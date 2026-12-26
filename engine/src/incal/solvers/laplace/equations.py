r"""Linear differential equations with constant coefficients by the Laplace transform
(P5.15g).

``y'' + 3y' + 2y = e^{-t}`` with ``y(0) = 1`` and ``y'(0) = 0``:

1. both sides are transformed: ``(s^2 + 3s + 2)Y(s) - sy(0) - y'(0) - 3y(0) =
   \frac{1}{s + 1}``;
2. the values at 0 are put in; a value that is not given is a constant ``C_1``;
3. the equation is solved for ``Y(s)``;
4. ``y`` is the inverse transform of ``Y(s)``;
5. values at other places give equations for the constants.

Two equations give two linear equations for ``X(s)`` and ``Y(s)``. Integral equations with a
convolution, ``y(t) = t + \int_0^t y(\tau)\sin(t - \tau)\,d\tau``, take the same way."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace

from incal.algebra.simplify import tidy
from incal.algebra.terms import expand
from incal.core.steps import Step, VStatus
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.solvers.laplace.answers import answer_of, in_short
from incal.solvers.laplace.common import (
    ONE,
    ZERO,
    Found,
    LaplaceError,
    Work,
    depends,
    facing,
    is_letter_free,
    minus,
    neat,
    product,
    quotient,
    step,
    terms_of,
    total,
    worked_out,
)
from incal.solvers.laplace.forms import factors_of
from incal.solvers.laplace.forward import start_value, transform
from incal.solvers.laplace.fractions import gone, solve_rows
from incal.solvers.laplace.linear import coefficient, is_transform_name, linear
from incal.solvers.odes.common import shortest
from incal.verify.check import equivalent
from incal.verify.intervals import derivative
from incal.verify.odes import Given, Ode

PRIME = Meta(hints=("prime",))
_LATER = Frac(Int(7), Int(5))
"""A function of ``t - v`` stays the same when both are later by any time."""


type Param = Expr | str | int


@dataclass(frozen=True)
class Lines:
    """``a X(s) + b Y(s) = r``: the coefficients and the right sides of the equations."""

    rows: tuple[tuple[Expr, ...], ...]
    right: tuple[Expr, ...]
    shown: tuple[Apply, ...]

    def line(self, i: int) -> Eq:
        parts = [product(c, y) for c, y in zip(self.rows[i], self.shown, strict=True)]
        kept = [p for p, c in zip(parts, self.rows[i], strict=True) if not gone(c)]
        return Eq(total(*kept), self.right[i])


@dataclass(frozen=True)
class Solved:
    """The functions and the way to them."""

    start: Expr
    """The equation, or both of them."""
    formulas: tuple[Expr, ...]
    """One for each function."""
    steps: tuple[Step, ...]
    images: Mapping[str, Expr]
    """``Y``: its formula in ``s``."""
    first: Mapping[str, tuple[Expr, ...]]
    """``y``: ``(y(0), y'(0))``; constants for the values that are not given."""
    constants: tuple[Sym, ...] = ()
    """The constants that stay."""
    general: tuple[Expr, ...] | None = None
    """The functions before values at other places are used."""
    fixed: Mapping[Sym, Expr] = field(default_factory=dict)
    """The constants that these values fix."""

    @property
    def at_zero(self) -> dict[str, tuple[Expr, ...]]:
        """``first`` with the values of the constants."""
        put: dict[Expr, Expr] = {c: v for c, v in self.fixed.items()}
        return {n: tuple(substitute(v, put) for v in vs) for n, vs in self.first.items()}


def by_laplace(w: Work, ode: Ode, new_constant: Callable[[int], Sequence[Sym]]) -> Solved:
    """The solutions of ``ode``; :class:`LaplaceError` says why the method does not work."""
    check_linear(ode)
    start = _together(ode.equations)
    images: list[Eq] = []
    ways: list[Step] = []
    for eq in ode.equations:
        both, way = _transformed(w, ode, eq)
        images.append(both)
        ways += way
    shown = [_name(w, name) for name in ode.names]
    after = _together(images)
    pairs = zip(ode.names, shown, strict=True)
    names: dict[str, Param] = {
        "names": _listed([Eq(y, w.forward(ode.function(name))) for name, y in pairs])
    }
    key = "ode-transform" if len(shown) == 1 else "ode-transform-both"
    steps = [step(key, start, after, names, ways)]
    first, constants = _first_values(w, ode, new_constant)
    values = _values_at_zero(w, ode, first)
    put = [Eq(_put_in(eq.lhs, values), _put_in(eq.rhs, values)) for eq in images]
    if values and _together(put) != after:
        steps.append(_value_step(w, ode, first, after, _together(put)))
    formulas, more = _solved(w, shown, put)
    steps += more
    found_functions: list[Expr] = []
    for name, y, value in zip(ode.names, shown, formulas, strict=True):
        found = answer_of(w, value)
        result = worked_out(found.value) if is_letter_free(found.value) else found.value
        inner = found if result == found.value else replace(found, value=result)
        before, answer = Eq(y, value), Eq(ode.function(name), result)
        said: dict[str, Param] = {"y": answer.lhs, "image": y}
        steps.append(step("ode-inverse", before, answer, said, inner.steps))
        found_functions.append(result)
    general = tuple(found_functions)
    whole = {y.fn: v for y, v in zip(shown, formulas, strict=True)}
    elsewhere = [g for g in ode.given if not _is_at_zero(g)]
    solved = Solved(start, general, tuple(steps), whole, first, constants)
    return _with_values_elsewhere(w, ode, solved, elsewhere) if elsewhere else solved


# -- the equation --------------------------------------------------------------------------
def check_linear(ode: Ode) -> None:
    """The method needs a linear equation with constant coefficients; an integral of the
    function counts as one more function."""

    def is_unit(e: Expr) -> bool:
        inner = e.expr if isinstance(e, Derivative) else e
        return inner in ode.functions or _is_area(e, ode)

    for eq in ode.equations:
        for side in (eq.lhs, eq.rhs):
            found = linear(side, is_unit)
            if found is None:
                raise LaplaceError("laplace-ode-linear")
            if any(depends(c, ode.x) for _, c in found.parts):
                raise LaplaceError("laplace-ode-constant", {"t": ode.x})
            for area in (u for u, _ in found.parts if isinstance(u, Integral)):
                _check_area(area, ode)


def _is_area(e: Expr, ode: Ode) -> bool:
    return isinstance(e, Integral) and _has_functions(e.expr, ode)


def _has_functions(e: Expr, ode: Ode) -> bool:
    return any(isinstance(n, Apply) and n.fn in ode.names for _, n in e.walk())


def _check_area(area: Integral, ode: Ode) -> None:
    """``\\int_0^t y(\\tau)k(t - \\tau)\\,d\\tau``: linear, and a convolution."""
    inside = linear(area.expr, lambda e: isinstance(e, Apply) and e.fn in ode.names)
    if inside is None:
        raise LaplaceError("laplace-ode-linear")
    v, t = area.var, ode.x
    for f, k in inside.parts:
        assert isinstance(f, Apply)
        # y(t - v)k(v) becomes y(v)k(t - v)
        at = k if f.args == (v,) else substitute(k, {v: total(t, minus(v))})
        later = substitute(at, {v: total(v, _LATER), t: total(t, _LATER)})
        if equivalent(later, at).status is VStatus.FAILED:
            raise LaplaceError("laplace-ode-kernel", {"t": t, "v": v})


def _together(equations: Sequence[Eq]) -> Expr:
    return equations[0] if len(equations) == 1 else Tuple(tuple(equations))


def _listed(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


def _name(w: Work, name: str) -> Apply:
    return w.transform_of(name)


def _transformed(w: Work, ode: Ode, eq: Eq) -> tuple[Eq, list[Step]]:
    """The transforms of both sides, and the steps to them."""
    sides: list[Expr] = []
    steps: list[Step] = []
    for side in (eq.lhs, eq.rhs):
        if side == ZERO:
            sides.append(ZERO)
            continue
        found = transform(w, side)
        sides.append(found.value)
        if len(found.steps) == 1:
            steps += found.steps
        else:
            steps.append(step("one", found.start, found.value, {"value": found.value}, found.steps))
    return Eq(sides[0], sides[1]), steps


# -- the values at 0 ---------------------------------------------------------------------
def _is_at_zero(g: Given) -> bool:
    return g.at == ZERO


def _first_values(
    w: Work, ode: Ode, new_constant: Callable[[int], Sequence[Sym]]
) -> tuple[dict[str, tuple[Expr, ...]], tuple[Sym, ...]]:
    """``y(0)``, ``y'(0)``, … for every function; a constant for each value that is not given."""
    given = {(g.name, g.order): g.value for g in ode.given if _is_at_zero(g)}
    wanted = [(n, k) for n, order in zip(ode.names, ode.orders, strict=True) for k in range(order)]
    missing = [place for place in wanted if place not in given]
    constants = tuple(new_constant(len(missing))) if missing else ()
    letters = dict(zip(missing, constants, strict=True))
    first = {
        name: tuple(given.get((name, k), letters.get((name, k), ZERO)) for k in range(order))
        for name, order in zip(ode.names, ode.orders, strict=True)
    }
    return first, constants


def _values_at_zero(w: Work, ode: Ode, first: Mapping[str, tuple[Expr, ...]]) -> dict[Expr, Expr]:
    out: dict[Expr, Expr] = {}
    for name, values in first.items():
        f = ode.function(name)
        for k, value in enumerate(values):
            out[start_value(w, f, k)] = value
    return out


def _put_in(e: Expr, values: Mapping[Expr, Expr]) -> Expr:
    """``3(sY(s) - 1)``: the values in the place of ``y(0)``."""
    put = {n: v for _, n in e.walk() for place, v in values.items() if _same_place(n, place)}
    if not put:
        return e
    parts = [tidy(x) for x in terms_of(substitute(e, put))]
    return total(*(p for p in parts if p != ZERO))


def _same_place(a: Expr, b: Expr) -> bool:
    if isinstance(a, At) and isinstance(b, At):
        one, two = a.expr, b.expr
        return (
            isinstance(one, Derivative)
            and isinstance(two, Derivative)
            and one.order == two.order
            and one.expr == two.expr
            and a.point == b.point
        )
    return a == b


def _value_step(
    w: Work, ode: Ode, first: Mapping[str, tuple[Expr, ...]], before: Expr, after: Expr
) -> Step:
    said: list[Expr] = []
    named: list[Expr] = []
    for name, values in first.items():
        f = ode.function(name)
        for k, value in enumerate(values):
            is_given = any(g.name == name and g.order == k and _is_at_zero(g) for g in ode.given)
            (said if is_given else named).append(Eq(start_value(w, f, k), value))
    if not named:
        return step("ode-values", before, after, {"values": _listed(said)})
    if not said:
        return step("ode-values-letters", before, after, {"letters": _listed(named)})
    params: dict[str, Param] = {"values": _listed(said), "letters": _listed(named)}
    return step("ode-values-some", before, after, params)


def with_given_values(w: Work, found: Found, given: Sequence[Given]) -> Found:
    """The transform with ``y(0) = 1`` and ``y'(0) = 2`` put in."""
    places = {start_value(w, Apply(g.name, (w.t,)), g.order): g.value for g in given}
    after = _put_in(found.value, places)
    if after == found.value:
        return found
    is_name = is_transform_name(w.names)
    parts = linear(after, is_name)
    if parts is not None:
        fronts = [product(coefficient(c, w.s), y) for y, c in parts.parts]
        after = total(*fronts, *terms_of(facing(expand(neat(total(*parts.rest))), w.s)))
    said = _listed([Eq(place, value) for place, value in places.items()])
    return found.then(after, lambda a, b: step("ode-values", a, b, {"values": said}))


# -- Y(s) ----------------------------------------------------------------------------------
def _solved(
    w: Work, shown: Sequence[Apply], equations: Sequence[Eq]
) -> tuple[list[Expr], list[Step]]:
    """The formulas of the transforms."""
    is_name = is_transform_name({y.fn: "" for y in shown})
    rows: list[list[Expr]] = []
    right: list[Expr] = []
    for eq in equations:
        found = linear(total(eq.lhs, minus(eq.rhs)), is_name)
        if found is None:
            raise LaplaceError("laplace-ode-linear")
        rows.append([coefficient(found.of(y), w.s) for y in shown])
        right.append(_grouped(w, [minus(r) for r in found.rest]))
    if len(shown) == 1:
        return _one(w, shown[0], equations[0], rows[0][0], right[0])
    return _two(w, equations, Lines(tuple(map(tuple, rows)), tuple(right), tuple(shown)))


def _one(w: Work, y: Apply, eq: Eq, front: Expr, right: Expr) -> tuple[list[Expr], list[Step]]:
    if gone(front):
        raise LaplaceError("laplace-ode-no-formula")
    front = facing(neat(front), w.s) if isinstance(front, Add) and _has_fraction(front) else front
    before = Eq(product(front, y), right)
    value = _divided(w, right, _with_plain_roots(front, w.s))
    after = Eq(y, value)
    children = []
    if before not in (eq, after):
        children.append(step("ode-collect", eq, before, {"image": y}))
        if front != ONE:
            children.append(step("ode-divide", before, after, {"front": front}))
    said: dict[str, Param] = {"image": y, "front": front}
    return [value], [step("ode-solve", eq, after, said, children if len(children) > 1 else ())]


def _with_plain_roots(e: Expr, s: Sym) -> Expr:
    """``\\frac{\\sqrt{\\pi}}{\\sqrt{s}}`` for ``\\sqrt{\\frac{\\pi}{s}}``"""
    if isinstance(e, Root) and isinstance(e.radicand, Frac) and depends(e.radicand.den, s):
        return quotient(replace(e, radicand=e.radicand.num), replace(e, radicand=e.radicand.den))
    children = e.children()
    new = tuple(_with_plain_roots(c, s) for c in children)
    return e if new == children else e.rebuild(new)


def _has_fraction(e: Expr) -> bool:
    return any(isinstance(n, Frac) for _, n in e.walk())


def _two(w: Work, equations: Sequence[Eq], x: Lines) -> tuple[list[Expr], list[Step]]:
    """Two linear equations: the other transform is eliminated."""
    before = _together(equations)
    ordered = _together([x.line(0), x.line(1)])
    steps: list[Step] = []
    if ordered != before:
        steps.append(step("ode-collect-both", before, ordered, {"images": _listed(x.shown)}))
    (a, b), (c, d) = x.rows
    r1, r2 = x.right
    if gone(b) or gone(c):
        return _one_after_the_other(w, x, (0, 1) if gone(b) else (1, 0), steps)
    whole = neat(total(product(a, d), minus(product(b, c))))
    if gone(whole):
        raise LaplaceError("laplace-ode-no-formula")
    whole = facing(whole, w.s)
    values: list[Expr] = []
    for i, y in enumerate(x.shown):
        first, second = (d, b) if i == 0 else (c, a)
        top = [(r1, first), (minus(r2), second)] if i == 0 else [(r2, second), (minus(r1), first)]
        right = _grouped(w, [product(z, u) for r, u in top for z in terms_of(r)])
        value = _divided(w, right, whole)
        middle, after = Eq(product(whole, y), right), Eq(y, value)
        params: dict[str, Param] = {
            "image": y,
            "other": x.shown[1 - i],
            "first": first,
            "second": second,
        }
        way = [
            step("ode-eliminate", ordered, middle, params),
            step("ode-divide", middle, after, {"front": whole}),
        ]
        steps.append(step("ode-one-image", ordered, after, {"image": y}, way))
        values.append(value)
    return values, steps


def _one_after_the_other(
    w: Work, x: Lines, order: tuple[int, int], steps: list[Step]
) -> tuple[list[Expr], list[Step]]:
    """One of the equations has only one of the transforms."""
    i, j = order  # equation i has only the transform i
    y, z = x.shown[i], x.shown[j]
    if gone(x.rows[i][i]) or gone(x.rows[j][j]):
        raise LaplaceError("laplace-ode-no-formula")
    value = _divided(w, x.right[i], x.rows[i][i])
    known = Eq(y, value)
    if x.line(i) != known:
        steps.append(step("ode-divide", x.line(i), known, {"front": x.rows[i][i]}))
    front = x.rows[j][i]
    more = [minus(product(front, u)) for u in terms_of(value)] if not gone(front) else []
    other = _divided(w, _grouped(w, [*terms_of(x.right[j]), *more]), x.rows[j][j])
    after = Eq(z, other)
    if gone(front):
        steps.append(step("ode-divide", x.line(j), after, {"front": x.rows[j][j]}))
    else:
        params: dict[str, Param] = {"image": z, "known": known}
        steps.append(step("ode-put-image", _together([x.line(j), known]), after, params))
    return [value, other] if i == 0 else [other, value], steps


def _divided(w: Work, right: Expr, front: Expr) -> Expr:
    """Every part of ``right`` over ``front``, as one fraction in lowest terms."""
    if right == ZERO:
        return ZERO
    out: list[Expr] = []
    for rest, inner in _parts(w, terms_of(right)):
        short = neat(quotient(inner, front))
        out.append(_with_rest(short, rest))
    return total(*out)


def _grouped(w: Work, parts: Iterable[Expr]) -> Expr:
    """The terms with the same delay ``e^{-as}`` or the same unknown transform in one fraction."""
    out = [_with_rest(_one_fraction(w, inner), rest) for rest, inner in _parts(w, parts)]
    return total(*(x for x in out if x != ZERO))


def _one_fraction(w: Work, e: Expr) -> Expr:
    if not isinstance(e, Add) or not _has_fraction_in(e, w.s):
        return facing(shortest(tidy(e), neat(e)), w.s)
    return neat(e)


def _has_fraction_in(e: Expr, s: Sym) -> bool:
    return any(isinstance(n, Frac) and depends(n.den, s) for _, n in e.walk())


def _with_rest(inner: Expr, rest: tuple[Expr, ...]) -> Expr:
    if not rest or inner == ZERO:
        return inner
    if isinstance(inner, Neg):
        return minus(_with_rest(inner.arg, rest))
    if isinstance(inner, Frac):
        return quotient(product(inner.num, *rest), inner.den)
    return product(inner, *rest)


def _parts(w: Work, parts: Iterable[Expr]) -> list[tuple[tuple[Expr, ...], Expr]]:
    """``(rest, inner)`` for each delay and each function of ``s`` that is not a quotient of
    polynomials: ``rest`` has these factors, ``inner`` the sum of what they are multiplied with."""
    groups: list[tuple[tuple[Expr, ...], list[Expr]]] = []
    for x in parts:
        for y in _opened(w, x):
            rest, inner = _apart(w, y)
            for known, found in groups:
                if known == rest:
                    found.append(inner)
                    break
            else:
                groups.append((rest, [inner]))
    return [(rest, total(*found)) for rest, found in groups]


def _opened(w: Work, x: Expr) -> list[Expr]:
    """``\\frac{1}{s}`` and ``-\\frac{e^{-2s}}{s}`` for ``\\frac{1 - e^{-2s}}{s}``"""
    if isinstance(x, (Mul, Frac)):
        above, below = _sides(x)
        sums = [f for f in above if isinstance(f, Add) and _has_special(w, f)]
        if sums:
            others = [f for f in above if f is not sums[0]]
            return [
                z for y in sums[0].terms for z in _opened(w, quotient(product(*others, y), below))
            ]
    if isinstance(x, Add):
        return [z for y in x.terms for z in _opened(w, y)]
    if isinstance(x, Neg):
        return [minus(z) for z in _opened(w, x.arg)]
    return [x]


def _has_special(w: Work, e: Expr) -> bool:
    return any(_is_special(w, n) for _, n in e.walk())


def _is_special(w: Work, e: Expr) -> bool:
    """A function of ``s`` that is not a quotient of polynomials."""
    if not depends(e, w.s):
        return False
    if isinstance(e, Pow):
        return depends(e.exp, w.s) or not isinstance(e.exp, Int)
    return isinstance(e, (Apply, Root, Derivative))


def _apart(w: Work, x: Expr) -> tuple[tuple[Expr, ...], Expr]:
    if isinstance(x, Neg):
        rest, inner = _apart(w, x.arg)
        return rest, minus(inner)
    above, under = _sides(x)
    rest = tuple(f for f in above if _has_special(w, f))
    inner = product(*(f for f in above if not _has_special(w, f)))
    special = [f for f in factors_of(under) if _has_special(w, f)]
    if special:
        under = product(*(f for f in factors_of(under) if not _has_special(w, f)))
        rest = (quotient(ONE, product(*special)), *rest)
    return rest, quotient(inner, under)


def _sides(x: Expr) -> tuple[list[Expr], Expr]:
    """The factors above and what is below: ``s\\frac{e^{-s}}{s}`` has one fraction inside."""
    above: list[Expr] = []
    below: list[Expr] = []
    for f in factors_of(x):
        if isinstance(f, Frac):
            inner, under = _sides(f.num)
            above += inner
            below += [f.den, *([] if under == ONE else [under])]
        else:
            above.append(f)
    return above, product(*below)


# -- values at other places --------------------------------------------------------------------
def _with_values_elsewhere(w: Work, ode: Ode, found: Solved, elsewhere: Sequence[Given]) -> Solved:
    """Every other value is a linear equation for the constants."""
    if len(elsewhere) != len(found.constants):
        raise LaplaceError("laplace-ode-values-count")
    formulas = dict(zip(ode.names, found.formulas, strict=True))
    rows: list[list[Expr]] = []
    right: list[Expr] = []
    ways: list[Step] = []
    for g in elsewhere:
        value = _value_at(w, formulas[g.name], g)
        parts = linear(value, lambda e: e in found.constants)
        if parts is None:
            raise LaplaceError("laplace-ode-no-formula")
        row = [neat(parts.of(c)) for c in found.constants]
        rows.append(row)
        right.append(neat(total(g.value, *(minus(r) for r in parts.rest))))
        line = total(
            *(product(c, x) for c, x in zip(row, found.constants, strict=True) if not gone(c))
        )
        said = Eq(_place_of(w, ode, g), g.value)
        ways.append(step("ode-value-equation", said, Eq(line, right[-1]), {"value": said}))
    values = solve_rows(rows, right)
    if values is None:
        raise LaplaceError("laplace-ode-values-not-one")
    fixed = {c: neat(v) for c, v in zip(found.constants, values, strict=True)}
    put: dict[Expr, Expr] = {c: v for c, v in fixed.items()}
    special = tuple(in_short(w, _tidied_parts(substitute(f, put))) for f in found.formulas)
    before = _answers(ode, found.formulas)
    after = _answers(ode, special)
    listed = _listed([Eq(c, v) for c, v in fixed.items()])
    last = step("ode-constants", before, after, {"constants": listed}, ways)
    return replace(
        found,
        formulas=special,
        steps=(*found.steps, last),
        general=found.formulas,
        fixed=fixed,
    )


def _tidied_parts(e: Expr) -> Expr:
    parts = [tidy(x) for x in terms_of(e)]
    return total(*(p for p in parts if p != ZERO))


def _answers(ode: Ode, formulas: Sequence[Expr]) -> Expr:
    """``y = …``, or both functions"""
    return _together([Eq(ode.function(n), f) for n, f in zip(ode.names, formulas, strict=True)])


def _place_of(w: Work, ode: Ode, g: Given) -> Expr:
    """``y'(\\pi)``"""
    f = ode.function(g.name)
    if g.order == 0:
        return Apply(g.name, (g.at,))
    return At(Derivative(f, w.t, g.order, PRIME), w.t, g.at)


def _value_at(w: Work, f: Expr, g: Given) -> Expr:
    """``y^{(k)}(a)`` with the values that the step functions have there."""
    put: dict[Expr, Expr] = {}
    for _, n in f.walk():
        if isinstance(n, Apply) and n.fn == "step":
            u = tidy(substitute(n.args[0], {w.t: g.at}))
            if u != ZERO and not w.is_positive(u) and not w.is_positive(tidy(minus(u))):
                raise LaplaceError("laplace-ode-no-formula")
            put[n] = ONE if u == ZERO or w.is_positive(u) else ZERO
        elif isinstance(n, Apply) and n.fn == "impulse":
            raise LaplaceError("laplace-ode-no-formula")
    value = substitute(f, put) if put else f
    for _ in range(g.order):
        value = derivative(value, w.t)
    return tidy(expand(worked_out(substitute(value, {w.t: g.at}))))


__all__ = ["Solved", "by_laplace", "check_linear", "with_given_values"]
