r"""Linear recurrences with constant coefficients by the Z transform (ADR-0022 §6).

``y[n] - \frac12 y[n-1] = u[n]`` with ``y[-1] = 0``:

1. with ``y[0], y[1], …`` given for an equation with ``y[n-1]``, ``n + 1`` is written for
   ``n`` first;
2. both sides are transformed: ``Y(z) - \frac12(z^{-1}Y(z) + y[-1]) = \frac{z}{z-1}``;
3. the first values are put in; a value that is not given is a constant ``C_1``;
4. the equation is solved for ``Y(z)``;
5. ``y[n]`` is the inverse transform of ``Y(z)``;
6. values at other places give equations for the constants.

Without first values, an equation with an input and only earlier values of ``y`` describes a
system at rest: ``y[n] = 0`` for ``n < 0``."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field, replace

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import Add, Apply, Eq, Expr, Int, Meta, Mul, Neg, Sum, Sym, Tuple
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.fractions import gone, polynomial, solve_rows
from incal.solvers.laplace.linear import linear
from incal.solvers.odes.common import evaluated, neat, over_one_line, terms_of
from incal.solvers.z.common import (
    ONE,
    ZERO,
    Found,
    Work,
    ZError,
    depends,
    minus,
    power,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.z.forms import settled
from incal.solvers.z.forward import transform
from incal.solvers.z.inverse import invert
from incal.solvers.z.members import short
from incal.verify.recurrences import Initial, Recurrence, shift
from incal.verify.transform_terms import Reader

FAR: int = 40
"""Values at places up to here fix constants."""


@dataclass(frozen=True)
class Solved:
    """The sequence and the way to it."""

    rec: Recurrence
    """The equation that is transformed: with ``n + 1`` for ``n`` when this is needed."""
    ahead: int
    """How much ``n`` was moved."""
    formula: Expr
    steps: tuple[Step, ...]
    image: Expr
    """``Y(z)``"""
    first: Mapping[int, Expr]
    """The values that were put in: ``y[-1]`` or ``y[0]``, ``y[1]``"""
    at_rest: bool = False
    """No values are given: ``y[n] = 0`` for ``n < 0``."""
    constants: tuple[Sym, ...] = ()
    """The constants that stay."""
    general: Expr | None = None
    """The formula before values at other places are used."""
    fixed: Mapping[Sym, Expr] = field(default_factory=dict)
    """The constants that these values fix."""


def by_z_transform(
    w: Work, rec: Recurrence, new_constants: Callable[[int], Sequence[Sym]]
) -> Solved:
    """The solution of ``rec``; :class:`ZError` says why the method does not work."""
    name = _check(rec)
    plan = _plan(rec, name)
    eq, steps = plan.equation, []
    if plan.ahead:
        said: dict[str, Param] = {
            "n": rec.n,
            "later": total(rec.n, Int(plan.ahead)),
            "values": _listed([rec.element(name, Int(k)) for k in plan.places]),
        }
        said_first = "rec-shift" if rec.initial else "rec-shift-letters"
        steps.append(step(said_first, rec.equations[0], eq, said))
    w.earlier = frozenset() if plan.at_rest else frozenset({name})
    y = w.transform_of(name)
    images, ways = _transformed(w, eq)
    naming = Eq(y, w.goal(rec.element(name, rec.n)))
    steps.append(step("rec-transform", eq, images, {"name": naming}, ways))
    given = {i.place: i.value for i in rec.initial if i.place in plan.places}
    missing = [k for k in plan.places if k not in given]
    constants = tuple(new_constants(len(missing))) if missing else ()
    first = given | dict(zip(missing, constants, strict=True))
    first = {k: first[k] for k in plan.places}
    values: dict[Expr, Expr] = {rec.element(name, Int(k)): v for k, v in first.items()}
    put = Eq(_put_in(images.lhs, values), _put_in(images.rhs, values))
    if put != images:
        steps.append(_value_step(values, constants, images, put))
    image, more = _solve_for(w, y, put)
    steps += more
    found = invert(w, image)
    result, answer = Eq(y, image), Eq(rec.element(name, rec.n), found.value)
    steps.append(step("rec-inverse", result, answer, {"y": answer.lhs, "image": y}, found.steps))
    moved = replace(rec, equations=(eq,))
    out = Solved(
        moved, plan.ahead, found.value, tuple(steps), image, first, plan.at_rest, constants
    )
    elsewhere = [i for i in rec.initial if i.place not in plan.places]
    return _with_values_elsewhere(w, out, name, elsewhere) if elsewhere else out


# -- the equation --------------------------------------------------------------------------
def _check(rec: Recurrence) -> str:
    """One linear equation with constant coefficients"""
    if len(rec.names) != 1:
        raise ZError("z-rec-one")
    if rec.base > 1:
        raise ZError("z-rec-linear")
    (name,) = rec.names
    for side in (rec.equations[0].lhs, rec.equations[0].rhs):
        found = linear(side, lambda e: isinstance(e, Apply) and e.fn == name)
        if found is None:
            raise ZError("z-rec-linear")
        if any(depends(c, rec.n) for _, c in found.parts):
            raise ZError("z-rec-constant", {"n": rec.n})
    return name


@dataclass(frozen=True)
class _Plan:
    """Which first values are used, and how the equation is written"""

    equation: Eq
    ahead: int
    places: tuple[int, ...]
    at_rest: bool = False


def _plan(rec: Recurrence, name: str) -> _Plan:
    """An equation with ``y[-1]`` given is used as it stands. With ``y[0]`` given it is
    written for ``y[n+1]`` and ``y[n]``."""
    eq = rec.equations[0]
    shifts = [shift(e, rec.n) for e in elements(eq) if e.fn == name]
    low, high = min(shifts), max(shifts)
    own = tuple(range(min(low, 0), max(high, 0)))
    given = {i.place for i in rec.initial}
    if given and given <= set(own):
        return _Plan(eq, 0, own)
    if any(k < 0 for k in given):
        raise ZError("z-rec-places", {"values": _listed([rec.element(name, Int(k)) for k in own])})
    if not given and high <= 0 and _has_input(rec, eq):
        return _Plan(eq, 0, (), at_rest=True)
    places = tuple(range(high - low))
    if low == 0:
        return _Plan(eq, 0, places)
    return _Plan(_moved(rec, eq, -low), -low, places)


def _has_input(rec: Recurrence, eq: Eq) -> bool:
    """A step, an impulse or an input ``x[n]``"""
    return bool(rec.inputs) or any(
        isinstance(e, Apply) and e.fn in ("step", "impulse") for _, e in eq.walk()
    )


def _moved(rec: Recurrence, eq: Eq, ahead: int) -> Eq:
    """``y[n+1] - \\frac12 y[n] = u[n+1]`` for ``y[n] - \\frac12 y[n-1] = u[n]``"""
    put: dict[Expr, Expr] = {rec.n: total(rec.n, Int(ahead))}

    def moved(e: Expr) -> Expr:
        if isinstance(e, Apply) and (not e.is_known or e.fn in ("step", "impulse")):
            return replace(e, args=tuple(tidy(expand(substitute(a, put))) for a in e.args))
        if e == rec.n:
            return put[rec.n]
        children = e.children()
        new = tuple(moved(c) for c in children)
        return e if new == children else _tidy_part(e.rebuild(new))

    return Eq(moved(eq.lhs), moved(eq.rhs))


def _tidy_part(e: Expr) -> Expr:
    """``2^{n+1}`` for ``2^{(n+2)-1}``"""
    return e if any(isinstance(x, Apply) for _, x in e.walk()) else tidy(e)


def _listed(items: Sequence[Expr]) -> Expr:
    return items[0] if len(items) == 1 else Tuple(tuple(items), Meta(hints=("bare",)))


# -- the transforms --------------------------------------------------------------------------
def _transformed(w: Work, eq: Eq) -> tuple[Eq, list[Step]]:
    """The transforms of both sides, and the steps to them"""
    sides: list[Expr] = []
    steps: list[Step] = []
    for side in (eq.lhs, eq.rhs):
        if side == ZERO:
            sides.append(ZERO)
            continue
        found = _side(w, side)
        sides.append(found.value)
        if len(found.steps) == 1:
            steps += found.steps
        else:
            steps.append(step("one", found.start, found.value, {"value": found.value}, found.steps))
    return Eq(sides[0], sides[1]), steps


def _side(w: Work, side: Expr) -> Found:
    """The transform of one side; every delay ``z^{-k}`` stays a factor"""
    parts = [x for t in terms_of(side) for x in _apart(w, t)]
    if len(parts) == 1:
        return _one(w, parts[0]) if parts[0] == side else _one(w, side)
    goal = w.goal(side)
    pairs = [split_constant(x, w.n) for x in parts]
    found = [_one(w, g) for _, g in pairs]
    start = total(*(product(c, x.start) for (c, _), x in zip(pairs, found, strict=True)))
    values = total(*(product(c, x.value) for (c, _), x in zip(pairs, found, strict=True)))
    steps = [step("linear", goal, start, {"f": side})]
    ways: list[Step] = []
    for x in found:
        if len(x.steps) == 1:
            ways += x.steps
        else:
            ways.append(step("one", x.start, x.value, {"value": x.value}, x.steps))
    steps.append(step("each", start, values, {}, ways))
    return Found(goal, values, tuple(steps))


def _apart(w: Work, t: Expr) -> list[Expr]:
    """``2^nu[n]`` and ``-2^nu[n-3]`` for ``2^n(u[n] - u[n-3])``"""
    if isinstance(t, Neg):
        return [minus(x) for x in _apart(w, t.arg)]
    if not isinstance(t, Mul):
        return [t]
    for i, f in enumerate(t.factors):
        if isinstance(f, Add) and any(_place(w, x) is not None for x in f.terms):
            rest = [*t.factors[:i], *t.factors[i + 1 :]]
            return [product(*rest, x) for x in f.terms]
    return [t]


def _place(w: Work, e: Expr) -> int | None:
    """3 for ``2^nu[n-3]`` and ``\\delta[n-3]``"""
    found = []
    for _, x in e.walk():
        if isinstance(x, Apply) and x.fn in ("step", "impulse"):
            k = tidy(expand(total(w.n, minus(x.args[0]))))
            if not isinstance(k, Int):
                return None
            found.append(k.value)
    return max(found) if found else None


def _one(w: Work, g: Expr) -> Found:
    """``z^{-3}\\frac{z}{z-1}`` for ``u[n-3]``"""
    found = transform(w, g)
    k = _place(w, g)
    if k is None or k < 1 or has_unknown(found.value):
        return found
    inner = _in_one(w, product(power(w.z, Int(k)), found.value))
    delayed = product(power(w.z, Int(-k)), inner)
    steps = found.steps
    if steps and steps[-1].rule_id == "z.simplify":
        steps = steps[:-1]
        if steps and steps[-1].after == delayed:
            return Found(found.start, delayed, steps)
        steps = found.steps
    if delayed == found.value:
        return found
    if len(steps) == 1:
        only = replace(steps[0], after=delayed)
        return Found(found.start, delayed, (only,))
    return Found(
        found.start,
        delayed,
        (
            *steps,
            step("rec-delay", found.value, delayed, {"k": Int(k), "delay": power(w.z, Int(-k))}),
        ),
    )


# -- the first values ------------------------------------------------------------------------
def _put_in(e: Expr, values: Mapping[Expr, Expr]) -> Expr:
    """``Y(z) - \\frac12(z^{-1}Y(z) + 3)``: the values in the place of ``y[-1]``"""
    put = {x: v for _, x in e.walk() for place, v in values.items() if x == place}
    if not put:
        return e
    return _with_numbers(substitute(e, put))


def _with_numbers(e: Expr) -> Expr:
    """``z^{-1}Y(z)`` for ``z^{-1}Y(z) + z^{-1} \\cdot 0``; nothing else is changed"""
    children = e.children()
    new = tuple(_with_numbers(c) for c in children)
    if isinstance(e, Add):
        return total(*(x for x in new if x != ZERO))
    if isinstance(e, Neg):
        return ZERO if new[0] == ZERO else minus(new[0])
    if isinstance(e, Mul):
        out = ZERO if ZERO in new else product(*(x for x in new if x != ONE))
        return out if has_unknown(out) else tidy(out)
    return e if new == children else e.rebuild(new)


def _value_step(
    values: Mapping[Expr, Expr], constants: Sequence[Sym], before: Expr, after: Expr
) -> Step:
    pairs = [Eq(place, v) for place, v in values.items()]
    named = [p for p in pairs if p.rhs in constants]
    said = [p for p in pairs if p not in named]
    if not named:
        return step("rec-values", before, after, {"values": _listed(said)})
    if not said:
        return step("rec-values-letters", before, after, {"letters": _listed(named)})
    both: dict[str, Param] = {"values": _listed(said), "letters": _listed(named)}
    return step("rec-values-some", before, after, both)


# -- Y(z) --------------------------------------------------------------------------------------
def _solve_for(w: Work, y: Apply, eq: Eq) -> tuple[Expr, list[Step]]:
    found = linear(total(eq.lhs, minus(eq.rhs)), lambda e: e == y)
    if found is None:
        raise ZError("z-rec-linear")
    front = _front(w, found.of(y))
    groups = _groups(w, [minus(r) for r in found.rest])
    right = total(*(_joined(w, k, unknown, inner) for (k, unknown), inner in groups))
    value = total(
        *(
            _joined(w, k, unknown, _in_one(w, quotient(inner, front)))
            for (k, unknown), inner in groups
        )
    )
    before, after = Eq(product(front, y), right), Eq(y, value)
    children: list[Step] = []
    if before not in (eq, after):
        children.append(step("rec-collect", eq, before, {"image": y}))
        children.append(step("rec-divide", before, after, {"front": front}))
    return value, [
        step("rec-solve", eq, after, {"image": y}, children if len(children) > 1 else ())
    ]


def _front(w: Work, c: Expr) -> Expr:
    """``1 - \\frac56 z^{-1} + \\frac16 z^{-2}``"""
    m = max((_delay(t, w.z) for t in terms_of(c)), default=0)
    whole = neat(expand(product(power(w.z, Int(m)), c)))
    p = polynomial(whole, w.z, Reader(w.z, ()))
    if not p:
        raise ZError("z-rec-no-formula")
    pairs = [(neat(x), k - m) for k, x in enumerate(p) if not gone(x)]
    return total(*(product(x, power(w.z, Int(k))) for x, k in reversed(pairs)))


type _Key = tuple[int, Expr | None]


def _in_one(w: Work, e: Expr) -> Expr:
    """One fraction, with factors below"""
    return settled(tidy(quotient(*over_one_line(e))), w.z)


def _groups(w: Work, parts: Sequence[Expr]) -> list[tuple[_Key, Expr]]:
    """The terms with the same delay, and with the same unknown transform, in one fraction"""
    found: dict[_Key, list[Expr]] = {}
    for x in parts:
        for t in terms_of(expand(x) if has_unknown(x) else x):
            unknown = next(
                (u for _, u in t.walk() if isinstance(u, Apply) and u.fn in w.names), None
            )
            k = 0 if unknown is not None else _delay(t, w.z)
            rest = t if unknown is None else quotient(t, unknown)
            rest = product(power(w.z, Int(k)), rest) if k else rest
            found.setdefault((k, unknown), []).append(rest)
    out: list[tuple[_Key, Expr]] = []
    for key, items in found.items():
        inner = _in_one(w, total(*items))
        if not gone(inner):
            out.append((key, inner))
    return out


def _delay(t: Expr, z: Sym) -> int:
    """3 for ``4z^{-3}\\frac{z}{z-1}``"""
    if isinstance(t, Neg):
        return _delay(t.arg, z)
    for x in t.factors if isinstance(t, Mul) else (t,):
        for k in range(1, FAR):
            if x == power(z, Int(-k)):
                return k
    return 0


def _joined(w: Work, k: int, unknown: Expr | None, inner: Expr) -> Expr:
    """``z^{-3}\\frac{z}{z-1}``, ``\\frac{z}{z-1}X(z)``"""
    if isinstance(inner, Neg):
        return minus(_joined(w, k, unknown, inner.arg))
    delay = [power(w.z, Int(-k))] if k else []
    return product(*delay, inner, *([] if unknown is None else [unknown]))


# -- values at other places ----------------------------------------------------------------------
def _with_values_elsewhere(
    w: Work, found: Solved, name: str, elsewhere: Sequence[Initial]
) -> Solved:
    """Every other value is a linear equation for the constants."""
    rec = found.rec
    if not found.constants:  # more values than needed
        for i in elsewhere:
            if not gone(neat(total(value_at(w, found.formula, i.place), minus(i.value)))):
                element = rec.element(name, Int(i.place))
                raise ZError("recurrence-does-not-fit", {"element": element, "value": i.value})
        return found
    if len(elsewhere) != len(found.constants):
        raise ZError("z-rec-count")
    rows: list[list[Expr]] = []
    right: list[Expr] = []
    ways: list[Step] = []
    for i in elsewhere:
        parts = linear(value_at(w, found.formula, i.place), lambda e: e in found.constants)
        if parts is None:
            raise ZError("z-rec-no-formula")
        row = [neat(parts.of(c)) for c in found.constants]
        rows.append(row)
        right.append(neat(total(i.value, *(minus(r) for r in parts.rest))))
        kept = [(c, x) for c, x in zip(row, found.constants, strict=True) if not gone(c)]
        said = Eq(rec.element(name, Int(i.place)), i.value)
        line = Eq(total(*(product(c, x) for c, x in kept)), right[-1])
        ways.append(step("rec-value-equation", said, line, {"value": said}))
    values = solve_rows(rows, right)
    if values is None:
        raise ZError("z-rec-not-one")
    fixed = {c: neat(v) for c, v in zip(found.constants, values, strict=True)}
    put: dict[Expr, Expr] = {c: v for c, v in fixed.items()}
    special = short(w, tidy(substitute(found.formula, put)))
    y = rec.element(name, rec.n)
    listed = _listed([Eq(c, v) for c, v in fixed.items()])
    last = step("rec-constants", Eq(y, found.formula), Eq(y, special), {"constants": listed}, ways)
    return replace(
        found,
        formula=special,
        steps=(*found.steps, last),
        general=found.formula,
        fixed=fixed,
        constants=(),
    )


def value_at(w: Work, f: Expr, k: int) -> Expr:
    """The formula at ``n = k``, with the values of the steps and impulses there"""
    put: dict[Expr, Expr] = {}
    for _, x in f.walk():
        if isinstance(x, Apply) and x.fn in ("step", "impulse"):
            u = tidy(substitute(x.args[0], {w.n: Int(k)}))
            if not isinstance(u, Int):
                raise ZError("z-rec-no-formula")
            put[x] = ONE if (u.value >= 0 if x.fn == "step" else u.value == 0) else ZERO
        elif isinstance(x, Sum):
            raise ZError("z-rec-no-formula")
    value = substitute(f, put) if put else f
    return tidy(expand(neat(evaluated(substitute(value, {w.n: Int(k)})))))


__all__ = ["Solved", "by_z_transform", "value_at"]
