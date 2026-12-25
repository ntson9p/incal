r"""Equations of the first order that a substitution makes separable or linear
(ADR-0020 §6): ``u = y^{1-n}`` for Bernoulli's equation, ``y = ux`` for homogeneous ones,
``u = ax + by + c``, and ``y = y_1 + \frac{1}{u}`` for Riccati's equation when one solution
``y_1`` is easy to find.

The equation for ``u`` is a question of its own (:func:`solve_for`); its steps stand
inside one step of the solution."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import islice
from typing import Final

import mpmath

from incal.algebra.terms import expand, is_positive
from incal.core.steps import Step
from incal.ir.build import num, power
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Gt, Int, Mul, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.common import (
    ONE,
    PM,
    SURE,
    ZERO,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    functions,
    is_number,
    linear_in,
    minus,
    neat,
    one_fraction,
    product,
    quotient,
    same,
    size,
    terms_of,
    total,
)
from incal.solvers.odes.linear import linear
from incal.solvers.odes.reading import is_solution, slope_of
from incal.solvers.odes.relation import Right, Stage, positive_first, solve_relation
from incal.solvers.odes.separable import direct, finished, separable
from incal.verify.check import equivalent
from incal.verify.evaluate import mp_value
from incal.verify.intervals import derivative

INNER: Final = (direct, separable, linear)
WAYS: Final = 2
"""Answers for ``u`` that are tried."""
PLACES: Final = (Fraction(13, 10), Fraction(7, 10))


# -- the equation for u ----------------------------------------------------------------------------
@dataclass(frozen=True)
class New:
    """The question about ``u``, and the step that leads to it."""

    q: Question
    outer: Question
    psi: Expr
    """``u`` in ``x`` and ``y``."""
    step: Step

    @property
    def u(self) -> Expr:
        return self.q.ode.function(self.q.ode.names[0])


def new_question(  # noqa: PLR0917 - the parts of a substitution
    q: Question,
    psi: Expr,
    equation: Callable[[Question], Eq],
    key: str,
    before: Expr,
    params: dict[str, Expr | str | int],
) -> New:
    u = q.names.new("u v w z")
    fresh = q.about(q.ode.about(u.name, q.ode.equations[0]), q.names)
    eq = equation(fresh)
    inner = replace(fresh, ode=replace(fresh.ode, equations=(eq,)))
    params = {"u": u, "psi": q.said(psi), "du": inner.said(inner.slope), **params}
    step = q.fact("substitute", before, eq, params, key=key)
    return New(inner, q, psi, replace(step, bindings=(("u", q.eq(u, psi)),)))


def solve_for(new: New) -> Iterator[Solution]:
    """The solutions ``u``, and the step that has the steps to them."""
    q = new.q
    for method in INNER:
        fresh = replace(q, names=q.names.copy())
        for found in islice(method(fresh), WAYS):
            params = {"u": q.y}
            key = "inner-linear" if method is linear else "inner"
            before, after = new.step.after, either(found.parts)
            step = new.outer.fact("inner", before, after, params, found.steps, key=key)
            yield replace(found, steps=(new.step, step))


def back_in(new: New, e: Expr) -> Expr:
    """``u`` replaced by what it stands for."""
    psi = new.outer.said(new.psi)
    whole = substitute(e, {new.u: psi})
    turned = {n: r for _, n in whole.walk() if (r := _turned_root(n)) is not None}
    return substitute(whole, turned) if turned else whole


def _turned_root(e: Expr) -> Expr | None:
    """``2\\sqrt{\\frac{x}{y}}`` for ``\\frac{2}{\\sqrt{\\frac{y}{x}}}``"""
    if not (isinstance(e, Frac) and isinstance(e.den, Root) and isinstance(e.den.radicand, Frac)):
        return None
    inner = e.den.radicand
    return product(e.num, Root(Frac(inner.den, inner.num), e.den.index))


def _returned(
    new: New, found: Solution, solve: Callable[[Expr], Expr]
) -> tuple[tuple[Expr, ...], tuple[Step, ...]]:
    """The answer for ``y``: ``u`` replaced, and ``y = solve(f)`` for ``u = f(x)``."""
    q = new.outer
    back = tuple(back_in(new, part) for part in found.parts)
    before = found.steps[-1].after
    params: dict[str, Expr | str | int] = {"u": new.q.y, "psi": q.said(new.psi)}
    steps = [q.fact("back", before, either(back), params)]
    parts = tuple(_solved_part(q, new, part, other, solve) for part, other in _pairs(found, back))
    if parts != back:
        steps.append(q.fact("solve", either(back), either(parts), key="solve-y"))
    return parts, tuple(steps)


def _pairs(found: Solution, back: tuple[Expr, ...]) -> Iterator[tuple[Expr, Expr]]:
    return zip(found.parts, back, strict=True)


def _solved_part(
    q: Question, new: New, part: Expr, back: Expr, solve: Callable[[Expr], Expr]
) -> Expr:
    if any(eq.lhs != new.u for eq in equations(part)):
        return back
    values = [solve(eq.rhs) for eq in equations(part)]
    if len(values) == 1:
        return q.eq(q.y, values[0])
    joined = [_under_root(v) for v in values]
    if joined[0] is not None:  # \pm x\sqrt{r} is \pm\sqrt{x^2 r}
        values = [joined[0], Neg(joined[0])]
    return Or(tuple(q.eq(q.y, v) for v in values), PM)


def _under_root(e: Expr) -> Expr | None:
    """``\\sqrt{x^2 + Cx}`` for ``x\\sqrt{1 + \\frac{C}{x}}``."""
    inner = e.arg if isinstance(e, Neg) else e
    if not isinstance(inner, Mul):
        return None
    roots = [f for f in inner.factors if isinstance(f, Root) and rational_value(f.index) == 2]
    others = [f for f in inner.factors if f not in roots]
    if len(roots) != 1:
        return None
    square = product(Pow(product(*others), Int(2)), roots[0].radicand)
    under = min((neat(square), neat(expand(square))), key=size)
    return Root(under)


# -- Bernoulli -------------------------------------------------------------------------------------
def bernoulli(q: Question) -> Iterator[Solution]:
    """``y' + P(x) y = Q(x) y^n``"""
    s = slope_of(q)
    found = None if s is None else _two_powers(s.g, q)
    if s is None or found is None:
        return
    p, r, n = found
    m = 1 - n
    steps: list[Step] = []
    before: Expr = q.ode.equations[0]
    own_power = _power(q.y, n)
    standard = q.eq(total(q.slope, product(p, q.y)), product(r, own_power))
    if standard != before:
        steps.append(q.fact("standard", before, standard, key="bernoulli-form"))
        before = standard
    lost: tuple[Eq, ...] = ()
    zero = q.eq(q.y, ZERO)
    if n > 0 and is_solution(q, zero):
        lost = (zero,)
        steps.append(q.fact("constant", before, zero, {"solutions": zero}, key="aside"))

    def linear_equation(new: Question) -> Eq:
        a, b = neat(product(num(m), p)), neat(product(num(m), r))
        return new.eq(total(new.slope, product(a, new.y)), b)

    said: dict[str, Expr | str | int] = {"n": num(n), "m": num(m), "power": q.said(own_power)}
    new = new_question(q, _power(q.y, m), linear_equation, "bernoulli", standard, said)
    for sol in solve_for(new):
        ((eq,),) = (equations(sol.parts[0]),)
        if eq.lhs != new.u or len(sol.parts) != 1:
            continue
        back = back_in(new, eq)
        params: dict[str, Expr | str | int] = {"u": new.q.y, "psi": q.said(new.psi)}
        returned = q.fact("back", eq, back, params)
        start = Stage(new.psi, Right(sol.constants[0], whole=eq.rhs))
        for out in solve_relation(q, start, lost):
            yield finished(
                q,
                (*steps, *sol.steps, returned, *out.steps),
                out.parts,
                out.lost,
                (*sol.conditions, *out.conditions),
                sol.constants,
            )


def _power(e: Expr, n: Fraction) -> Expr:
    if n == Fraction(1, 2):
        return Root(e)
    if n < 0:
        return Frac(ONE, _power(e, -n))
    return e if n == 1 else Pow(e, num(n))


def _two_powers(g: Expr, q: Question) -> tuple[Expr, Expr, Fraction] | None:
    """``(P, Q, n)`` for ``g = -P y + Q y^n``."""
    terms = powers_of(expand(g), q.y)
    if terms is None or len(terms) != 2 or 1 not in terms:
        return None
    ((n, r),) = [(k, e) for k, e in terms.items() if k != 1]
    if n == 0:
        return None
    return neat(minus(terms[Fraction(1)])), neat(r), n


def powers_of(e: Expr, y: Sym) -> dict[Fraction, Expr] | None:
    """``{1: a, 3: b}`` for ``ay + by^3``."""
    out: dict[Fraction, Expr] = {}
    for t in e.terms if isinstance(e, Add) else (e,):
        found = one_power(t, y)
        if found is None:
            return None
        a, k = found
        out[k] = total(out[k], a) if k in out else a
    return out


def one_power(e: Expr, y: Sym) -> tuple[Expr, Fraction] | None:
    """``(a, n)`` for ``a y^n``."""
    if e.free_of(y):
        return e, Fraction(0)
    if e == y:
        return ONE, Fraction(1)
    if isinstance(e, Neg):
        found = one_power(e.arg, y)
        return None if found is None else (minus(found[0]), found[1])
    if isinstance(e, Mul):
        parts = [one_power(f, y) for f in e.factors]
        known = [p for p in parts if p is not None]
        if len(known) != len(parts):
            return None
        return product(*(a for a, _ in known)), sum((k for _, k in known), Fraction(0))
    if isinstance(e, Frac):
        above, below = one_power(e.num, y), one_power(e.den, y)
        if above is None or below is None:
            return None
        return quotient(above[0], below[0]), above[1] - below[1]
    k = _exponent(e)
    if k is not None and e.children()[0] == y:
        return ONE, k
    return None


def _exponent(e: Expr) -> Fraction | None:
    if isinstance(e, Pow):
        return rational_value(e.exp)
    if isinstance(e, Root):
        n = rational_value(e.index)
        return None if not n else 1 / n
    return None


# -- homogeneous -----------------------------------------------------------------------------------
def homogeneous(q: Question) -> Iterator[Solution]:
    """``y' = G(\\frac{y}{x})``: ``y = ux`` gives ``u + xu' = G(u)``."""
    s = slope_of(q)
    if s is None or s.g.free_of(q.y) or s.g.free_of(q.x):
        return
    yield from _through_quotient(q, s.g, list(s.steps), ZERO, ZERO)


def shifted(q: Question) -> Iterator[Solution]:
    """``y' = G(\\frac{a_1x + b_1y + c_1}{a_2x + b_2y + c_2})`` with lines that meet in
    ``(h, k)``: ``y - k = u(x - h)``."""
    s = slope_of(q)
    if s is None:
        return
    lines = _lines(s.g, q)
    for i, one in enumerate(lines):
        for two in lines[i + 1 :]:
            meet = _meeting(one, two, q.x, q.y)
            if meet is not None and meet != (ZERO, ZERO):
                yield from _through_quotient(q, s.g, list(s.steps), *meet)
                return


def _through_quotient(
    q: Question, g: Expr, steps: list[Step], h: Expr, k: Expr
) -> Iterator[Solution]:
    x, y = total(q.x, minus(h)), total(q.y, minus(k))
    u = q.names.copy().new("u v w z")
    found = _of_quotient(q, g, u, h, k)
    if found is None:
        return
    value, where = found
    last = steps[-1].after if steps else q.ode.equations[0]

    def equation(new: Question) -> Eq:
        right = substitute(value, {u: new.y})
        return new.eq(total(new.y, product(x, new.slope)), right)

    said: dict[str, Expr | str | int] = {
        "back": q.said(total(product(u, x), k)),
        "front": x,
    }
    key = "homogeneous" if (h, k) == (ZERO, ZERO) else "shifted"
    if key == "shifted":
        said |= {"h": h, "k": k}
    new = new_question(q, quotient(y, x), equation, key, last, said)
    for sol in solve_for(new):
        parts, own = _returned(new, sol, lambda f: _times_x(f, x, k))
        better = in_x_and_y(q, parts, x, sol.constants)
        if better is not None:
            parts, key = better
            own = (
                *own,
                q.fact(
                    "solve",
                    own[-1].after,
                    either(parts),
                    {"front": x, "c": sol.constants[0]},
                    key=key,
                ),
            )
        done = Solution(parts, (*steps, *sol.steps, *own), sol.constants)
        yield replace(done, conditions=(*where, *sol.conditions))


def _times_x(f: Expr, x: Expr, k: Expr) -> Expr:
    out = neat(product(x, f))
    return neat(total(out, k)) if k != ZERO else out


def in_x_and_y(
    q: Question, parts: tuple[Expr, ...], x: Expr, constants: tuple[Sym, ...]
) -> tuple[tuple[Expr, ...], str] | None:
    """``y^2 + 2xy - x^2 = C`` for ``(\\frac{y}{x})^2 + \\frac{2y}{x} - 1 = \\frac{C}{x^2}``, and
    ``\\ln|x + y| = C`` for ``\\ln|1 + \\frac{y}{x}| = C - \\ln|x|``."""
    if len(constants) != 1:
        return None
    (c,) = constants
    for i, part in enumerate(parts):
        eq = q.read(part) if isinstance(part, Eq) else None
        if not isinstance(eq, Eq) or eq.lhs == q.y or eq.lhs.free_of(q.y):
            continue
        side = linear_in(eq.rhs, c)
        if side is None:
            continue
        factor, rest = side
        if rest == ZERO and factor != ONE and is_number(factor, q.y):
            left, key = neat(quotient(eq.lhs, factor)), "solve-clear"
            right: Expr = c
        elif factor == ONE:
            found = _joined_logarithms(eq.lhs, minus(rest), q, x)
            both = terms_of(total(*terms_of(eq.lhs), rest))
            gathered = expand(total(eq.lhs, minus(rest)))
            if found is not None:
                left, right, key = found, c, "solve-join-logs"
            elif rest != ZERO and len(terms_of(gathered)) < len(both):
                left, right, key = gathered, c, "solve-gather"
            else:
                continue
        else:
            continue
        if _weight(Eq(left, right), q.x) < _weight(eq, q.x):
            return (*parts[:i], q.eq(left, right), *parts[i + 1 :]), key
    return None


def _weight(e: Expr, x: Sym) -> int:
    """How hard ``e`` is to read: ``\\frac{y}{x}`` in the middle of it counts more."""
    return size(e) + 2 * sum(isinstance(n, Frac) and not n.den.free_of(x) for _, n in e.walk())


def _joined_logarithms(left: Expr, more: Expr, q: Question, x: Expr) -> Expr | None:
    """``k\\ln|x|`` from the right side goes into the logarithm on the left:
    ``\\frac{1}{2}\\ln(1 + \\frac{y^2}{x^2}) + \\ln|x| = \\frac{1}{2}\\ln(x^2 + y^2)``."""
    log = _logarithm_of(more)
    logs = [(t, found) for t in terms_of(left) if (found := _logarithm_of(t)) is not None]
    if log is None or not same(log[1], x) or len(logs) != 1:
        return None
    ((term, (a, inside)),) = logs
    n = log[0] / a
    if n.denominator != 1:
        return None
    joined = neat(product(inside, power(x, int(n))))
    if isinstance(joined, Neg):
        joined = joined.arg  # it stands between bars
    if any(isinstance(e, Frac) for _, e in joined.walk()):
        return None
    inner = joined if is_positive(joined) or _is_even(joined) else Apply("abs", (joined,))
    first = product(num(a), Apply("ln", (inner,)))
    return total(*(first if t is term else one_fraction(neat(t), q.x) for t in terms_of(left)))


def _is_even(e: Expr) -> bool:
    """A sum of squares: positive where it is not 0."""
    return all(
        (isinstance(t, Pow) and rational_value(t.exp) in {2, 4}) or (rational_value(t) or 0) > 0
        for t in terms_of(e)
    )


def _logarithm_of(e: Expr) -> tuple[Fraction, Expr] | None:
    """``(a, v)`` for ``a\\ln|v|``."""
    if isinstance(e, Neg):
        found = _logarithm_of(e.arg)
        return None if found is None else (-found[0], found[1])
    if isinstance(e, Frac):
        found, below = _logarithm_of(e.num), rational_value(e.den)
        return None if found is None or not below else (found[0] / below, found[1])
    if isinstance(e, Mul) and len(e.factors) == 2:
        found, k = _logarithm_of(e.factors[1]), rational_value(e.factors[0])
        return None if found is None or k is None else (found[0] * k, found[1])
    if isinstance(e, Apply) and e.fn == "ln":
        (inside,) = e.args
        if isinstance(inside, Apply) and inside.fn == "abs":
            (inside,) = inside.args
        return Fraction(1), inside
    return None


def _of_quotient(
    q: Question, g: Expr, u: Sym, h: Expr, k: Expr
) -> tuple[Expr, tuple[Expr, ...]] | None:
    """``G(u)`` with ``g(x, y) = G(\\frac{y - k}{x - h})``; for ``x > 0`` only when ``g`` has
    ``\\sqrt{x^2 + y^2}``."""
    line = total(product(u, total(q.x, minus(h))), k)
    full = substitute(g, {q.y: line})
    out = _known_free(full, q.x)
    if out is not None:
        return out, ()
    at = total(h, ONE) if h != ZERO else ONE
    value = neat(evaluated(substitute(full, {q.x: neat(at)})))
    if same(full, value):
        return value, ()
    where = Gt(q.x, h)
    if equivalent(full, value, None, (where,)).status in SURE:
        # \\ln y - \\ln x has values for x > 0 only, so there is nothing to add
        return value, () if _needs(g, q.x, h) else (where,)
    return None


def _needs(g: Expr, x: Sym, h: Expr) -> bool:
    """``g`` has no value for ``x < h``."""
    return any(
        isinstance(n, Apply) and n.fn == "ln" and same(n.args[0], total(x, minus(h)))
        for _, n in g.walk()
    )


def _known_free(e: Expr, v: Sym) -> Expr | None:
    out = neat(e)
    return out if out.free_of(v) else None


# -- u = ax + by + c -------------------------------------------------------------------------------
def of_line(q: Question) -> Iterator[Solution]:
    """``y' = G(ax + by + c)``: ``u = ax + by + c`` gives ``u' = a + b G(u)``."""
    s = slope_of(q)
    if s is None:
        return
    for psi in _candidates(q, s.g):
        found = linear_in(psi, q.y)
        slope = linear_in(psi, q.x)
        if found is None or slope is None:
            continue
        b, rest = found
        a = slope[0]
        u = q.names.copy().new("u v w z")
        value = neat(substitute(s.g, {q.y: neat(quotient(total(u, minus(rest)), b))}))
        if not value.free_of(q.x):
            continue
        yield from _through_line(q, s.g, list(s.steps), psi, (a, b, rest), Eq(u, value))
        return


def _through_line(  # noqa: PLR0917 - the parts of the method
    q: Question, g: Expr, steps: list[Step], psi: Expr, line: tuple[Expr, Expr, Expr], value: Eq
) -> Iterator[Solution]:
    a, b, rest = line
    last = steps[-1].after if steps else q.ode.equations[0]

    def equation(new: Question) -> Eq:
        inner = substitute(value.rhs, {value.lhs: new.y})
        return new.eq(new.slope, neat(total(a, product(b, inner))))

    rate = q.said(total(a, product(b, q.slope)))
    new = new_question(q, psi, equation, "line", last, {"rate": rate, "slope": q.said(g)})

    def solve(f: Expr) -> Expr:
        whole = total(f, minus(rest))
        out = neat(quotient(whole, b))
        return min((out, neat(expand(out))), key=size)

    for sol in solve_for(new):
        parts, own = _returned(new, sol, solve)
        better = in_x_and_y(q, parts, q.x, sol.constants)
        if better is not None:
            own = (*own, q.fact("solve", either(parts), either(better[0]), key=better[1]))
            parts = better[0]
        yield Solution(parts, (*steps, *sol.steps, *own), sol.constants, sol.conditions)


def _lines(g: Expr, q: Question) -> list[Expr]:
    """The sums ``ax + by + c`` in ``g``, each of them once."""
    out: list[Expr] = []
    for _, n in g.walk():
        if not isinstance(n, (Add, Sym)) or n in out:
            continue
        in_x, in_y = linear_in(n, q.x), linear_in(n, q.y)
        if in_x is None or in_y is None:
            continue
        if all(e.free_of(q.x) and e.free_of(q.y) for e in (in_x[0], in_y[0])):
            out.append(n)
    return [e for e in out if isinstance(e, Add)]


def _candidates(q: Question, g: Expr) -> list[Expr]:
    both = [e for e in _lines(g, q) if not e.free_of(q.x) and not e.free_of(q.y)]
    if len(both) > 1:  # x + y for \frac{x + y + 1}{x + y - 1}
        at: dict[Expr, Expr] = {q.x: ZERO, q.y: ZERO}
        bare = total(both[0], minus(neat(substitute(both[0], at))))
        return [neat(bare), *both]
    return both


def _meeting(one: Expr, two: Expr, x: Sym, y: Sym) -> tuple[Expr, Expr] | None:
    """The point in which two lines meet."""
    rows = []
    for e in (one, two):
        in_x, in_y = linear_in(e, x), linear_in(e, y)
        assert in_x is not None
        assert in_y is not None
        rows.append((in_x[0], in_y[0], substitute(e, {x: ZERO, y: ZERO})))
    (a, b, c), (d, e_, f) = rows
    det = neat(total(product(a, e_), minus(product(b, d))))
    if same(det, ZERO):
        return None
    h = neat(quotient(total(product(b, f), minus(product(c, e_))), det))
    k = neat(quotient(total(product(c, d), minus(product(a, f))), det))
    return h, k


# -- Riccati ---------------------------------------------------------------------------------------
def riccati(q: Question) -> Iterator[Solution]:
    """``y' = a(x) + b(x) y + c(x) y^2`` with a solution ``y_1``: ``y = y_1 + \\frac{1}{u}`` gives
    ``u' = -(b + 2cy_1) u - c``."""
    s = slope_of(q)
    if s is None:
        return
    terms = powers_of(expand(s.g), q.y)
    if terms is None or 2 not in terms or not set(terms) <= {0, 1, 2}:
        return
    b, c = terms.get(Fraction(1), ZERO), terms[Fraction(2)]
    first = next(_one_solution(q, s.g), None)
    if first is None:
        return
    steps = list(s.steps)
    last = steps[-1].after if steps else q.ode.equations[0]
    known = q.eq(q.y, first)
    steps.append(q.fact("constant", last, known, {"solution": known}, key="riccati-one"))

    def equation(new: Question) -> Eq:
        factor = neat(total(b, product(Int(2), c, first)))
        return new.eq(total(new.slope, product(factor, new.y)), neat(minus(c)))

    psi = quotient(ONE, total(q.y, minus(first)))
    u = q.names.copy().new("u v w z")
    params: dict[str, Expr | str | int] = {"back": q.eq(q.y, total(first, quotient(ONE, u)))}
    new = new_question(q, psi, equation, "riccati", last, params)
    for sol in solve_for(new):
        parts, own = _returned(new, sol, lambda f: total(first, quotient(ONE, positive_first(f))))
        yield finished(
            q, (*steps, *sol.steps, *own), parts, (known,), sol.conditions, sol.constants
        )


def _one_solution(q: Question, g: Expr) -> Iterator[Expr]:
    """Solutions that are looked for: ``cx^n`` and ``ax + b`` with small numbers, and
    a few functions."""
    x = q.x
    simple = [Fraction(n, d) for d in (1, 2, 3) for n in range(-6, 7) if n % d or d == 1]
    simple.sort(key=lambda v: (v.denominator, abs(v), v < 0))
    shapes: list[Expr] = [x, quotient(ONE, x), Pow(x, Int(2)), quotient(ONE, Pow(x, Int(2)))]
    shapes += [Pow(x, Int(3))]
    names = functions(g)
    trig = {"sin", "cos", "tan", "sec", "csc", "cot"}
    shapes += [Apply(f, (x,)) for f in sorted(trig) if names & trig]
    shapes += [n for _, n in g.walk() if isinstance(n, Pow) and not n.exp.free_of(x)]
    for v in simple:
        if v:
            for shape in shapes:
                yield from _checked(q, g, product(num(v), shape))
        yield from _checked(q, g, num(v))
    small = [v for v in simple if v.denominator == 1 and 0 < abs(v) <= 3]
    for a in small:
        for b in small:
            yield from _checked(q, g, total(product(num(a), x), num(b)))


def _checked(q: Question, g: Expr, e: Expr) -> Iterator[Expr]:
    """``e`` when it solves ``y' = g``: first at two places, then by the certificate."""
    letters = {s: Fraction(3 + 2 * i, 7) for i, s in enumerate(q.ode.letters)}
    for place in PLACES:
        env = {**letters, q.x: mpmath.mpf(place.numerator) / place.denominator}
        value, slope = mp_value(e, env), mp_value(derivative(e, q.x), env)
        want = None if value is None else mp_value(g, {**env, q.y: value})
        if slope is None or want is None or not mpmath.almosteq(slope, want, 1e-9, 1e-9):
            return
    if is_solution(q, q.eq(q.y, neat(e))):
        yield neat(e)


__all__ = [
    "New",
    "back_in",
    "bernoulli",
    "homogeneous",
    "in_x_and_y",
    "new_question",
    "of_line",
    "one_power",
    "powers_of",
    "riccati",
    "shifted",
    "solve_for",
]
