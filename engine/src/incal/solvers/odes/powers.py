r"""Equations that are not linear in ``y'`` (ADR-0020 §6): Clairaut's equation ``y = xy' +
f(y')``, and equations of degree 2 in ``y'``, which are two equations of the usual kind."""

from __future__ import annotations

import math
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.terms import expand, read_sum
from incal.core.steps import Step
from incal.ir.build import power
from incal.ir.nodes import Add, Eq, Expr, Frac, Int, Mul, Neg, Or, Pow, Root, Sym
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.integral.common import constant_coefficients, derivative
from incal.solvers.odes.both_signs import by_cosh
from incal.solvers.odes.common import (
    ONE,
    PM,
    SURE,
    ZERO,
    Method,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    linear_in,
    minus,
    neat,
    one_fraction,
    plain_logarithms,
    product,
    quotient,
    same,
    shortest,
    terms_of,
    total,
    whole_number,
)
from incal.solvers.odes.reading import is_solution
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import isolate
from incal.verify.ode_solutions import complete
from incal.verify.odes import branches, solves

WAYS: Final = 3
"""Answers of each case that are tried."""


# -- Clairaut --------------------------------------------------------------------------------------
def clairaut(q: Question) -> Iterator[Solution]:
    """``y = xy' + f(y')``: the lines ``y = Cx + f(C)`` and the curve that they touch."""
    f = _clairaut_part(q)
    if f is None:
        return
    p = q.slope
    form = q.eq(q.y, total(product(q.x, p), f))
    steps: list[Step] = []
    before: Expr = q.ode.equations[0]
    if form != before:
        steps.append(q.fact("clairaut-form", before, form))
    c = q.names.constant()
    lines = q.eq(q.y, total(product(c, q.x), substitute(f, {p: c})))
    said: dict[str, Expr | str | int] = {"c": c, "slope": q.said(p)}
    steps.append(q.fact("clairaut", form, lines, said))
    curve = _envelope(q, f)
    if not curve:
        yield Solution((lines,), tuple(steps), (c,))
        return
    rate = derivative(f, p)
    assert rate is not None
    where = q.eq(total(q.x, rate.result), ZERO)
    said = {"where": where, "curve": either(curve)}
    steps.append(q.fact("envelope", form, either(curve), said))
    whole = (lines, *curve)
    last = q.fact("together", steps[-1].after, either(whole), {"others": either(curve)})
    yield Solution(whole, (*steps, last), (c,))


def _clairaut_part(q: Question) -> Expr | None:
    """``f(y')``"""
    eq = q.equation
    line = linear_in(total(eq.lhs, minus(eq.rhs)), q.y)
    if line is None or line[0] == ZERO or not line[0].free_of(q.y):
        return None
    a, b = line
    found = linear_in(neat(quotient(minus(b), a)), q.x)
    if found is None or not found[1].free_of(q.x) or not same(found[0], q.slope):
        return None
    return shortest(neat(expand(found[1])), neat(found[1]))


def _envelope(q: Question, f: Expr) -> tuple[Eq, ...]:
    """``y = xp + f(p)`` with ``x + f'(p) = 0``"""
    p = q.slope
    rate = derivative(f, p)
    if rate is None or rate.result.free_of(p):
        return ()
    letter = q.names.copy().new("p r s")
    goals = _goals(substitute(rate.result, {p: letter}), q.x)
    found = next((d for g in goals if (d := solve_equation(g, letter, q.ctx)) is not None), None)
    if found is None:
        values = _undone(substitute(rate.result, {p: letter}), letter, minus(q.x))
    else:
        items = found.result.items if isinstance(found.result, Or) else (found.result,)
        values = [_split_roots(i.rhs) for i in items if isinstance(i, Eq) and i.lhs == letter]
    curves = [total(product(q.x, v), substitute(f, {p: v})) for v in values]
    out = [q.eq(q.y, shortest(*_forms(plain_logarithms(e)))) for e in curves]
    return tuple(eq for eq in dict.fromkeys(out) if is_solution(q, eq))


def _undone(rate: Expr, p: Sym, target: Expr) -> list[Expr]:
    """``p = \\ln(-x)`` for ``e^p = -x``"""
    try:
        return [neat(evaluated(neat(v))) for v in isolate(rate, p, target)]
    except UnsupportedError:
        return []


def _forms(e: Expr) -> Iterator[Expr]:
    """``\\sqrt{1 - x^2}`` for ``\\frac{1}{\\sqrt{1 - x^2}} - \\frac{x^2}{\\sqrt{1 - x^2}}``"""
    yield neat(e)
    other = _split_roots(neat(e))
    yield neat(other)
    below = {t.den for t in terms_of(other) if isinstance(t, Frac)}
    if len(below) == 1:
        (d,) = below
        above = neat(expand(total(*(neat(product(t, d)) for t in terms_of(other)))))
        square = d.radicand if isinstance(d, Root) else None
        yield d if square is not None and same(above, square) else neat(quotient(above, d))


def _split_roots(e: Expr) -> Expr:
    """``\\frac{x}{\\sqrt{1 - x^2}}`` for ``\\sqrt{\\frac{x^2}{1 - x^2}}``, up to the sign."""
    new: dict[Expr, Expr] = {
        n: quotient(_square_root(n.radicand.num), _square_root(n.radicand.den))
        for _, n in e.walk()
        if isinstance(n, Root) and n.index == Int(2) and isinstance(n.radicand, Frac)
    }
    return substitute(e, new)


def _goals(rate: Expr, x: Sym) -> Iterator[Eq]:
    """``f'(p) = -x``, and the same without denominators, then without roots."""
    yield Eq(rate, minus(x))
    for e, side in ((neat(rate), minus(x)), (neat(Pow(rate, Int(2))), Pow(x, Int(2)))):
        a, b = (e.arg, minus(side)) if isinstance(e, Neg) else (e, side)
        if isinstance(a, Frac):
            yield Eq(a.num, product(b, a.den))
        else:
            yield Eq(a, b)


# -- degree 2 --------------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Case:
    """One of the equations ``y' = g``, and an answer of it."""

    slope: Eq
    found: Solution


def by_slope(solve: Method) -> Method:
    """``a y'^2 + b y' + c = 0`` as two equations, each of which ``solve`` answers."""

    def method(q: Question) -> Iterator[Solution]:
        slopes = _slopes(q)
        if slopes is None:
            return
        before = q.ode.equations[0]
        cases = [q.eq(q.slope, g) for g in slopes]
        opposite = same(slopes[0], minus(slopes[1]))
        split = Or(tuple(cases), PM) if opposite else either(cases)
        first = q.fact("slopes", before, split, {"slope": q.said(q.slope)})
        whole = by_cosh(q, cases) if opposite else None
        if whole is not None:
            yield replace(whole, steps=(first, *whole.steps))
        found = [_Case(eq, a) for eq in cases if (a := _answer(solve, _about(q, eq))) is not None]
        if len(found) == len(cases):
            yield from _together(q, first, found)

    return method


def _answer(solve: Method, q: Question) -> Solution | None:
    """The first answer of a case that is right and complete."""
    for found in islice(solve(q), WAYS):
        try:
            parts = branches(q.ode, either(found.parts))
            checks = [solves(q.ode, p, found.conditions) for p in parts]
            if all(v.status in SURE for v in checks) and (
                complete(q.ode, parts, found.conditions).status in SURE
            ):
                return found
        except UnsupportedError:
            continue
    return None


def _about(q: Question, eq: Eq) -> Question:
    return Question(replace(q.ode, equations=(eq,)), q.names.copy(), q.ctx)


def _slopes(q: Question) -> tuple[Expr, Expr] | None:
    """The two values of ``y'``."""
    p = q.slope
    gap = total(q.equation.lhs, minus(q.equation.rhs))
    at = [neat(substitute(gap, {p: Int(k)})) for k in (0, 1, -1)]
    c = at[0]
    a = neat(total(quotient(total(at[1], at[2]), Int(2)), minus(c)))
    b = neat(quotient(total(at[1], minus(at[2])), Int(2)))
    whole = total(product(a, Pow(p, Int(2))), product(b, p), c)
    if same(a, ZERO) or not same(gap, whole):
        return None
    root = _square_root(total(Pow(b, Int(2)), minus(product(Int(4), a, c))))
    below = product(Int(2), a)
    plus, less = (one_fraction(neat(quotient(total(minus(b), r), below)), q.y) for r in _both(root))
    return None if same(plus, less) else (plus, less)


def _both(e: Expr) -> tuple[Expr, Expr]:
    return e, minus(e)


def _square_root(e: Expr) -> Expr:
    """``x - y`` for ``x^2 - 2xy + y^2`` and ``2\\sqrt{y}`` for ``4y``; one of the two roots."""
    ways = []
    whole = expand(e)
    squares = [f for v in whole.free_symbols() if (f := _one_square(whole, v)) is not None]
    for form in (neat(e), closed_form(whole), *squares):
        outside, inside = _squares(form)
        ways.append(product(outside, ONE if inside == ONE else Root(inside)))
    return shortest(*ways)


def _one_square(e: Expr, v: Sym) -> Expr | None:
    """``a(v + \\frac{b}{2a})^2`` for ``av^2 + bv + c`` with ``b^2 = 4ac``"""
    found = constant_coefficients(e, v)
    if found is None or len(found) != 3:
        return None
    c, b, a = found
    if not same(product(b, b), product(Int(4), a, c)):
        return None
    return product(neat(a), Pow(total(v, neat(quotient(b, product(Int(2), a)))), Int(2)))


def _squares(e: Expr) -> tuple[Expr, Expr]:
    """``(a, b)`` with ``e = a^2 b``"""
    if isinstance(e, Frac):
        (a, b), (c, d) = _squares(e.num), _squares(e.den)
        return quotient(a, product(c, d)), product(b, d)
    if isinstance(e, Mul):
        parts = [_squares(f) for f in e.factors]
        return product(*(a for a, _ in parts)), product(*(b for _, b in parts))
    if isinstance(e, Neg):
        a, b = _squares(e.arg)
        return a, minus(b)
    if isinstance(e, Pow):
        n = whole_number(e.exp)
        if n is not None and n > 1:
            return power(e.base, n // 2), power(e.base, n % 2) if n % 2 else ONE
    n = whole_number(e)
    if n is not None and n > 1:
        root = next(k for k in range(math.isqrt(n), 0, -1) if n % (k * k) == 0)
        return Int(root), Int(n // root**2)
    if isinstance(e, Add):
        k = _content(e)
        root = next(r for r in range(math.isqrt(k), 0, -1) if k % (r * r) == 0)
        if root > 1:
            return Int(root), total(*(neat(quotient(t, Int(root**2))) for t in e.terms))
    return ONE, e


def _content(e: Expr) -> int:
    """The largest whole number that is a factor of every term."""
    coefs = [t.coef for t in read_sum(e)]
    whole = all(c.denominator == 1 for c in coefs)
    return math.gcd(*(c.numerator for c in coefs)) if whole else 1


def _together(q: Question, first: Step, cases: Sequence[_Case]) -> Iterator[Solution]:
    """The answers of both cases. The conditions go when the formula of one case has the
    solutions of the other one outside of them: ``y = (x + C)^2`` for ``y'^2 = 4y``."""
    steps: list[Step] = [first]
    for case in cases:
        said = either(case.found.parts)
        own = case.found
        params = {"slope": case.slope}
        steps.append(q.fact("case", case.slope, said, params, own.steps, conditions=own.conditions))
    parts = tuple(dict.fromkeys(p for case in cases for p in case.found.parts))
    constants = tuple(dict.fromkeys(c for case in cases for c in case.found.constants))
    conditions = tuple(dict.fromkeys(c for case in cases for c in case.found.conditions))
    for case in cases:
        one = case.found.parts
        if len(one) < len(parts) or conditions:
            more = tuple(p for p in parts if p not in one and not _has_constant(q, p, constants))
            last = q.fact("cases-same", steps[-1].after, either((*one, *more)))
            yield Solution((*one, *more), (*steps, last), constants)
    last = q.fact("cases", steps[-1].after, either(parts))
    yield Solution(parts, (*steps, last), constants)
    if conditions:
        yield Solution(parts, (*steps, last), constants, conditions)


def _has_constant(q: Question, part: Expr, constants: Sequence[Expr]) -> bool:
    return any(
        not (eq.lhs.free_of(c) and eq.rhs.free_of(c)) for eq in equations(part) for c in constants
    )


__all__ = ["by_slope", "clairaut"]
