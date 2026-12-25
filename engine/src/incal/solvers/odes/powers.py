r"""Equations that are not linear in ``y'`` (ADR-0020 §6): Clairaut's equation ``y = xy' +
f(y')``, and equations of degree 2 in ``y'``, which are two equations of the usual kind."""

from __future__ import annotations

import math
from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.terms import expand, read_sum
from incal.algebra.values import surd_of
from incal.core.steps import Step
from incal.ir.build import num, power
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Gt, Int, Lt, Mul, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.integral.common import constant_coefficients, derivative
from incal.solvers.odes.both_signs import by_cosh
from incal.solvers.odes.common import (
    ONE,
    PM,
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
    size,
    terms_of,
    total,
    whole_number,
)
from incal.solvers.odes.reading import is_solution, is_whole
from incal.solvers.odes.substitution import powers_of
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import isolate, only_value

PAIR: Final = 2
HIGHEST: Final = 4
"""The highest power of ``y'``."""
WAYS: Final = 3
"""Answers of each case that are tried."""


# -- Clairaut --------------------------------------------------------------------------------------
def clairaut(q: Question) -> Iterator[Solution]:
    """``y = xy' + f(y')``: the lines ``y = Cx + f(C)`` and the curve that they touch."""
    parts = _clairaut_parts(q)
    if not parts:
        return
    p = q.slope
    form = _with_both(q.eq(q.y, total(product(q.x, p), f)) for f in parts)
    steps: list[Step] = []
    before: Expr = q.ode.equations[0]
    if form != before:
        steps.append(q.fact("clairaut-form", before, form))
    c = q.names.constant()
    lines = _with_both(q.eq(q.y, total(product(c, q.x), substitute(f, {p: c}))) for f in parts)
    said: dict[str, Expr | str | int] = {"c": c, "slope": q.said(p)}
    steps.append(q.fact("clairaut", form, lines, said))
    curves = tuple(dict.fromkeys(eq for f in parts for eq in _envelope(q, f)))
    curve = tuple(eq for eq in curves if is_solution(q, eq))
    where_: tuple[Expr, ...] = ()
    if not curve:
        yield Solution((lines,), tuple(steps), (c,))
        for side in (Gt(q.x, ZERO), Lt(q.x, ZERO)):  # y = -\frac{1}{4x} for y = xy' - \sqrt{y'}
            curve = tuple(eq for eq in curves if is_solution(q, eq, side))
            where_ = (side,)
            if curve:
                break
        else:
            return
    if len(curve) == PAIR and same(curve[0].rhs, minus(curve[1].rhs)):
        curve = _with_one_root(q, curve)
    rates = [rate.result for f in parts if (rate := derivative(f, p)) is not None]
    where = _with_both(q.eq(total(q.x, rate), ZERO) for rate in rates)
    said = {"where": where, "curve": either(curve)}
    steps.append(q.fact("envelope", form, either(curve), said, conditions=where_))
    if len(curve) == PAIR and same(curve[0].rhs, minus(curve[1].rhs)):
        whole: tuple[Expr, ...] = (lines, Or(curve, PM))
    else:
        whole = (lines, *curve)
    last = q.fact("together", steps[-1].after, either(whole), {"others": either(curve)})
    yield Solution(whole, (*steps, last), (c,), where_)


def _with_one_root(q: Question, curve: tuple[Eq, ...]) -> tuple[Eq, ...]:
    """``y = \\pm 2\\sqrt{3x}`` for ``\\frac{6\\sqrt x}{\\sqrt 3}`` and its opposite, from ``y^2 =
    12x``. It has values for ``a < 0`` too when ``y^2 = 4ax``."""
    e = min((eq.rhs for eq in curve), key=size)
    terms = read_sum(expand(neat(expand(Pow(e, Int(2))))))
    new = (e, minus(e))
    if len(terms) == 1 and all(
        isinstance(exp, Fraction) and exp.denominator == 1 for _, exp in terms[0].factors
    ):
        front: list[Expr] = []
        inside: list[Expr] = []
        for base, exp in terms[0].factors:
            assert isinstance(exp, Fraction)
            front.append(power(base, num(exp.numerator // 2)))
            inside.append(base if exp.numerator % 2 else ONE)
        c = terms[0].coef
        surd = surd_of(Root(Int(abs(c.numerator) * c.denominator), Int(2)))
        assert surd is not None
        outside, n = surd[0] / c.denominator, surd[1]
        under = product(num(n if c > 0 else -n), *inside)
        root = under if under == ONE else Root(under, Int(2))
        one = neat(product(num(outside), *front))
        value = quotient(product(one.num, root), one.den) if isinstance(one, Frac) else None
        value = product(one, root) if value is None else value
        if same(product(value, value), product(e, e)):
            new = (value, minus(value))
    found = tuple(q.eq(q.y, v) for v in new)
    return found if all(is_solution(q, eq) for eq in found) else curve


def _with_both(eqs: Iterable[Eq]) -> Expr:
    """One equation, or ``\\pm`` for the two of ``(y - xy')^2 = 1 + y'^2``"""
    found = tuple(dict.fromkeys(eqs))
    return found[0] if len(found) == 1 else Or(found, PM)


def _clairaut_parts(q: Question) -> tuple[Expr, ...]:
    """``f(y')``, or the two of an equation of degree 2 in ``y``."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    line = linear_in(gap, q.y)
    if line is not None and line[0] != ZERO and line[0].free_of(q.y):
        values: tuple[Expr, ...] = (neat(quotient(minus(line[1]), line[0])),)
    else:
        values = _two_values(gap, q.y, q.x) or ()
    out = []
    for value in values:
        found = linear_in(expand(value), q.x)
        if found is None or not found[1].free_of(q.x) or not same(found[0], q.slope):
            return ()
        out.append(shortest(neat(expand(found[1])), neat(found[1])))
    return tuple(out)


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
    return tuple(dict.fromkeys(out))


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
        for root in {n: None for _, n in d.walk() if isinstance(n, Root) and n.index == Int(2)}:
            ratio = neat(quotient(above, root.radicand))
            front = neat(quotient(d, root))
            if rational_value(ratio) and rational_value(front):
                yield neat(product(quotient(ratio, front), root))
        yield neat(quotient(above, d))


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
        factors, two = _of_factors(q), _slopes(q)
        slopes = factors or two or _more_slopes(q)
        if not slopes:
            return
        before = q.ode.equations[0]
        cases = [q.eq(q.slope, g) for g in slopes]
        opposite = len(slopes) == PAIR and same(slopes[0], minus(slopes[1]))
        split = Or(tuple(cases), PM) if opposite else either(cases)
        way = "" if two else "-one" if len(slopes) == 1 else "-several"
        key = f"slopes{'-factors' if len(factors) > 1 else way}"
        first = q.fact("slopes", before, split, {"slope": q.said(q.slope)}, key=key)
        if len(slopes) == 1:
            for one in islice(solve(_about(q, cases[0])), WAYS):
                yield replace(one, steps=(first, _case_step(q, _Case(cases[0], one))))
            return
        whole = by_cosh(q, cases) if opposite else None
        if whole is not None:
            yield replace(whole, steps=(first, *whole.steps))
        found = [_Case(eq, a) for eq in cases if (a := _answer(solve, _about(q, eq))) is not None]
        if len(found) == len(cases):
            yield from _together(q, first, found)

    return method


def _answer(solve: Method, q: Question) -> Solution | None:
    """The first answer of a case that is right and complete."""
    return next((found for found in islice(solve(q), WAYS) if is_whole(q, found)), None)


def _about(q: Question, eq: Eq) -> Question:
    return Question(replace(q.ode, equations=(eq,)), q.names.copy(), q.ctx)


def _of_factors(q: Question) -> tuple[Expr, ...]:
    """One value of ``y'`` from each factor of ``(y' - 3)(y' + e^x)^2 = 0``."""
    left, right = q.equation.lhs, q.equation.rhs
    if right != ZERO:
        return ()
    out: list[Expr] = []
    for f in left.factors if isinstance(left, Mul) else (left,):
        if rational_value(f) is not None:
            continue
        n = whole_number(f.exp) if isinstance(f, Pow) else None
        base = f.base if isinstance(f, Pow) and n is not None and n > 0 else f
        found = linear_in(base, q.slope)
        if found is None or same(found[0], ZERO) or not all(map(found[0].free_of, (q.x, q.y))):
            return ()
        g = neat(quotient(minus(found[1]), found[0]))
        if not any(same(g, o) for o in out):
            out.append(g)
    return tuple(out)


def _slopes(q: Question) -> tuple[Expr, Expr] | None:
    """The two values of ``y'``."""
    return _two_values(total(q.equation.lhs, minus(q.equation.rhs)), q.slope, q.y)


def _two_values(gap: Expr, p: Sym, y: Sym) -> tuple[Expr, Expr] | None:
    """The two ``p`` with ``ap^2 + bp + c = 0``"""
    at = [neat(substitute(gap, {p: Int(k)})) for k in (0, 1, -1)]
    c = at[0]
    a = neat(total(quotient(total(at[1], at[2]), Int(2)), minus(c)))
    b = neat(quotient(total(at[1], minus(at[2])), Int(2)))
    whole = total(product(a, Pow(p, Int(2))), product(b, p), c)
    if same(a, ZERO) or not same(gap, whole):
        return None
    root = _square_root(total(Pow(b, Int(2)), minus(product(Int(4), a, c))))
    below = product(Int(2), a)
    plus, less = (one_fraction(neat(quotient(total(minus(b), r), below)), y) for r in _both(root))
    return None if same(plus, less) else (plus, less)


def _more_slopes(q: Question) -> tuple[Expr, ...]:
    """The values of ``y'`` when the equation has another degree: a factor ``y'^m``, and what
    is left has degree 1 or 2 or says ``y'^n = g``; or numbers, as for ``p^3 - p^2 - 2p = 0``."""
    p = q.slope
    gap = expand(neat(total(q.equation.lhs, minus(q.equation.rhs))))
    only = only_value(gap, p, ZERO)
    if only is not None:
        return (neat(evaluated(neat(only))),)
    powers = powers_of(gap, p)
    if powers is None or any(k.denominator != 1 or k < 0 for k in powers) or len(powers) < 1:
        return ()
    parts = {int(k): neat(a) for k, a in powers.items() if not same(a, ZERO)}
    if not parts or max(parts) <= PAIR or max(parts) > HIGHEST:
        return ()
    low = min(parts)
    out: list[Expr] = [ZERO] if low else []
    rest = {k - low: a for k, a in parts.items()}
    n = max(rest)
    if n == 1:
        out.append(neat(quotient(minus(rest.get(0, ZERO)), rest[1])))
    elif set(rest) == {0, n}:
        found = _roots_of(neat(quotient(minus(rest[0]), rest[n])), n)
        if not found:
            return ()
        out += found
    elif n == PAIR:
        root = _square_root(
            total(Pow(rest.get(1, ZERO), Int(2)), minus(product(Int(4), rest[2], rest[0])))
        )
        below = product(Int(2), rest[2])
        above = (total(minus(rest.get(1, ZERO)), r) for r in _both(root))
        out += [one_fraction(neat(quotient(a, below)), q.y) for a in above]
    elif n > PAIR:
        out += _by_factors(q, rest)
        if len(out) == (1 if low else 0):
            return ()
    return tuple(dict.fromkeys(out))


def _roots_of(g: Expr, n: int) -> list[Expr]:
    """The real ``p`` with ``p^n = g``"""
    root = _square_root(g) if n == PAIR else _root_out_of(g, n)
    if n % 2:
        return [root]
    known = rational_value(neat(g))
    return [] if known is not None and known <= 0 else [root, minus(root)]


def _root_out_of(g: Expr, n: int) -> Expr:
    """``x\\sqrt[3]{y}`` for ``\\sqrt[3]{x^3 y}``, with an odd ``n``"""
    if n % 2 and isinstance(g, Mul):
        return neat(product(*(_root_out_of(f, n) for f in g.factors)))
    k = whole_number(g.exp) if isinstance(g, Pow) else None
    if n % 2 and isinstance(g, Pow) and k is not None and k > 0 and k % n == 0:
        return g.base if k == n else power(g.base, k // n)
    return neat(Root(g, Int(n)))


def _by_factors(q: Question, parts: dict[int, Expr]) -> list[Expr]:
    """``p = x`` and ``p = 2y`` for ``p^2 - (x + 2y)p + 2xy``, also in a higher degree: values
    that are terms of the coefficients, their quotients and small numbers."""
    letter = Sym("p#")
    whole = total(*(product(a, power(letter, k)) if k else a for k, a in parts.items()))
    found = solve_equation(Eq(whole, ZERO), letter, q.ctx)
    if found is not None:
        items = found.result.items if isinstance(found.result, Or) else (found.result,)
        if all(isinstance(i, Eq) and i.lhs == letter for i in items):
            return [i.rhs for i in items if isinstance(i, Eq)]
    guesses = [t for a in parts.values() for t in terms_of(expand(a))]
    guesses += [ONE, Int(2), Int(3), q.x, q.y]
    out: list[Expr] = []
    degree = max(parts)
    for g in dict.fromkeys(f for t in guesses for f in (t, minus(t), *_parts_of(t))):
        if same(substitute(whole, {letter: g}), ZERO) and not any(same(g, o) for o in out):
            out.append(neat(g))
        if len(out) == degree:
            return out
    return []


def _parts_of(e: Expr) -> Iterator[Expr]:
    """``x`` and ``2y`` for ``2xy``"""
    if isinstance(e, Mul):
        for f in e.factors:
            other = neat(quotient(e, f))
            yield from (f, minus(f), other, minus(other))


def _both(e: Expr) -> tuple[Expr, Expr]:
    return e, minus(e)


def _square_root(e: Expr) -> Expr:
    """``x - y`` for ``x^2 - 2xy + y^2`` and ``2\\sqrt{y}`` for ``4y``; one of the two roots."""
    ways = []
    whole = expand(e)
    squares = [f for v in whole.free_symbols() if (f := _one_square(whole, v)) is not None]
    for form in (neat(e), closed_form(whole), *squares):
        outside, inside = squares_in(form)
        ways.append(product(outside, ONE if inside == ONE else Root(inside)))
    return shortest(*ways)


def _one_square(e: Expr, v: Sym) -> Expr | None:
    """``a(v + \\frac{b}{2a})^2`` for ``av^2 + bv + c`` with ``b^2 = 4ac``, and the same in
    ``v^2``"""
    found = constant_coefficients(e, v)
    w: Expr = v
    if found is not None and len(found) == 5 and found[1] == found[3] == ZERO:
        w, found = Pow(v, Int(2)), found[::2]
    if found is None or len(found) != 3:
        return None
    c, b, a = found
    if not same(product(b, b), product(Int(4), a, c)):
        return None
    return product(neat(a), Pow(total(w, neat(quotient(b, product(Int(2), a)))), Int(2)))


def squares_in(e: Expr) -> tuple[Expr, Expr]:
    """``(a, b)`` with ``e = a^2 b``"""
    if isinstance(e, Frac):
        (a, b), (c, d) = squares_in(e.num), squares_in(e.den)
        return quotient(a, product(c, d)), product(b, d)
    if isinstance(e, Mul):
        parts = [squares_in(f) for f in e.factors]
        return product(*(a for a, _ in parts)), product(*(b for _, b in parts))
    if isinstance(e, Neg):
        a, b = squares_in(e.arg)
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


def _case_step(q: Question, case: _Case) -> Step:
    own = case.found
    params = {"slope": case.slope}
    said = either(own.parts)
    return q.fact("case", case.slope, said, params, own.steps, conditions=own.conditions)


def _together(q: Question, first: Step, cases: Sequence[_Case]) -> Iterator[Solution]:
    """The answers of both cases. The conditions go when the formula of one case has the
    solutions of the other one outside of them: ``y = (x + C)^2`` for ``y'^2 = 4y``."""
    steps: list[Step] = [first]
    steps += [_case_step(q, case) for case in cases]
    parts = tuple(dict.fromkeys(p for case in cases for p in case.found.parts))
    constants = tuple(dict.fromkeys(c for case in cases for c in case.found.constants))
    conditions = tuple(dict.fromkeys(c for case in cases for c in case.found.conditions))
    found = {p: way for p in parts if (way := _without_own_root(q, p)) is not None}
    if found:
        plain = tuple(dict.fromkeys(found[p][0] if p in found else p for p in parts))
        curve, w = next(iter(found.values()))
        rest = tuple(p for p in plain if p == curve or not _has_constant(q, p, constants))
        done = q.fact("own-root", steps[-1].after, either(rest), {"curve": curve, "w": w})
        yield Solution(rest, (*steps, done), constants)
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


def _without_own_root(q: Question, part: Expr) -> tuple[Eq, Expr] | None:
    """``y = \\frac{Cx^2}{2} + \\frac{2}{C}`` for ``w + \\sqrt{w^2 - 4} = Cx`` with ``w =
    \\frac{y}{x}``: then ``w - \\sqrt{w^2 - 4} = \\frac{4}{Cx}``, and ``w`` is half of the sum.
    With the other sign of the root this solves the equation of degree 2 as well."""
    if not isinstance(part, Eq):
        return None
    gap = q.read(part.lhs)
    left = gap.args[0] if isinstance(gap, Apply) and gap.fn == "abs" else gap
    roots = [t for t in terms_of(left) if isinstance(t, Root) and t.index == Int(2)]
    if len(roots) != 1 or not part.rhs.free_of(q.y):
        return None
    w = total(*(t for t in terms_of(left) if t is not roots[0]))
    more = neat(total(roots[0].radicand, minus(Pow(w, Int(2)))))
    line = linear_in(w, q.y)
    if line is None or line[0] == ZERO or not more.free_of(q.y) or not line[0].free_of(q.y):
        return None
    side = part.rhs
    if any(isinstance(n, Apply) and n.args == (q.x,) and n.fn == "abs" for _, n in side.walk()):
        # x < 0 only changes the sign of the root, and both signs are looked at
        side = neat(plain_logarithms(neat(substitute(side, {Apply("abs", (q.x,)): q.x}))))
    value = quotient(total(side, minus(quotient(more, side))), Int(2))
    whole = neat(quotient(total(value, minus(line[1])), line[0]))
    other = neat(expand(whole))
    return q.eq(q.y, shortest(whole, other) if _is_nested(other) else other), q.said(w)


def _is_nested(e: Expr) -> bool:
    """A fraction inside of a fraction"""
    fractions = [n for _, n in e.walk() if isinstance(n, Frac)]
    return any(isinstance(n, Frac) for f in fractions for path, n in f.walk() if path)


def _has_constant(q: Question, part: Expr, constants: Sequence[Expr]) -> bool:
    return any(
        not (eq.lhs.free_of(c) and eq.rhs.free_of(c)) for eq in equations(part) for c in constants
    )


__all__ = ["by_slope", "clairaut", "squares_in"]
