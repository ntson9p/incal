r"""Equations that are integrated at once: ``y' = f(x)`` and separable ones,
``y' = h(x) k(y)`` (ADR-0020 §6)."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra.simplify import simplified
from incal.algebra.terms import is_positive
from incal.core.steps import Level, Step, VStatus
from incal.ir.nodes import (
    Apply,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Integral,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    SURE,
    ZERO,
    Question,
    Solution,
    either,
    evaluated,
    factors_of,
    joined_roots,
    minus,
    neat,
    one_fraction,
    product,
    quotient,
    total,
)
from incal.solvers.odes.reading import Slope, slope_of
from incal.solvers.odes.relation import Right, Stage, solve_relation
from incal.solvers.odes.separate import has_even_root, is_product, mixed_root, separate, where_real
from incal.verify.check import conditions_hold, equivalent
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import isolate
from incal.verify.odes import draws
from incal.verify.real_values import undefined_part

MANY: Final = 5
"""Values of the letters that must meet the conditions of an integral."""


def direct(q: Question) -> Iterator[Solution]:
    """``y' = f(x)``"""
    s = slope_of(q)
    if s is None or not s.g.free_of(q.y):
        return
    steps = list(s.steps)
    goal = Integral(s.g, q.x)
    found = q.antiderivative(s.g, q.x)
    if found is None:
        return
    value, inner = found
    c = q.names.constant()
    last = steps[-1].after if steps else q.eq(q.slope, s.g)
    if s.g == ZERO:
        done = q.eq(q.y, c)
        yield Solution(
            (done,), (*steps, q.fact("integrate", last, done, {"c": c}, key="zero-slope")), (c,)
        )
        return
    open_ = q.eq(q.y, goal)
    steps.append(q.fact("integrate", last, open_, key="integrate"))
    done = q.eq(q.y, total(value, c))
    steps.append(q.fact("integrated", open_, done, {"c": c}, inner, key="integrated"))
    yield Solution((done,), tuple(steps), (c,))


def separable(q: Question) -> Iterator[Solution]:
    """``y' = h(x) k(y)``: first the constant solutions, ``k(y) = 0``, then
    ``\\int\\frac{dy}{k(y)} = \\int h(x)\\,dx``."""
    s = slope_of(q)
    if s is None or s.g.free_of(q.y):
        return
    pair = separate(s.g, q.x, q.y)
    if pair is None:
        return
    h, k = pair
    joined = joined_roots(s.g)
    if joined != s.g:
        yield from _with_joined_roots(q, s, joined)
        return
    steps: list[Step] = []
    where: tuple[Expr, ...] = ()
    root = mixed_root(s.g, q.x, q.y)
    if root is not None and not has_even_root(h, q.x):  # |x|\\sqrt{1 + y^2} for every x
        root = None if equivalent(s.g, product(h, k)).status in SURE else root
    if not _is_ready(q) or root is not None:
        steps += s.steps
        last = steps[-1].after if steps else q.ode.equations[0]
        if root is not None:
            only = where_real(h, q.x)
            where = () if only is None else (only,)
            params = {} if only is None else {"where": only}
            key = "factor" if only is None else "factor-root"
            apart = q.eq(q.slope, product(h, k))
            steps.append(q.fact("factor", last, apart, params, key=key, conditions=where))
        elif not is_product(s.g, q.x, q.y):
            steps.append(q.fact("factor", last, q.eq(q.slope, product(h, k))))
    last = steps[-1].after if steps else q.ode.equations[0]
    constant = constant_solutions(q, k, last)
    if constant is None:
        return
    lost, found = constant.lost, constant.steps
    where += constant.where
    f, left = _reciprocal(q, k)
    right = q.antiderivative(h, q.x)
    if left is None or right is None:
        return
    needed = (*q.given, *_conditions((*left[1], *right[1])))
    if lost and _never_together(_conditions(found), needed, q):
        lost, found = (), ()
    steps += found
    apart = q.eq(product(f, q.slope), h)
    steps.append(q.fact("separate", last, apart))
    open_ = Eq(Integral(f, q.y), Integral(h, q.x))
    steps.append(q.fact("integrate-both", apart, open_))
    c = q.names.constant()
    side = Right(c, right[0])
    start = Stage(left[0], side)
    relation = q.eq(start.left, side.expr)
    inner = (*left[1], *right[1])
    steps.append(q.fact("integrated-both", open_, relation, {"c": c}, inner))
    for out in solve_relation(q, start, lost):
        yield finished(
            q, (*steps, *out.steps), out.parts, out.lost, (*where, *out.conditions), (c,)
        )


def _reciprocal(q: Question, k: Expr) -> tuple[Expr, tuple[Expr, tuple[Step, ...]] | None]:
    """``\\frac{1}{k(y)}`` in a form that can be integrated: ``\\frac{\\cos y}{\\sin y}`` for
    ``\\frac{1}{\\tan y}``."""
    f = one_fraction(neat(quotient(ONE, k)), q.y)
    ways = dict.fromkeys((f, simplified(f), neat(_sines(f)), *_square_in_front(k, q.y)))
    native = replace(q, ctx=replace(q.ctx, fallback=None), integrals={}, missing=[])
    for way in ways:
        found = native.antiderivative(way, q.y)
        if found is not None:
            return way, found
    return f, q.antiderivative(f, q.y)


def _square_in_front(k: Expr, y: Sym) -> Iterator[Expr]:
    """``\\frac{1}{b(\\frac{a}{b} - y^2)}`` for ``\\frac{1}{a - by^2}`` with letters"""
    found = constant_coefficients(k, y)
    if found is None or len(found) != 3 or found[1] != ZERO or not found[2].free_symbols():
        return
    a, _, b = found
    square = Pow(y, Int(2))
    if isinstance(b, Neg):
        yield quotient(ONE, product(b.arg, total(neat(quotient(a, b.arg)), minus(square))))
    else:
        yield quotient(ONE, product(b, total(square, neat(quotient(a, b)))))


def _sines(e: Expr) -> Expr:
    """``\\tan y`` and the like as quotients of ``\\sin y`` and ``\\cos y``."""
    new: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn in {"tan", "cot", "sec", "csc"}:
            sin, cos = Apply("sin", n.args), Apply("cos", n.args)
            above, below = {
                "tan": (sin, cos),
                "cot": (cos, sin),
                "sec": (ONE, cos),
                "csc": (ONE, sin),
            }[n.fn]
            new[n] = Frac(above, below)
    return substitute(e, new)


def _is_ready(q: Question) -> bool:
    """The equation is ``a(x) b(y) y' = \\text{product}``: no other form is needed."""
    eq = q.equation
    for side, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if side.free_of(q.slope) or not other.free_of(q.slope):
            continue
        front = Slope.front(side, q.slope)
        return front is not None and all(is_product(e, q.x, q.y) for e in (front, other))
    return False


def _with_joined_roots(q: Question, s: Slope, g: Expr) -> Iterator[Solution]:
    """``y' = \\sqrt[4]{y}`` for ``y' = \\sqrt{\\sqrt y}``"""
    new = q.eq(q.slope, g)
    last = s.steps[-1].after if s.steps else q.ode.equations[0]
    step = q.fact("rewrite", last, new, key="rewrite-roots")
    for found in separable(replace(q, ode=replace(q.ode, equations=(new,)))):
        yield found.after((*s.steps, step))


@dataclass(frozen=True)
class Constants:
    """The solutions ``y = c``, the step to them, and what this needs of the letters."""

    lost: tuple[Eq, ...] = ()
    steps: tuple[Step, ...] = ()
    where: tuple[Expr, ...] = ()


def constant_solutions(q: Question, k: Expr, last: Expr) -> Constants | None:
    """The solutions ``y = c`` with ``k(c) = 0``; ``None`` when the equation for them
    cannot be solved."""
    if k.free_of(q.y) or _has_no_zero(k, q.y):
        return Constants()
    parts = [f for f in factors_of(k) if not f.free_of(q.y)]
    others = free_letters(k) - {q.y}
    goals = parts if len(parts) > 1 and others else [k]
    values: list[Expr] = []
    children: tuple[Step, ...] = ()
    where: tuple[Expr, ...] = ()
    for goal in goals:
        found = solve_equation(Eq(goal, ZERO), q.y, q.ctx)
        if found is None:
            e = _radicand(goal) or goal  # \sqrt{e^y - a} = 0 is e^y - a = 0
            at = _by_inverses(e, q.y)
            if not at:
                return None
            for value in at:
                holds, needs = _under_root(q, e, value)
                values += [value] if holds else []
                where += needs
            children = ()
            continue
        children = found.steps if len(goals) == 1 else ()
        if isinstance(found.result, In):
            continue
        items = found.result.items if isinstance(found.result, Or) else (found.result,)
        own = [i.rhs for i in items if isinstance(i, Eq) and i.lhs == q.y]
        if len(own) != len(items) or any(not v.free_of(q.x) for v in own):
            return None
        values += [v for v in own if undefined_part(v, functions=True) is None]
    # y = 0 is no solution of y' = y\sqrt{y - 1}, where the root has no real value
    values = [v for v in _without_even_roots(values) if _is_real_at(k, q.y, v)]
    if not values:
        return Constants((), (), where)
    lost = tuple(q.eq(q.y, v) for v in values)
    said = either(lost)
    params = {"k": Eq(k, ZERO), "solutions": said}
    many = len(lost) > 1 or any(s.domain is Domain.INTEGER for s in free_letters(said))
    key = "constants" if many else "constant"
    step = q.fact("constant", last, said, params, children, key=key, conditions=where)
    return Constants(lost, (step,), where)


def _is_real_at(k: Expr, y: Sym, value: Expr) -> bool:
    there = substitute(k, {y: value})
    return undefined_part(there, functions=True, in_complex=False) is None


def _under_root(q: Question, k: Expr, value: Expr) -> tuple[bool, tuple[Expr, ...]]:
    """Whether ``k`` is 0 at this value, and for which letters: ``\\sqrt{y} = a`` gives
    ``y = a^2`` for ``a \\ge 0``, and ``\\sqrt{y} = -a`` has no solution for ``a > 0``. For a
    constant of integration nothing is said: another check looks for solutions that are
    missing."""
    there = substitute(k, {q.y: value})
    if equivalent(there, ZERO).status is not VStatus.FAILED:
        return True, ()
    roots = [n for _, n in k.walk() if not n.free_of(q.y) and _radicand(n) == q.y]
    if len(set(roots)) != 1:
        return False, ()
    s = Sym("s#")
    try:
        (w,) = isolate(substitute(k, {roots[0]: s}), s, ZERO)
    except (UnsupportedError, ValueError):
        return False, ()
    w = neat(w)
    if not free_letters(w) <= {*q.ode.letters}:
        return False, ()
    if isinstance(w, Neg):
        return False, (Gt(w.arg, ZERO),)
    return True, (Ge(w, ZERO),)


def _radicand(e: Expr) -> Expr | None:
    """``y`` for ``\\sqrt{y}``"""
    if isinstance(e, Root) and e.index == Int(2):
        return e.radicand
    return e.base if isinstance(e, Pow) and rational_value(e.exp) == Fraction(1, 2) else None


def _by_inverses(k: Expr, y: Sym) -> tuple[Expr, ...]:
    """``y = \\ln(\\frac{a}{2})`` for ``2e^y - a``, with ``y`` at one place only."""
    if sum(1 for _, n in k.walk() if n == y) != 1:
        return ()
    try:
        found = isolate(k, y, ZERO)
    except UnsupportedError:
        return ()
    return tuple(neat(evaluated(neat(v))) for v in found)


def _conditions(steps: Sequence[Step]) -> tuple[Expr, ...]:
    return tuple(dict.fromkeys(c for top in steps for s in top.walk() for c in s.conditions_added))


def _without_even_roots(values: Sequence[Expr]) -> list[Expr]:
    """``a`` and ``-a`` for ``\\sqrt[4]{a^4}`` and ``-\\sqrt[4]{a^4}``: together they are the
    same for every sign of ``a``."""
    out = list(values)
    for v in values:
        if isinstance(v, Root) and isinstance(v.radicand, Pow) and v.radicand.exp == v.index:
            n = rational_value(v.index)
            if n is not None and n % 2 == 0 and Neg(v) in out:
                out[out.index(v)], out[out.index(Neg(v))] = v.radicand.base, minus(v.radicand.base)
    return out


def _never_together(a: tuple[Expr, ...], b: tuple[Expr, ...], q: Question) -> bool:
    """``y^2 = -a`` needs ``a \\le 0`` and ``\\int\\frac{dy}{a + y^2}`` needs ``a > 0``: then there
    are no constant solutions."""
    a, b = (tuple(c for c in few if c.free_of(q.x) and c.free_of(q.y)) for few in (a, b))
    if not a or not b:
        return False
    places = [p for p in draws(ZERO, ZERO, 0, *a, *b) if conditions_hold(b, p)]
    return len(places) > MANY and not any(conditions_hold(a, p) for p in places)


def _has_no_zero(k: Expr, y: Sym) -> bool:
    """``k`` has no zero that is seen at once: ``\\frac{1}{y}``, ``e^{-y}``, ``1 + y^2``."""
    return is_positive(k) or (isinstance(k, Frac) and k.num.free_of(y))


def finished(  # noqa: PLR0917 - the parts of a solution
    q: Question,
    steps: Sequence[Step],
    parts: Sequence[Expr],
    lost: Sequence[Eq],
    conditions: tuple[Expr, ...],
    constants: tuple[Sym, ...],
) -> Solution:
    """The answer with the solutions that were set aside."""
    if not lost:
        return Solution(tuple(parts), tuple(steps), constants, conditions)
    whole = (*parts, *lost)
    before = either(parts)
    params = {"others": either(lost)}
    last = q.fact("together", before, either(whole), params, level=Level.MINOR)
    return Solution(whole, (*steps, last), constants, conditions)


__all__ = ["constant_solutions", "direct", "finished", "separable"]
