r"""Equations of a higher order that are solved step by step through lower orders (P5.11).

* ``y^{(n)} = f(x)`` is integrated ``n`` times.
* Without ``y`` (``xy'' = y'``): ``v = y'`` has an equation of a lower order.
* Without ``x`` (``yy'' = (y')^2``): ``y'`` is a function ``v(y)``, and by the chain rule
  ``y'' = v\frac{dv}{dy}``. The equation for ``v`` is of the first order.

The solutions ``v`` are put back, ``y' = v``, which is again an equation of the first
order."""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import chain, islice
from itertools import product as choices
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Step, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.odes.common import (
    ONE,
    PM,
    ZERO,
    Method,
    Names,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    joined_roots,
    minus,
    neat,
    product,
    quotient,
    total,
)
from incal.solvers.odes.higher_form import linear_form
from incal.verify.intervals import UnsupportedError
from incal.verify.odes import branches, solves
from incal.verify.real_values import undefined_part

WAYS: Final = 2
"""Answers of the equations on the way that are tried."""


# -- y^(n) = f(x) ----------------------------------------------------------------------------------
def integrated(q: Question) -> Iterator[Solution]:
    """``y'' = x^2 + 1``: every integration brings one constant."""
    form = linear_form(q)
    if form is None or any(e != ZERO for e in form.a[:-1]):
        return
    x, n = q.x, q.order
    top = q.letter(n)
    f = form.g if form.a[-1] == ONE else neat(quotient(form.g, form.a[-1]))
    steps: list[Step] = []
    before: Expr = q.ode.equations[0]
    start = q.eq(top, f)
    if start != before:
        steps.append(q.fact("solve-slope", before, start, {"slope": q.said(top)}))
        before = start
    constants: list[Sym] = []
    for k in range(n - 1, -1, -1):
        found = q.antiderivative(f, x)
        if found is None:
            return
        f = found[0] if constant_coefficients(found[0], x) is None else expand(found[0])
        constants.append(q.names.constant())
        after = q.eq(q.letter(k), total(f, _of_constants(constants, x)))
        key = "integrate-once" if len(constants) == 1 else "integrate-again"
        said = {"c": constants[-1], "left": q.said(q.letter(k))}
        steps.append(q.fact("integrate-once", before, after, said, found[1], key=key))
        before = after
    if n > 2:
        whole = total(f, _of_constants(constants, x, plain=True))
        said = {"c": constants[0]}
        steps.append(q.fact("rename", before, q.eq(q.y, whole), said))
        before = steps[-1].after
    yield Solution((before,), tuple(steps), tuple(constants))


def _of_constants(constants: Sequence[Sym], x: Sym, *, plain: bool = False) -> Expr:
    """``\\frac{C_1x^2}{2} + C_2x + C_3``; ``C_1x^2 + …`` when it is ``plain``."""
    terms = []
    for i, c in enumerate(constants):
        k = len(constants) - 1 - i
        below = 1
        for j in range(2, k + 1):
            below *= j
        power = ONE if not k else x if k == 1 else Pow(x, Int(k))
        terms.append(quotient(product(c, power), ONE if plain else num(below)))
    return total(*terms)


# -- without y, without x --------------------------------------------------------------------------
@dataclass(frozen=True)
class Lowered:
    """The equation of a lower order for ``v = y^{(m)}``, after the step."""

    step: Step
    v: Sym
    m: int


def lowered(q: Question) -> Iterator[Lowered]:
    """The equation for a derivative of ``y``, when there is one of a lower order."""
    for way in (_without_function, _without_variable):
        found = way(q)
        if found is not None:
            yield found


def by_lower_order(solve: Method) -> Method:
    """The equations without ``y`` or without ``x``."""

    def method(q: Question) -> Iterator[Solution]:
        for one in lowered(q):
            yield from _through(q, solve, one)

    return method


def _without_function(q: Question) -> Lowered | None:
    """``v = y'`` for an equation without ``y``; ``v = y''`` when ``y'`` is missing too."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    there = [k for k in range(q.order + 1) if not gap.free_of(q.letter(k))]
    m = there[0]
    if m in {0, q.order}:
        return None
    v = q.names.new("v w z")
    name = q.ode.names[0]
    fresh = replace(q.ode, names=(v.name,), given=())
    put: dict[Expr, Expr] = {
        q.ode.derivative(name, k): fresh.derivative(v.name, k - m) for k in there
    }
    given = q.ode.equations[0]
    lower = Eq(substitute(given.lhs, put), substitute(given.rhs, put))
    if lower.contains(q.ode.function(name)):
        return None
    said = {"v": v, "slope": q.said(q.letter(m)), "next": q.said(q.letter(m + 1))}
    said["dv"] = fresh.derivative(v.name, 1)
    step = q.fact("lower", given, lower, said)
    named = Eq(fresh.function(v.name), q.said(q.letter(m)))
    return Lowered(replace(step, bindings=(("v", named),)), v, m)


def _without_variable(q: Question) -> Lowered | None:
    """``y' = v(y)`` for an equation of order 2 without ``x``."""
    eq = q.equation
    gap = total(eq.lhs, minus(eq.rhs))
    if q.order != 2 or not gap.free_of(q.x) or gap.free_of(q.y):
        return None
    v = q.names.new("v w z")
    function = Apply(v.name, (q.y,), Meta(hints=("dependent",)))
    rate = Derivative(function, q.y, 1)
    put: dict[Expr, Expr] = {q.slope: function, q.letter(2): product(function, rate)}
    lower = Eq(substitute(eq.lhs, put), substitute(eq.rhs, put))
    said = {"v": v, "slope": q.said(q.slope), "rate": rate, "second": q.said(q.letter(2))}
    step = q.fact("lower", q.ode.equations[0], lower, said, key="lower-in-function")
    named = Eq(function, q.said(q.slope))
    return Lowered(replace(step, bindings=(("v", named),)), v, 1)


def _through(q: Question, solve: Method, one: Lowered) -> Iterator[Solution]:
    """The solutions ``v``, then the ones of ``y^{(m)} = v``."""
    first, v, m = one.step, one.v, one.m
    lower = first.after
    assert isinstance(lower, Eq)
    inner = Question(q.ode.about(v.name, lower), q.names, q.ctx, plain=q.plain)
    own = inner.ode.function(v.name)
    for found in islice(solve(inner), WAYS):
        if any(eq.lhs != own for part in found.parts for eq in equations(part)):
            continue  # v is only known by a relation
        shown = either(found.parts)
        step = q.fact("inner", lower, shown, {"u": v}, found.steps)
        psi = q.said(q.letter(m))
        back = [_put_back(q, part, m) for part in found.parts]
        said = {"u": v, "psi": psi}
        steps = (first, step, q.fact("back", shown, either(back), said))
        yield from _finished(q, solve, found, back, steps)


def _put_back(q: Question, part: Expr, m: int) -> Expr:
    """``y' = \\pm\\sqrt{y^2 + C_1}``"""
    top = q.said(q.letter(m))
    found = tuple(Eq(top, q.said(joined_roots(eq.rhs))) for eq in equations(part))
    return found[0] if len(found) == 1 else Or(found, PM)


def _finished(
    q: Question, solve: Method, found: Solution, back: Sequence[Expr], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    goals = [eq for part in back for eq in equations(part)]
    ways = [collected(q, solve, found, goals, steps)]
    first = next(ways[0], None)
    if first is not None:
        yield first
    if first is None or any(_is_delicate(q, p, found.constants) for p in first.parts):
        for values in (_same_and_zero, _by_sign):
            cases = _in_cases(q, found, goals, values)
            if cases is not None:
                new, step = cases
                ways.append(collected(q, solve, found, new, (*steps, step)))
                yield from islice(ways[-1], 1)
    yield from chain(*ways)


def collected(
    q: Question,
    solve: Method,
    found: Solution,
    goals: Sequence[Eq],
    steps: tuple[Step, ...],
) -> Iterator[Solution]:
    """The solutions of all the equations of the first order, put together."""
    ways = []
    for eq in goals:
        own = replace(q.ode, equations=(eq,), orders=(_order_of(q, eq),), given=())
        fresh = replace(q, ode=own, names=_names_for(q, eq, found.constants))
        ways.append(tuple(islice(solve(fresh), WAYS)))
    for chosen in choices(*ways):
        parts: dict[Expr, None] = {}
        constants: dict[Sym, None] = {}
        conditions: dict[Expr, None] = dict.fromkeys(found.conditions)
        more: list[Step] = []
        for eq, one in zip(goals, chosen, strict=True):
            again = q.fact("again", eq, either(one.parts), {}, one.steps, conditions=one.conditions)
            more.append(again)
            parts |= dict.fromkeys(one.parts)
            constants |= dict.fromkeys((*_constants_in(eq, found.constants), *one.constants))
            conditions |= dict.fromkeys(one.conditions)
        right = [p for p in parts if _is_solution(q, p, tuple(conditions))]
        if not right:
            continue
        kept = _without_covered(q, right, tuple(constants))
        before = more[-1].after if len(goals) == 1 else either(goals)
        if len(right) < len(parts):
            out = either([p for p in parts if p not in right])
            more.append(
                q.fact(
                    "collect",
                    before,
                    either(kept),
                    {"wrong": out, "slope": q.said(q.slope)},
                    key="collect-only",
                )
            )
        elif len(goals) > 1:
            more.append(q.fact("collect", before, either(kept)))
        whole, last = kept, more[-1].after
        if not conditions:
            whole = tuple(_tidied(p, tuple(constants)) for p in kept)
            if whole != kept:
                more.append(q.fact("rename", last, either(whole), key="rename-all"))
        every = tuple(c for c in constants if any(not p.free_of(c) for p in whole))
        solution = Solution(whole, (*steps, *more), every)
        if conditions:  # the two signs of a root can have the same formula on both sides
            yield solution
        yield replace(solution, conditions=tuple(conditions))


def _without_covered(
    q: Question, parts: Sequence[Expr], constants: tuple[Sym, ...]
) -> tuple[Expr, ...]:
    """Without ``y = 0`` when ``y = C_1`` is there too."""
    every = [p for p in parts if isinstance(p, Eq) and p.lhs == q.said(q.y) and p.rhs in constants]
    if not every:
        return tuple(parts)
    flat = [
        p
        for p in parts
        if p != every[0]
        and all(eq.lhs == every[0].lhs and eq.rhs.free_of(q.x) for eq in equations(p))
    ]
    return tuple(p for p in parts if p not in flat)


def _is_solution(q: Question, part: Expr, conditions: tuple[Expr, ...]) -> bool:
    """Not for ``y = \\frac{1}{C_1}``, on which ``v = 0``, in ``2yy'' = 1 + (y')^2``."""
    key = (q.ode.equations, part, conditions)
    if key not in q.checked:
        try:
            found = [solves(q.ode, b, conditions).status for b in branches(q.ode, part)]
        except UnsupportedError:
            found = []
        q.checked[key] = VStatus.FAILED not in found
    return bool(q.checked[key])


# -- cases for a constant --------------------------------------------------------------------------
def _is_delicate(q: Question, part: Expr, constants: Sequence[Sym]) -> bool:
    """A constant in a denominator or under a root on its own: ``\\frac{x}{C_1}`` does not say
    what happens for ``C_1 = 0``, and ``\\sqrt{C_1}`` nothing for ``C_1 < 0``."""
    for _, n in part.walk():
        inside = n.den if isinstance(n, Frac) else n.radicand if isinstance(n, Root) else None
        if isinstance(n, Pow) and (rational_value(n.exp) or 1).denominator > 1:
            inside = n.base
        if inside is None or not inside.free_of(q.x) or not inside.free_of(q.y):
            continue
        if any(not inside.free_of(c) for c in constants):
            return True
    return False


def _same_and_zero(c: Sym) -> tuple[Expr, ...]:
    return c, ZERO


def _by_sign(c: Sym) -> tuple[Expr, ...]:
    square = Pow(c, Int(2))
    return square, ZERO, minus(square)


def _in_cases(
    q: Question, found: Solution, goals: Sequence[Eq], values: Callable[[Sym], tuple[Expr, ...]]
) -> tuple[list[Eq], Step] | None:
    """``y' = y^2 + C_1^2``, ``y' = y^2`` and ``y' = y^2 - C_1^2`` for ``y' = y^2 + C_1``"""
    if len(found.constants) != 1 or found.conditions:
        return None
    (c,) = found.constants
    new = []
    for value in values(c):
        for eq in goals:
            rhs = evaluated(neat(substitute(eq.rhs, {c: value})))
            if undefined_part(rhs) is None and not eq.free_of(c):
                new.append(Eq(eq.lhs, rhs))
    if not new:
        return None
    new += [eq for eq in goals if eq.free_of(c)]
    key = "constant-zero" if len(values(c)) == 2 else "constant-sign"
    step = q.fact("constant-cases", either(goals), either(new), {"c": c}, key=key)
    return new, replace(step, bindings=(("c", c),))


# -- the constants in a short form -----------------------------------------------------------------
def _tidied(part: Expr, constants: Sequence[Sym]) -> Expr:
    """``\\sqrt{C_1x + C_2}`` for ``\\sqrt{2C_1x + C_2}``: ``2C_1`` is any number too."""
    for c in constants:
        seen: list[Fraction] = []
        new = _without_factor(part, c, seen)
        if seen and seen[0] != 1 and len(set(seen)) == 1:
            part = new
    return part


def _without_factor(e: Expr, c: Sym, seen: list[Fraction]) -> Expr:
    """``e`` with ``C`` for every ``kC``; the factors ``k`` go to ``seen``."""
    if e.free_of(c):
        return e
    term = _factor_of(e, c)
    if term is not None:
        seen.append(term[0])
        if sum(n == c for _, n in term[1].walk()) > 1:
            seen.append(Fraction(1))  # -C\ln|y + C|: the other C keeps its sign
        return term[1]
    return e.rebuild(tuple(_without_factor(k, c, seen) for k in e.children()))


def _factor_of(e: Expr, c: Sym) -> tuple[Fraction, Expr] | None:
    """``(-2, Cx)`` for ``-2Cx``"""
    if e == c:
        return Fraction(1), c
    if isinstance(e, Neg):
        inner = _factor_of(e.arg, c)
        return None if inner is None else (-inner[0], inner[1])
    if isinstance(e, Mul) and c in e.factors:
        numbers = [rational_value(f) for f in e.factors]
        k = math.prod((v for v in numbers if v is not None), start=Fraction(1))
        return k, product(*(f for f, v in zip(e.factors, numbers, strict=True) if v is None))
    if isinstance(e, Frac) and (below := rational_value(e.den)):
        inner = _factor_of(e.num, c)
        return None if inner is None else (inner[0] / below, inner[1])
    return None


def _order_of(q: Question, eq: Eq) -> int:
    read = q.read(eq)
    return next(k for k in range(q.order, 0, -1) if read.contains(q.letter(k)))


def _constants_in(eq: Eq, constants: Sequence[Sym]) -> tuple[Sym, ...]:
    return tuple(c for c in constants if c in free_letters(eq))


def _names_for(q: Question, eq: Eq, constants: Sequence[Sym]) -> Names:
    """The letters in use for one of the cases: ``y = C_1`` for ``y' = 0``."""
    names = q.names.copy()
    names.used |= {c.name for c in _constants_in(eq, constants)}
    return names


__all__ = ["Lowered", "by_lower_order", "collected", "integrated", "lowered"]
