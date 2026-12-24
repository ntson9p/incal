r"""Equations of a higher order that are solved step by step through lower orders (P5.11).

* ``y^{(n)} = f(x)`` is integrated ``n`` times.
* Without ``y`` (``xy'' = y'``): ``v = y'`` has an equation of a lower order.
* Without ``x`` (``yy'' = (y')^2``): ``y'`` is a function ``v(y)``, and by the chain rule
  ``y'' = v\frac{dv}{dy}``. The equation for ``v`` is of the first order.

The solutions ``v`` are put back, ``y' = v``, which is again an equation of the first
order."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from itertools import islice
from itertools import product as choices
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Int, Meta, Or, Pow, Sym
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
    minus,
    neat,
    product,
    quotient,
    total,
)
from incal.solvers.odes.higher_form import linear_form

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
def without_function(solve: Method) -> Method:
    """``v = y'`` for an equation without ``y``; ``v = y''`` when ``y'`` is missing too."""

    def method(q: Question) -> Iterator[Solution]:
        eq = q.equation
        gap = total(eq.lhs, minus(eq.rhs))
        there = [k for k in range(q.order + 1) if not gap.free_of(q.letter(k))]
        m = there[0]
        if m in {0, q.order}:
            return
        v = q.names.new("v w z")
        name = q.ode.names[0]
        fresh = replace(q.ode, names=(v.name,), given=())
        put: dict[Expr, Expr] = {
            q.ode.derivative(name, k): fresh.derivative(v.name, k - m) for k in there
        }
        given = q.ode.equations[0]
        lower = Eq(substitute(given.lhs, put), substitute(given.rhs, put))
        if lower.contains(q.ode.function(name)):
            return
        said = {"v": v, "slope": q.said(q.letter(m)), "next": q.said(q.letter(m + 1))}
        said["dv"] = fresh.derivative(v.name, 1)
        step = q.fact("lower", given, lower, said)
        named = Eq(fresh.function(v.name), q.said(q.letter(m)))
        yield from _through(q, solve, replace(step, bindings=(("v", named),)), v, m)

    return method


def without_variable(solve: Method) -> Method:
    """``y' = v(y)`` for an equation of order 2 without ``x``."""

    def method(q: Question) -> Iterator[Solution]:
        eq = q.equation
        gap = total(eq.lhs, minus(eq.rhs))
        if q.order != 2 or not gap.free_of(q.x) or gap.free_of(q.y):
            return
        v = q.names.new("v w z")
        function = Apply(v.name, (q.y,), Meta(hints=("dependent",)))
        rate = Derivative(function, q.y, 1)
        put: dict[Expr, Expr] = {q.slope: function, q.letter(2): product(function, rate)}
        lower = Eq(substitute(eq.lhs, put), substitute(eq.rhs, put))
        said = {"v": v, "slope": q.said(q.slope), "rate": rate, "second": q.said(q.letter(2))}
        step = q.fact("lower", q.ode.equations[0], lower, said, key="lower-in-function")
        named = Eq(function, q.said(q.slope))
        yield from _through(q, solve, replace(step, bindings=(("v", named),)), v, 1)

    return method


def _through(q: Question, solve: Method, first: Step, v: Sym, m: int) -> Iterator[Solution]:
    """The solutions ``v``, then the ones of ``y^{(m)} = v``."""
    lower = first.after
    assert isinstance(lower, Eq)
    inner = Question(q.ode.about(v.name, lower), q.names, q.ctx)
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
    found = tuple(Eq(top, q.said(eq.rhs)) for eq in equations(part))
    return found[0] if len(found) == 1 else Or(found, PM)


def _finished(
    q: Question, solve: Method, found: Solution, back: Sequence[Expr], steps: tuple[Step, ...]
) -> Iterator[Solution]:
    goals = [eq for part in back for eq in equations(part)]
    ways = []
    for eq in goals:
        own = replace(q.ode, equations=(eq,), orders=(_order_of(q, eq),), given=())
        fresh = replace(q, ode=own, names=_names_for(q, eq, found.constants))
        ways.append(tuple(islice(solve(fresh), WAYS)))
    for chosen in choices(*ways):
        parts: list[Expr] = []
        constants: dict[Sym, None] = {}
        conditions: dict[Expr, None] = dict.fromkeys(found.conditions)
        more: list[Step] = []
        for eq, one in zip(goals, chosen, strict=True):
            more.append(q.fact("again", eq, either(one.parts), {}, one.steps))
            parts += one.parts
            constants |= dict.fromkeys((*_constants_in(eq, found.constants), *one.constants))
            conditions |= dict.fromkeys(one.conditions)
        whole = tuple(dict.fromkeys(parts))
        if len(goals) > 1:
            more.append(q.fact("collect", either(goals), either(whole)))
        yield Solution(whole, (*steps, *more), tuple(constants), tuple(conditions))


def _order_of(q: Question, eq: Eq) -> int:
    return next(k for k in range(1, q.order + 1) if eq.lhs == q.said(q.letter(k)))


def _constants_in(eq: Eq, constants: Sequence[Sym]) -> tuple[Sym, ...]:
    return tuple(c for c in constants if c in free_letters(eq))


def _names_for(q: Question, eq: Eq, constants: Sequence[Sym]) -> Names:
    """The letters in use for one of the cases: ``y = C_1`` for ``y' = 0``."""
    names = q.names.copy()
    names.used |= {c.name for c in _constants_in(eq, constants)}
    return names


__all__ = ["integrated", "without_function", "without_variable"]
