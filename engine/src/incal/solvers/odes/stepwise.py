r"""Starting values put in on the way (P5.11). For an equation that is not linear, the first
constant is often easier to find before the second integration: ``y'' = 6y^2`` with
``y(0) = 1`` and ``y'(0) = 2`` gives ``(y')^2 = 4y^3 + C_1`` with ``C_1 = 0``, and
``y' = 2y^{3/2}`` can be solved, while the equation with ``C_1`` in it cannot."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from itertools import islice
from typing import Final

from incal.core.steps import Step
from incal.ir.nodes import Eq, Expr
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.common import ZERO, Question, Solution, either, joined_roots, same
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.lowering import Lowered, lowered
from incal.solvers.odes.solver import solutions
from incal.solvers.odes.starting import with_values
from incal.solvers.odes.starting_higher import given_list, with_all_values
from incal.verify.odes import Given

WAYS: Final = 3
"""Solutions of an equation on the way that are tried."""

type Found = tuple[Solution, tuple[Step, ...]]


def values_on_the_way(q: Question) -> Iterator[Solution]:
    """The solution with ``y, y', …`` given at one place, one order after the other."""
    given = {g.order: g for g in q.ode.given}
    plain = replace(q, ode=replace(q.ode, given=()))
    if q.order < 2 or {*given} != {*range(q.order)} or len(q.ode.given) != q.order:
        return
    if len({g.at for g in given.values()}) > 1 or linear_form(plain) is not None:
        return
    yield from at_rest(q)
    names = replace(q.names.copy(), several=True)
    for one in lowered(replace(plain, names=names)):
        yield from _through(replace(q, names=names), one, given)


def at_rest(q: Question) -> Iterator[Solution]:
    """``y = 0`` for ``y'' = 3y^2`` with ``y(0) = 0`` and ``y'(0) = 0``: the function starts
    at a value at which it stays."""
    given = {g.order: g for g in q.ode.given}
    if {*given} != {*range(q.order)} or len(q.ode.given) != q.order:
        return
    if len({g.at for g in given.values()}) > 1:
        return
    if any(rational_value(given[k].value) != 0 for k in range(1, q.order)):
        return
    c = given[0].value
    put: dict[Expr, Expr] = {q.letter(k): ZERO for k in range(1, q.order + 1)}
    there = substitute(q.equation, {**put, q.y: c})
    assert isinstance(there, Eq)
    if same(there.lhs, there.rhs):
        done = q.eq(q.y, c)
        said = {"solution": done, "there": there, "given": given_list(q)}
        yield Solution((done,), (q.fact("rest", q.ode.equations[0], done, said),))


def _through(q: Question, one: Lowered, given: dict[int, Given]) -> Iterator[Solution]:
    first, v, m = one.step, one.v, one.m
    lower = first.after
    assert isinstance(lower, Eq)
    ode = q.ode.about(v.name, lower)
    if ode.x == q.x:
        values = tuple(Given(v.name, k - m, given[k].at, given[k].value) for k in range(m, q.order))
    elif rational_value(given[1].value) == 0:
        return  # y' = \pm\sqrt{f(y)} is 0 there: the sign is not known
    else:
        values = (Given(v.name, 0, given[0].value, given[1].value),)
    inner = Question(replace(ode, given=values), q.names.copy(), q.ctx)
    for found, steps in _solved(inner):
        (part, *more) = found.parts
        if more or not isinstance(part, Eq) or part.lhs != inner.ode.function(v.name):
            continue
        top = q.said(q.letter(m))
        solve = q.fact("inner", lower, part, {"u": v}, steps, conditions=found.conditions)
        solve = replace(solve, bindings=first.bindings)
        slope = Eq(top, q.said(joined_roots(part.rhs)))
        back = q.fact("back", part, slope, {"u": v, "psi": top})
        rest = tuple(given[k] for k in range(m))
        own = replace(q.ode, equations=(slope,), orders=(m,), given=rest)
        for last, more_steps in _solved(replace(q, ode=own, names=inner.names.copy())):
            where = last.conditions
            again = q.fact("again", slope, either(last.parts), {}, more_steps, conditions=where)
            yield Solution(last.parts, (first, solve, back, again), last.constants, where)


def _solved(q: Question) -> Iterator[Found]:
    """The solutions with the given values, and all steps to them."""
    way = with_values if q.order == 1 else with_all_values
    for general in islice(solutions(replace(q, ode=replace(q.ode, given=()))), WAYS):
        for one in way(q, general):
            yield one, (*general.steps, *one.steps)


__all__ = ["at_rest", "values_on_the_way"]
