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
from incal.ir.nodes import Eq, Expr, Or
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.both_signs import is_power
from incal.solvers.odes.common import (
    PM,
    ZERO,
    Question,
    Solution,
    either,
    equations,
    evaluated,
    minus,
    quotient,
    same,
)
from incal.solvers.odes.higher_form import linear_form
from incal.solvers.odes.lowering import BOTH, Lowered, lowered, one_pair
from incal.solvers.odes.new_unknown import changed, returned, with_values_for
from incal.solvers.odes.solver import solutions
from incal.solvers.odes.starting import finished, is_right, with_values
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
    yield from _changed(replace(q, names=names))
    for one in lowered(replace(plain, names=names)):
        yield from _through(replace(q, names=names), one, given)


def _changed(q: Question) -> Iterator[Solution]:
    """The values for ``u = \\ln y``: ``u(0) = 1`` for ``y(0) = e``"""
    one = changed(replace(q, ode=replace(q.ode, given=())))
    values = None if one is None else with_values_for(q, one)
    if one is None or values is None:
        return
    inner = replace(one.inner, ode=replace(one.inner.ode, given=values))
    named = {"values": given_list(inner), "given": given_list(q), "psi": q.said(one.new.g)}
    said = q.fact("values-for", one.step.after, given_list(inner), named)
    said = replace(said, bindings=one.step.bindings)
    for found, steps in _solved(inner):
        plain = replace(found, steps=steps, conditions=())
        for whole in returned(q, one, plain):
            first, solve, back, *_ = whole.steps
            start = q.ode.given[0]
            for eq in equations(whole.parts[0]):
                own = replace(back, after=eq)
                for last in finished(q, start, eq, (first, said, solve, own), ()):
                    if is_right(q, last):
                        yield last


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
    if one.is_ratio:
        if rational_value(given[0].value) == 0:
            return  # y = 0 at the start: there is no quotient y'/y
        start = evaluated(quotient(given[1].value, given[0].value))
        values: tuple[Given, ...] = (Given(v.name, 0, given[0].at, start),)
    elif ode.x == q.x:
        values = tuple(Given(v.name, k - m, given[k].at, given[k].value) for k in range(m, q.order))
    else:
        values = (Given(v.name, 0, given[0].value, given[1].value),)
    inner = q.about(replace(ode, given=values), q.names.copy())
    if ode.x != q.x:
        yield from _turning(q, one, inner)
        if rational_value(given[1].value) == 0:
            return  # y' = \pm\sqrt{f(y)} is 0 there: the sign is not known
    for found, steps in _solved(inner):
        (part, *more) = found.parts
        if more or not isinstance(part, Eq) or part.lhs != inner.ode.function(v.name):
            continue
        solve = q.fact("inner", lower, part, {"u": v}, steps, conditions=found.conditions)
        solve = replace(solve, bindings=first.bindings)
        slope = one.back(q, part.rhs)
        back = q.fact("back", part, slope, {"u": v, "psi": one.named(q)})
        rest = tuple(given[k] for k in range(m))
        own = replace(q.ode, equations=(slope,), orders=(m,), given=rest)
        for last, more_steps in _solved(replace(q, ode=own, names=inner.names.copy())):
            where = last.conditions
            again = q.fact("again", slope, either(last.parts), {}, more_steps, conditions=where)
            whole = (first, solve, back, again)
            yield from _further(q, last, given[0], whole)
            yield Solution(last.parts, whole, last.constants, where)


def _turning(q: Question, one: Lowered, inner: Question) -> Iterator[Solution]:
    """``y' = \\pm\\sqrt{2e^y - 2}`` with both signs at once: the solution of ``y'' = e^y`` with
    ``y(0) = y'(0) = 0`` falls before 0 and rises after it."""
    first, v = one.step, one.v
    lower, function = first.after, inner.ode.function(v.name)
    for found, steps in _solved(inner):
        rows = [eq for part in found.parts for eq in equations(part)]
        if any(eq.lhs != function for eq in rows) or not 1 <= len(rows) <= 2:
            continue
        shown = either(found.parts)
        solve = q.fact("inner", lower, shown, {"u": v}, steps, conditions=found.conditions)
        solve = replace(solve, bindings=first.bindings)
        slopes, ways = [one.back(q, eq.rhs) for eq in rows], BOTH
        back = q.fact("back", shown, either(slopes), {"u": v, "psi": one.named(q)})
        whole = [first, solve, back]
        if len(rows) == 1:
            if is_power(q, slopes[0].rhs):
                return
            pair = [slopes[0], Eq(slopes[0].lhs, minus(slopes[0].rhs))]
            whole.append(q.fact("turn", slopes[0], Or(tuple(pair), PM), {"slope": slopes[0].lhs}))
            slopes, ways = pair, BOTH[1:]  # \cosh: from the general solution
        plain = replace(q, ode=replace(q.ode, given=()), names=inner.names.copy())
        general = one_pair(plain, slopes, ways=ways)
        if general is None:
            return
        for last in with_all_values(q, general):
            yield replace(last, steps=(*whole, *general.steps, *last.steps), general=None)
        return


def _further(
    q: Question, found: Solution, start: Given, steps: tuple[Step, ...]
) -> Iterator[Solution]:
    """``y = \\sqrt{2 - (x - 1)^2}`` solves ``y' = \\frac{\\sqrt{2 - y^2}}{y}`` for ``x < 1``
    only, where it goes up, and ``y'' = -\\frac{2}{y^3}`` as long as ``y`` is there."""
    (part, *more) = found.parts
    if more or not found.conditions or not isinstance(part, Eq) or part.lhs != q.said(q.y):
        return
    for one in finished(q, start, part, steps, ()):
        if one.conditions != found.conditions and is_right(q, one):
            yield one


def _solved(q: Question) -> Iterator[Found]:
    """The solutions with the given values, and all steps to them."""
    way = with_values if q.order == 1 else with_all_values
    for general in islice(solutions(replace(q, ode=replace(q.ode, given=()))), WAYS):
        for one in way(q, general):
            yield one, (*general.steps, *one.steps)


__all__ = ["at_rest", "values_on_the_way"]
