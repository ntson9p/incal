r"""Systems in which a function stays at its starting value (P5.13).

``x' = x - xy,\ y' = xy - y`` with ``x(0) = y(0) = 1``: every derivative is 0 at the start, and
with the constants 1 and 1 both equations hold for every ``t``. So this is the solution, also
for equations that have no formula for other values. With ``x(0) = 2`` and ``y(0) = 0`` only ``y``
stays, and ``x' = x`` is left, an equation for one function."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import replace

from incal.core.steps import Step
from incal.ir.nodes import And, Eq, Expr, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.common import ZERO, Question, Solution, evaluated, neat, same
from incal.solvers.odes.starting_higher import given_list
from incal.solvers.odes.systems import said
from incal.solvers.odes.undetermined import listed
from incal.verify.odes import jet, sides

type Solve = Callable[[Question], Iterator[tuple[Solution, tuple[Step, ...]]]]


def resting(q: Question, solve: Solve) -> Iterator[Solution]:
    """The solution with the given values when a function, or both, do not change. ``solve``
    gives the solutions of an equation for one function with starting values, with all steps."""
    ode = q.ode
    value = {(g.name, g.order): g.value for g in ode.given}
    wanted = {(f, k) for f, n in zip(ode.names, ode.orders, strict=True) for k in range(n)}
    if {*value} != wanted or len({g.at for g in ode.given}) != 1 or len(ode.given) != len(wanted):
        return
    still = [
        f
        for f, n in zip(ode.names, ode.orders, strict=True)
        if all(rational_value(value[f, k]) == 0 for k in range(1, n))
    ]
    put: dict[str, dict[Expr, Expr]] = {
        f: {jet(f, 0): value[f, 0], **{jet(f, k): ZERO for k in range(1, max(ode.orders) + 1)}}
        for f in still
    }
    if len(still) == len(ode.names):
        every = {k: v for f in still for k, v in put[f].items()}
        there = [(substitute(a, every), substitute(b, every)) for a, b in sides(ode)]
        if all(same(a, b) for a, b in there):
            yield _both(q, value, there)
            return
    for f in still:
        yield from _one(q, solve, f, put[f], value[f, 0])


def _both(
    q: Question, value: dict[tuple[str, int], Expr], there: list[tuple[Expr, Expr]]
) -> Solution:
    rows = [Eq(q.ode.function(f), value[f, 0]) for f in q.ode.names]
    params = {"solution": listed(rows), "there": listed([Eq(a, b) for a, b in there])}
    before = listed(q.ode.equations)
    return Solution((And(tuple(rows)),), (q.fact("system-rest", before, And(tuple(rows)), params),))


def _one(q: Question, solve: Solve, v: str, put: dict[Expr, Expr], c: Expr) -> Iterator[Solution]:
    """``y = 0`` solves its equation for every ``x``; the other equation is one for ``x``."""
    (u,) = (f for f in q.ode.names if f != v)
    pairs = [(substitute(a, put), substitute(b, put)) for a, b in sides(q.ode)]
    for i, (a, b) in enumerate(pairs):
        if not same(a, b):
            continue
        own, other = q.ode.equations[i], q.ode.equations[1 - i]
        done = Eq(q.ode.function(v), c)
        there = Eq(said(q, a), said(q, b))
        names = {"u": Sym(u), "v": Sym(v)}
        first = q.fact("system-rest-one", own, done, {**names, "solution": done, "there": there})
        left, right = (said(q, neat(evaluated(e))) for e in pairs[1 - i])
        then = Eq(left, right)
        ode = q.ode.about(u, then)
        if ode.order != q.ode.orders[q.ode.names.index(u)]:
            return
        # the names are the other way round here: the formula for y goes into the equation for x
        second = q.fact("system-put-known", other, then, {"u": Sym(v), "v": Sym(u)})
        given = tuple(g for g in q.ode.given if g.name == u)
        inner = q.about(replace(ode, given=given), q.names.copy())
        for found, steps in solve(inner):
            (part, *more) = found.parts
            if more or not isinstance(part, Eq) or part.lhs != ode.function(u) or found.constants:
                continue
            said_: dict[str, Expr | str | int] = {"u": Sym(u), "given": given_list(inner)}
            where = found.conditions
            third = q.fact("system-solve-values", then, part, said_, steps, conditions=where)
            formulas = {u: part.rhs, v: c}
            answer = And(tuple(Eq(q.ode.function(f), formulas[f]) for f in q.ode.names))
            last = q.fact("system-together", part, answer, {}, key="system-together-values")
            yield Solution((answer,), (first, second, third, last), (), where)
        return


__all__ = ["resting"]
