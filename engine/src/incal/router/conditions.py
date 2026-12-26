r"""Conditions after a comma (docs/04 §4.2): ``\int \frac{dx}{x^2 + a^2},\ a > 0``.

They belong to integrals, limits and derivatives. The problem is routed without them; then its
letters get the signs that follow from the conditions, and the conditions go along with it
(``Problem.given``), so that the solver, the engines and the checks can use them."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from typing import Final

from incal.ir.build import neg
from incal.ir.nodes import (
    Apply,
    At,
    BigOperator,
    Bounds,
    Derivative,
    Eq,
    Expr,
    Integral,
    Le,
    Limit,
    Lt,
    Meta,
    Ne,
    Sym,
    Tuple,
)
from incal.ir.subst import free_letters, substitute
from incal.router.problem import Problem, RouteError
from incal.verify.given import (
    RELATIONS,
    edges,
    inside,
    never_together,
    one_by_one,
    signs,
    with_signs,
)

TASKS: Final = ("auto", "integrate", "limit", "differentiate")
"""The tasks that read conditions."""

_KINDS: Final = ("integral", "definite", "limit", "derivative", "point", "transform")
_CALCULUS: Final = (Derivative, At, Bounds, Integral, Limit, BigOperator)


@dataclass(frozen=True)
class Asked:
    """A problem and the conditions after it."""

    problem: Expr
    conditions: tuple[Expr, ...]


def asked(expr: Expr, task: str) -> Asked | None:
    """The problem and its conditions, or ``None`` when ``expr`` is something else: a list of
    equations, or ``x^2,\\ x = 3`` with the task ``differentiate``."""
    if task not in TASKS or not isinstance(expr, Tuple) or "bare" not in expr.hints():
        return None
    problem, *rest = expr.items
    calculus = any(isinstance(n, (Derivative, Integral, Limit)) for _, n in problem.walk())
    if task == "auto" and not calculus:
        return None
    problem, rest = _at_its_value(problem, rest, task)
    conditions = read(rest)
    if conditions is None:
        if task == "auto" or (task == "integrate" and calculus):
            raise form()
        return None
    return Asked(problem, conditions) if conditions or isinstance(problem, At) else None


def _at_its_value(problem: Expr, items: list[Expr], task: str) -> tuple[Expr, list[Expr]]:
    """``\\frac{d}{dx} x^2,\\ x = 3`` is the derivative at 3. ``x^2,\\ x = 3`` is so too for the
    task ``differentiate``; :mod:`incal.router.route` reads this pair."""
    values = [c for c in items if isinstance(c, Eq) and isinstance(c.lhs, Sym)]
    if len(values) != 1:
        return problem, items
    (value,) = values
    rest = [c for c in items if c is not value]
    if isinstance(problem, Derivative):
        if value.lhs == problem.var and value.rhs.free_of(problem.var):
            return At(problem, problem.var, value.rhs), rest
    elif task == "differentiate" and not isinstance(problem, _CALCULUS):
        return Tuple((problem, value), Meta(hints=("bare",))), rest
    return problem, items


def read(items: list[Expr]) -> tuple[Expr, ...] | None:
    """The conditions in the items, or ``None`` when one of them is something else."""
    out: list[Expr] = []
    for item in for_each_letter(items):
        if isinstance(item, Eq) and isinstance(item.lhs, Sym):
            raise RouteError(
                "route-conditions-value",
                "to give a letter a value, write the value in the problem itself",
            )
        parts = tuple(p for c in one_by_one((item,)) for p in _without_bars(c))
        if not all(isinstance(p, RELATIONS) and _is_plain(p) for p in parts):
            return None
        out += parts
    return tuple(out)


def for_each_letter(items: Iterable[Expr]) -> tuple[Expr, ...]:
    """``a > 0`` and ``b > 0`` for ``a, b > 0``; a letter without a condition stays."""
    out: list[Expr] = []
    waiting: list[Sym] = []
    for item in items:
        if isinstance(item, Sym):
            waiting.append(item)
            continue
        if waiting and isinstance(item, RELATIONS) and isinstance(item.children()[0], Sym):
            out += [item.rebuild((s, *item.children()[1:])) for s in waiting]
        else:
            out += waiting
        waiting = []
        out.append(item)
    return (*out, *waiting)


def _without_bars(c: Expr) -> tuple[Expr, ...]:
    """``-1 < r`` and ``r < 1`` for ``|r| < 1``"""
    if not isinstance(c, (Lt, Le)) or not isinstance(c.lhs, Apply) or c.lhs.fn != "abs":
        return (c,)
    r, relation = c.lhs.args[0], type(c)
    return (relation(neg(c.rhs), r), relation(r, c.rhs))


def _is_plain(c: Expr) -> bool:
    """A condition on letters, without functions that are not known."""
    return bool(free_letters(c)) and not any(
        isinstance(n, _CALCULUS) or (isinstance(n, Apply) and "dependent" in n.hints())
        for _, n in c.walk()
    )


def with_conditions(problem: Problem, conditions: tuple[Expr, ...], shown: Expr) -> Problem:
    """The problem where the conditions hold."""
    if problem.kind not in _KINDS:
        raise RouteError(
            "route-conditions-task",
            "conditions after a comma are read for integrals, limits and derivatives",
        )
    if problem.kind in ("definite", "limit", "transform") and any(
        problem.variable in free_letters(c) for c in conditions
    ):
        raise RouteError(
            "route-conditions-variable",
            "the variable of a limit or of an integral between bounds has no value of its own: "
            "give conditions on the other letters",
        )
    given = inside(conditions)
    if never_together((*given, *_at_the_point(problem, given))):
        raise RouteError("route-conditions-never", "the conditions do not hold together")
    known = signs(given)
    variable = problem.variable
    return replace(
        problem,
        goal=with_signs(problem.goal, known),
        variable=None if variable is None else known.get(variable, variable),
        shown=shown,
        given=tuple(with_signs(c, known) for c in given),
        exists=tuple(with_signs(c, known) for c in problem.exists),
        period=None if problem.period is None else with_signs(problem.period, known),
        values=tuple(replace(g, value=with_signs(g.value, known)) for g in problem.values),
        edges=tuple(
            Ne(with_signs(c.lhs, known), with_signs(c.rhs, known)) for c in edges(conditions)
        ),
    )


def _at_the_point(problem: Problem, given: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """What the conditions say about the point where a derivative is taken."""
    goal = problem.goal
    if not isinstance(goal, At):
        return ()
    return tuple(substitute(c, {goal.var: goal.point}) for c in given if not c.free_of(goal.var))


def form() -> RouteError:
    """The answer to a list that is no problem with conditions."""
    return RouteError(
        "route-conditions-form",
        "write one problem, and after it only conditions on its letters, such as a > 0",
    )


__all__ = ["TASKS", "Asked", "asked", "for_each_letter", "form", "read", "with_conditions"]
