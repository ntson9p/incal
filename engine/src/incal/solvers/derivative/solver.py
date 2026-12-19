"""The derivative solver: rules applied anywhere until no derivative is left,
then a clean-up (docs/05 §3)."""

from __future__ import annotations

from incal.algebra.rules import simplify
from incal.core.rules import Context
from incal.core.search import Budget, best
from incal.core.steps import Derivation
from incal.core.strategy import Strategy, attempt, first, first_rule, repeat, seq, somewhere
from incal.ir.nodes import Derivative, Expr
from incal.solvers.derivative.rules import GOAL_RULES, LOCAL_RULES

differentiate: Strategy = seq(
    repeat(somewhere(first(first_rule(*LOCAL_RULES), first_rule(*GOAL_RULES)))),
    attempt(simplify),
)
"""Differentiate every ``Derivative`` node, then tidy the result."""


def has_derivative(expr: Expr) -> bool:
    """True while some ``Derivative`` node is left."""
    return any(isinstance(n, Derivative) for _, n in expr.walk())


def solve_derivative(goal: Expr, ctx: Context, budget: Budget | None = None) -> Derivation | None:
    """The best complete derivation of ``goal``, or ``None`` if the rules
    cannot remove every derivative (the caller then falls back to the
    oracle)."""
    d = best(differentiate, goal, _with_solver(ctx), budget)
    if d is None or has_derivative(d.result):
        return None
    return d


def solve_derivative_partial(goal: Expr, ctx: Context, budget: Budget | None = None) -> Derivation:
    """Like :func:`solve_derivative` but returns what the rules managed,
    possibly with derivatives left (for ``partial_steps``)."""
    d = best(differentiate, goal, _with_solver(ctx), budget)
    return d if d is not None else Derivation.identity(goal)


def _subgoal(goal: Expr, ctx: Context) -> Derivation | None:
    return solve_derivative(goal, ctx)


def _with_solver(ctx: Context) -> Context:
    if ctx.solver is _subgoal:
        return ctx
    return Context(ctx.variable, ctx.assumptions, ctx.locale, _subgoal)
