"""The derivative solver: rules applied anywhere until no derivative is left,
then a clean-up (docs/05 §3)."""

from __future__ import annotations

from dataclasses import replace

from incal.algebra.simplify import simplify
from incal.core.rules import Context
from incal.core.search import Budget, best
from incal.core.steps import Derivation
from incal.core.strategy import Strategy, attempt, first, first_rule, repeat, seq, somewhere
from incal.ir.nodes import Derivative, Expr
from incal.solvers.derivative.rules import GOAL_RULES, LOCAL_RULES, is_irreducible

differentiate: Strategy = seq(
    repeat(somewhere(first(first_rule(*LOCAL_RULES), first_rule(*GOAL_RULES)))),
    attempt(simplify),
)
"""Differentiate every ``Derivative`` node, then tidy the result."""


def has_derivative(expr: Expr) -> bool:
    """True while some ``Derivative`` node is left that the rules could
    still work out (``\\frac{dy}{dx}`` of a dependent ``y`` is finished)."""
    return any(isinstance(n, Derivative) and not is_irreducible(n) for _, n in expr.walk())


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


def solve_derivative_with_gaps(goal: Expr, ctx: Context) -> Derivation | None:
    """A complete derivation of ``goal``: the rules' steps, with the parts
    they cannot do closed by ``ctx.fallback`` (the oracle, as gap steps)
    when there is one."""
    d = solve_derivative(goal, ctx)
    if d is not None or ctx.fallback is None:
        return d
    # The rules get stuck: keep their steps and let the fallback (the
    # oracle, as a visible gap step) close what is left.
    partial = solve_derivative_partial(goal, ctx)
    rest = ctx.fallback(partial.result, ctx)
    return None if rest is None else partial.then(rest)


_subgoal = solve_derivative_with_gaps


def _with_solver(ctx: Context) -> Context:
    if ctx.solver is _subgoal:
        return ctx
    return replace(ctx, solver=_subgoal)
