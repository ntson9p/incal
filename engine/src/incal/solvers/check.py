"""Check derivations: an answer that an engine found, checked by steps
(level L1, docs/13 §3.7).

An engine's antiderivative comes without a method, but it can always be
*checked* by a method the step engine covers completely: differentiate the
answer and arrive at the integrand. The check is shown under the gap step
that names the engine, as a side derivation of kind ``check``:

1. the derivative rules work out ``\\frac{d}{dx} F`` step by step;
2. if that is not the integrand yet, the simplifier's stages bring it there;
3. if they do not reach it, one last step says that the result simplifies
   to the integrand. It is verified like every step (exact sampling, then
   numbers), but its algebra is not shown.

A check never decides anything: the gap step is verified on its own, and a
check that does not verify in full is dropped (:func:`incal.verify.verify_step`).
Its work is bounded by the size of the answer and the derivative search's
candidate budget, so the output does not depend on the machine.
"""

from __future__ import annotations

from dataclasses import replace

from incal.algebra.simplify import simplify
from incal.core.rules import Context
from incal.core.search import Budget, best
from incal.core.steps import Level, Msg, Step, StepKind
from incal.ir.nodes import Derivative, Expr, Sym
from incal.ir.normal import canonical_key
from incal.solvers.derivative import solve_derivative

CHECK_MAX_SIZE = 400
"""Answers with more nodes than this get no check (their derivative is
long, and so is its simplification)."""

CHECK_BUDGET = Budget(max_candidates=8)
"""Derivations the derivative search compares for a check."""


def antiderivative_check(answer: Expr, integrand: Expr, x: Sym, ctx: Context) -> Step | None:
    """The derivation ``\\frac{d}{dx}(answer) = … = integrand`` as one
    ``check`` step, or ``None`` when the answer is too large or the rules
    cannot differentiate it."""
    if answer.size() > CHECK_MAX_SIZE or integrand.size() > CHECK_MAX_SIZE:
        return None
    # The check stands alone: no gap of its own, and differentiation by x.
    local = replace(ctx, variable=x, fallback=None)
    goal = Derivative(answer, x)
    d = solve_derivative(goal, local, CHECK_BUDGET)
    if d is None or not d.steps:
        return None
    steps = d.steps + _to_integrand(d.result, integrand, local)
    return Step(
        rule_id="core.check",
        kind=StepKind.CHECK,
        level=Level.MINOR,
        title=Msg.of("core-check.title"),
        explanation=Msg.of("core-check", {"integrand": integrand}),
        before=goal,
        after=integrand,
        children=steps,
    )


def _to_integrand(result: Expr, integrand: Expr, ctx: Context) -> tuple[Step, ...]:
    """Steps from the derivative's ``result`` to ``integrand``."""
    if result == integrand:
        return ()
    tidy = best(simplify, result, ctx)
    if tidy is not None and tidy.steps and _same(tidy.result, integrand):
        return tidy.steps + _last(tidy.result, integrand, "core-check-reorder")
    if _same(result, integrand):
        return _last(result, integrand, "core-check-reorder")
    return _last(result, integrand, "core-check-integrand")


def _same(a: Expr, b: Expr) -> bool:
    """Equal up to the order of terms and factors."""
    return a == b or canonical_key(a) == canonical_key(b)


def _last(before: Expr, integrand: Expr, key: str) -> tuple[Step, ...]:
    if before == integrand:
        return ()
    return (
        Step(
            rule_id=key.replace("core-check-", "core.check_"),
            kind=StepKind.REWRITE,
            level=Level.MINOR,
            title=Msg.of(f"{key}.title"),
            explanation=Msg.of(key),
            before=before,
            after=integrand,
        ),
    )


__all__ = ["CHECK_BUDGET", "CHECK_MAX_SIZE", "antiderivative_check"]
