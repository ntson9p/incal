"""Choosing among alternative derivations (docs/05 §4).

Phase 0 implements the simple version: enumerate the strategy's derivations
up to a budget and keep the cheapest. Ties are broken by the sequence of
rule ids, so the choice never depends on hashing or timing.
"""

from __future__ import annotations

from dataclasses import dataclass

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.core.strategy import Strategy
from incal.ir.nodes import Expr

STEP_PENALTY = 0.25
"""α in the cost formula: every step costs a little, so shorter wins."""


@dataclass(frozen=True)
class Budget:
    """Limits for one search."""

    max_candidates: int = 64


def score(d: Derivation) -> tuple[float, int, tuple[str, ...]]:
    """Sort key: cost, then number of steps, then rule ids (deterministic)."""
    n = sum(len(s.walk()) for s in d.steps)
    return (d.cost + STEP_PENALTY * n, n, d.rule_ids())


def best(
    strategy: Strategy, expr: Expr, ctx: Context, budget: Budget | None = None
) -> Derivation | None:
    """The best derivation the strategy offers within the budget."""
    limit = (budget or Budget()).max_candidates
    chosen: Derivation | None = None
    for i, d in enumerate(strategy.run(expr, ctx)):
        if i >= limit:
            break
        if chosen is None or score(d) < score(chosen):
            chosen = d
    return chosen
