"""Limits (docs/06 §3): the first rules of the Phase 3 solver, used for
improper integrals (limits of antiderivatives at ``±∞`` and at singular
endpoints)."""

from incal.solvers.limit.analysis import Approach, Fact, Order, analyze, approach_of
from incal.solvers.limit.solver import solve_limit

__all__ = ["Approach", "Fact", "Order", "analyze", "approach_of", "solve_limit"]
