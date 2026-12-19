"""Integrals (docs/06 §2, docs/10 Phase 2)."""

from incal.solvers.integral.realify import realify
from incal.solvers.integral.solver import integrate, integrate_partial

__all__ = ["integrate", "integrate_partial", "realify"]
