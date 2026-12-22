"""Function analysis (ADR-0018): one solver per property."""

from incal.solvers.analysis.common import AnalysisError
from incal.solvers.analysis.domain import solve_domain
from incal.solvers.analysis.parity import solve_parity
from incal.solvers.analysis.period import solve_period

__all__ = ["AnalysisError", "solve_domain", "solve_parity", "solve_period"]
