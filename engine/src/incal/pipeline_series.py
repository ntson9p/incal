"""The pipeline for sums, products and series (ADR-0019): a problem of
the kinds in :data:`KINDS` to a Solution document.

The work packages P5.1 to P5.6 add the solvers; until then each kind is
answered ``unsolved`` with ``series-not-yet``.
"""

from __future__ import annotations

from typing import Final

from incal.pipeline_analysis import unsolved
from incal.present.messages import Bundle
from incal.present.schema import SolutionDoc
from incal.router.problem import Problem

KINDS: Final = ("sum", "convergence", "taylor", "expansion")
"""The problem kinds of ADR-0019."""


def solve_series_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The solution of a sum, a product, a convergence question or an
    expansion."""
    return unsolved(source, problem, bundle, "series-not-yet")
