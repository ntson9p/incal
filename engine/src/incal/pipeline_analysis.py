"""The pipeline for function analysis, optimization, applications of
integrals and identity proofs (ADR-0018): a problem the router gives with a
:class:`~incal.router.problem.Function` or a
:class:`~incal.router.problem.Region`, to a Solution document.

Each package of P4.9 adds its tasks here; a task without its solver yet is
answered ``unsolved`` with ``analysis-not-yet``.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Final

from incal import engine_version
from incal.core.steps import VStatus
from incal.present.schema import SCHEMA_ID, SolutionDoc

if TYPE_CHECKING:
    from incal.present.messages import Bundle
    from incal.router import Problem

KINDS: Final = ("analysis", "optimization", "application", "identity")
"""The problem kinds of ADR-0018."""


def solve_analysis_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The Solution document of an ADR-0018 problem."""
    from incal.pipeline import _localized, _problem_doc, _vdoc  # noqa: PLC0415 - imports this module

    key = "analysis-not-yet"
    return SolutionDoc(
        schema=SCHEMA_ID,
        status="unsolved",
        engine_version=engine_version(),
        problem=_problem_doc(source, problem),
        assumptions=[],
        answer=None,
        conditions=[],
        verification=_vdoc(VStatus.UNKNOWN, "not solved"),
        steps=[],
        error=_localized(bundle, key, key),
        error_key=key,
    )
