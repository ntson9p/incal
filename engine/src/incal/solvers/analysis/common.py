"""Shared pieces of the function-analysis solvers (ADR-0018)."""

from __future__ import annotations

from collections.abc import Mapping

from incal.core.steps import Level, Msg, Param, Step, StepKind
from incal.ir.nodes import Expr


def fact(
    rule_id: str,
    message: str,
    before: Expr,
    after: Expr,
    params: Mapping[str, Param] | None = None,
    *,
    children: tuple[Step, ...] = (),
    level: Level = Level.MAJOR,
) -> Step:
    """A step of an analysis: a fact read off the definition, a claim, or
    a rewrite of the whole statement or value (checked by
    :func:`incal.verify.analysis.verify_analysis`)."""
    return Step(
        rule_id=rule_id,
        kind=StepKind.REWRITE,
        level=level,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=before,
        after=after,
        focus_before=((),),
        focus_after=((),),
        children=children,
        cost=1.0,
    )


class AnalysisError(Exception):
    """A function the solver cannot analyse for its task: ``key`` is the
    message of the refusal."""

    def __init__(self, key: str, message: str) -> None:
        super().__init__(message)
        self.key = key
