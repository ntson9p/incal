r"""Solution documents for Laplace transforms and inverse Laplace transforms (ADR-0021)."""

from __future__ import annotations

from typing import Final

from incal.pipeline_analysis import unsolved
from incal.present.messages import Bundle
from incal.present.schema import SolutionDoc
from incal.router.problem import Problem

KINDS: Final = ("transform",)


def solve_transform_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The transform with its steps and where it exists."""
    return unsolved(source, problem, bundle, "transform-later")


__all__ = ["KINDS", "solve_transform_problem"]
