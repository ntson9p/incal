r"""Solution documents for differential equations (ADR-0020).

P5.9 reads the equations, the values given for them and the conditions. Their
solution begins with P5.10; until then the answer says so."""

from __future__ import annotations

from typing import Final

from incal.pipeline_analysis import unsolved
from incal.present.messages import Bundle
from incal.present.schema import SolutionDoc
from incal.router.problem import Problem

KINDS: Final = ("ode",)


def solve_ode_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The solutions of a differential equation, or the reason why there are none."""
    ode = problem.ode
    assert ode is not None
    key = "ode-not-yet" if len(ode.names) == 1 else "ode-system-not-yet"
    return unsolved(source, problem, bundle, key)


__all__ = ["KINDS", "solve_ode_problem"]
