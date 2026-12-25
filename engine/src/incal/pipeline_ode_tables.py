r"""Solution documents of Euler's method, the improved Euler method and the Runge–Kutta method
(ADR-0020 §2, P5.13).

The solver does the steps (:mod:`incal.solvers.iteration.odes`), and the verifier does the whole
method again (:mod:`incal.verify.ode_tables`). A note compares the value with the one of the
solution itself, which is followed with many more digits."""

from __future__ import annotations

from fractions import Fraction
from typing import Final

import mpmath

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import Apply, Approx, Eq, Expr
from incal.pipeline_analysis import unsolved
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.iteration.odes import as_decimal, solve_by_steps
from incal.solvers.iteration.values import PLACES, MethodError, decimal
from incal.solvers.odes.common import Names, Question
from incal.verify.intervals import UnsupportedError, rounded
from incal.verify.iteration import places_of
from incal.verify.ode_numbers import EndsError
from incal.verify.ode_tables import Way, value_of_solution, verify_table

KINDS: Final = ("ode_table",)
SMALL: Final = 7
"""An error below ``10^{-7}`` can come from rounding."""
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)

Note = tuple[str, dict[str, MathValue | str | int]]


def solve_ode_table_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The table of the method and the approximate value, or the reason why there is none."""
    ode, steps = problem.ode, problem.ode_steps
    assert ode is not None and steps is not None
    q = Question(ode, Names.of(ode), Context(variable=ode.x, locale=bundle.locale))
    try:
        d = solve_by_steps(q, problem.task, steps)
    except MethodError as err:
        return unsolved(source, problem, bundle, err.key)
    way = Way(steps.start, steps.value, steps.step, steps.count, steps.end)
    d, status = verify_table(d, ode, problem.task, way)
    if status.status not in _SHOWN:
        return unsolved(source, problem, bundle, "ode-table-unverified")
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    doc = _document(source, problem, bundle, d, status, None)
    answer = doc["answer"]
    assert answer is not None and isinstance(d.result, Approx)
    key, params = _note(problem, d.result)
    answer["note"], answer["note_key"] = bundle.format(key, params), key
    return doc


def _note(problem: Problem, answer: Approx) -> Note:
    """How far the value is from the solution itself"""
    ode, steps = problem.ode, problem.ode_steps
    assert ode is not None and steps is not None
    try:
        v = value_of_solution(ode, steps.end)
    except (UnsupportedError, EndsError):
        return "answer-ode-table-unknown", {"end": _math(Eq(ode.x, as_decimal(steps.end)))}
    found = places_of(answer.rhs)
    assert found is not None
    true = Fraction(int(mpmath.nint(v * mpmath.mpf(10) ** 16)), 10**16)
    shown = Approx(Apply(ode.names[0], answer.lhs.children()), _decimal(true))
    gap = abs(true - found[0])
    if gap < Fraction(1, 10**SMALL):
        limit = decimal(Fraction(1, 10**SMALL), SMALL)
        return "answer-ode-table-close", {"value": _math(shown), "error": _math(limit)}
    return "answer-ode-table-error", {"value": _math(shown), "error": _math(_size(gap))}


def _decimal(q: Fraction) -> Expr:
    return decimal(rounded(q, PLACES), PLACES)


def _size(gap: Fraction) -> Expr:
    """``gap`` with two digits: 0.076, 0.0000013"""
    places = 1
    while gap * 10**places < 10 and places < PLACES + 1:
        places += 1
    return decimal(rounded(gap, places), places) if gap < 10 else decimal(rounded(gap, 0), 0)


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["KINDS", "solve_ode_table_problem"]
