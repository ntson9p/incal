r"""Solution documents for Fourier series (ADR-0022)."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Eq, Expr, Integral, Meta, Tuple
from incal.pipeline_analysis import unsolved
from incal.pipeline_recurrence import Note
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.fourier_series.common import FourierError
from incal.solvers.fourier_series.solve import Solution, solve_series
from incal.verify.fourier_series import Checker

KINDS: Final = ("fourier_series",)
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def solve_fourier_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The Fourier series with its steps and where it is equal to the function."""
    from incal.pipeline_series import (  # noqa: PLC0415 - imports this module
        _document,
        _integral_solver,
    )

    q = problem.fourier
    assert q is not None
    solve = _integral_solver(Context(variable=q.x, locale=bundle.locale))
    try:
        found = solve_series(q, lambda i: solve(i) if isinstance(i, Integral) else None)
    except FourierError as gone:
        return unsolved(source, problem, bundle, gone.key)
    checker = Checker(replace(q, conditions=(*q.conditions, *found.needs)))
    d = checker.derivation(found.d)
    answer = Tuple((found.series, *found.said, *found.where), Meta(hints=("bare",)))
    own = checker.answer(answer)
    every = (s.verification for top in d.steps for s in top.walk())
    if not all(v is not None and _holds(v) for v in (own, *every)):
        return unsolved(source, problem, bundle, "fourier-series-unknown")
    doc = _document(source, problem, bundle, d, own, None)
    doc["conditions"] = [math_doc(c) for c in (*found.where, *q.conditions, *found.needs)]
    notes = _notes(found, checker)
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _notes(found: Solution, checker: Checker) -> list[Note]:
    """The first terms, and the values at the jumps: each is checked too."""
    out: list[Note] = []
    if found.first is not None and _holds(checker.true(found.first)):
        out.append(("fourier-series-note-first", {"terms": _math(found.first)}))
    places: dict[Expr, list[Expr]] = {}
    for place, value in found.jumps:
        if _holds(checker.middle(place, value)):
            places.setdefault(value, []).append(place)
    for value, at in places.items():
        shown = [Eq(checker.q.x, p) for p in at]
        where = shown[0] if len(shown) == 1 else Tuple(tuple(shown), Meta(hints=("bare",)))
        out.append(("fourier-series-note-jump", {"place": _math(where), "value": _math(value)}))
    return out


def _holds(v: Verification) -> bool:
    return v.status in _SHOWN


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["KINDS", "solve_fourier_problem"]
