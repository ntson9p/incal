r"""Solution documents for the task ``taylor`` (ADR-0019 §5, P5.5).

* First the verifier's own exact coefficients (:mod:`incal.verify.local`) tell
  whether the function has a Taylor series at the centre at all. If not, the
  answer is a reason: ``\ln x`` has no value at 0, ``|x|`` no derivative.
* Then the solver finds the series with its general term, or the polynomial of
  the degree asked for (:mod:`incal.solvers.taylor`), and every step and the
  answer are checked (:mod:`incal.verify.taylor`).
* A function without a simple general term gets the polynomial of degree
  :data:`~incal.solvers.taylor.solve.FALLBACK`, with a note that says so. The
  same is done when a series cannot be confirmed.
"""

from __future__ import annotations

from typing import Final

from incal.algebra.simplify import tidy
from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Apply, Eq, Expr, Int, Sym
from incal.pipeline_analysis import unsolved
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.solve import FALLBACK, Taylor, solve_polynomial, solve_taylor
from incal.verify.check import worst_status
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.local import NoSeriesError, TooShortError, coefficients
from incal.verify.real_values import undefined_part
from incal.verify.series_functions import at_number
from incal.verify.taylor import Question, degree_bound, verify_taylor

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def solve_taylor_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The Taylor series of a function, or its polynomial of a degree."""
    from incal.pipeline_series import (  # noqa: PLC0415 - imports this module
        _document,
        _integral_solver,
    )

    asked = problem.expansion
    assert asked is not None and problem.variable is not None
    x, fn = problem.variable, asked.function
    q = Question(fn.body, x, asked.centre, fn.name, asked.degree)
    place = {"at": _math(Eq(x, q.a))}
    try:
        coefficients(q.f, x, q.a, FALLBACK if q.degree is None else q.degree)
    except NoSeriesError as gone:
        return unsolved(source, problem, bundle, f"taylor-{gone.reason}", place)
    except (UndecidedError, UnsupportedError, TooShortError):
        return unsolved(source, problem, bundle, "taylor-unknown")
    ctx = Context(variable=x, locale=bundle.locale)
    s = Setting(q.f, x, q.a, ctx, fn.name, _integral_solver(ctx))
    found = solve_taylor(s, q.degree)
    shown = confirmed(found, q)
    fallback = shown is not None and shown[0].fallback
    if shown is None and q.degree is None:
        shown, fallback = confirmed(solve_polynomial(s, FALLBACK), q), True
    if shown is None:
        return unsolved(source, problem, bundle, "taylor-unknown")
    why = "taylor-only-polynomial"
    if found is not None and found.fallback:
        why = _why_no_series(q.f, x)
    solution, d, status = shown
    doc = _document(source, problem, bundle, d, status, None)
    notes: list[tuple[str, dict[str, MathValue]]] = []
    if fallback:
        notes.append((why, {"n": _math(Int(FALLBACK))}))
    if solution.kind == "polynomial" and undefined_part(at_number(q.f, {x: q.a})) is not None:
        notes.append(("taylor-hole", place))
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, params) for key, params in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _why_no_series(f: Expr, x: Sym) -> str:
    """The note for a polynomial in place of the whole series."""
    if tidy(f).free_of(x):
        return "taylor-only-polynomial"
    if degree_bound(f, x) is not None:
        return "taylor-too-long"
    if any(isinstance(n, Apply) and n.fn == "abs" for _, n in f.walk()):
        return "taylor-absolute"
    return "taylor-no-general-term"


def confirmed(found: Taylor | None, q: Question) -> tuple[Taylor, Derivation, Verification] | None:
    """The solution with its checks, when every step and the answer pass."""
    if found is None:
        return None
    d, answer = verify_taylor(found.d, q)
    steps = worst_status(d.steps)
    if steps not in _SHOWN or answer.status not in _SHOWN:
        return None
    worst = answer.status if steps is VStatus.PASSED else steps
    return found, d, Verification(worst, f"every step; {answer.method}")


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["confirmed", "solve_taylor_problem"]
