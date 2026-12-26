r"""Solution documents for recurrences (ADR-0019 §5, P5.7).

* The first values come first: values that the recurrence itself contradicts
  (``F_2 = 5``), or a sequence that ends because an element has no value, are the
  answer.
* Then the solver finds the formula of every sequence
  (:mod:`incal.solvers.recurrences`). The formulas are checked for every ``n``,
  with the first values, and that the constants give every solution
  (:mod:`incal.verify.recurrences`); each step is checked too
  (:mod:`incal.verify.recurrence_steps`).
* A sequence that repeats is answered with ``a_{n+3} = a_n`` and its values.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import neg, num
from incal.ir.nodes import Add, Expr, Frac, Ge, Gt, Int, Mul, Ne, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.pipeline_analysis import unsolved
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.recurrences.common import (
    Names,
    RecurrenceError,
    Solution,
    problem_of,
    whole_answer,
)
from incal.solvers.recurrences.periodic import MAX_PERIOD, SHORT, solve_period
from incal.solvers.recurrences.solver import is_linear, solve_recurrence
from incal.verify.check import SymbolicCheck, worst_status
from incal.verify.constants import UnsupportedError
from incal.verify.denominators import denominators
from incal.verify.given import is_settled
from incal.verify.recurrence_steps import verify_recurrence
from incal.verify.recurrences import (
    MAX_SHOWN,
    NoValueError,
    Number,
    Recurrence,
    element_value,
    ends_at,
    orbit_of,
    places,
    same_number,
    same_value,
    verify_formulas,
)

KINDS: Final = ("recurrence",)
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
FIRST: Final = 6
"""How many elements are shown when there is no formula."""
LOOKED_AT: Final = 60
"""How many elements are worked out to see whether the sequence ends."""

Note = tuple[str, dict[str, MathValue | str | int]]


def solve_recurrence_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The formula of a sequence, or the reason why there is none."""
    rec = problem.recurrence
    assert rec is not None
    reason = first_values(rec)
    if reason is not None:
        return unsolved(source, problem, bundle, *reason)
    ctx = Context(variable=rec.n, locale=bundle.locale)
    repeats = None if is_linear(rec) else _repeating(rec, SHORT)
    try:
        found = (
            None
            if repeats is not None
            else solve_recurrence(without_extra(rec), Names.of(rec), ctx)
        )
    except RecurrenceError as gone:
        params = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        return unsolved(source, problem, bundle, gone.key, params)
    if found is not None:
        found = replace(found, conditions=(*problem.given, *found.conditions))
        wrong = wrong_values(rec, found)
        if wrong is not None:
            return unsolved(source, problem, bundle, *wrong)
    shown = None if found is None else confirmed(rec, found)
    notes = [] if found is None else _notes(rec, found)
    conditions: Sequence[Expr] = () if found is None else conditions_of(rec, found)
    conditions = (
        *problem.given,
        *(c for c in conditions if not _is_said(c, rec, problem.given)),
    )
    if shown is None:
        shown, conditions = repeats or _repeating(rec, MAX_PERIOD), ()
        notes = []
    if shown is None:
        return unsolved(source, problem, bundle, *_no_formula(rec))
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    d, status = shown
    doc = _document(source, problem, bundle, d, status, None)
    if rec.start != 0 and rec.base == 1:
        conditions = (Ge(rec.n, Int(rec.start)), *conditions)
    doc["conditions"] = [math_doc(c) for c in dict.fromkeys(conditions)]
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, params) for key, params in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def wrong_values(rec: Recurrence, found: Solution) -> Note | None:
    """The sequence ends (``a_n = \\frac{1}{n - 100}``), or a value that is given on
    top of the others is not the one that follows from them."""
    last = ends_at(rec, found.formulas)
    if last is not None:
        return "recurrence-stops", {"element": _math(rec.element(last[0], Int(last[1])))}
    kept = without_extra(rec).initial
    for i in rec.initial:
        if i not in kept:
            at = element_value(rec, found.formulas[i.name], i.place)
            if same_value(at, i.value, rec.n, found.conditions).status is VStatus.FAILED:
                element = _math(rec.element(i.name, Int(i.place)))
                return "recurrence-does-not-fit", {"element": element, "value": _math(i.value)}
    return None


def conditions_of(rec: Recurrence, found: Solution) -> tuple[Expr, ...]:
    """The conditions of the solution, and that denominators with letters
    are not 0: ``Cn + 1 \\neq 0``."""
    out = [
        c
        for e in found.conditions
        for c in (_not_zero(e.lhs) if isinstance(e, Ne) and e.rhs == Int(0) else [e])
    ]
    for f in found.formulas.values():
        for d in denominators(f, rec.n, rec.start):
            letters = {s for s in d.e.free_symbols() if s != d.n}
            if letters and d.n == rec.n and _can_be_zero(d.e):
                out.extend(_not_zero(d.e))
    return tuple(dict.fromkeys(out))


def _is_said(c: Expr, rec: Recurrence, given: tuple[Expr, ...]) -> bool:
    """The condition follows from the given ones: ``cn + 1 \\neq 0`` for ``c > 0``"""
    if c.free_of(rec.n):
        return bool(is_settled(c, given))
    later = is_settled(c, (*given, Gt(rec.n, Int(0))))
    at_0 = substitute(c, {rec.n: Int(0)})
    assert isinstance(at_0, (Ne, Ge, Gt))
    first = closed_form(at_0.lhs)
    return rec.start >= 0 and bool(later) and rational_value(first) not in {None, 0}


def _not_zero(e: Expr) -> list[Expr]:
    """``r \\neq 1`` for ``(r - 1)^2 \\neq 0``"""
    e = closed_form(e)
    if isinstance(e, Neg):
        return _not_zero(e.arg)
    if isinstance(e, Pow) and isinstance(e.exp, Int) and e.exp.value > 0:
        return _not_zero(e.base)
    if isinstance(e, Mul | Frac):
        parts = e.factors if isinstance(e, Mul) else (e.num, e.den)
        return [c for f in parts if f.free_symbols() for c in _not_zero(f)]
    if isinstance(e, Add) and len(e.terms) == 2:
        for t, other in (e.terms, e.terms[::-1]):
            if isinstance(t, Sym):
                return [Ne(t, closed_form(neg(other)))]
            if isinstance(t, Neg) and isinstance(t.arg, Sym):
                return [Ne(t.arg, other)]
            if isinstance(t, Mul) and isinstance(t.factors[0], Int) and len(t.factors) == 2:
                return [Ne(t.factors[1], closed_form(Frac(neg(other), t.factors[0])))]
    return [Ne(e, Int(0))]


def _can_be_zero(e: Expr) -> bool:
    return not (isinstance(e, Pow) and not e.base.free_symbols())


def confirmed(rec: Recurrence, found: Solution) -> tuple[Derivation, Verification] | None:
    """The solution with its checks, when every step and the answer pass."""
    symbolic = symbolic_check()
    answer = verify_formulas(rec, found.formulas, found.constants, found.conditions, symbolic)
    if answer.status not in _SHOWN:
        return None
    d = Derivation(problem_of(rec), whole_answer(rec, found.formulas), found.steps, 0.0)
    d = verify_recurrence(d, without_extra(rec), found.conditions, symbolic)
    return _together(d, answer)


def symbolic_check() -> SymbolicCheck:
    from incal import oracle  # noqa: PLC0415 - SymPy loads lazily

    return oracle.symbolic_equal


def _together(d: Derivation, answer: Verification) -> tuple[Derivation, Verification] | None:
    steps = worst_status(d.steps)
    if steps not in _SHOWN:
        return None
    worst = answer.status if steps is VStatus.PASSED else steps
    return d, Verification(worst, f"every step; {answer.method}")


def _repeating(rec: Recurrence, most: int) -> tuple[Derivation, Verification] | None:
    """``a_{n+3} = a_n`` with the first values."""
    found = solve_period(rec, most)
    if found is None:
        return None
    answer, step = found
    d = verify_recurrence(Derivation(problem_of(rec), answer, (step,), 0.0), rec, ())
    return _together(d, _own(d.steps[-1]))


def _own(step: Step) -> Verification:
    return step.verification or Verification(VStatus.UNKNOWN, "not checked")


# -- the first values ------------------------------------------------------------------------------
def without_extra(rec: Recurrence) -> Recurrence:
    """Only the first values that the others follow from, when all of these
    are given."""
    needed = set(places(rec))
    if rec.base > 1 or not needed <= {(i.name, i.place) for i in rec.initial}:
        return rec
    kept = tuple(i for i in rec.initial if (i.name, i.place) in needed)
    return replace(rec, initial=kept)


def first_values(rec: Recurrence) -> Note | None:
    """The reason why these first values have no sequence."""
    orbit = None if rec.base > 1 else orbit_of(rec)
    if orbit is None:
        return None
    last = max((i.place for i in rec.initial), default=rec.start)
    for place in range(rec.start, max(last, rec.start + LOOKED_AT) + 1):
        try:
            orbit.run(place)
        except NoValueError as gone:
            return "recurrence-stops", {"element": _math(rec.element(gone.name, Int(gone.place)))}
        except UnsupportedError:
            return None
        for i in rec.initial:
            known = orbit.values.get((i.name, i.place))
            if i.place == place and known is not None and not same_number(known, i.value):
                element = _math(rec.element(i.name, Int(i.place)))
                return "recurrence-contradiction", {"element": element, "value": _shown(known)}
        if any(_long(v) for v in orbit.values.values()) and place >= last:
            return None
    return None


def constant_notes(constants: Sequence[Sym]) -> list[Note]:
    """``C_1`` and ``C_2`` are any numbers."""
    if not constants:
        return []
    if len(constants) == 1:
        return [("recurrence-one-constant", {"constant": _math(constants[0])})]
    latex = ",\\ ".join(to_latex(c) for c in constants)
    text = ", ".join(to_text(c) for c in constants)
    return [("recurrence-constants", {"constants": MathValue(latex, text)})]


def _no_formula(rec: Recurrence) -> Note:
    """No formula: at least the first elements."""
    orbit = None if rec.base > 1 or len(rec.names) > 1 else orbit_of(rec)
    if orbit is None:
        return "recurrence-no-formula", {}
    latex, text = [], []
    for i in range(FIRST):
        try:
            orbit.run(rec.start + i)
        except UnsupportedError:
            break
        value = orbit.values[rec.names[0], rec.start + i]
        if _long(value):
            break
        element, shown = _math(rec.element(rec.names[0], Int(rec.start + i))), _shown(value)
        sign = "=" if isinstance(value, Fraction) else "\\approx"
        latex.append(f"{element.latex} {sign} {shown.latex}")
        text.append(f"{element.text} {'=' if sign == '=' else '≈'} {shown.text}")
    if len(latex) <= len(rec.initial):
        return "recurrence-no-formula", {}
    listed = MathValue(",\\ ".join(latex), ", ".join(text))
    return "recurrence-no-formula-elements", {"elements": listed}


def _long(v: Number) -> bool:
    return isinstance(v, Fraction) and max(abs(v.numerator), v.denominator) > MAX_SHOWN


def _shown(v: Number) -> MathValue:
    if isinstance(v, Fraction):
        return _math(num(v))
    said = f"{float(v):.6g}"
    return MathValue(said, said)


# -- notes -----------------------------------------------------------------------------------------
def _notes(rec: Recurrence, found: Solution) -> list[Note]:
    notes: list[Note] = []
    if rec.base > 1:
        listed = ", ".join(str(rec.start * rec.base**j) for j in range(4))
        shown = MathValue(f"{listed}, \\ldots", f"{listed}, …")
        base = _math(Int(rec.base))
        notes.append(("recurrence-powers-only", {"n": _math(rec.n), "base": base, "places": shown}))
    notes += constant_notes(found.constants)
    return notes


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = [
    "KINDS",
    "Note",
    "conditions_of",
    "confirmed",
    "constant_notes",
    "first_values",
    "solve_recurrence_problem",
    "symbolic_check",
    "without_extra",
    "wrong_values",
]
