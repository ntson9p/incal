r"""Solution documents for transforms: the Laplace transform and its inverse (ADR-0021), and
the way to the other ones (ADR-0022)."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Lt,
    Mul,
    Ne,
    Neg,
    Sym,
    Transform,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.ir.transforms import family
from incal.pipeline_analysis import unsolved
from incal.pipeline_fourier_transforms import solve_fourier_transform
from incal.pipeline_mellin import solve_mellin
from incal.pipeline_recurrence import Note
from incal.pipeline_z_transforms import solve_z_transform
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.laplace.answers import answer_of
from incal.solvers.laplace.common import (
    Found,
    LaplaceError,
    Work,
    minus,
    product,
    tidy,
    total,
    with_time,
    worked_out,
)
from incal.solvers.laplace.equations import with_given_values
from incal.solvers.laplace.forward import has_unknown, transform, transform_with_period
from incal.solvers.laplace.pieces import in_pieces
from incal.solvers.laplace.places import zeros_below
from incal.verify.check import derivation_conditions
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.odes import Given
from incal.verify.positive import sign_where
from incal.verify.transform_none import Pole, TooFast, has_no_function, why_none
from incal.verify.transform_terms import image, is_zero, largest
from incal.verify.transforms import Answer, Checker, Question, check_answer, growth, worst

KINDS: Final = ("transform",)
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def solve_transform_problem(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The transform with its steps and where it exists."""
    goal = problem.goal
    assert isinstance(goal, Transform)
    if family(goal.kind) == "fourier":
        return solve_fourier_transform(source, problem, bundle)
    if family(goal.kind) == "z_transform":
        return solve_z_transform(source, problem, bundle)
    if family(goal.kind) == "mellin":
        return solve_mellin(source, problem, bundle)
    try:
        return _solved(source, problem, bundle, goal)
    except LaplaceError as gone:
        why = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        return unsolved(source, problem, bundle, gone.key, why)


def _solved(source: str, problem: Problem, bundle: Bundle, goal: Transform) -> SolutionDoc:
    given = tuple(problem.given)
    q = Question(goal, given, problem.period)
    t, s = q.letters
    if goal.kind != "laplace":
        goal = replace(goal, expr=with_time(goal.expr, t))
        q = replace(q, goal=goal)
    work = Work(t, s, Context(variable=goal.var, locale=bundle.locale), given)
    work.note_letters(goal)
    if goal.kind == "laplace":
        found = _forward(work, problem, goal)
        answer, where = _region(work, q, found)
    else:
        found, answer = _inverse(work, goal)
        where = ()
    checker = Checker(
        t,
        s,
        (*given, *work.needs),
        work.names,
        {},
        work.known,
        problem.period,
        problem.periodic,
        None if problem.period is None else goal.expr,
    )
    d = checker.derivation(Derivation(found.start, found.value, found.steps, 0.0))
    if problem.values:
        found = with_given_values(work, found, problem.values)
        checker = with_first_values(checker, problem.values)
        put_in = checker.steps(found.steps[len(d.steps) :])
        d = replace(d, result=found.value, steps=(*d.steps, *put_in))
        answer = replace(answer, value=found.value)
    own = _own_check(q, answer, checker)
    status = _status(d, own)
    if status is None:
        raise _reason(goal, LaplaceError(_no_answer(goal)))
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    if problem.answer_lhs is not None:
        d = replace(d, result=Eq(problem.answer_lhs, d.result))
    doc = _document(source, problem, bundle, d, status, None)
    doc["conditions"] = [math_doc(c) for c in (*where, *minimal(work.needs))]
    notes = _notes(goal, found, where) if goal.kind == "laplace" else _pieces(work, q, found)
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _no_answer(goal: Transform) -> str:
    return "laplace-unknown" if goal.kind == "laplace" else "laplace-unknown-inverse"


def _forward(work: Work, problem: Problem, goal: Transform) -> Found:
    try:
        if problem.period is None or problem.periodic is None:
            return transform(work, goal.expr)
        return transform_with_period(work, problem.periodic, goal.expr, problem.period)
    except LaplaceError as gone:
        raise _reason(goal, gone) from None


def _inverse(work: Work, goal: Transform) -> tuple[Found, Answer]:
    try:
        found = answer_of(work, goal.expr)
    except LaplaceError as gone:
        raise _reason(goal, gone) from None
    return found, Answer(found.value, (), tuple(work.needs))


def _pieces(work: Work, q: Question, found: Found) -> list[Note]:
    """The same function in pieces, for an answer with step functions."""
    pieces = in_pieces(work, found.value)
    if pieces is None:
        return []
    if check_answer(q, Answer(pieces, (), tuple(work.needs))).status not in _SHOWN:
        return []
    return [("laplace-in-pieces", {"f": _math(pieces)})]


def _reason(goal: Transform, gone: LaplaceError) -> LaplaceError:
    """Why there is no transform, or no function, when this can be proved."""
    if goal.kind != "laplace":
        if gone.key == "laplace-unknown-inverse" and has_no_function(goal.expr, goal.var):
            return LaplaceError("laplace-none-limit", {"f": goal.expr})
        return gone
    why = why_none(goal.expr, goal.var) if gone.key == "laplace-unknown" else None
    if isinstance(why, Pole):
        return LaplaceError("laplace-none-pole", {"f": goal.expr, "t": goal.var, "a": why.at})
    if isinstance(why, TooFast):
        return LaplaceError("laplace-none-growth", {"f": why.term})
    return gone


def _own_check(q: Question, answer: Answer, checker: Checker) -> Verification:
    """The certificate of the answer; a function without a formula is checked with
    test functions."""
    if has_unknown(q.goal):
        return checker.holds(q.goal, answer.value)
    return checker.answer(q, answer)


def with_first_values(checker: Checker, given: Sequence[Given]) -> Checker:
    """The checker with test functions that have these values at 0. A value that is not
    given but belongs to a lower derivative is some number."""
    first: dict[str, list[Expr]] = {}
    for g in sorted(given, key=lambda g: (g.name, g.order)):
        values = first.setdefault(g.name, [])
        while len(values) < g.order:
            values.append(num(Fraction(11 + 6 * len(values), 7)))
        values.append(g.value)
    return replace(checker, given={n: tuple(v) for n, v in first.items()}, _values={}, _status=[])


def _status(d: Derivation, own: Verification) -> Verification | None:
    found = [s.verification for s in d.steps if s.verification is not None]
    whole = worst([own, *found])
    return own if whole.status in _SHOWN else None


def _region(w: Work, q: Question, found: Found) -> tuple[Answer, tuple[Expr, ...]]:
    """Where the transform exists: ``s > 2``."""
    f = q.goal.expr
    if has_unknown(f):
        return Answer(found.value, (), tuple(w.needs)), ()
    try:
        above = image(f, w.t, w.s, w.conditions, period=q.period).above
    except (UnsupportedError, UndecidedError):
        try:
            above = largest([tidy(a) for a in growth(f, w.t)])
        except (UnsupportedError, UndecidedError):
            raise LaplaceError("laplace-unknown") from None
    above = tuple(worked_out(a) for a in above)
    answer = Answer(found.value, above, tuple(w.needs))
    known = (*w.conditions, *w.needs)
    where: tuple[Expr, ...] = tuple(Gt(w.s, a) for a in _shown_bounds(above, known))
    if not above:
        where = tuple(Ne(w.s, z) for z in _holes(found.value, w.s))
    return answer, where


def minimal(needs: list[Expr]) -> list[Expr]:
    """The conditions that do not follow from the others: ``a > 0`` alone, without
    ``2a \\ge 0``."""
    found = list(dict.fromkeys(needs))
    for c in [*found]:
        others = tuple(x for x in found if x != c)
        if isinstance(c, (Gt, Ge)) and sign_where(total(c.lhs, minus(c.rhs)), others) > 0:
            found.remove(c)
        if isinstance(c, Ne) and c.rhs == Int(0) and sign_where(c.lhs, others) != 0:
            found.remove(c)
    return found


def _shown_bounds(above: tuple[Expr, ...], conditions: tuple[Expr, ...]) -> tuple[Expr, ...]:
    """The numbers that can be the largest where the conditions hold: ``a`` for ``a`` and
    ``-a`` with ``a > 0``, and ``|a|`` without a condition."""
    letters = {x for b in above for x in free_letters(b)}
    if len(letters) == 1:
        (a,) = letters
        cases = [(*conditions, Gt(a, Int(0))), (*conditions, Lt(a, Int(0)))]
        if sign_where(a, conditions) != 0:
            cases = [conditions]
    else:
        cases = [conditions]
    largest_ones = {b for case in cases for b in _largest_where(above, case)}
    kept = [b for b in above if b in largest_ones]
    if len(kept) == 2 and is_zero(total(*kept)):
        plain = [b for b in kept if not isinstance(b, Neg)]
        return (_size(plain[0]),) if plain else tuple(kept)
    return tuple(kept)


def _largest_where(above: tuple[Expr, ...], conditions: tuple[Expr, ...]) -> list[Expr]:
    kept = [*above]
    for b in above:
        if any(sign_where(total(c, minus(b)), conditions) > 0 for c in kept if c != b):
            kept.remove(b)
    return kept


def _size(e: Expr) -> Expr:
    """``2|a|`` for ``2a``"""
    if isinstance(e, Mul) and rational_value(e.factors[0]) is not None:
        return product(e.factors[0], Apply("abs", (product(*e.factors[1:]),)))
    return Apply("abs", (e,))


def _holes(value: Expr, s: Sym) -> list[Expr]:
    """Numbers where the formula, but not the transform, has no value: ``s \\neq 0`` for
    ``\\frac{1 - e^{-s}}{s}``."""
    return [tidy(z) for z in zeros_below(value, s)]


def _notes(goal: Transform, found: Found, where: tuple[Expr, ...]) -> list[Note]:
    notes: list[Note] = []
    letters = [
        n.args[0]
        for _, n in found.value.walk()
        if isinstance(n, Apply) and n.fn == "Gamma" and free_letters(n)
    ]
    if letters:
        inner = letters[0]
        if isinstance(inner, Add) and inner.terms[-1] == Int(1) and len(inner.terms) == 2:
            notes.append(("laplace-factorial", {"n": _math(inner.terms[0])}))
    if any(isinstance(n, Const) and n.kind is ConstKind.EULER for _, n in found.value.walk()):
        notes.append(("laplace-euler", {}))
    if not where and not has_unknown(goal.expr):
        notes.append(("laplace-every-s", {"s": _math(goal.target)}))
    return notes


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["KINDS", "derivation_conditions", "solve_transform_problem"]
