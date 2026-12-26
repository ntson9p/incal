r"""Solution documents for recurrences that are solved with the Z transform (ADR-0022 §6).

For the task ``z_transform``, and for every recurrence that only this method can solve: with
a unit step, a unit impulse or an input ``x[n]``. An answer is shown when every step holds and
the sequence solves the recurrence (:mod:`incal.verify.z_recurrences`)."""

from __future__ import annotations

from dataclasses import replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Eq, Expr, Ge, Int, Sym
from incal.ir.sequences import elements
from incal.ir.transforms import default_target
from incal.pipeline_analysis import unsolved
from incal.pipeline_recurrence import Note, constant_notes
from incal.pipeline_z_transforms import definition
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.router.recurrences import by_transform
from incal.solvers.laplace.common import LaplaceError
from incal.solvers.recurrences.common import Names, problem_of
from incal.solvers.z.common import Work, ZError
from incal.solvers.z.equations import Solved, by_z_transform
from incal.verify.given import is_settled
from incal.verify.recurrences import Recurrence, worst
from incal.verify.z_recurrences import Answer, RecurrenceChecker, fixes_one, solves

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def is_for_z_transform(problem: Problem) -> bool:
    """The task ``z_transform``, or a recurrence that only this method can solve"""
    rec = problem.recurrence
    if rec is None or problem.kind != "recurrence":
        return False
    return problem.task == "z_transform" or by_transform(rec)


def solve_with_z_transform(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The sequence with its steps, or the reason why there are none."""
    try:
        return _solved(source, problem, bundle)
    except LaplaceError as gone:
        said = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        key = {"laplace-no-letter": "z-no-letter", "z-unknown-inverse": "z-rec-no-formula"}
        return unsolved(source, problem, bundle, key.get(gone.key, gone.key), said)


def _solved(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module
    from incal.pipeline_transforms import minimal  # noqa: PLC0415 - imports this module

    rec = problem.recurrence
    assert rec is not None
    names = Names.of(rec)
    z = Sym(default_target("z_transform", names.used))
    w = Work(rec.n, z, Context(variable=rec.n, locale=bundle.locale), tuple(problem.given))
    w.note_letters(*rec.equations, *(i.value for i in rec.initial))
    w.written = elements(rec.equations[0])[0].hints()
    names.used |= {z.name, *w.used}
    found = by_z_transform(w, rec, names.constants)
    where = (*problem.given, *w.needs)
    d, status = _checked(w, rec, found, where)
    doc = _document(source, problem, bundle, d, status, None)
    doc["assumptions"] = [definition(problem, bundle)]
    begin = max(0, rec.start)
    said = [*problem.given, *(c for c in minimal(w.needs) if not is_settled(c, problem.given))]
    doc["conditions"] = [math_doc(c) for c in (Ge(rec.n, Int(begin)), *said)]
    notes = _notes(w, rec, found)
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _checked(
    w: Work, rec: Recurrence, found: Solved, where: tuple[Expr, ...]
) -> tuple[Derivation, Verification]:
    """Every step, and the answer in the recurrence"""
    (name,) = rec.names
    y = w.transform_of(name)
    checker = RecurrenceChecker(
        "z_transform",
        rec.n,
        w.z,
        where,
        dict(w.names),
        causal=w.causal,
        rec=found.rec,
        image=(y.fn, found.image),
        first={rec.element(name, Int(k)): v for k, v in found.first.items()},
        fixed=found.fixed,
        ahead=found.ahead,
        at_rest=found.at_rest,
    )
    answer = Eq(rec.element(name, rec.n), found.formula)
    d = checker.derivation(Derivation(problem_of(rec), answer, found.steps, 0.0))
    before = {k: v for k, v in found.first.items() if k < 0}
    answer_ = Answer(
        found.formula, before, found.at_rest, found.constants, found.general is not None
    )
    own = solves(rec, answer_, where)
    if found.general is not None:
        own = worst([own, _general(rec, found, where)])
    every = (s.verification for top in d.steps for s in top.walk())
    if not all(v is not None and v.status in _SHOWN for v in (own, *every)):
        raise ZError("z-rec-no-formula")
    return d, own


def _general(rec: Recurrence, found: Solved, where: tuple[Expr, ...]) -> Verification:
    """The formula with constants is every solution, and the other values fix them."""
    assert found.general is not None
    used = tuple(i for i in rec.initial if i.place in found.first)
    constants = tuple(found.fixed)
    before = {k: v for k, v in found.first.items() if k < 0}
    every = solves(
        replace(rec, initial=used), Answer(found.general, before, constants=constants), where
    )
    places = tuple(i.place for i in rec.initial if i not in used)
    if not fixes_one(found.general, constants, rec.n, places, where):
        return Verification(VStatus.UNKNOWN, "the values do not fix the constants")
    return every


def _notes(w: Work, rec: Recurrence, found: Solved) -> list[Note]:
    """What was taken for ``n < 0``"""
    (name,) = rec.names
    y = rec.element(name, rec.n)
    out: list[Note] = []
    late = w.causal and bool(rec.inputs)
    if found.at_rest and rec.inputs:
        x = rec.element(rec.inputs[0], rec.n)
        out.append(("z-rec-note-rest-input", {"y": _math(y), "x": _math(x), "n": _math(rec.n)}))
    elif found.at_rest:
        out.append(("z-rec-note-rest", {"y": _math(y), "n": _math(rec.n)}))
    elif late:
        x = rec.element(rec.inputs[0], rec.n)
        out.append(("z-rec-note-input", {"x": _math(x), "n": _math(rec.n)}))
    return [*out, *constant_notes(found.constants)]


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["is_for_z_transform", "solve_with_z_transform"]
