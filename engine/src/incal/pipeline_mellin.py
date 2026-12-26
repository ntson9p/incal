r"""Solution documents for Mellin transforms and their inverses (ADR-0022 §7)."""

from __future__ import annotations

from typing import Final

import mpmath

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import Add, And, Eq, Expr, Ge, Gt, Int, Le, Lt, Sym, Transform
from incal.ir.subst import free_letters
from incal.ir.transforms import is_inverse
from incal.pipeline_analysis import unsolved
from incal.pipeline_recurrence import Note
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import AssumptionDoc, SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.laplace.common import LaplaceError
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.mellin.common import Found, MellinError, Strip, Work, conditions
from incal.solvers.mellin.forward import transform
from incal.solvers.mellin.inverse import invert
from incal.solvers.mellin.strips import limits_at, measured, same_strip
from incal.verify.mellin import Checker

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
DEFINITION: Final = "assume-mellin"


def solve_mellin(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The transform with its steps and its strip, or the function."""
    goal = problem.goal
    assert isinstance(goal, Transform)
    assert isinstance(goal.target, Sym)
    x = goal.target if is_inverse(goal.kind) else goal.var
    s = goal.var if is_inverse(goal.kind) else goal.target
    w = Work(x, s, Context(variable=goal.var, locale=bundle.locale), tuple(problem.given))
    w.note_letters(goal)
    try:
        solve = _inverse if is_inverse(goal.kind) else _forward
        doc = solve(source, problem, bundle, goal, w)
    except LaplaceError as gone:
        said = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        key = {"laplace-no-letter": "mellin-no-letter"}.get(gone.key, gone.key)
        doc = unsolved(source, problem, bundle, key, said)
    message = bundle.format(DEFINITION, {})
    doc["assumptions"] = [
        AssumptionDoc(id=DEFINITION, message_key=DEFINITION, message=message, chosen=problem.task)
    ]
    return doc


def _forward(
    source: str, problem: Problem, bundle: Bundle, goal: Transform, w: Work
) -> SolutionDoc:
    given = tuple(problem.given)
    try:
        image = transform(w, goal.expr)
    except MellinError as gone:
        checker = Checker(goal.kind, w.x, w.s, given)
        if gone.key == "mellin-unknown" and checker.none(goal):
            raise MellinError("mellin-none-strip") from gone
        raise
    notes: list[Note] = []
    strip = image.strip
    if strip is not None:
        whole = measured(w, goal.expr, [*strip.low, *strip.high], [])
        if not same_strip(w, strip, whole):
            strip = whole
            notes.append(("mellin-note-wider", {}))
        for place in limits_at(w, image.value, strip):
            notes.append(("mellin-note-limit", {"v": _math(w.s), "s": _math(num(place))}))
    if w.principal is not None:
        notes.insert(0, ("mellin-note-principal", {"a": _math(w.principal)}))
    where = () if strip is None else conditions(w, strip)
    checker = Checker(
        goal.kind,
        w.x,
        w.s,
        (*given, *w.needs),
        dict(w.names),
        principal=w.principal is not None,
    )
    own = checker.answer(goal, image.value, where)
    return _document(source, problem, bundle, (image.found, own, checker), (where, w, notes))


def _inverse(
    source: str, problem: Problem, bundle: Bundle, goal: Transform, w: Work
) -> SolutionDoc:
    given = tuple(problem.given)
    strip = _strip(problem.exists, w.s)
    found, own_strip = invert(w, goal.expr, strip)

    def checker_on(strip: Strip) -> Checker:
        return Checker(
            goal.kind,
            w.x,
            w.s,
            (*given, *w.needs),
            {big: small for big, small in w.names.items()},
            (strip.low[0] if strip.low else None, strip.high[0] if strip.high else None),
            principal=w.principal is not None,
        )

    checker = checker_on(own_strip)
    own = checker.answer(goal, found.value, ())
    notes: list[Note] = []
    if strip is None and isinstance(found.value, Add) and w.principal is None:
        whole = _wider(w, found.value, own_strip)
        if whole is not None:
            more = checker_on(whole).answer(goal, found.value, ())
            if more.status in _SHOWN:
                own_strip, own = whole, more
                notes.append(("mellin-note-wider", {}))
    where = conditions(w, own_strip)
    if w.principal is not None:
        notes.append(("mellin-note-principal", {"a": _math(w.principal)}))
    if strip is None and len(where) == 1:
        notes.insert(0, ("mellin-note-strip", {"strip": _math(where[0])}))
    return _document(source, problem, bundle, (found, own, checker), (where, w, notes))


def _wider(w: Work, f: Expr, own: Strip) -> Strip | None:
    """The strip of a sum whose parts cancel: ``e^{-x} - e^{-2x}`` has ``s > -1``"""
    if has_unknown(f):
        return None
    try:
        whole = measured(w, f, [*own.low, *own.high], [])
    except MellinError:
        return None
    return None if same_strip(w, own, whole) else whole


def _strip(said: tuple[Expr, ...], s: Sym) -> Strip | None:
    """``0 < s < 1`` as its ends; ``None`` when no strip is given"""
    if not said:
        return None
    low: list[Expr] = []
    high: list[Expr] = []
    for item in said:
        for x in item.items if isinstance(item, And) else (item,):
            if not isinstance(x, (Lt, Le, Gt, Ge)):
                raise MellinError("mellin-strip-form")
            small, large = (x.rhs, x.lhs) if isinstance(x, (Gt, Ge)) else (x.lhs, x.rhs)
            if large == s and s not in free_letters(small):
                low.append(small)
            elif small == s and s not in free_letters(large):
                high.append(large)
            else:
                raise MellinError("mellin-strip-form")
    if len(low) > 1 or len(high) > 1:
        raise MellinError("mellin-strip-form")
    return Strip(tuple(low), tuple(high))


def _document(
    source: str,
    problem: Problem,
    bundle: Bundle,
    solved: tuple[Found, Verification, Checker],
    more: tuple[tuple[Expr, ...], Work, list[Note]],
) -> SolutionDoc:
    from incal.pipeline_series import _document as document  # noqa: PLC0415 - imports this
    from incal.pipeline_transforms import minimal  # noqa: PLC0415 - imports this module

    found, own, checker = solved
    where, w, notes = more
    with mpmath.workdps(15):
        d = checker.derivation(Derivation(found.start, found.value, found.steps, 0.0))
    every = (s.verification for top in d.steps for s in top.walk())
    if not all(v is not None and v.status in _SHOWN for v in (own, *every)):
        goal = problem.goal
        assert isinstance(goal, Transform)
        raise MellinError("mellin-unknown-inverse" if is_inverse(goal.kind) else "mellin-unknown")
    if problem.answer_lhs is not None:
        d = Derivation(d.start, Eq(problem.answer_lhs, d.result), d.steps, d.cost)
    doc = document(source, problem, bundle, d, own, None)
    doc["conditions"] = [
        math_doc(c) for c in (*where, *problem.given, *minimal(w.needs)) if c != Int(1)
    ]
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["solve_mellin"]
