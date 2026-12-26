r"""Solution documents for Fourier transforms and their inverses (ADR-0022 §5)."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Integral, Ne, Pow, Sym, Transform
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.ir.transforms import is_inverse
from incal.pipeline_analysis import unsolved
from incal.pipeline_recurrence import Note
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.problem import Problem
from incal.solvers.fourier.cells import Cell, cells_of, in_cases, in_line
from incal.solvers.fourier.common import (
    TWO,
    ZERO,
    E,
    Found,
    FourierError,
    I,
    Work,
    fold,
    has_i,
    less,
    minus,
    product,
    quotient,
    surd,
    tidy,
    total,
)
from incal.solvers.fourier.exact import area
from incal.solvers.fourier.forms import settled
from incal.solvers.fourier.forward import transform
from incal.solvers.fourier.table import line, quadratic
from incal.solvers.laplace.common import LaplaceError
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.laplace.fractions import square_root
from incal.solvers.odes.common import factors_of, neat, terms_of
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.fourier_transforms import Checker

_MEANINGS: Final = {"poles": "fourier-note-principal", "far": "fourier-note-general"}
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def solve_fourier_transform(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The transform with its steps, and what it means where the integral has no value."""
    from incal.pipeline_series import (  # noqa: PLC0415 - imports this module
        _document,
        _integral_solver,
    )
    from incal.pipeline_transforms import minimal  # noqa: PLC0415 - imports this module

    goal = problem.goal
    assert isinstance(goal, Transform)
    assert isinstance(goal.target, Sym)
    given = tuple(problem.given)
    ctx = Context(variable=goal.var, locale=bundle.locale)
    solve = _integral_solver(ctx)

    def integrate(i: Integral) -> Derivation | None:
        d = solve(i)
        return d if isinstance(d, Derivation) else None

    work = Work(goal.var, goal.target, ctx, given, kind=goal.kind, integrate=integrate)
    work.note_letters(goal)
    time, wave = (goal.target, goal.var) if is_inverse(goal.kind) else (goal.var, goal.target)
    checker = Checker(goal.kind, time, wave, given)
    try:
        found = transform(work, goal.expr)
    except LaplaceError as gone:
        key = "fourier-no-letter" if gone.key == "laplace-no-letter" else gone.key
        if key == "fourier-unknown" and _grows(checker, goal):
            return unsolved(source, problem, bundle, "fourier-none-growth", {"f": _math(goal.expr)})
        return unsolved(source, problem, bundle, key)
    checker = Checker(goal.kind, time, wave, (*given, *work.needs), dict(work.names))
    d = checker.derivation(Derivation(found.start, found.value, found.steps, 0.0))
    own = checker.holds(goal, found.value)
    every = (s.verification for top in d.steps for s in top.walk())
    if not all(v is not None and _holds(v) for v in (own, *every)):
        return unsolved(source, problem, bundle, "fourier-unknown")
    if problem.answer_lhs is not None:
        d = Derivation(d.start, Eq(problem.answer_lhs, d.result), d.steps, d.cost)
    doc = _document(source, problem, bundle, d, own, None)
    notes, where = _notes(work, goal, found, checker)
    doc["conditions"] = [math_doc(c) for c in (*where, *given, *minimal(work.needs))]
    if notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in notes)
        doc["answer"]["note_key"] = notes[0][0]
    return doc


def _grows(checker: Checker, goal: Transform) -> bool:
    """The function grows like ``e^{2t}``: not even a generalized function helps."""
    return checker.grows(goal)


def _notes(
    w: Work, goal: Transform, found: Found, checker: Checker
) -> tuple[list[Note], list[Expr]]:
    notes: list[Note] = []
    where: list[Expr] = []
    value = found.value
    known = not has_unknown(goal.expr)
    why = checker.meaning(goal) if w.spread and known else ""
    if why:
        notes.append((_MEANINGS[why], {"x": _math(goal.var)}))
    elif known:
        for z in _holes(w, value):
            there = _value_at(w, goal, z, checker)
            place = _math(Eq(w.s, z))
            if there is None:
                where.append(Ne(w.s, z))
            else:
                notes.append(("fourier-note-hole", {"place": place, "value": _math(there)}))
    pieces = _in_pieces(w, value, checker)
    if pieces is not None:
        notes.append(("fourier-in-pieces", {"f": _math(pieces)}))
    return notes, where


def _holes(w: Work, value: Expr) -> list[Expr]:
    """The real places at which the formula divides by 0, from left to right"""
    there = replace(w, t=w.s, s=w.t)
    out: list[Expr] = []
    for below in _denominators(value):
        for u in factors_of(below):
            base = u.base if isinstance(u, Pow) else u
            out += [z for z in _zeros_of(there, base) if z not in out]
    try:
        return in_line(there, out)
    except (UnsupportedError, UndecidedError):
        return out


def _denominators(e: Expr) -> Iterator[Expr]:
    for _, n in e.walk():
        if isinstance(n, Frac):
            yield n.den
        elif isinstance(n, Pow) and (rational_value(n.exp) or 0) < 0:
            yield n.base


def _zeros_of(w: Work, u: Expr) -> list[Expr]:
    if u.free_of(w.t):
        return []
    found = line(w, u)
    if found is not None and found[0] != ZERO:
        z = neat(quotient(minus(found[1]), found[0]))
        return [] if has_i(z) else [z]
    three = quadratic(w, u)
    if three is None or any(has_i(c) for c in three):
        return []
    a, b, c = three
    under = neat(total(product(b, b), minus(product(Int(4), a, c))))
    middle = neat(quotient(minus(b), product(TWO, a)))
    if under == ZERO:
        return [middle]
    if not w.is_positive(under):
        return []
    square = neat(quotient(under, product(Int(4), a, a)))
    r = square_root(square) or surd(square)
    return [neat(less(middle, r)), neat(total(middle, r))]


def _value_at(w: Work, goal: Transform, z: Expr, checker: Checker) -> Expr | None:
    """``F(z)``: the area under the function times ``\\cos`` and ``\\sin``"""
    spiky = [x for x in terms_of(goal.expr) if _has_impulse(x)]
    f = total(*(x for x in terms_of(goal.expr) if x not in spiky))
    angle = tidy(product(neat(substitute(w.speed, {w.s: z})), w.t))
    try:
        if z == ZERO:
            found = [_area(w, f)]
        else:
            real, other = (_area(w, tidy(product(f, Apply(fn, (angle,))))) for fn in ("cos", "sin"))
            if real is None or other is None:
                return None
            turned = fold(tidy(product(I, other)))
            found = [settled(neat(e), w.s) for e in (less(real, turned), total(real, turned))]
        if spiky:
            more = neat(substitute(transform(w, total(*spiky)).value, {w.s: z}))
            found = [None if e is None else neat(total(e, more)) for e in found]
    except FourierError:
        return None
    for there in found:
        if there is not None and _holds(checker.holds(_at(goal, z), there)):
            return there
    return None


def _has_impulse(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "impulse" for _, n in e.walk())


def _at(goal: Transform, z: Expr) -> Transform:
    return Transform(goal.kind, goal.expr, goal.var, z)


def _area(w: Work, f: Expr) -> Expr | None:
    found = area(w, f)
    return None if found is None else neat(fold(tidy(product(w.front, found))))


def _in_pieces(w: Work, value: Expr, checker: Checker) -> Expr | None:
    """The same value in pieces, for an answer with step functions"""
    jumps = {
        n
        for _, n in value.walk()
        if isinstance(n, Apply) and n.fn in ("step", "sgn", "abs", "rect", "tri")
    }
    if not any(n.fn == "step" for n in jumps) and (
        not any(n.fn in ("sgn", "abs") for n in jumps)
        or jumps == {Apply("abs", (w.s,))}
        or any(isinstance(n, Pow) and n.base == E for _, n in value.walk())
    ):
        return None  # e^{-2|ω|}: short as it is
    if any(isinstance(n, Apply) and (n.fn == "impulse" or not n.is_known) for _, n in value.walk()):
        return None
    there = replace(w, t=w.s, s=w.t)
    try:
        cells = cells_of(there, value)
    except FourierError:
        return None
    if cells is None or len(cells) < 2:
        return None
    pieces = in_cases(there, [Cell(c.low, c.high, settled(c.f, w.s)) for c in cells])
    return pieces if _holds(checker.holds(value, pieces)) else None


def _holds(v: Verification) -> bool:
    return v.status in _SHOWN


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["solve_fourier_transform"]
