r"""Solution documents for differential equations by the Laplace transform (P5.15g).

The way is chosen for equations with a step function, an impulse or a function in pieces, and
for every other one with the task ``laplace``. An answer is shown when every step holds
(:mod:`incal.verify.ode_laplace`) and the function solves the equation between its places,
with the right jumps and starting values (:mod:`incal.verify.ode_pieces`)."""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Final

from incal.core.rules import Context
from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import And, Apply, Derivative, Eq, Expr, Meta, Sym
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import default_target
from incal.pipeline_analysis import unsolved
from incal.pipeline_transforms import minimal
from incal.present.document import math_doc
from incal.present.latex import to_latex
from incal.present.messages import Bundle, MathValue
from incal.present.schema import SolutionDoc
from incal.present.text import to_text
from incal.router.integral_equations import areas
from incal.router.problem import Problem
from incal.router.transforms import has_switches
from incal.solvers.laplace.common import LaplaceError, Work, less
from incal.solvers.laplace.equations import Solved, by_laplace
from incal.solvers.laplace.moved import back, common_place, first_step, moved
from incal.solvers.laplace.pieces import in_pieces
from incal.solvers.odes.common import Names
from incal.verify.check import equivalent
from incal.verify.constants import UndecidedError
from incal.verify.constants import UnsupportedError as NoConstantError
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_areas import solves_with_areas
from incal.verify.ode_laplace import OdeChecker, same_in_another_time
from incal.verify.ode_pieces import changes_of, solves_in_pieces, values_fix_one
from incal.verify.odes import Ode
from incal.verify.transforms import worst

_PRIME: Final = Meta(hints=("prime",))
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def is_for_laplace(problem: Problem) -> bool:
    """The task ``laplace``, or an equation that only this method can solve."""
    ode = problem.ode
    assert ode is not None
    return problem.task == "laplace" or any(has_switches(eq) or areas(eq) for eq in ode.equations)


def solve_by_laplace(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    """The solutions with their steps, or the reason why the method does not find them."""
    problem = _with_primes(problem)
    try:
        return _solved(source, problem, bundle)
    except LaplaceError as gone:
        why = {k: _math(v) if isinstance(v, Expr) else v for k, v in gone.params.items()}
        return unsolved(source, problem, bundle, gone.key, why)


def _with_primes(problem: Problem) -> Problem:
    """``y''`` as the reader wrote it: ``s^2Y(s) - sy(0) - y'(0)`` is about the same letters,
    and ``Y(s)`` shows the variable."""
    ode = problem.ode
    assert ode is not None
    slopes = [n for eq in ode.equations for _, n in eq.walk() if isinstance(n, Derivative)]
    if not slopes or "written-prime" not in slopes[0].hints():
        return problem

    def primed(e: Expr) -> Expr:
        children = e.children()
        new = e.rebuild(tuple(primed(c) for c in children)) if children else e
        return replace(new, meta=_PRIME) if isinstance(new, Derivative) else new

    equations = tuple(Eq(primed(eq.lhs), primed(eq.rhs), eq.meta) for eq in ode.equations)
    ode = replace(ode, equations=equations, notation=("prime",))
    shown = None if problem.shown is None else primed(problem.shown)
    return replace(problem, goal=primed(problem.goal), shown=shown, ode=ode)


def _solved(source: str, problem: Problem, bundle: Bundle) -> SolutionDoc:
    ode = problem.ode
    assert ode is not None
    way = _with_shift(ode, bundle) or _way(ode, bundle)
    if way is None:
        raise LaplaceError("laplace-ode-no-formula")
    from incal.pipeline_series import _document  # noqa: PLC0415 - imports this module

    doc = _document(source, problem, bundle, way.derivation, way.status, None)
    doc["conditions"] = [math_doc(c) for c in minimal(way.work.needs)]
    if way.notes and doc["answer"] is not None:
        doc["answer"]["note"] = " ".join(bundle.format(key, said) for key, said in way.notes)
        doc["answer"]["note_key"] = way.notes[0][0]
    return doc


type _Note = tuple[str, dict[str, MathValue | str | int]]


@dataclass(frozen=True)
class _Way:
    """The checked steps to the answer."""

    work: Work
    found: Solved
    derivation: Derivation
    status: Verification
    notes: list[_Note]


def _way(ode: Ode, bundle: Bundle) -> _Way | None:
    """The method for values at 0; None when a check does not hold."""
    t = ode.x
    said = tuple(c for c in ode.conditions if t not in free_letters(c))
    used = [*ode.names, *(x.name for x in ode.letters), t.name]
    s = Sym(default_target("laplace", used))
    work = Work(t, s, Context(variable=t, locale=bundle.locale), said)
    work.note_letters(*ode.equations, *(g.value for g in ode.given), *ode.conditions)
    names = Names.of(ode)
    names.used |= {s.name, *work.used}

    def constants(count: int) -> tuple[Sym, ...]:
        names.several = count > 1
        return names.constants(count)

    found = by_laplace(work, ode, constants)
    where = (*said, *work.needs)
    checker = OdeChecker(
        t,
        s,
        where,
        work.names,
        {},
        work.known,
        images=found.images,
        first=found.first,
        fixed=found.fixed,
    )
    answer = _answer(ode, found.formulas)
    d = checker.derivation(Derivation(found.start, answer, found.steps, 0.0))
    status = _status(d, _own_check(ode, found, where))
    return None if status is None else _Way(work, found, d, status, _notes(work, ode, found, where))


def _with_shift(ode: Ode, bundle: Bundle) -> _Way | None:
    """All values are at another place: this place becomes 0. Not with step functions, whose
    places could be before it, and not with integrals from 0."""
    place = common_place(ode)
    if place is None or changes_of(ode.equations, ode.x).some or any(map(areas, ode.equations)):
        return None
    used = {*ode.names, *(x.name for x in ode.letters), ode.x.name, "e"}
    other = moved(ode, place, used)
    inner = _way(other.ode, bundle)
    if inner is None:
        return None
    w = replace(inner.work, t=ode.x)
    formulas, last = back(w, ode, other, inner.found.formulas)
    where = (*inner.work.conditions, *inner.work.needs)
    same = same_in_another_time(ode, other.ode, other.names, place)
    put: dict[Expr, Expr] = {other.ode.x: less(ode.x, place)}
    pairs = zip(inner.found.formulas, formulas, strict=True)
    equal = worst([equivalent(substitute(f, put), g, conditions=where) for f, g in pairs])
    steps = (
        replace(first_step(ode, other), verification=same),
        *inner.derivation.steps,
        replace(last, verification=equal),
    )
    answer = _answer(ode, formulas)
    d = Derivation(steps[0].before, answer, steps, 0.0)
    own = _own_check(ode, replace(inner.found, formulas=formulas), where, at_zero=False)
    status = _status(d, own)
    return None if status is None else replace(inner, derivation=d, status=status)


def _answer(ode: Ode, formulas: tuple[Expr, ...]) -> Expr:
    """``y = …``, or ``x = … \\text{ and } y = …``"""
    parts = tuple(Eq(ode.function(n), f) for n, f in zip(ode.names, formulas, strict=True))
    return parts[0] if len(parts) == 1 else And(parts)


def _own_check(
    ode: Ode, found: Solved, where: tuple[Expr, ...], *, at_zero: bool = True
) -> Verification | None:
    """The check without transforms; None when it cannot be made."""
    parts = [*found.formulas, *(e for eq in ode.equations for e in (eq.lhs, eq.rhs))]
    known = set(ode.names)
    unknown = [
        n
        for p in parts
        for _, n in p.walk()
        if isinstance(n, Apply) and not n.is_known and n.fn not in known
    ]
    if unknown:
        return None
    formulas = dict(zip(ode.names, found.formulas, strict=True))
    try:
        if found.general is not None:
            general = dict(zip(ode.names, found.general, strict=True))
            if not values_fix_one(ode, general, tuple(found.fixed), where):
                return Verification(VStatus.UNKNOWN, "the values do not fix the constants")
        if any(areas(eq) for eq in ode.equations):
            return solves_with_areas(ode, formulas, found.at_zero, where)
        first = found.at_zero if at_zero else None
        return solves_in_pieces(ode, formulas, first, where)
    except (UnsupportedError, UndecidedError, NoConstantError):
        return None


def _status(d: Derivation, own: Verification | None) -> Verification | None:
    checks = [s.verification for s in d.steps if s.verification is not None]
    if own is not None:
        checks.append(own)
    whole = worst(checks)
    if whole.status not in _SHOWN:
        return None
    return whole if own is None else Verification(whole.status, own.method)


def _notes(w: Work, ode: Ode, found: Solved, where: tuple[Expr, ...]) -> list[_Note]:
    """The same functions in pieces, for answers with step functions, and where they hold."""
    changes = changes_of(ode.equations, ode.x)
    out: list[_Note] = []
    text = _in_pieces(w, ode, found, where)
    if text is not None:
        out.append(("laplace-in-pieces", {"f": text}))
    if changes.early:
        out.append(("laplace-after-zero", {"t": _math(ode.x)}))
    if changes.impulse and ode.given:
        out.append(("laplace-ode-impulse-first", {"t": _math(ode.x)}))
    return out


def _in_pieces(w: Work, ode: Ode, found: Solved, where: tuple[Expr, ...]) -> MathValue | None:
    shown: list[Expr] = []
    pieces: dict[str, Expr] = {}
    for name, f in zip(ode.names, found.formulas, strict=True):
        short = in_pieces(w, f)
        pieces[name] = f if short is None else short
        if short is not None:
            shown.append(short if len(ode.names) == 1 else Eq(ode.function(name), short))
    if not shown:
        return None
    try:
        check = solves_with_areas if any(map(areas, ode.equations)) else solves_in_pieces
        same = check(ode, pieces, found.at_zero, where)
    except (UnsupportedError, UndecidedError, NoConstantError):
        return None
    if same.status not in _SHOWN:
        return None
    return MathValue(r",\quad ".join(map(to_latex, shown)), ", ".join(map(to_text, shown)))


def _math(e: Expr) -> MathValue:
    return MathValue(to_latex(e), to_text(e))


__all__ = ["is_for_laplace", "solve_by_laplace"]
