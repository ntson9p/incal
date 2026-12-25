r"""The answers for two linear differential equations with two functions (P5.12).

:mod:`incal.solvers.odes.systems` proposes ``x = … \\text{ and } y = …``. It is shown when it
solves both equations, no solution is missing (:mod:`incal.verify.ode_systems`), and every
step holds (:mod:`incal.verify.ode_system_steps`)."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import replace
from typing import Final

from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Expr, In, Tuple
from incal.pipeline_recurrence import symbolic_check
from incal.solvers.odes.common import Question, Solution, size
from incal.solvers.odes.letters import with_letters
from incal.solvers.odes.resting import resting
from incal.solvers.odes.starting_systems import with_system_values
from incal.solvers.odes.systems import by_elimination
from incal.solvers.odes.undetermined import TooLongError
from incal.verify.check import SymbolicCheck, worst_status
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_series import only_with_values
from incal.verify.ode_system_steps import verify_system_steps
from incal.verify.ode_systems import (
    Family,
    complete_family,
    complete_with_given,
    family_of,
    fits_all,
    holds_where,
    solves_all,
)
from incal.verify.odes import Ode, worst

type Shown = tuple[Solution, Derivation, Verification]

LONG: Final = 150
"""Formulas with more parts are checked by numbers only."""
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def confirmed_system(q: Question, solve: Callable[[Question], Iterator[Shown]]) -> Iterator[Shown]:
    """The answers that pass every check. ``solve`` gives them for one function."""
    ode = q.ode
    alone = replace(q, ode=replace(ode, given=()))
    for found in by_elimination(alone, lambda one: (s for s, _, _ in solve(one))):
        if isinstance(found.parts[0], In):
            none = _nothing(ode, found)
            if none is not None:
                yield found, *none
            return
        general = with_letters(alone.ode, found)
        shown = _general(alone.ode, general)
        if shown is None:
            continue
        family, d, status = shown
        if not ode.given:
            yield general, d, status
            continue
        general = replace(general, ode=alone.ode)
        try:
            for one in with_system_values(q, general):
                last = with_letters(ode, one)
                own = _with_values(ode, last, family, d)
                if own is not None:
                    yield last, *own
        except TooLongError:
            return  # the solutions in another form have the same numbers


def confirmed_resting(q: Question, solve: Callable[[Question], Iterator[Shown]]) -> Iterator[Shown]:
    """The solution with the given values when one of the functions stays at its value."""
    ode = q.ode
    for found in resting(q, lambda one: ((s, d.steps) for s, d, _ in solve(one))):
        (answer,) = found.parts
        symbolic = _symbolic(answer)
        try:
            own = family_of(ode, answer)
            checks = [
                solves_all(own, found.where, symbolic),
                fits_all(own, ode.given, symbolic),
                holds_where(own, ode.given, found.where),
                only_with_values(ode, dict(zip(ode.names, own.formulas, strict=True)), found.where),
            ]
        except UnsupportedError:
            continue
        if worst(checks).status not in _SHOWN:
            continue
        d = Derivation(Tuple(ode.equations), answer, found.steps, 0.0)
        d = verify_system_steps(d, ode, own, found.where, symbolic)
        if worst_status(d.steps) in _SHOWN:
            yield found, d, _status(d, worst(checks), checks[-1])


def _symbolic(answer: Expr) -> SymbolicCheck | None:
    """SymPy proves nothing about long formulas, and takes long for it."""
    return symbolic_check() if size(answer) <= LONG else None


def _general(ode: Ode, found: Solution) -> tuple[Family, Derivation, Verification] | None:
    """The solutions with constants: each solves the system, and there are no others."""
    (answer,) = found.parts
    symbolic = _symbolic(answer)
    try:
        family = family_of(ode, answer)
        solved = solves_all(family, found.where, symbolic)
        if solved.status not in _SHOWN:
            return None
        whole = complete_family(family, found.where)
    except UnsupportedError:
        return None
    if whole.status not in _SHOWN:
        return None
    d = Derivation(Tuple(ode.equations), answer, found.steps, 0.0)
    d = verify_system_steps(d, ode, family, found.where, symbolic)
    return None if worst_status(d.steps) not in _SHOWN else (family, d, _status(d, solved, whole))


def _nothing(ode: Ode, found: Solution) -> tuple[Derivation, Verification] | None:
    """The equations contradict each other: the steps end with a false statement."""
    d = Derivation(Tuple(ode.equations), found.parts[0], found.steps, 0.0)
    d = verify_system_steps(d, ode, None, (), symbolic_check())
    status = worst_status(d.steps)
    if status not in _SHOWN:
        return None
    return d, Verification(status, "every step; a false statement follows from the equations")


def _with_values(
    ode: Ode, found: Solution, general: Family, before: Derivation
) -> tuple[Derivation, Verification] | None:
    """The solution with the given values, or that there is none. ``before`` has the steps to
    the solutions with constants."""
    first = found.general
    assert first is not None
    (answer,) = found.parts
    symbolic = _symbolic(answer)
    solved = Verification(VStatus.PASSED, "no solution")
    try:
        own = None if isinstance(answer, In) else family_of(ode, answer)
        if own is not None:
            solved = worst(
                [
                    solves_all(own, found.where, symbolic),
                    fits_all(own, ode.given, symbolic),
                    holds_where(own, ode.given, found.where),
                ]
            )
        whole = complete_with_given(general, ode.given, own, first.where)
    except UnsupportedError:
        return None
    if solved.status not in _SHOWN or whole.status not in _SHOWN:
        return None
    where = found.where if own is not None else first.where
    d = Derivation(before.start, answer, found.steps, 0.0)
    d = verify_system_steps(d, ode, general, where, symbolic)
    if worst_status(d.steps) not in _SHOWN:
        return None
    d = replace(d, steps=(*before.steps, *d.steps))
    return d, _status(d, solved, whole)


def _status(d: Derivation, solved: Verification, whole: Verification) -> Verification:
    numeric = VStatus.NUMERIC in {worst_status(d.steps), solved.status, whole.status}
    status = VStatus.NUMERIC if numeric else VStatus.PASSED
    return Verification(status, f"every step; {whole.method}")


__all__ = ["confirmed_resting", "confirmed_system"]
