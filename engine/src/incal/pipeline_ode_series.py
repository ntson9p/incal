r"""Answers of differential equations that are series (ADR-0020 §4, P5.13).

They come last, when no formula is found: ``y'' = xy`` has the solutions ``C_1\left(1 +
\frac{x^3}{6} + \ldots\right) + C_2\left(x + \frac{x^4}{12} + \ldots\right)``. The series solves
the equation, has the given values, and no solution is missing
(:mod:`incal.verify.ode_series`); every step holds."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from typing import Final

from incal.core.steps import Derivation, Verification, VStatus
from incal.ir.nodes import Expr
from incal.solvers.odes.common import Question, Solution
from incal.solvers.odes.series_frobenius import frobenius
from incal.solvers.odes.series_linear import about_another_place, power_series
from incal.solvers.odes.series_names import name_of
from incal.solvers.odes.series_terms import first_coefficients
from incal.solvers.odes.undetermined import listed
from incal.verify.check import worst_status
from incal.verify.intervals import UnsupportedError
from incal.verify.local import NoSeriesError
from incal.verify.ode_series import complete_as_series, fits_as_series, solves_as_series
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.odes import Ode, worst

_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)


def series_answers(q: Question) -> Iterator[tuple[Solution, Derivation, Verification]]:
    """The answers as series that pass every check"""
    one = len(q.ode.names) == 1
    methods = (power_series, frobenius, about_another_place) if one else ()
    for method in (*methods, first_coefficients):
        for found in method(q):
            own = confirmed_series(q.ode, found)
            if own is not None:
                yield replace(found, named=name_of(q) if one else None), *own


def confirmed_series(ode: Ode, found: Solution) -> tuple[Derivation, Verification] | None:
    """The answer with its checks, or nothing when one of them does not pass"""
    (said,) = found.parts
    try:
        if found.short is not None and not _is_right(ode, found.short, found.conditions):
            return None
        checks = [
            solves_as_series(ode, said, found.conditions),
            fits_as_series(ode, said),
            complete_as_series(ode, said, found.conditions),
        ]
    except (UnsupportedError, NoSeriesError):
        return None
    status = worst(checks)
    if status.status not in _SHOWN:
        return None
    asked: Expr = ode.equations[0] if len(ode.equations) == 1 else listed(ode.equations)
    d = verify_ode_steps(Derivation(asked, said, found.steps, 0.0), ode, found.conditions)
    every = worst_status(d.steps)
    if every not in _SHOWN:
        return None
    last = checks[-1]
    known = VStatus.NUMERIC if VStatus.NUMERIC in {every, status.status} else last.status
    return replace(d, result=said), Verification(known, f"every step; {last.method}")


def _is_right(ode: Ode, short: Expr, where: tuple[Expr, ...]) -> bool:
    """The first terms solve the equation too, with the given values."""
    checks = [solves_as_series(ode, short, where), fits_as_series(ode, short)]
    checks.append(complete_as_series(ode, short, where))
    return worst(checks).status in _SHOWN


__all__ = ["confirmed_series", "series_answers"]
