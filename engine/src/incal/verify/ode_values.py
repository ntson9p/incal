r"""Whether an answer has every solution with values given at several places (P5.11):
``y(0) = 0``, ``y(\pi) = 0``.

For a linear equation of order ``n`` whose solutions ``y = f(x, C_1, …, C_n)`` are known, the
values are linear equations for the constants. Without a solution there is no function with
these values. Otherwise ``n - r`` constants stay, where ``r`` is the number of independent
equations, and the answer must have as many. Each part of it solves the equation and has the
values (:mod:`incal.verify.odes`), so then it has them all.

This needs that a solution on one side of a place goes on in one way only: ``y^{(n)}`` has a
value everywhere between the places."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import sub
from incal.ir.nodes import Expr, Int, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.affine_rows import DIGITS, Row, echelon, is_impossible, row
from incal.verify.check import conditions_hold, seed_for
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_intervals import has_values_between, slope_from
from incal.verify.ode_solutions import SEVERAL, complete
from incal.verify.odes import Branch, Ode, branches, draws, jet, sides

SAMPLES: Final = 3
"""Values of the letters of the equation."""
PLACES: Final = 6


def complete_with_values(
    ode: Ode, general: Expr, parts: Sequence[Branch], conditions: Sequence[Expr] = ()
) -> Verification:
    """``parts`` are all solutions with the given values, or there are none when it is empty.
    ``general`` are the solutions with ``n`` constants."""
    free = replace(ode, given=())
    whole = branches(free, general)
    known = complete(free, whole, conditions)
    if known.status is not VStatus.PASSED or len(whole) != 1 or len(parts) > 1:
        raise UnsupportedError("values at several places for an equation that is not linear")
    (branch,) = whole
    if not _goes_on(ode):
        return SEVERAL
    gaps = []
    for g in ode.given:
        value = branch.derivatives(g.order)[g.order]
        gaps.append(sub(substitute(value, {ode.x: g.at}), g.value))
    with mpmath.workdps(DIGITS):
        for env in _numbers(ode, gaps, conditions):
            rows = [row(gap, branch.constants, env) for gap in gaps]
            found = [r for r in rows if r is not None]
            if len(found) < len(rows):
                raise UnsupportedError("a value of the solutions that does not exist")
            wrong = _is_wrong(ode, branch, parts, found, env)
            if wrong is not None:
                return Verification(VStatus.FAILED, wrong)
    if not parts:
        return Verification(VStatus.PASSED, "the values contradict each other")
    stay = len(parts[0].constants)
    return Verification(VStatus.PASSED, f"the values leave {stay} constants of {ode.order}")


def _is_wrong(
    ode: Ode, branch: Branch, parts: Sequence[Branch], rows: list[Row], env: dict[Sym, Mpc]
) -> str | None:
    if is_impossible(rows):
        return "no solution has the given values" if parts else None
    if not parts:
        return "a solution has the given values"
    left = len(branch.constants) - len(echelon(rows))
    if len(parts[0].constants) != left:
        return f"the values leave {left} constants"
    if left and _independent(ode, parts[0], env) != left:
        return "the parts of the constants are not independent"
    return None


def _independent(ode: Ode, part: Branch, env: dict[Sym, Mpc]) -> int:
    """How many of the functions in front of the constants are independent."""
    assert part.formula is not None
    rows: list[Row] = []
    for point in draws(part.formula, Int(0), seed_for(part.formula, Int(0))):
        x = mpmath.mpf(point[ode.x].numerator) / point[ode.x].denominator
        found = row(part.formula, part.constants, {**env, ode.x: x})
        if found is not None:
            rows.append([*found[:-1], mpmath.mpf(0)])
        if len(rows) == len(part.constants) + PLACES:
            return len(echelon(rows))
    raise UnsupportedError("too few places at which the answer has values")


def _numbers(
    ode: Ode, gaps: Sequence[Expr], conditions: Sequence[Expr]
) -> Iterator[dict[Sym, Mpc]]:
    """Some values of the letters for which the conditions hold."""
    letters = set(ode.letters)
    if not letters:
        yield {}
        return
    own = tuple(c for c in (*ode.conditions, *conditions) if free_letters(c) <= letters)
    seen = 0
    for point in draws(gaps[0], Int(0), seed_for(gaps[0], Int(0)), *gaps, *own):
        if own and not conditions_hold(own, point):
            continue
        yield {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items() if s in letters}
        seen += 1
        if seen == SAMPLES:
            return
    raise UnsupportedError("conditions that no numbers were found for")


def _goes_on(ode: Ode) -> bool:
    """``y^{(n)} = a_{n-1}(x) y^{(n-1)} + … + g(x)`` with numbers between the places."""
    ((lhs, rhs),) = sides(ode)
    name, n = ode.names[0], ode.order
    top = slope_from(lhs, rhs, jet(name, n))
    if top is None:
        raise UnsupportedError("an equation that is not linear in the derivative")
    letters = [jet(name, k) for k in range(n)]
    nothing: dict[Expr, Expr] = dict.fromkeys(letters, Int(0))  # the equation is linear
    parts = [substitute(e, nothing) for e in (top, *(derivative(top, s) for s in letters))]
    return has_values_between(parts, ode.x, [g.at for g in ode.given])


__all__ = ["complete_with_values"]
