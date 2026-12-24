r"""Sequences that repeat (P5.7): ``a_{n+1} = \frac{1}{1 - a_n}`` with ``a_0 = 2``
is ``2, -1, \frac{1}{2}, 2, …``. The recurrence ``a_{n+3} = a_n`` with these values
is the answer when no formula is found.
"""

from __future__ import annotations

from typing import Final

from incal.algebra.factorials import shifted
from incal.core.steps import Step
from incal.ir.nodes import Eq, Expr, Int
from incal.solvers.recurrences.common import fact, listed, problem_of
from incal.verify.recurrences import Recurrence, period_of

MAX_PERIOD: Final = 24
SHORT: Final = 6
"""With a period up to this one the elements say more than a formula:
``a_{n+1} = \\frac{1}{a_n}`` is ``2, \\frac{1}{2}, 2, …``."""


def solve_period(rec: Recurrence, most: int = MAX_PERIOD) -> tuple[Expr, Step] | None:
    """``a_{n+3} = a_n`` with the first values, and the step to it."""
    found = period_of(rec, most)
    if found is None or found[0] == 1:
        return None
    period, values = found
    (name,) = rec.names
    given = [Eq(rec.element(name, Int(rec.start + i)), v) for i, v in enumerate(values)]
    again = Eq(rec.element(name, shifted(rec.n, period)), rec.element(name, rec.n))
    answer = listed([again, *given[:period]])
    params: dict[str, Expr | str | int] = {"elements": listed(given), "period": period}
    key = "rec-period" if len(values) == period + 1 else "rec-period-several"
    return answer, fact("rec.period", key, problem_of(rec), answer, params)


__all__ = ["MAX_PERIOD", "SHORT", "solve_period"]
