r"""Taylor series from the pattern of the derivatives: ``f^{(n)}(0) = 0, 1, 0,
-1, 0, 1, \ldots`` for ``\sin x``.

This is the first way that a course shows, and it needs no other series. It is
used for ``e^x`` with any centre, and for ``\sin x``, ``\cos x``, ``\sinh x`` and
``\cosh x`` about 0. The other series are found from these.
"""

from __future__ import annotations

from typing import Final

from incal.core.steps import Param, Step
from incal.ir.build import add
from incal.ir.nodes import REALS, Apply, Eq, Expr, In, Int, Pow, Sum, Sym
from incal.solvers.series.power import solve_region
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.derivatives import statement, table_of, table_step
from incal.solvers.taylor.general import ONE, N
from incal.solvers.taylor.rewrite import Written
from incal.solvers.taylor.series import Series, Setting
from incal.solvers.taylor.sums import Reach, Total, part_of
from incal.solvers.taylor.table import E, Unit, unit_of

_AT_ZERO: Final = ("sine", "cosine", "sinh", "cosh")
ROWS: Final = 4
"""The derivatives up to this order show the pattern."""


def by_pattern(s: Setting) -> Series | None:
    """The series of ``e^x``, ``\\sin x``, … from the derivatives."""
    unit = _unit(s)
    rows = None if unit is None else table_of(s, ROWS)
    if unit is None or rows is None or s.integrate is None:
        return None
    first = rows[0].value  # e^a
    front = first if unit.name == "exponential" else ONE
    total = Total({}, (part_of(Written(front, 0, unit)),))
    chain = Chain(s.f)
    chain.steps.append(table_step(s, rows))
    params: dict[str, Param] = {"x": s.x, "a": s.a, "f": s.f, "value": first}
    params |= {"name": Sym(s.name), "power": Pow(s.power, N)}
    series = total.written(s.power)
    chain.go(series, "taylor.pattern", f"taylor-pattern-{unit.name}", params)
    where = _where(s, series)
    if where is None:
        return None
    chain.steps.append(where)
    return Series(chain.derivation(), total, Reach(), (), "pattern")


def _unit(s: Setting) -> Unit | None:
    if s.f == Pow(E, s.x):
        return Unit("exponential", ONE, 1)
    unit = unit_of(s.f, Int(1), s.x) if s.at_zero else None
    if unit is None or unit.name not in _AT_ZERO or (unit.b, unit.k) != (ONE, 1):
        return None
    return unit


def _where(s: Setting, series: Expr) -> Step | None:
    """The series converges for every ``x``, and its sum is the function,
    because the remainder goes to 0."""
    found = next((n for _, n in series.walk() if isinstance(n, Sum)), None)
    if found is None or s.integrate is None:
        return None
    region = solve_region(found, s.x, s.ctx, s.integrate)
    everywhere = In(s.x, REALS)
    if region is None:
        return None
    return statement(
        "taylor.remainder",
        "taylor-remainder",
        Eq(s.f, series),
        everywhere,
        {
            "x": s.x,
            "a": s.a,
            "f": s.f,
            "power": Pow(Apply("abs", (s.power,)), add(N, ONE)),
        },
        children=region.steps,
    )


__all__ = ["by_pattern"]
