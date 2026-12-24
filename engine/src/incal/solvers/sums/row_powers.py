r"""``\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} k^n = n!`` (P5.8).

The sum is the difference of a polynomial taken ``n`` times. Each time the degree gets smaller
by one, so for degree ``n`` only the leading coefficient counts, and for a smaller degree
nothing is left.
"""

from __future__ import annotations

from fractions import Fraction

from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Expr, Int, Neg, Pow, Sum
from incal.ir.normal import rational_value
from incal.solvers.sums.binomials import missing_places, simple_term
from incal.solvers.sums.common import Chain, at_least
from incal.solvers.sums.forms import combined
from incal.verify.row_differences import read_row


def difference_of_powers(op: Sum) -> Chain | None:
    """The steps for ``(\\alpha k + \\beta)^{n-j}`` over a row of Pascal's
    triangle with alternating signs."""
    row = read_row(op)
    if row is None:
        return None
    missing = missing_places(op, row.n)
    if missing is None:
        return None
    k = op.var
    chain = Chain(op)
    ends: list[Expr] = []
    for i in missing:
        base = combined(add(mul(row.slope, i), row.rest))  # 0^n = 0
        end = Int(0) if rational_value(base) == 0 else simple_term(op, i)
        if rational_value(end) != 0:
            ends.append(Neg(end))
    whole = Sum(op.expr, k, Int(0), row.n)
    if missing:
        chain.go(add(whole, *ends), "sum.whole_row", "sum-whole-row", {"top": row.n})
    needed = at_least(row.n, num(Fraction(row.gap + 1)))
    params: dict[str, Param] = {"index": k, "top": row.n}
    key = "sum-row-difference-lower" if row.gap else "sum-row-difference"
    if not row.gap:
        params["leading"] = Int(1) if row.slope == Int(1) else Pow(row.slope, row.n)
    chain.go(
        add(row.value, *ends),
        "sum.row_difference",
        key,
        params,
        conditions=() if needed is None else (needed,),
        cost=2.0,
    )
    return chain


__all__ = ["difference_of_powers"]
