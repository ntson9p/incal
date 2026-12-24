"""Sums whose places are listed in another way (P5.8): an absolute value that
changes its sign inside the sum, and two sums in the other order."""

from __future__ import annotations

from typing import Final

from incal.algebra.factorials import COMBINED
from incal.algebra.terms import normalize
from incal.ir.build import add, mul, neg
from incal.ir.nodes import Apply, Domain, Eq, Expr, Int, Sum
from incal.ir.subst import substitute
from incal.solvers.sums.common import Chain, at_least, conditions, few_indices
from incal.verify.sum_ranges import in_other_order, not_negative, signs_in, slope_of

MAX_NESTED: Final = 6
"""An outer sum of at most this many terms is written out."""


def cut_at_a_zero(op: Sum) -> Chain | None:
    r"""``\sum_{k=1}^{2n-1} |k-n|``: up to ``k = n`` it is ``n - k``, and from there
    on ``k - n``."""
    known = conditions(op)
    signs = signs_in(op, known)
    if signs:
        chain = Chain(op)
        after = normalize(substitute(op.expr, signs), COMBINED)
        params = {"identity": _equal(signs), "index": op.var}
        whole = Sum(after, op.var, op.lower, op.upper)
        chain.go(whole, "sum.known_signs", "sum-known-signs", params)
        return chain
    for _, e in op.expr.walk():
        if not (isinstance(e, Apply) and e.fn == "abs") or e.free_of(op.var):
            continue
        slope = slope_of(e.args[0], op.var)
        if slope is None or abs(slope) != 1:
            continue
        u = e.args[0]
        zero = normalize(add(op.var, neg(mul(Int(int(slope)), u))), COMBINED)
        if any(s.domain is not Domain.INTEGER for s in zero.free_symbols()):
            return None
        return _cut(op, zero, known)
    return None


def _cut(op: Sum, zero: Expr, known: tuple[Expr, ...]) -> Chain | None:
    needed = []
    for high, low in ((zero, op.lower), (op.upper, zero)):
        if not_negative(add(high, neg(low)), known):
            continue
        stated = at_least(high, low)
        if stated is None:  # the zero is not between the bounds
            return None
        needed.append(stated)
    chain = Chain(op)
    parts = [
        Sum(op.expr, op.var, op.lower, zero),
        Sum(op.expr, op.var, normalize(add(zero, Int(1)), COMBINED), op.upper),
    ]
    now = (*known, *needed)
    params = {"zero": zero, "index": op.var}
    chain.go(add(*parts), "sum.cut", "sum-cut", params, conditions=tuple(needed))
    signs = [signs_in(p, now) for p in parts]
    if not all(signs):
        return None
    chain.go(
        add(
            *(
                Sum(normalize(substitute(op.expr, s), COMBINED), op.var, p.lower, p.upper)
                for p, s in zip(parts, signs, strict=True)
            )
        ),
        "sum.known_signs",
        "sum-both-signs",
        {"first": _equal(signs[0]), "second": _equal(signs[1])},
        conditions=tuple(needed),
    )
    return chain


def _equal(signs: dict[Expr, Expr]) -> Expr:
    e, value = next(iter(signs.items()))
    return Eq(e, value)


def written_out(op: Sum) -> Chain | None:
    r"""``\sum_{i=1}^{4} \sum_{j=1}^{i} \frac{i}{j}`` as four sums."""
    few = few_indices(op, MAX_NESTED)
    if few is None or op.lower.free_symbols():
        return None
    chain = Chain(op)
    terms = [substitute(op.expr, {op.var: i}) for i in few]
    chain.go(add(*terms), "sum.write_out", "sum-write-out", {"count": len(terms)})
    return chain


def exchanged(op: Sum) -> Chain | None:
    r"""``\sum_{i=1}^{n} \sum_{j=i}^{n} \frac{i}{j} = \sum_{j=1}^{n} \sum_{i=1}^{j}
    \frac{i}{j}``."""
    other = in_other_order(op)
    if other is None or not isinstance(other.expr, Sum):
        return None
    chain = Chain(op)
    params = {
        "outer": other.var,
        "inner": other.expr.var,
        "first": other.expr.lower,
        "last": other.expr.upper,
    }
    chain.go(other, "sum.exchange", "sum-exchange", params)
    return chain
