r"""Geometric sums: every term is the same number ``q`` times the one before.

``A + Aq + \dots + Aq^{N-1} = A \cdot \frac{1 - q^N}{1 - q}`` for ``q \ne 1``,
with the first term ``A`` and ``N`` terms. For a number ``q`` with ``|q| >
1`` the fraction is written ``\frac{q^N - 1}{q - 1}``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import mpmath

from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, expand, read_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, power
from incal.ir.nodes import Domain, Expr, Frac, Int, Mul, Neg, Pow, Sum, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import linear_parts
from incal.solvers.sums.common import Chain, count, not_one, term_at
from incal.solvers.sums.forms import combined
from incal.verify.evaluate import mp_value


@dataclass(frozen=True)
class Geometric:
    """The terms ``A q^{k - lower}``."""

    ratio: Expr
    first: Expr


def ratio_of(t: Expr, k: Sym) -> Expr | None:
    """``q`` when ``t`` is a constant times ``q^k``."""
    terms = read_sum(t, Options())
    if len(terms) != 1:
        return None
    parts: list[Expr] = []
    for base, exp in terms[0].factors:
        if isinstance(exp, Fraction):
            if not base.free_of(k):
                return None
            continue
        if not base.free_of(k):
            return None
        if exp.free_of(k):
            continue
        linear = linear_parts(expand(exp), k)  # -(k+1)
        if linear is None:
            return None
        parts.append(power(base, linear[0]))
    return tidy(mul(*parts)) if parts else None


def geometric(op: Sum) -> Geometric | None:
    """``op`` as a geometric sum."""
    q = ratio_of(op.expr, op.var)
    if q is None or rational_value(q) in (0, 1):
        return None
    return Geometric(q, tidy(term_at(op, op.lower)))


def geometric_sum(op: Sum) -> Chain | None:
    """The value by the formula, as it is written before it is worked out."""
    g = geometric(op)
    if g is None:
        return None
    terms = count(op)
    q = g.ratio
    size = None if q.free_symbols() else mp_value(q, {})
    grows = size is not None and mpmath.isfinite(size) and abs(size) > 1
    base = q
    top: tuple[Expr, Expr] = (Int(1), Pow(base, terms))
    bottom: tuple[Expr, Expr] = (Int(1), q)
    if grows:
        fraction = Frac(add(top[1], Neg(top[0])), add(bottom[1], Neg(bottom[0])))
    else:
        fraction = Frac(add(top[0], Neg(top[1])), add(bottom[0], Neg(bottom[1])))
    value: Expr = fraction if g.first == Int(1) else Mul((g.first, fraction))
    chain = Chain(op)
    params: dict[str, Param] = {
        "ratio": q,
        "first": g.first,
        "count": terms,
        "formula": _formula(grows=grows),
    }
    symbolic = bool(q.free_symbols())
    if symbolic:
        params["each"] = combined(mul(g.first, terms)) if g.first != Int(1) else terms
    chain.go(
        value,
        "sum.geometric",
        "sum-geometric-symbol" if symbolic else "sum-geometric",
        params,
        conditions=(not_one(q),) if symbolic else (),
    )
    return chain


def _formula(*, grows: bool) -> Expr:
    a, q, n = Sym("A"), Sym("q"), Sym("N", Domain.INTEGER)
    qn = Pow(q, n)
    if grows:
        return mul(a, Frac(add(qn, Neg(Int(1))), add(q, Neg(Int(1)))))
    return mul(a, Frac(add(Int(1), Neg(qn)), add(Int(1), Neg(q))))


__all__ = ["Geometric", "geometric", "geometric_sum", "ratio_of"]
