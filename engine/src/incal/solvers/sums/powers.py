r"""Sums of powers: ``\sum_{k=1}^{n} k^p`` for ``p \ge 0``.

The formulas for ``p = 1, 2, 3`` are the ones every textbook lists. For
higher powers the polynomial comes from Faulhaber's formula

``\sum_{k=1}^{n} k^p = \frac{1}{p+1} \sum_{j=0}^{p} \binom{p+1}{j} B_j
n^{p+1-j}``

with the Bernoulli numbers ``B_1 = +\frac{1}{2}``.
"""

from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from typing import Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.core.steps import Level, Param
from incal.ir.nodes import Domain, Eq, Expr, Int, Pow, Sum, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import poly_expr
from incal.solvers.sums.common import Chain, factorwise
from incal.solvers.sums.forms import whole_number

MAX_POWER: Final = 20
NAMES: Final = {1: "sum-first-numbers", 2: "sum-first-squares", 3: "sum-first-cubes"}
_n = Sym("n", Domain.INTEGER)
_k = Sym("k", Domain.INTEGER)


@lru_cache(maxsize=64)
def bernoulli(m: int) -> Fraction:
    """``B_m`` with ``B_1 = +\\frac{1}{2}``."""
    b = [Fraction(0)] * (m + 1)
    b[0] = Fraction(1)
    for i in range(1, m + 1):
        b[i] = 1 - sum((math.comb(i, j) * b[j] / (i - j + 1) for j in range(i)), Fraction(0))
    return b[m]


@lru_cache(maxsize=64)
def faulhaber(p: int) -> poly.Poly:
    """``\\sum_{k=1}^{n} k^p`` as a polynomial in ``n``."""
    out = [Fraction(0)] * (p + 2)
    for j in range(p + 1):
        out[p + 1 - j] = math.comb(p + 1, j) * bernoulli(j) / (p + 1)
    return poly.trim(out)


@lru_cache(maxsize=64)
def power_formula(p: int) -> Expr:
    """The same, factored, in the letter ``n``."""
    return closed_form(poly_expr(faulhaber(p), _n))


def power_sum(op: Sum, p: int) -> Chain | None:
    """``\\sum_{k=1}^{N} k^p`` (or from 0) by the formula."""
    start = whole_number(op.lower)
    if start not in (0, 1) or not 1 <= p <= MAX_POWER:
        return None
    chain = Chain(op)
    if start == 0:
        after = Sum(op.expr, op.var, Int(1), op.upper)
        params: dict[str, Param] = {"index": op.var}
        chain.go(after, "sum.skip_zero", "sum-skip-zero", params, level=Level.MINOR, cost=0.3)
    value = factorwise(substitute(power_formula(p), {_n: op.upper}))
    key = NAMES.get(p, "sum-first-powers")
    n = op.upper if isinstance(op.upper, Sym) else _n
    k = op.var if op.var != n else _k
    formula = Eq(Sum(_power(k, p), k, Int(1), n), substitute(power_formula(p), {_n: n}))
    params = {"formula": formula, "upper": op.upper, "power": p}
    if n != op.upper:
        key += "-at"
    chain.go(value, f"sum.power_{min(p, 4)}", key, params)
    return chain


def _power(k: Sym, p: int) -> Expr:
    return k if p == 1 else Pow(k, Int(p))


__all__ = ["bernoulli", "faulhaber", "power_formula", "power_sum"]
