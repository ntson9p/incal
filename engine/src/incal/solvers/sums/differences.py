r"""A polynomial times a geometric term: ``\sum_{k=1}^{n} k \cdot 2^k``.

The school method: call the sum ``S``, multiply it by the ratio ``q`` and
subtract. Terms with the same power combine to ``(p(k) - p(k-1)) q^k``, a
polynomial of lower degree, so after a few rounds a geometric sum is left:

``S = \frac{1}{q-1} \left( p(n) G(n+1) - p(a-1) G(a) - \sum_{k=a}^{n}
(p(k) - p(k-1)) G(k) \right)`` for the terms ``p(k) G(k)`` with ``G(k+1) =
q G(k)``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul
from incal.ir.nodes import Expr, Frac, Int, Mul, Neg, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import constant_coefficients
from incal.solvers.sums.common import Chain, not_one
from incal.solvers.sums.forms import combined, gentle, positive_first
from incal.solvers.sums.geometric import ratio_of
from incal.solvers.sums.telescope import normal
from incal.verify.evaluate import mp_value

MAX_DEGREE: Final = 6
S: Final = Sym("S")
"""The sum, in the message."""


@dataclass(frozen=True)
class Mixed:
    """``p(k) \\cdot G(k)`` with a polynomial ``p`` of degree 1 or more and
    ``G(k+1) = q G(k)``."""

    p: Expr
    g: Expr
    q: Expr
    degree: int


def mixed(t: Expr, k: Sym) -> Mixed | None:
    """``t`` as a polynomial times a geometric term."""
    terms = read_sum(t, Options())
    if len(terms) != 1:
        return None
    powers: list[tuple[Expr, Fraction | Expr]] = []
    rest: list[tuple[Expr, Fraction | Expr]] = []
    for f in terms[0].factors:
        moving = isinstance(f[1], Expr) and not f[1].free_of(k)
        (powers if moving else rest).append(f)
    if not powers:
        return None
    g = write_sum([Term(Fraction(1), tuple(powers))])
    p = write_sum([Term(terms[0].coef, tuple(rest))])
    q = ratio_of(g, k)
    if q is None or rational_value(q) in (0, 1):
        return None
    coefficients = constant_coefficients(p, k)
    if coefficients is None or not 2 <= len(coefficients) <= MAX_DEGREE + 1:
        return None
    return Mixed(p, g, q, len(coefficients) - 1)


def shift_and_subtract(op: Sum) -> Chain | None:
    """One round of the method: the sum by a sum of lower degree."""
    k = op.var
    m = mixed(op.expr, k)
    if m is None:
        return None
    q = m.q
    smaller = tidy(expand(add(m.p, Neg(normal(substitute(m.p, {k: add(k, Neg(Int(1)))}))))))
    top = _value(m.p, k, op.upper)
    end = gentle(mul(top, _value(m.g, k, add(op.upper, Int(1)))))
    start = gentle(mul(_value(m.p, k, add(op.lower, Neg(Int(1)))), _value(m.g, k, op.lower)))
    rest = Sum(tidy(mul(smaller, m.g)), k, op.lower, op.upper)
    size = None if q.free_symbols() else mp_value(q, {})
    grows = size is not None and mpmath.isfinite(size) and abs(size) > 1
    parts = [rest, start, _minus(end)]
    below = combined(add(Int(1), Neg(q)))
    if grows:
        parts = [_minus(p) for p in reversed(parts)]
        below = combined(add(q, Neg(Int(1))))
    body = add(*positive_first([p for p in parts if rational_value(p) != 0]))
    after = body if below == Int(1) else Mul((Frac(Int(1), below), body))
    symbolic = bool(q.free_symbols())
    moved = Sum(mul(m.p, normal(substitute(m.g, {k: add(k, Int(1))}))), k, op.lower, op.upper)
    params: dict[str, Param] = {
        "ratio": q,
        "sum": op,
        "times": mul(q, S),
        "moved": moved,
        "difference": add(mul(q, S), Neg(S)) if grows else add(S, Neg(mul(q, S))),
        "below": below,
    }
    key = "sum-shift-and-subtract-one" if below == Int(1) else "sum-shift-and-subtract"
    chain = Chain(op)
    chain.go(
        after,
        "sum.shift_and_subtract",
        key,
        params,
        conditions=(not_one(q),) if symbolic else (),
        cost=2.0,
    )
    return chain


def _minus(e: Expr) -> Expr:
    return e.arg if isinstance(e, Neg) else Neg(e)


def _value(e: Expr, k: Sym, at: Expr) -> Expr:
    return gentle(normal(substitute(e, {k: combined(at)})))


__all__ = ["Mixed", "mixed", "shift_and_subtract"]
