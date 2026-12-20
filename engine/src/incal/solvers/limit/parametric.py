"""Polynomials whose coefficients hold parameters (docs/06 §3, Phase 3
work package P3.8).

``x^2 - a^2`` in ``x`` has the coefficients ``(-a^2, 0, 1)``; ``(x + h)^2 -
x^2`` in ``h`` has ``(0, 2x, 1)``. Coefficients are expressions free of the
variable, kept in the normal form of :mod:`incal.algebra.terms` (so that
``a^2 - a^2`` reads as 0). Division by ``t - p`` (Horner's scheme) needs
only sums and products of coefficients, so it is exact for a point ``p``
that is a parameter too; a remainder counts as 0 only when its normal form
is 0, whatever the parameters are.
"""

from __future__ import annotations

from incal.algebra.terms import normalize
from incal.ir.build import num
from incal.ir.nodes import Add, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.solvers.integral.common import FULL, depends, rational

PPoly = tuple[Expr, ...]
"""Coefficients from the constant term up, the last one not 0; ``()`` is
the zero polynomial."""

MAX_POWER = 12
"""The largest power that is multiplied out."""


def as_ppoly(e: Expr, t: Sym) -> PPoly | None:
    """``e`` as a polynomial in ``t`` with coefficients free of ``t``, or
    ``None`` when it is not one."""
    if not depends(e, t):
        return _trim((_norm(e),))
    if e == t:
        return (Int(0), Int(1))
    if isinstance(e, Neg):
        p = as_ppoly(e.arg, t)
        return None if p is None else _scale(p, Int(-1))
    if isinstance(e, Add):
        out: PPoly = ()
        for term in e.terms:
            q = as_ppoly(term, t)
            if q is None:
                return None
            out = _add(out, q)
        return out
    if isinstance(e, Mul):
        prod: PPoly = (Int(1),)
        for factor in e.factors:
            q = as_ppoly(factor, t)
            if q is None:
                return None
            prod = _mul(prod, q)
        return prod
    if isinstance(e, Pow):
        k = rational(e.exp)
        if k is None or k.denominator != 1 or not 0 <= k <= MAX_POWER:
            return None
        base = as_ppoly(e.base, t)
        if base is None:
            return None
        power: PPoly = (Int(1),)
        for _ in range(int(k)):
            power = _mul(power, base)
        return power
    if isinstance(e, Frac) and not depends(e.den, t):
        top = as_ppoly(e.num, t)
        return None if top is None else _trim(tuple(_norm(Frac(c, e.den)) for c in top))
    return None


def divide_linear(p: PPoly, a: Expr) -> tuple[PPoly, Expr]:
    """``(q, r)`` with ``p = (t - a) q + r`` (Horner's scheme)."""
    if not p:
        return (), Int(0)
    carry = p[-1]
    quotient = [carry]
    for c in reversed(p[1:-1]):
        carry = _norm(Add((c, Mul((a, carry)))))
        quotient.append(carry)
    remainder = _norm(Add((p[0], Mul((a, carry))))) if len(p) > 1 else p[0]
    if len(p) == 1:
        return (), remainder
    return _trim(tuple(reversed(quotient))), remainder


def is_zero(e: Expr) -> bool:
    """``e`` is 0 for every value of the parameters (its normal form is 0)."""
    return _norm(e) == Int(0)


def ppoly_expr(p: PPoly, t: Sym) -> Expr:
    """The polynomial in descending powers: ``x + a``, ``2x + h``."""
    terms: list[Expr] = []
    for i in range(len(p) - 1, -1, -1):
        c = p[i]
        if is_zero(c):
            continue
        negative = isinstance(c, Neg) or (rational(c) is not None and (rational(c) or 0) < 0)
        magnitude = _magnitude(c)
        if i == 0:
            body = magnitude
        else:
            monomial: Expr = t if i == 1 else Pow(t, Int(i))
            body = monomial if magnitude == Int(1) else Mul((magnitude, monomial))
        terms.append(Neg(body) if negative else body)
    if not terms:
        return Int(0)
    return terms[0] if len(terms) == 1 else Add(tuple(terms))


def degree(p: PPoly) -> int:
    return len(p) - 1


def _magnitude(c: Expr) -> Expr:
    v = rational(c)
    if v is not None:
        return num(abs(v))
    return c.arg if isinstance(c, Neg) else c


def _norm(e: Expr) -> Expr:
    return normalize(e, FULL)


def _trim(p: PPoly) -> PPoly:
    out = list(p)
    while out and is_zero(out[-1]):
        out.pop()
    return tuple(out)


def _add(p: PPoly, q: PPoly) -> PPoly:
    n = max(len(p), len(q))
    out = []
    for i in range(n):
        a = p[i] if i < len(p) else Int(0)
        b = q[i] if i < len(q) else Int(0)
        out.append(_norm(Add((a, b))))
    return _trim(tuple(out))


def _mul(p: PPoly, q: PPoly) -> PPoly:
    if not p or not q:
        return ()
    sums: list[list[Expr]] = [[] for _ in range(len(p) + len(q) - 1)]
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            sums[i + j].append(Mul((a, b)))
    return _trim(tuple(_norm(s[0] if len(s) == 1 else Add(tuple(s))) for s in sums))


def _scale(p: PPoly, c: Expr) -> PPoly:
    return _trim(tuple(_norm(Mul((c, x))) for x in p))


__all__ = ["MAX_POWER", "PPoly", "as_ppoly", "degree", "divide_linear", "is_zero", "ppoly_expr"]
