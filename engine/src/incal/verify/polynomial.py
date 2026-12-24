"""Reading an expression as a polynomial, independently of the solvers.

The certificates of :mod:`incal.verify.relations` count real roots with
Sturm's theorem (:mod:`incal.algebra.poly`, exact). The coefficients they
count with must not come from the code whose steps they check, so they are
found here by **interpolation**: a bound on the degree from the shape of
the expression, exact values at that many integer points, Newton's divided
differences, and then a check at further rational points (an expression
that is not a polynomial of that degree, such as ``\\frac{x^2 - 1}{x - 1}``
with its hole, fails the check or has no value at a point and is refused).
"""

from __future__ import annotations

import random
from fractions import Fraction
from functools import lru_cache

from incal.algebra import poly
from incal.ir.nodes import Add, Dec, Expr, Frac, Int, Mul, Neg, Pow, Rat, Sym
from incal.ir.normal import canonical_key, rational_value
from incal.verify.evaluate import exact_value

MAX_DEGREE = 60
"""Higher degrees are not read (the exact values grow quickly)."""

EXTRA_POINTS = 4
"""Rational points where the interpolated polynomial is checked."""


def degree_bound(e: Expr, x: Sym) -> int | None:
    """An upper bound on the degree of ``e`` in ``x`` when its shape is a
    polynomial in ``x`` (sums, products, numeric divisors and nonnegative
    integer powers), else ``None``."""
    if e == x:
        return 1
    if isinstance(e, (Int, Rat, Dec)):
        return 0
    if isinstance(e, Sym):
        return None  # another symbol: not a polynomial in x alone
    if isinstance(e, Neg):
        return degree_bound(e.arg, x)
    if isinstance(e, (Add, Mul)):
        bounds = [degree_bound(c, x) for c in e.children()]
        if any(b is None for b in bounds):
            return None
        known = [b for b in bounds if b is not None]
        return max(known) if isinstance(e, Add) else sum(known)
    if isinstance(e, Frac):
        den = rational_value(e.den)
        if den is None or den == 0:
            return None
        return degree_bound(e.num, x)
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        if n is None or n.denominator != 1 or n < 0:
            return None
        base = degree_bound(e.base, x)
        return None if base is None else base * int(n)
    return None


@lru_cache(maxsize=1024)
def read_polynomial(e: Expr, x: Sym) -> poly.Poly | None:
    """The coefficients of ``e`` as a polynomial in ``x`` with rational
    coefficients (constant first), or ``None`` when it is not one."""
    bound = degree_bound(e, x)
    if bound is None or bound > MAX_DEGREE:
        return None
    xs = [Fraction(i) for i in range(bound + 1)]
    ys: list[Fraction] = []
    for v in xs:
        y = exact_value(e, {x: v})
        if y is None:
            return None
        ys.append(y)
    p = interpolate(xs, ys)
    rng = random.Random(canonical_key(e))
    for _ in range(EXTRA_POINTS):
        v = Fraction(rng.randint(-97, 97), rng.randint(1, 13))
        y = exact_value(e, {x: v})
        if y is None or y != poly.value(p, v):
            return None
    return p


def interpolate(xs: list[Fraction], ys: list[Fraction]) -> poly.Poly:
    """The polynomial of degree below ``len(xs)`` through the points
    (Newton's divided differences, expanded to coefficients)."""
    n = len(xs)
    coef = list(ys)
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            coef[i] = (coef[i] - coef[i - 1]) / (xs[i] - xs[i - j])
    out: poly.Poly = ()
    for i in range(n - 1, -1, -1):
        out = poly.add(poly.mul(out, (-xs[i], Fraction(1))), (coef[i],))
    return out


__all__ = ["degree_bound", "interpolate", "read_polynomial"]
