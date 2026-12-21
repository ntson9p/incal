"""Univariate polynomials over the rationals: division, GCD and real roots.

Used to cancel common factors of a numerator and a denominator
(:mod:`incal.algebra.terms`, the ``cancel`` stage), and to count and find
the real roots of polynomial equations (ADR-0017): Sturm's theorem counts
the distinct real roots exactly, and the rational roots come from the
rational root theorem. A polynomial is the tuple of its coefficients,
constant first, with no trailing zeros; ``()`` is the zero polynomial.
Exact arithmetic only (``fractions.Fraction``).
"""

from __future__ import annotations

import math
from fractions import Fraction
from itertools import pairwise

Poly = tuple[Fraction, ...]

MAX_DEGREE = 1000
"""The highest degree read into a list of coefficients: ``x^{10^{50}}`` is
not a polynomial the dense algorithms here can hold."""


def trim(coefficients: list[Fraction] | Poly) -> Poly:
    """Drop trailing zero coefficients."""
    c = list(coefficients)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def degree(p: Poly) -> int:
    """The degree (``-1`` for the zero polynomial)."""
    return len(p) - 1


def divide(a: Poly, b: Poly) -> tuple[Poly, Poly]:
    """Quotient and remainder of ``a / b`` (``b`` nonzero)."""
    if not b:
        raise ZeroDivisionError("division by the zero polynomial")
    rem = list(a)
    quot = [Fraction(0)] * max(len(a) - len(b) + 1, 0)
    lead = b[-1]
    for i in range(len(a) - len(b), -1, -1):
        c = rem[i + len(b) - 1] / lead
        quot[i] = c
        if c:
            for j, bj in enumerate(b):
                rem[i + j] -= c * bj
    return trim(quot), trim(rem[: len(b) - 1])


def monic(p: Poly) -> Poly:
    """``p`` divided by its leading coefficient."""
    return tuple(c / p[-1] for c in p) if p else p


def gcd(a: Poly, b: Poly) -> Poly:
    """The monic greatest common divisor (Euclid's algorithm)."""
    while b:
        a, b = b, divide(a, b)[1]
    return monic(a)


def add(a: Poly, b: Poly) -> Poly:
    """``a + b``."""
    n = max(len(a), len(b))
    zero = Fraction(0)
    return trim([(a[i] if i < len(a) else zero) + (b[i] if i < len(b) else zero) for i in range(n)])


def scale(a: Poly, c: Fraction) -> Poly:
    """``c·a``."""
    return trim([c * v for v in a])


def sub(a: Poly, b: Poly) -> Poly:
    """``a - b``."""
    return add(a, scale(b, Fraction(-1)))


def mul(a: Poly, b: Poly) -> Poly:
    """``a·b``."""
    if not a or not b:
        return ()
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return trim(out)


def power(a: Poly, n: int) -> Poly:
    """``a^n`` for ``n ≥ 0``."""
    out: Poly = (Fraction(1),)
    for _ in range(n):
        out = mul(out, a)
    return out


def derivative(p: Poly) -> Poly:
    """``p'``."""
    return trim([i * c for i, c in enumerate(p)][1:])


def value(p: Poly, x: Fraction) -> Fraction:
    """``p(x)`` (Horner)."""
    out = Fraction(0)
    for c in reversed(p):
        out = out * x + c
    return out


def squarefree(p: Poly) -> Poly:
    """The monic product of the distinct irreducible factors of ``p``: the
    same roots, each simple (``p / gcd(p, p')``)."""
    if degree(p) < 1:
        return (Fraction(1),) if p else ()
    return monic(divide(p, gcd(p, derivative(p)))[0])


def sturm_sequence(p: Poly) -> tuple[Poly, ...]:
    """``p, p', -rem(p, p'), …`` down to a constant."""
    seq = [p, derivative(p)]
    while seq[-1]:
        r = divide(seq[-2], seq[-1])[1]
        if not r:
            break
        seq.append(scale(r, Fraction(-1)))
    return tuple(q for q in seq if q)


def _variations(signs: list[int]) -> int:
    nonzero = [s for s in signs if s]
    return sum(1 for a, b in pairwise(nonzero) if a != b)


def _sign(v: Fraction) -> int:
    return (v > 0) - (v < 0)


def _signs_at(seq: tuple[Poly, ...], x: Fraction | None, end: int) -> list[int]:
    """Signs of the sequence at ``x``, or at ``end·∞`` when ``x`` is None."""
    if x is not None:
        return [_sign(value(q, x)) for q in seq]
    return [_sign(q[-1]) * (end if degree(q) % 2 else 1) for q in seq]


def count_real_roots(p: Poly, lo: Fraction | None = None, hi: Fraction | None = None) -> int:
    """The number of distinct real roots of ``p`` in ``(lo, hi]`` (``None``
    for an infinite end), by Sturm's theorem; ``p`` must not be zero.
    Multiple roots count once."""
    if not p:
        raise ValueError("the zero polynomial has every number as a root")
    if degree(p) == 0:
        return 0
    seq = sturm_sequence(p)
    return _variations(_signs_at(seq, lo, -1)) - _variations(_signs_at(seq, hi, 1))


def integer_coefficients(p: Poly) -> tuple[int, ...]:
    """``p`` scaled to coprime integer coefficients (positive leading one)."""
    if not p:
        return ()
    lcm = 1
    for c in p:
        lcm = lcm * c.denominator // math.gcd(lcm, c.denominator)
    ints = [int(c * lcm) for c in p]
    g = 0
    for v in ints:
        g = math.gcd(g, v)
    sign = 1 if ints[-1] > 0 else -1
    return tuple(sign * v // g for v in ints)


MAX_ROOT_CANDIDATES = 4000
"""The rational root theorem tries ``±d/e`` for divisors ``d`` of the
constant term and ``e`` of the leading coefficient; past this many
candidates the search is skipped (huge coefficients)."""


def rational_roots(p: Poly) -> tuple[Fraction, ...] | None:
    """The distinct rational roots of ``p`` in increasing order, by the
    rational root theorem; ``None`` when there are too many candidates."""
    q = integer_coefficients(p)
    if len(q) < 2:
        return ()
    roots: list[Fraction] = []
    shift = next(i for i, c in enumerate(q) if c)
    if shift:
        roots.append(Fraction(0))
        q = q[shift:]
    if len(q) < 2:
        return tuple(roots)
    nums, dens = _divisors(abs(q[0])), _divisors(abs(q[-1]))
    if nums is None or dens is None or len(nums) * len(dens) > MAX_ROOT_CANDIDATES:
        return None
    poly_q = tuple(Fraction(c) for c in q)
    candidates = sorted({Fraction(s * n, d) for n in nums for d in dens for s in (1, -1)})
    roots.extend(c for c in candidates if value(poly_q, c) == 0)
    return tuple(sorted(roots))


MAX_DIVISOR_SEARCH = 10**12
"""Divisors are found by trial division up to the square root."""


def _divisors(n: int) -> list[int] | None:
    if n == 0 or n > MAX_DIVISOR_SEARCH:
        return None
    small = [d for d in range(1, math.isqrt(n) + 1) if n % d == 0]
    return sorted(set(small + [n // d for d in small]))


__all__ = [
    "MAX_ROOT_CANDIDATES",
    "Poly",
    "add",
    "count_real_roots",
    "degree",
    "derivative",
    "divide",
    "gcd",
    "integer_coefficients",
    "monic",
    "mul",
    "power",
    "rational_roots",
    "scale",
    "squarefree",
    "sturm_sequence",
    "sub",
    "trim",
    "value",
]
