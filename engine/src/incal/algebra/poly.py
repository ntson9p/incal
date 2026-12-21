"""Univariate polynomials over the rationals: division and GCD.

Used to cancel common factors of a numerator and a denominator
(:mod:`incal.algebra.terms`, the ``cancel`` stage). A polynomial is the
tuple of its coefficients, constant first, with no trailing zeros; ``()``
is the zero polynomial. Exact arithmetic only (``fractions.Fraction``).
"""

from __future__ import annotations

from fractions import Fraction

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


__all__ = [
    "Poly",
    "add",
    "degree",
    "divide",
    "gcd",
    "monic",
    "mul",
    "power",
    "scale",
    "sub",
    "trim",
]
