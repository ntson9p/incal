r"""Polynomials in several letters with rational coefficients.

A polynomial is a mapping from the exponents of the letters to the
coefficient, without zero coefficients: ``{(2, 0): 1, (0, 1): -3}`` is ``x^2 -
3y`` in the letters ``x, y``. The letters have places, not names.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from functools import reduce
from typing import Final

Monomial = tuple[int, ...]
"""The exponents of the letters, in their order."""
MPoly = dict[Monomial, Fraction]
"""A polynomial in several letters; no zero coefficients."""


# -- making them ------------------------------------------------------------------------------
def constant(c: Fraction | int, size: int) -> MPoly:
    return {(0,) * size: Fraction(c)} if c else {}


def letter(i: int, size: int) -> MPoly:
    return {tuple(int(j == i) for j in range(size)): Fraction(1)}


def monomial(i: int, power: int, size: int) -> MPoly:
    """``x_i^power``."""
    return {tuple(power if j == i else 0 for j in range(size)): Fraction(1)}


# -- arithmetic -------------------------------------------------------------------------------
def plus(p: MPoly, q: Mapping[Monomial, Fraction], c: Fraction | int = 1) -> MPoly:
    """``p + c q``."""
    out = dict(p)
    for m, v in q.items():
        new = out.get(m, Fraction(0)) + c * v
        if new:
            out[m] = new
        else:
            out.pop(m, None)
    return out


def product(p: Mapping[Monomial, Fraction], q: Mapping[Monomial, Fraction]) -> MPoly:
    out: MPoly = {}
    for a, u in p.items():
        for b, v in q.items():
            m = tuple(i + j for i, j in zip(a, b, strict=True))
            out[m] = out.get(m, Fraction(0)) + u * v
    return {m: v for m, v in out.items() if v}


def scaled(p: Mapping[Monomial, Fraction], c: Fraction | int) -> MPoly:
    return {m: c * v for m, v in p.items()} if c else {}


def power(p: MPoly, k: int, size: int) -> MPoly:
    return reduce(product, [p] * k, constant(1, size))


def quotient(p: MPoly, q: Mapping[Monomial, Fraction]) -> MPoly | None:
    """``p / q`` when ``q`` divides ``p``."""
    lead = max(q)
    out: MPoly = {}
    rest = dict(p)
    while rest:
        top = max(rest)
        m = tuple(i - j for i, j in zip(top, lead, strict=True))
        if min(m, default=0) < 0:
            return None
        c = rest[top] / q[lead]
        out[m] = c
        rest = plus(rest, product({m: c}, q), -1)
    return out


def as_number(p: MPoly) -> Fraction | None:
    """``p`` as a number, when it is one."""
    if not p:
        return Fraction(0)
    ((m, c), *others) = p.items()
    return c if not others and not any(m) else None


def primitive(p: MPoly) -> tuple[Fraction, MPoly]:
    """``p = c · q`` with coprime whole coefficients in ``q``, the leading
    one positive."""
    lcm = math.lcm(*(v.denominator for v in p.values()))
    gcd = math.gcd(*(int(v * lcm) for v in p.values()))
    c = Fraction(gcd, lcm) * (1 if p[max(p)] > 0 else -1)
    return c, {m: v / c for m, v in p.items()}


# -- one letter at a time ---------------------------------------------------------------------
def degree(p: Mapping[Monomial, Fraction], i: int) -> int:
    """The degree in the letter ``i``, -1 for the polynomial 0."""
    return max((m[i] for m in p), default=-1)


def by_powers(p: MPoly, i: int) -> list[MPoly]:
    """The coefficients of the powers of the letter ``i``, lowest first."""
    out: list[MPoly] = [{} for _ in range(degree(p, i) + 1)]
    for m, v in p.items():
        out[m[i]][(*m[:i], 0, *m[i + 1 :])] = v
    return out


def composed(p: MPoly, i: int, q: MPoly) -> MPoly:
    """``p`` with the polynomial ``q`` for the letter ``i``."""
    out: MPoly = {}
    for c in reversed(by_powers(p, i)):
        out = plus(product(out, q), c)
    return out


def shifted(p: MPoly, i: int, by: int) -> MPoly:
    """``p`` with ``x_i + by`` for the letter ``i``."""
    if not p or not by:
        return p
    size = len(next(iter(p)))
    return composed(p, i, plus(letter(i, size), constant(by, size)))


def value(p: Mapping[Monomial, Fraction], at: Sequence[Fraction]) -> Fraction:
    """The value for numbers for all letters."""
    return sum(
        (v * math.prod(x**e for x, e in zip(at, m, strict=True) if e) for m, v in p.items()),
        Fraction(0),
    )


# -- common divisors --------------------------------------------------------------------------
class TooLongError(Exception):
    """The work for a question is used up."""


def gcd(p: MPoly, q: MPoly, work: list[int] | None = None) -> MPoly:
    """The greatest common divisor, with coprime whole coefficients (by
    pseudo-division in one letter after the other). ``work`` is what is left of
    a number of products of two terms, :class:`TooLongError` after that."""
    if not p or not q:
        rest = p or q
        return primitive(rest)[1] if rest else {}
    size = len(next(iter(p)))
    i = next((i for i in range(size) if degree(p, i) > 0 or degree(q, i) > 0), None)
    if i is None:
        return constant(1, size)
    if degree(p, i) < 1 or degree(q, i) < 1:
        # the one without the letter has to divide every coefficient of the other
        a, b = (p, q) if degree(q, i) > 0 else (q, p)
        return gcd_of([a, *by_powers(b, i)], work)
    contents = gcd_of(by_powers(p, i), work), gcd_of(by_powers(q, i), work)
    if _is_without(p, q, i):
        return gcd(*contents, work)
    a, b = (_exact(x, c) for x, c in zip((p, q), contents, strict=True))
    if degree(a, i) < degree(b, i):
        a, b = b, a
    while r := _remainder(a, b, i, work):
        if degree(r, i) == 0:
            b = constant(1, size)
            break
        a, b = b, primitive(_exact(r, gcd_of(by_powers(r, i), work)))[1]
    return primitive(product(gcd(*contents, work), b))[1]


def gcd_of(ps: Iterable[MPoly], work: list[int] | None = None) -> MPoly:
    out: MPoly = {}
    for p in sorted((p for p in ps if p), key=len):
        out = gcd(out, p, work)
        if as_number(out) is not None:
            break
    return out


PRIME: Final = 2**61 - 1


def _is_without(p: MPoly, q: MPoly, i: int) -> bool:
    """The greatest common divisor surely does not have the letter ``i``.

    A common divisor ``g`` keeps its degree in ``x_i`` when the other letters are
    numbers (modulo a prime) for which the leading coefficient of ``p`` is not 0,
    because the one of ``g`` divides it. When the values of ``p`` and ``q`` have no
    common divisor, the degree is 0."""
    a, b = (_at_numbers(primitive(x)[1], i) for x in (p, q))
    if len(a) <= degree(p, i):
        return False
    while b:
        lead = pow(b[-1], -1, PRIME)
        while len(a) >= len(b):
            c, move = a[-1] * lead % PRIME, len(a) - len(b)
            for j, v in enumerate(b):
                a[move + j] = (a[move + j] - c * v) % PRIME
            _trimmed(a)
        a, b = b, a
    return len(a) == 1


def _at_numbers(p: MPoly, i: int) -> list[int]:
    out = [0] * (degree(p, i) + 1)
    for m, v in p.items():
        others = (pow(1009 * (j + 2) + 1, e, PRIME) for j, e in enumerate(m) if e and j != i)
        out[m[i]] = (out[m[i]] + int(v) * math.prod(others)) % PRIME
    return _trimmed(out)


def _trimmed(p: list[int]) -> list[int]:
    while p and not p[-1]:
        p.pop()
    return p


def _exact(p: MPoly, q: MPoly) -> MPoly:
    out = quotient(p, q)
    assert out is not None
    return out


def _remainder(a: MPoly, b: MPoly, i: int, work: list[int] | None) -> MPoly:
    """A multiple of ``a`` minus one of ``b``, of a lower degree than ``b``
    in the letter ``i``."""
    low = degree(b, i)
    lead = by_powers(b, i)[low]
    while a and (high := degree(a, i)) >= low:
        size, first = len(next(iter(a))), by_powers(a, i)[high]
        if work is not None:
            work[0] -= len(a) * len(lead) + len(b) * len(first)
            if work[0] < 0:
                raise TooLongError
        less = product(product(b, first), monomial(i, high - low, size))
        a = plus(product(a, lead), less, -1)
    return a


__all__ = [
    "MPoly",
    "Monomial",
    "TooLongError",
    "as_number",
    "by_powers",
    "composed",
    "constant",
    "degree",
    "gcd",
    "gcd_of",
    "letter",
    "monomial",
    "plus",
    "power",
    "primitive",
    "product",
    "quotient",
    "scaled",
    "shifted",
    "value",
]
