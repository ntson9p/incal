r"""Exact solutions written the way a textbook writes them: roots of
rational numbers with perfect powers taken out and no root in a
denominator (``\sqrt{8} = 2\sqrt{2}``, ``\sqrt{\frac{1}{2}} =
\frac{\sqrt{2}}{2}``), and the two values of the quadratic formula,
reduced (``\frac{2 \pm \sqrt{8}}{2} = 1 \pm \sqrt{2}``).

Integer arithmetic only. Taking perfect powers out is by trial division
by small primes plus a perfect-power test of what remains, so a huge
radicand may stay less simplified, never wrong.
"""

from __future__ import annotations

import math
from fractions import Fraction

from incal.ir.build import add, num
from incal.ir.nodes import Expr, Frac, Int, Mul, Neg, Root

TRIAL_PRIMES = tuple(p for p in range(2, 1000) if all(p % d for d in range(2, math.isqrt(p) + 1)))
"""Primes tried when taking perfect powers out of a radicand."""


def integer_root(m: int, n: int) -> int | None:
    """``r`` with ``r^n = m`` for ``m >= 0``, else ``None``."""
    if m < 0:
        return None
    if m < 2:
        return m
    if n == 2:
        r = math.isqrt(m)
        return r if r * r == m else None
    # Newton's iteration started above the root decreases to its floor
    r = 1 << -(-m.bit_length() // n)
    while True:
        s = ((n - 1) * r + m // r ** (n - 1)) // n
        if s >= r:
            break
        r = s
    return r if r**n == m else None


def take_out_powers(m: int, n: int) -> tuple[int, int]:
    """``(outside, inside)`` with ``m = outside^n · inside`` (``m >= 1``)."""
    outside, inside = 1, m
    for p in TRIAL_PRIMES:
        if p**n > inside:
            break
        while inside % p**n == 0:
            inside //= p**n
            outside *= p
    whole = integer_root(inside, n)
    if whole is not None and inside > 1:
        return outside * whole, 1
    return outside, inside


def times_root(c: Fraction, root: Expr) -> Expr:
    """``c · root`` for ``c > 0``: ``root``, ``2\\sqrt{2}``, ``\\frac{\\sqrt{2}}{2}``,
    ``\\frac{3\\sqrt{2}}{2}``."""
    top = root if c.numerator == 1 else Mul((Int(c.numerator), root))
    return top if c.denominator == 1 else Frac(top, Int(c.denominator))


def nth_root(k: Fraction, n: int) -> Expr:
    """The positive real ``n``-th root of ``k > 0``, simplified."""
    if k <= 0:
        raise ValueError("nth_root needs a positive number")
    p, q = k.numerator, k.denominator
    outside, inside = take_out_powers(p * q ** (n - 1), n)
    c = Fraction(outside, q)
    if inside == 1:
        return num(c)
    return times_root(c, Root(Int(inside), Int(n)))


def formula_values(a: int, b: int, d: int) -> tuple[Expr, Expr]:
    """``\\frac{-b + \\sqrt{d}}{2a}`` and ``\\frac{-b - \\sqrt{d}}{2a}`` as
    written by the formula, for ``a > 0`` and ``d > 0``."""
    root = Root(Int(d), Int(2))
    top_plus = root if b == 0 else add(num(-b), root)
    top_minus = Neg(root) if b == 0 else add(num(-b), Neg(root))
    return Frac(top_plus, Int(2 * a)), Frac(top_minus, Int(2 * a))


def simplified_formula_values(a: int, b: int, d: int) -> tuple[Expr, Expr]:
    """The same two values, simplified: the square root with its perfect
    squares taken out and the fraction reduced; rational when ``d`` is a
    perfect square."""
    s, inside = take_out_powers(d, 2)
    if inside == 1:
        return num(Fraction(-b + s, 2 * a)), num(Fraction(-b - s, 2 * a))
    g = math.gcd(math.gcd(b, s), 2 * a)
    top, coefficient, bottom = -b // g, s // g, 2 * a // g
    root = Root(Int(inside), Int(2))
    term = root if coefficient == 1 else Mul((Int(coefficient), root))
    plus = term if top == 0 else add(num(top), term)
    minus = Neg(term) if top == 0 else add(num(top), Neg(term))
    if bottom == 1:
        return plus, minus
    return Frac(plus, Int(bottom)), Frac(minus, Int(bottom))
