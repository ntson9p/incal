r"""Coefficients with ``\pi`` as one fraction in lowest terms.

The partial fractions of ``\frac{1}{(s^2+5)((s+\frac{1}{2})^2+\pi^2)}`` have coefficients like
``\frac{16\pi^2-19}{16\pi^4-152\pi^2+441}``. They are rational functions of ``\pi``, of the
letters, and of one square root such as ``\sqrt 2``. Here they are read as quotients of two
polynomials, the common divisor is taken out, and there is no root below."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.algebra import mpoly
from incal.algebra.mpoly import MPoly, TooLongError
from incal.ir.build import PI, num
from incal.ir.nodes import Add, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import ONE, minus, power, product, quotient, tidy, total

MAX_POWER: Final = 80
MAX_POWER_OF_SUM: Final = 8
MAX_RADICAND: Final = 10**9
WORK: Final = 200_000
"""Products of two terms for one common divisor."""


class NotRationalError(Exception):
    """Not a rational function of the letters."""


@dataclass(frozen=True)
class Letters:
    """The letters, ``\\pi`` among them, and the root at the end."""

    names: tuple[Expr, ...]
    radicand: int = 0
    """2 for ``\\sqrt 2``; 0 without a root."""

    @property
    def size(self) -> int:
        return len(self.names)

    @staticmethod
    def of(e: Expr) -> Letters:
        names: set[Expr] = set()
        roots: set[int] = set()
        for _, n in e.walk():
            if isinstance(n, Sym) or n == PI:
                names.add(n)
            elif isinstance(n, Root):
                q = rational_value(n.radicand)
                if q is None or q <= 0 or rational_value(n.index) != 2:
                    raise NotRationalError
                roots |= {_without_squares(q.numerator * q.denominator)[1]} - {1}
        if len(roots) > 1:
            raise NotRationalError
        order = tuple(sorted(names, key=lambda x: (x == PI, getattr(x, "name", ""))))
        d = min(roots, default=0)
        return Letters((*order, Root(Int(d), Int(2))) if d else order, d)


def _without_squares(n: int) -> tuple[int, int]:
    """``(2, 3)`` for 12"""
    if n > MAX_RADICAND:
        raise NotRationalError
    out, k = 1, 2
    while k * k <= n:
        while n % (k * k) == 0:
            n //= k * k
            out *= k
        k += 1
    return out, n


@dataclass(frozen=True)
class Quotient:
    """``top / below`` in lowest terms; no root below."""

    top: MPoly
    below: MPoly


class Field:
    """Arithmetic with these quotients."""

    def __init__(self, letters: Letters) -> None:
        self.letters = letters
        self.one = mpoly.constant(1, letters.size)

    def number(self, q: Fraction | int) -> Quotient:
        return Quotient(mpoly.constant(q, self.letters.size), self.one)

    def plus(self, a: Quotient, b: Quotient) -> Quotient:
        if a.below == b.below:
            return self.normal(mpoly.plus(a.top, b.top), a.below)
        top = mpoly.plus(mpoly.product(a.top, b.below), mpoly.product(b.top, a.below))
        return self.normal(top, mpoly.product(a.below, b.below))

    def times(self, a: Quotient, b: Quotient) -> Quotient:
        return self.normal(mpoly.product(a.top, b.top), mpoly.product(a.below, b.below))

    def over(self, a: Quotient, b: Quotient) -> Quotient:
        if not b.top:
            raise NotRationalError
        return self.normal(mpoly.product(a.top, b.below), mpoly.product(a.below, b.top))

    # -- lowest terms ----------------------------------------------------------------------
    def normal(self, top: MPoly, below: MPoly) -> Quotient:
        top, below = self._squared(top), self._squared(below)
        if not below:
            raise NotRationalError
        if self.letters.radicand and mpoly.degree(below, self.letters.size - 1) > 0:
            other = {(*m[:-1], m[-1]): -v if m[-1] else v for m, v in below.items()}
            top = self._squared(mpoly.product(top, other))
            below = self._squared(mpoly.product(below, other))
        if not top:
            return Quotient({}, self.one)
        parts = mpoly.by_powers(top, self.letters.size - 1) if self.letters.radicand else [top]
        common = mpoly.gcd_of([below, *parts], [WORK])
        if mpoly.as_number(common) is None:
            a, b = mpoly.quotient(top, common), mpoly.quotient(below, common)
            assert a is not None
            assert b is not None
            top, below = a, b
        c, below = mpoly.primitive(below)
        return Quotient(mpoly.scaled(top, 1 / c), below)

    def _squared(self, p: MPoly) -> MPoly:
        """``2`` for the square of ``\\sqrt 2``"""
        d = self.letters.radicand
        if not d or mpoly.degree(p, self.letters.size - 1) < 2:
            return p
        out: MPoly = {}
        for m, v in p.items():
            whole, left = divmod(m[-1], 2)
            out = mpoly.plus(out, {(*m[:-1], left): v * d**whole})
        return out

    # -- expressions -------------------------------------------------------------------------
    def read(self, e: Expr) -> Quotient:
        q = rational_value(e)
        if q is not None:
            return self.number(q)
        if e in self.letters.names:
            return Quotient(mpoly.letter(self.letters.names.index(e), self.letters.size), self.one)
        if isinstance(e, Root):
            inside = rational_value(e.radicand)
            assert inside is not None
            c, d = _without_squares(inside.numerator * inside.denominator)
            front = self.number(Fraction(c, inside.denominator))
            if d == 1:
                return front
            return self.times(front, self.read(self.letters.names[-1]))
        if isinstance(e, Neg):
            return self.times(self.number(-1), self.read(e.arg))
        if isinstance(e, Add):
            out = self.number(0)
            for x in e.terms:
                out = self.plus(out, self.read(x))
            return out
        if isinstance(e, Mul):
            out = self.number(1)
            for x in e.factors:
                out = self.times(out, self.read(x))
            return out
        if isinstance(e, Frac):
            return self.over(self.read(e.num), self.read(e.den))
        if isinstance(e, Pow):
            n = rational_value(e.exp)
            if n is None or n.denominator != 1 or abs(n) > MAX_POWER:
                raise NotRationalError
            if isinstance(e.base, Add) and abs(n) > MAX_POWER_OF_SUM:
                raise NotRationalError
            base = self.read(e.base)
            top, below = (
                mpoly.power(p, abs(int(n)), self.letters.size) for p in (base.top, base.below)
            )
            return self.normal(below, top) if n < 0 else self.normal(top, below)
        raise NotRationalError

    def written(self, q: Quotient) -> Expr:
        if not q.top:
            return num(0)
        c, top = mpoly.primitive(q.top)
        if c < 0 and len(top) > 1 and sum(v > 0 for v in top.values()) < len(top) / 2:
            c, top = -c, mpoly.scaled(top, -1)
        low = tuple(min(m[i] for m in top) for i in range(self.letters.size))
        inner = {tuple(a - b for a, b in zip(m, low, strict=True)): v for m, v in top.items()}
        front = [self._monomial(low)] if any(low) else []
        above = [*front, self._sum(inner)] if len(inner) > 1 or not front else front
        if abs(c.numerator) != 1 or (above == [ONE]):
            above = [num(abs(c.numerator)), *(x for x in above if x != ONE)]
        below = [num(c.denominator)] if c.denominator != 1 else []
        if mpoly.as_number(q.below) is None:
            below.append(self._with_power(q.below))
        out = tidy(quotient(product(*above), product(*below)))
        return minus(out) if c < 0 else out

    def _with_power(self, p: MPoly) -> Expr:
        """``(\\pi^2 + 4)^2`` for ``\\pi^4 + 8\\pi^2 + 16``"""
        i = next(i for i in range(self.letters.size) if mpoly.degree(p, i) > 0)
        slope = {(*m[:i], m[i] - 1, *m[i + 1 :]): v * m[i] for m, v in p.items() if m[i]}
        base = mpoly.quotient(p, mpoly.gcd(p, slope, [WORK]))
        for k in range(2, 5):
            if (
                base is not None
                and mpoly.primitive(mpoly.power(base, k, self.letters.size))[1] == p
            ):
                return power(self._sum(mpoly.primitive(base)[1]), Int(k))
        return self._sum(p)

    def _sum(self, p: MPoly) -> Expr:
        order = sorted(p, key=lambda m: (sum(m), m), reverse=True)
        return total(*(self._term(m, p[m]) for m in order))

    def _term(self, m: tuple[int, ...], v: Fraction) -> Expr:
        c = num(abs(v))
        body = self._monomial(m) if any(m) else None
        out = c if body is None else body if c == ONE else product(c, body)
        return minus(out) if v < 0 else out

    def _monomial(self, m: tuple[int, ...]) -> Expr:
        return product(*(power(x, Int(n)) for x, n in zip(self.letters.names, m, strict=True) if n))


def has_pi(e: Expr) -> bool:
    return any(n == PI for _, n in e.walk())


def one_fraction(e: Expr) -> Expr | None:
    """``e`` as one fraction in lowest terms; ``None`` when it is another kind of number."""
    try:
        field = Field(Letters.of(e))
        return field.written(field.read(e))
    except (NotRationalError, TooLongError):
        return None


__all__ = ["has_pi", "one_fraction"]
