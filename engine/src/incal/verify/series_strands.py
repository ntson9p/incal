r"""The solution of a differential equation as a series, taken apart (ADR-0020 §5, P5.13).

``y = C_1\sum_{k=0}^{\infty} \frac{(-1)^k}{4^k (k!)^2} x^{2k} + C_2\left(\ldots\right) + O(x^6)``
is a sum of **strands**, ``front \cdot u^p (\ln u)^j`` with ``u = x - a`` and a front without
``x``, or the same times a series ``\sum_k t(k)\,u^{mk}``. Everything about them is exact:

* :func:`strands_of` reads a formula, :func:`without_order` takes ``O(x^6)`` off it;
* :func:`ratio_of` is the rational function ``\frac{t(k+1)}{t(k)}``, for terms made of
  polynomials, powers, factorials and products ``\prod_{j=1}^{k}(3j-1)``.
"""

from __future__ import annotations

import math
from collections.abc import Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.ir.build import add, frac, mul, neg, power
from incal.ir.nodes import (
    Add,
    Apply,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import exact_value
from incal.verify.intervals import UnsupportedError
from incal.verify.polynomial import read_polynomial

ONE: Final = Int(1)
ZERO: Final = Int(0)
ONE_POLY: Final[Poly] = (Fraction(1),)
MAX_STEP: Final = 24
"""The longest step ``a`` of ``(ak + b)!``."""
MAX_STRANDS: Final = 200


# -- rational functions of one letter --------------------------------------------------------------
@dataclass(frozen=True)
class Rational:
    """``\\frac{top}{below}``"""

    top: Poly
    below: Poly = ONE_POLY

    def __mul__(self, other: Rational) -> Rational:
        return Rational(poly.mul(self.top, other.top), poly.mul(self.below, other.below))

    def __add__(self, other: Rational) -> Rational:
        if self.below == other.below:
            return Rational(poly.add(self.top, other.top), self.below)
        top = poly.add(poly.mul(self.top, other.below), poly.mul(other.top, self.below))
        return Rational(top, poly.mul(self.below, other.below))

    def power(self, n: int) -> Rational:
        if n >= 0:
            return Rational(poly.power(self.top, n), poly.power(self.below, n))
        if not self.top:
            raise UnsupportedError("a division by 0")
        return Rational(poly.power(self.below, -n), poly.power(self.top, -n))

    def moved(self, by: int) -> Rational:
        """The function at ``k + by``."""
        return Rational(moved(self.top, by), moved(self.below, by)) if by else self


def moved(p: Poly, by: Fraction | int, step: int = 1) -> Poly:
    """``p(step \\cdot x + by)``"""
    out: Poly = ()
    line: Poly = poly.trim([Fraction(by), Fraction(step)])
    for c in reversed(p):
        out = poly.add(poly.mul(out, line), poly.trim([c]))
    return out


def rational_of(e: Expr, x: Sym) -> Rational:
    """``e`` as a quotient of polynomials in ``x`` with rational coefficients."""
    found = read_polynomial(e, x)
    if found is not None:
        return Rational(found)
    if isinstance(e, Neg):
        return Rational((Fraction(-1),)) * rational_of(e.arg, x)
    if isinstance(e, Add):
        out = Rational(())
        for t in e.terms:
            out += rational_of(t, x)
        return out
    if isinstance(e, Mul):
        out = Rational(ONE_POLY)
        for f in e.factors:
            out *= rational_of(f, x)
        return out
    if isinstance(e, Frac):
        return rational_of(e.num, x) * rational_of(e.den, x).power(-1)
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        if n is not None and n.denominator == 1 and abs(n) <= 40:
            return rational_of(e.base, x).power(int(n))
    raise UnsupportedError("not a rational function")


# -- the quotient of two neighbours ----------------------------------------------------------------
def ratio_of(t: Expr, k: Sym) -> Rational:
    """``\\frac{t(k+1)}{t(k)}``"""
    if t.free_of(k):
        return Rational(ONE_POLY)
    p = read_polynomial(t, k)
    if p is not None:
        return Rational(moved(p, 1), p)
    if isinstance(t, Neg):
        return ratio_of(t.arg, k)
    if isinstance(t, Mul):
        out = Rational(ONE_POLY)
        for f in t.factors:
            out *= ratio_of(f, k)
        return out
    if isinstance(t, Frac):
        return ratio_of(t.num, k) * ratio_of(t.den, k).power(-1)
    if isinstance(t, Pow):
        return _ratio_of_power(t, k)
    if isinstance(t, Apply) and t.fn == "factorial":
        a, b = whole_line(t.args[0], k)
        out = Rational(ONE_POLY)
        for i in range(1, a + 1):
            out *= Rational(poly.trim([Fraction(b + i), Fraction(a)]))
        return out
    if isinstance(t, Product) and t.lower.free_of(k) and not t.is_infinite:
        a, b = whole_line(t.upper, k)
        inner = rational_of(t.expr, t.var)
        out = Rational(ONE_POLY)
        for i in range(1, a + 1):
            out *= Rational(moved(inner.top, b + i, a), moved(inner.below, b + i, a))
        return out
    raise UnsupportedError("a term of another kind")


def _ratio_of_power(t: Pow, k: Sym) -> Rational:
    n = rational_value(t.exp)
    if n is not None and n.denominator == 1 and abs(n) <= 40:
        return ratio_of(t.base, k).power(int(n))
    base = rational_value(t.base)
    if base is None or not base:
        raise UnsupportedError("a power of another kind")
    line = read_polynomial(t.exp, k)
    if line is None or len(line) != 2 or line[1].denominator != 1 or abs(line[1]) > MAX_STEP:
        raise UnsupportedError("an exponent of another kind")
    return Rational((base ** int(line[1]),))


def whole_line(e: Expr, k: Sym) -> tuple[int, int]:
    """``(a, b)`` for ``ak + b`` with ``a \\ge 0``"""
    line = read_polynomial(e, k)
    if line is None or len(line) > 2 or any(c.denominator != 1 for c in line):
        raise UnsupportedError("not a line with whole coefficients")
    a = int(line[1]) if len(line) == 2 else 0
    if not 0 <= a <= MAX_STEP:
        raise UnsupportedError("a line that goes down")
    return a, int(line[0]) if line else 0


# -- strands ---------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Series:
    """``\\sum_{k=first}^{\\infty} t(k)\\,u^{step \\cdot k}``"""

    term: Expr
    k: Sym
    first: int
    step: int

    def value(self, k: int) -> Fraction:
        v = exact_value(self.term, {self.k: Fraction(k)})
        if v is None:
            raise UnsupportedError("a coefficient without a rational value")
        return v


@dataclass(frozen=True)
class Strand:
    """``front \\cdot u^{power} (\\ln u)^{logs}``, times the series if there is one"""

    front: Expr
    power: Fraction = Fraction(0)
    logs: int = 0
    series: Series | None = None

    def times(self, other: Strand) -> Strand:
        if self.series is not None and other.series is not None:
            raise UnsupportedError("a product of two series")
        return Strand(
            _product(self.front, other.front),
            self.power + other.power,
            self.logs + other.logs,
            self.series or other.series,
        )

    def upto(self, end: Fraction) -> Iterable[Strand]:
        """The strand without a series, as far as its powers are below ``end``."""
        if self.series is None:
            return (self,)
        out = []
        k = self.series.first
        while (p := self.power + self.series.step * k) < end:
            c = self.series.value(k)
            if c:
                out.append(Strand(scaled(self.front, c), p, self.logs))
            k += 1
        return out


def _product(a: Expr, b: Expr) -> Expr:
    return b if a == ONE else a if b == ONE else mul(a, b)


def scaled(e: Expr, c: Fraction) -> Expr:
    v = rational_value(e)
    return number(v * c) if v is not None else e if c == 1 else mul(number(c), e)


def number(q: Fraction) -> Expr:
    inner: Expr = Int(abs(q.numerator))
    if q.denominator != 1:
        inner = Frac(inner, Int(q.denominator))
    return neg(inner) if q < 0 else inner


@dataclass(frozen=True)
class Reader:
    """Reads formulas in ``u = x - at``."""

    x: Sym
    at: Expr

    def strands(self, e: Expr) -> tuple[Strand, ...]:
        out = self._read(e)
        if len(out) > MAX_STRANDS:
            raise UnsupportedError("a formula that is too long")
        return out

    def is_line(self, e: Expr) -> bool:
        """``e`` is ``x - at``."""
        if self.at == ZERO:
            return e == self.x
        if not isinstance(e, Add) or len(e.terms) != 2 or e.terms[0] != self.x:
            return False
        rest = e.terms[1]
        if rest == neg(self.at):
            return True
        a, b = rational_value(rest), rational_value(self.at)
        return a is not None and b is not None and a == -b

    def _read(self, e: Expr) -> tuple[Strand, ...]:
        if e.free_of(self.x):
            return () if rational_value(e) == 0 else (Strand(e),)
        if self.is_line(e):
            return (Strand(ONE, Fraction(1)),)
        if e == self.x:
            return (Strand(ONE, Fraction(1)), Strand(self.at))
        if isinstance(e, Neg):
            return tuple(replace(s, front=scaled(s.front, Fraction(-1))) for s in self._read(e.arg))
        if isinstance(e, Add):
            return tuple(s for t in e.terms for s in self._read(t))
        if isinstance(e, Mul):
            return self._multiplied([self._read(f) for f in e.factors])
        if isinstance(e, Frac):
            return self._multiplied([self._read(e.num), (self._power(e.den, Fraction(-1)),)])
        if isinstance(e, Pow):
            r = rational_value(e.exp)
            if r is None:
                raise UnsupportedError("a power with a letter")
            if r.denominator == 1 and 0 <= r <= 40:
                return self._multiplied([self._read(e.base)] * int(r))
            return (self._power(e.base, r),)
        if isinstance(e, Root):
            r = rational_value(e.index)
            if r is None or not r:
                raise UnsupportedError("a root with this index")
            return (self._power(e.radicand, 1 / r),)
        if isinstance(e, Apply) and e.fn == "ln" and self.is_line(e.args[0]):
            return (Strand(ONE, logs=1),)
        if isinstance(e, Sum) and e.is_infinite:
            return (self._series(e),)
        raise UnsupportedError("a formula that is no series")

    @staticmethod
    def _multiplied(parts: list[tuple[Strand, ...]]) -> tuple[Strand, ...]:
        out: tuple[Strand, ...] = (Strand(ONE),)
        for part in parts:
            out = tuple(a.times(b) for a in out for b in part)
            if len(out) > MAX_STRANDS:
                raise UnsupportedError("a formula that is too long")
        return out

    def _power(self, e: Expr, r: Fraction) -> Strand:
        """``e^r`` for a single power ``c u^p``"""
        found = self._read(e)
        if len(found) != 1 or found[0].series is not None or found[0].logs:
            raise UnsupportedError("a power of a sum")
        ((front, p),) = [(s.front, s.power) for s in found]
        if front != ONE:
            front = power(front, number(r))
        return Strand(front, p * r)

    def _series(self, e: Sum) -> Strand:
        first = rational_value(e.lower)
        if first is None or first.denominator != 1:
            raise UnsupportedError("a series with another start")
        term, step, p = self._term(e.expr, e.var)
        if step.denominator != 1 or not 1 <= step <= MAX_STEP:
            raise UnsupportedError("a series in other powers")
        return Strand(ONE, p, 0, Series(term, e.var, int(first), int(step)))

    def _term(self, e: Expr, k: Sym) -> tuple[Expr, Fraction, Fraction]:
        """``(t, m, p)`` for ``t(k)\\,u^{mk+p}``"""
        nothing = Fraction(0)
        if e.free_of(self.x):
            return e, nothing, nothing
        if self.is_line(e):
            return ONE, nothing, Fraction(1)
        if isinstance(e, Neg):
            t, m, p = self._term(e.arg, k)
            return neg(t), m, p
        if isinstance(e, Mul):
            parts = [self._term(f, k) for f in e.factors]
            ts = [t for t, _, _ in parts if t != ONE]
            t = mul(*ts) if len(ts) > 1 else ts[0] if ts else ONE
            return t, sum((m for _, m, _ in parts), nothing), sum((p for *_, p in parts), nothing)
        if isinstance(e, Frac):
            a, m, p = self._term(e.num, k)
            b, n, q = self._term(e.den, k)
            return a if b == ONE else frac(a, b), m - n, p - q
        if isinstance(e, Pow):
            t, m, p = self._term(e.base, k)
            line = read_polynomial(e.exp, k)
            if line is None or len(line) > 2 or m:
                raise UnsupportedError("a power of another kind in a series")
            c = line[1] if len(line) == 2 else nothing
            d = line[0] if line else nothing
            return ONE if t == ONE else power(t, e.exp), c * p, d * p
        raise UnsupportedError("a term of another kind in a series")


# -- where a series is about -----------------------------------------------------------------------
def without_order(e: Expr) -> tuple[Expr, Expr | None]:
    """The formula without ``O(x^6)``, and ``x^6``."""
    terms = e.terms if isinstance(e, Add) else (e,)
    ends = [t.args[0] for t in terms if isinstance(t, Apply) and t.fn == "O"]
    kept = [t for t in terms if not (isinstance(t, Apply) and t.fn == "O")]
    inside = [n for t in kept for _, n in t.walk() if isinstance(n, Apply) and n.fn == "O"]
    if len(ends) > 1 or inside:
        raise UnsupportedError("several orders")
    return add(*kept) if kept else ZERO, ends[0] if ends else None


def is_series(e: Expr) -> bool:
    """``e`` has an infinite series or an order ``O(x^6)`` in it."""
    return any(
        (isinstance(n, Sum) and n.is_infinite) or (isinstance(n, Apply) and n.fn == "O")
        for _, n in e.walk()
    )


def centre_of(e: Expr, x: Sym) -> Expr:
    """The place ``a`` for a series in powers of ``x - a``."""
    inside = [n.expr for _, n in e.walk() if isinstance(n, Sum) and n.is_infinite]
    inside += [n for _, n in e.walk() if isinstance(n, Apply) and n.fn == "O"]
    for part in inside:
        for _, n in part.walk():
            if isinstance(n, Pow) and not n.base.free_of(x):
                if n.base == x:
                    return ZERO
                terms = n.base.terms if isinstance(n.base, Add) else ()
                if len(terms) == 2 and terms[0] == x and terms[1].free_of(x):
                    rest = terms[1]
                    return rest.arg if isinstance(rest, Neg) else neg(rest)
    return ZERO


def limit_of(r: Rational) -> Fraction | None:
    """The limit of ``|r(k)|`` for ``k \\to \\infty``; ``None`` when it is infinite."""
    a, b = poly.degree(r.top), poly.degree(r.below)
    if a > b:
        return None
    return abs(r.top[-1] / r.below[-1]) if a == b else Fraction(0)


def pole_from(r: Rational, first: int) -> bool:
    """The function has no value at a whole number from ``first`` on, or this is not seen."""
    whole = poly.integer_coefficients(r.below)
    if len(whole) < 2:
        return not whole
    bound = 1 + max(abs(Fraction(c, whole[-1])) for c in whole[:-1])
    if bound > 10**4:
        return True
    return any(poly.value(r.below, Fraction(k)) == 0 for k in range(first, math.floor(bound) + 1))


def at_letters(e: Expr, values: dict[Sym, Fraction]) -> Expr:
    """``e`` with numbers for letters"""
    put: dict[Expr, Expr] = {s: number(v) for s, v in values.items()}
    return substitute(e, put)


__all__ = [
    "Rational",
    "Reader",
    "Series",
    "Strand",
    "at_letters",
    "centre_of",
    "is_series",
    "limit_of",
    "moved",
    "number",
    "pole_from",
    "ratio_of",
    "rational_of",
    "scaled",
    "without_order",
]
