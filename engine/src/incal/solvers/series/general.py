r"""The general term of a series, read as ``c \cdot r^n \cdot
\frac{P(n)}{Q(n)}`` times factorials, binomial coefficients or a sine.

The known series are recognised from these parts (:mod:`.known`), so
``\frac{(-1)^n \pi^{2n}}{6^{2n} (2n)!}`` and ``\frac{(-\pi^2/36)^n}{(2n)!}``
are the same series to them.
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.algebra import poly
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import Apply, Expr, Int, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.series.numbers import surd, surd_expr
from incal.solvers.series.terms import factors_of, linear, tidy_term
from incal.verify.polynomial import read_polynomial
from incal.verify.tendency import sign_at

ONE: Final[poly.Poly] = (Fraction(1),)
MAX_EXPANDED: Final = 6
"""``(2n+5)!`` is written ``(2n)!`` times at most so many factors."""


@dataclass(frozen=True, slots=True)
class General:
    """``c r^n \\frac{P(n)}{Q(n)}`` times ``others``."""

    c: Expr
    r: Expr
    top: poly.Poly
    below: tuple[tuple[poly.Poly, int], ...]
    """The factors of ``Q``, with whole coefficients without a common
    divisor, and their exponents."""
    factorials: tuple[tuple[int, int, int], ...]
    """``(a, b, k)`` for ``((an + b)!)^k``."""
    waves: tuple[tuple[str, Expr], ...]
    """``(\\sin, \\theta)`` for ``\\sin(\\theta n)``."""

    @property
    def is_rational(self) -> bool:
        return not self.factorials and not self.waves

    @property
    def is_constant_top(self) -> bool:
        return len(self.top) == 1

    @property
    def base(self) -> tuple[int, int, int] | None:
        """``(a, b, p)`` when ``Q = (an + b)^p`` and ``P`` is 1."""
        if len(self.below) != 1 or not self.is_constant_top:
            return None
        (p, k) = self.below[0]
        return (int(p[1]), int(p[0]), k) if len(p) == 2 else None

    def denominator(self) -> poly.Poly:
        out = ONE
        for p, k in self.below:
            out = poly.mul(out, poly.power(p, k))
        return out


def read_general(a: Expr, n: Sym) -> General | None:
    """``a`` in this form, or ``None``."""
    found = factors_of(a)
    if found is None:
        return None
    coef, factors = found
    fixed: list[Expr] = []
    ratio: list[Expr] = []
    top = ONE
    below: list[tuple[poly.Poly, int]] = []
    factorials: list[tuple[int, int, int]] = []
    waves: list[tuple[str, Expr]] = []
    for base, exp in factors:
        if exp.free_of(n) and base.free_of(n):
            fixed.append(power(base, exp))
            continue
        if base.free_of(n):
            line = linear(exp, n)
            if line is None:
                return None
            ratio.append(power(base, num(line[0])))
            fixed.append(power(base, num(line[1])))
            continue
        k = rational_value(exp)
        if k is None or k.denominator != 1:
            return None
        if isinstance(base, Apply):
            if not _function(base, n, int(k), factorials, waves):
                return None
            continue
        p = read_polynomial(base, n)
        if p is None:
            return None
        whole = tuple(Fraction(c) for c in poly.integer_coefficients(p))
        if whole[-1] < 0:
            whole = tuple(-c for c in whole)
        coef *= (p[-1] / whole[-1]) ** int(k)
        if k > 0:
            top = poly.mul(top, poly.power(whole, int(k)))
        else:
            below.append((whole, int(-k)))
    c = tidy_term(mul(num(coef), *fixed))
    return General(c, tidy_term(mul(*ratio)), top, tuple(below), tuple(factorials), tuple(waves))


def _function(
    e: Apply,
    n: Sym,
    k: int,
    factorials: list[tuple[int, int, int]],
    waves: list[tuple[str, Expr]],
) -> bool:
    """Adds a factorial, a binomial coefficient or a sine to the lists."""
    if e.fn == "factorial":
        line = linear(e.args[0], n)
        if line is None or any(v.denominator != 1 for v in line):
            return False
        factorials.append((int(line[0]), int(line[1]), k))
        return True
    if e.fn == "binomial":
        high, low = (linear(u, n) for u in e.args)
        if high is None or low is None:
            return False
        rest = (high[0] - low[0], high[1] - low[1])
        if any(v.denominator != 1 for v in (*high, *low)):
            return False
        for (a, b), sign in ((high, k), (low, -k), (rest, -k)):
            if a:
                factorials.append((int(a), int(b), sign))
            elif b not in (0, 1):
                return False
        return True
    if e.fn in ("sin", "cos") and k == 1:
        p = tidy_term(e.args[0])
        theta = tidy_term(mul(p, Pow(n, Int(-1))))
        if not theta.free_of(n):
            return False
        waves.append((e.fn, theta))
        return True
    return False


def power(base: Expr, exp: Expr) -> Expr:
    k = rational_value(exp)
    if k == 1:
        return base
    if k == 0:
        return Int(1)
    if k is not None and k.numerator == 1:
        return Root(base, num(Fraction(k.denominator)))
    return Pow(base, exp)


# -- numbers ----------------------------------------------------------------------------------
_N: Final = Sym("n")

_SAMPLE: Final[ContextVar[Mapping[Expr, Expr] | None]] = ContextVar("sample", default=None)
"""Numbers for the letters of a power series, positive and inside its
interval of convergence. They choose the form of the known series: ``\\sum
\\frac{(-x)^n}{n}`` has alternating signs for them. That the value found
holds for the other numbers ``x`` too is up to the verifier."""


@contextmanager
def sampled(values: Mapping[Expr, Expr]) -> Iterator[None]:
    """:func:`sign` and :func:`compared` with these numbers for letters."""
    token = _SAMPLE.set(values)
    try:
        yield
    finally:
        _SAMPLE.reset(token)


def at_sample(e: Expr) -> Expr:
    """``e`` with the numbers of :func:`sampled` for its letters."""
    values = _SAMPLE.get()
    return e if values is None or not e.free_symbols() else substitute(e, values)


def sign(c: Expr) -> int | None:
    """The sign of a number."""
    return sign_at(at_sample(c), _N, 1)


def size(c: Expr) -> Expr:
    """``|c|`` without the bars."""
    return tidy_term(neg(c)) if sign(c) == -1 else c


def compared(c: Expr, v: int) -> int | None:
    """The sign of ``c - v``."""
    return sign(add(c, num(Fraction(-v))))


def square_root(c: Expr) -> Expr:
    """``\\sqrt{c}`` for ``c > 0``, factor by factor: ``\\frac{\\pi}{6}`` for
    ``\\frac{\\pi^2}{36}``."""
    found = factors_of(c)
    if found is None:
        return tidy_term(Root(c, Int(2)))
    coef, factors = found
    root = surd(Root(num(coef), Int(2)))
    parts: list[Expr] = [Root(num(coef), Int(2)) if root is None else surd_expr(root)]
    for base, exp in factors:
        k = rational_value(exp)
        parts.append(power(base, num(k / 2)) if k is not None else Root(power(base, exp), Int(2)))
    return tidy_term(mul(*parts))


# -- factorials -------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Central:
    """``\\binom{2n}{n}^k`` with ``k = \\pm 1``, times a rational function."""

    k: int
    top: poly.Poly
    below: tuple[tuple[poly.Poly, int], ...]


def central(g: General) -> Central | None:
    """The factorials of ``g`` as a central binomial coefficient:
    ``\\frac{(n!)^2}{(2n+1)!} = \\frac{1}{(2n+1) \\binom{2n}{n}}``."""
    powers = {1: 0, 2: 0}
    top, below = g.top, list(g.below)
    for a, b, k in g.factorials:
        if a not in powers or abs(b) > MAX_EXPANDED:
            return None
        powers[a] += k
        lines = [(Fraction(b + 1 + i if b < 0 else i + 1), Fraction(a)) for i in range(abs(b))]
        above = (k > 0) == (b > 0)
        for line in lines:
            if above:
                top = poly.mul(top, poly.power(line, abs(k)))
            else:
                below.append((line, abs(k)))
    if (powers[1], powers[2]) not in ((-2, 1), (2, -1)):
        return None
    return Central(powers[2], top, tuple(below))


__all__ = [
    "ONE",
    "Central",
    "General",
    "at_sample",
    "central",
    "compared",
    "power",
    "read_general",
    "sampled",
    "sign",
    "size",
    "square_root",
]
