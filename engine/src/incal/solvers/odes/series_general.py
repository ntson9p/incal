r"""The general term of a series from the quotient of two neighbours (P5.13).

``a_{k+3} = \frac{a_k}{(k+2)(k+3)}`` leads from ``a_0`` to ``a_3, a_6, …`` with the quotients
``\frac{1}{(3i+2)(3i+3)}`` for ``i = 0, 1, …``. Their product is

.. math:: a_{3k} = \frac{a_0}{3^k\,k!\,\prod_{j=1}^{k}(3j-1)}.

In general the quotient is ``L\frac{\prod(i+\alpha)}{\prod(i+\beta)}`` with rational ``\alpha,
\beta``, and the product of ``i + \alpha`` for ``i < k`` is written, whenever possible, with
factorials:

* ``1\cdot2\cdots k = k!`` and ``p(p+1)\cdots(p+k-1) = \frac{(k+p-1)!}{(p-1)!}``;
* ``\frac{1}{2}\cdot\frac{3}{2}\cdots = \frac{(2k)!}{4^k\,k!}``;
* ``\frac{1}{3}\cdot\frac{2}{3}\cdot\frac{4}{3}\cdots = \frac{(3k)!}{27^k\,k!}``, and in the
  same way for quarters;
* else as ``\prod_{j=1}^{k}(3j-1)``."""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import prod
from typing import Final

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Pow, Product, Sym

MAX_FACTORS: Final = 2
"""The most linear factors behind one product sign."""
MAX_BASE: Final = 10**6
ONE: Final = Fraction(1)
HALF: Final = Fraction(1, 2)


@dataclass(frozen=True)
class Quotient:
    """``factor \\cdot \\frac{\\prod(i + \\alpha)}{\\prod(i + \\beta)}``"""

    factor: Fraction
    above: tuple[Fraction, ...] = ()
    below: tuple[Fraction, ...] = ()

    @property
    def ends(self) -> int | None:
        """The first ``i`` with the quotient 0: the series is a polynomial."""
        zeros = [-int(a) for a in self.above if a.denominator == 1 and a <= 0]
        return min(zeros, default=None)

    @property
    def limit(self) -> Fraction | None:
        """The limit of its size, ``None`` when it is infinite."""
        gap = len(self.above) - len(self.below)
        return None if gap > 0 else abs(self.factor) if gap == 0 else Fraction(0)


def quotient_of(top: Poly, below: Poly) -> Quotient | None:
    """``\\frac{top(i)}{below(i)}`` with its factors, when all of them are linear"""
    found = []
    for p in (top, below):
        roots, rest = [], p
        for r in poly.rational_roots(p) or ():
            while len(rest) > 1 and not poly.value(rest, r):
                rest = poly.divide(rest, (-r, ONE))[0]
                roots.append(-r)
        if len(rest) != 1:
            return None
        found.append((rest[0], roots))
    (a, up), (b, down) = found
    for r in list(up):
        if r in down:
            up.remove(r)
            down.remove(r)
    return Quotient(a / b, tuple(sorted(up)), tuple(sorted(down)))


@dataclass
class _Term:
    """The product of the quotients, part by part, each with its exponent."""

    number: Fraction = ONE
    base: Fraction = ONE
    """``base^k``"""
    factorials: Counter[tuple[int, int]] = field(default_factory=Counter)
    """``(ak + b)!``"""
    lines: Counter[tuple[int, int]] = field(default_factory=Counter)
    """``ak + b``"""
    products: Counter[Fraction] = field(default_factory=Counter)
    """``\\prod_{i<k}(i + r)``"""

    def rising(self, r: Fraction, e: int) -> None:
        """``(\\prod_{i<k}(i + r))^e``"""
        while r < 0:  # (r)_k = (r+1)_k r/(k + r)
            self.line(r, -e)
            self.number *= r**e
            r += 1
        if r.denominator > 2:
            self.products[r] += e
            return
        first = HALF if r.denominator == 2 else ONE
        while r > first:  # (r)_k = (r-1)_k (k + r - 1)/(r - 1)
            r -= 1
            self.line(r, e)
            self.number /= r**e
        if r == ONE:
            self.factorials[1, 0] += e
            return
        self.factorials[2, 0] += e
        self.factorials[1, 0] -= e
        self.base /= Fraction(4) ** e

    def line(self, r: Fraction, e: int) -> None:
        """``(k + r)^e``"""
        self.lines[r.denominator, r.numerator] += e
        self.number /= Fraction(r.denominator) ** e

    def whole_sets(self) -> None:
        """``\\frac{1}{3}`` and ``\\frac{2}{3}`` together give ``\\frac{(3k)!}{27^k k!}``."""
        for q, parts, over, base in ((3, (1, 2), 1, 27), (4, (1, 3), 2, 64)):
            for e in (1, -1):
                while True:
                    own = [self._of_class(Fraction(p, q), e) for p in parts]
                    if any(r is None for r in own):
                        break
                    for r in own:
                        assert r is not None
                        self.products[r] -= e
                        low = r - int(r)
                        while r > low:
                            r -= 1  # noqa: PLW2901 - down to the first one
                            self.line(r, e)
                            self.number /= r**e
                    self.factorials[q, 0] += e
                    self.factorials[over, 0] -= e
                    self.base /= Fraction(base) ** e

    def _of_class(self, low: Fraction, e: int) -> Fraction | None:
        found = [r for r, n in self.products.items() if n * e > 0 and (r - low).denominator == 1]
        return min((r for r in found if r > 0), default=None)

    def absorb(self) -> None:
        """``(2k)!(2k+1) = (2k+1)!`` and ``\\frac{k+1}{(k+1)!} = \\frac{1}{k!}``"""
        again = True
        while again:
            again = False
            for (a, b), n in sorted(self.lines.items()):
                for (c, d), m in sorted(self.factorials.items()):
                    if not n or not m or a != c:
                        continue
                    grows, falls = n * m > 0 and b == d + 1, n * m < 0 and b == d and b > 0
                    if not (grows or falls):
                        continue
                    sign = 1 if n > 0 else -1
                    self.lines[a, b] -= sign
                    self.factorials[c, d] -= sign if grows else -sign
                    self.factorials[c, d + (1 if grows else -1)] += sign if grows else -sign
                    again = True
                    break
                if again:
                    break
            if not again:
                again = self._halves()

    def _halves(self) -> bool:
        """``(2k+2) \\cdot k! = 2(k+1)!`` with a factorial of the other kind"""
        for (a, b), n in sorted(self.lines.items()):
            if a == 1 and n and self.factorials[2, 2 * b - 1] * n > 0:
                sign = 1 if n > 0 else -1
                self.lines[a, b] -= sign
                self.factorials[2, 2 * b - 1] -= sign
                self.factorials[2, 2 * b] += sign
                self.number /= Fraction(2) ** sign
                return True
        return False


def _pairs(t: _Term, above: list[Fraction], below: list[Fraction]) -> None:
    """``\\frac{\\prod(i + r + 1)}{\\prod(i + r)} = \\frac{k + r}{r}``"""
    for a in sorted(above):
        same = [b for b in below if (a - b).denominator == 1]
        if not same:
            continue
        b = min(same, key=lambda r: (abs(a - r), r))
        above.remove(a)
        below.remove(b)
        low, high, e = (b, a, 1) if a > b else (a, b, -1)
        while low < high:
            t.line(low, e)
            t.number /= low**e
            low += 1


def product_term(
    q: Quotient, k: Sym, j: Sym, x: Expr | None = None, first: Fraction = ONE
) -> Expr | None:
    """``first`` times the quotients for ``i = 0, …, k-1`` as an expression in ``k``, with the
    power ``x`` among the factors. ``j`` counts behind a product sign. ``None`` when no short
    form is found."""
    if q.ends is not None or any(b.denominator == 1 and b <= 0 for b in q.below):
        return None
    t = _Term(first, q.factor)
    above, below = list(q.above), list(q.below)
    _pairs(t, above, below)
    for r in above:
        t.rising(r, 1)
    for r in below:
        t.rising(r, -1)
    t.whole_sets()
    t.absorb()
    return _written(t, k, j, x)


def _written(t: _Term, k: Sym, j: Sym, x: Expr | None) -> Expr | None:
    top: list[Expr] = []
    below: list[Expr] = []
    base = t.base / prod((r.denominator**n for r, n in t.products.items() if n > 0), start=1)
    base *= prod((r.denominator**-n for r, n in t.products.items() if n < 0), start=1)
    if max(abs(base.numerator), base.denominator) > MAX_BASE:
        return None
    if base < 0:
        top.append(Pow(neg(num(1)), k if t.number > 0 else add(k, num(1))))
    for side, number, b in (
        (top, abs(t.number.numerator), abs(base.numerator)),
        (below, t.number.denominator, base.denominator),
    ):
        more = 0  # 2 \cdot 2^k = 2^{k+1}
        while b > 1 and number % b == 0:
            number, more = number // b, more + 1  # noqa: PLW2901 - what is left of it
        if b > 1:
            side.append(Pow(num(b), line(1, more, k)))
        if number > 1:
            side.insert(0, num(number))
    for (a, b), n in sorted(t.lines.items()):
        if n:
            (top if n > 0 else below).append(_power(line(a, b, k), abs(n)))
    for (a, b), n in sorted(t.factorials.items()):
        if n:
            (top if n > 0 else below).append(_power(Apply("factorial", (line(a, b, k),)), abs(n)))
    for side, sign in ((top, 1), (below, -1)):
        own = sorted((r, abs(n)) for r, n in t.products.items() if n * sign > 0)
        if sum(n for _, n in own) > MAX_FACTORS:
            return None
        if own:
            parts = [_power(line(r.denominator, r.numerator - r.denominator, j), n) for r, n in own]
            side.append(Product(_product(parts), j, num(1), k))
    if x is not None:
        top.append(x)
    above = _product(top)
    out = Frac(above, _product(below)) if below else above
    return neg(out) if t.number < 0 < base else out


def _product(parts: Sequence[Expr]) -> Expr:
    return mul(*parts) if len(parts) > 1 else parts[0] if parts else num(1)


def _power(e: Expr, n: int) -> Expr:
    return e if n == 1 else Pow(e, Int(n))


def line(a: int, b: int, k: Sym) -> Expr:
    """``ak + b``"""
    if not a:
        return num(b)
    first: Expr = k if a == 1 else mul(num(a), k)
    if not b:
        return first
    return add(first, num(b)) if b > 0 else Add((first, neg(num(-b))))


def value_of(q: Quotient, count: int) -> Fraction:
    """The product of the first ``count`` quotients."""
    out = ONE
    for i in range(count):
        out *= q.factor
        out *= prod((i + a for a in q.above), start=ONE)
        out /= prod((i + b for b in q.below), start=ONE)
    return out


__all__ = ["Quotient", "line", "product_term", "quotient_of", "value_of"]
