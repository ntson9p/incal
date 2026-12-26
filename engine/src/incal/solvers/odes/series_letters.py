r"""Power series with letters as coefficients (P5.13).

``y = 1 + a_2x^2 + a_3x^3 + \ldots`` in ``\sin(xy)`` gives ``x + (a_2 - \frac16)x^3 + \ldots``.
A coefficient is a polynomial in the unknown ``a_k``, with numbers or expressions in the
constants ``C`` as factors. A function of a series is

.. math:: f(c + w) = \sum_k \frac{f^{(k)}(c)}{k!}\,w^k,

where ``w`` has no constant term, and ``c`` has no unknown letters in it."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from math import factorial
from typing import Final

from incal.algebra.values import one_root
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.common import ONE, ZERO, neat, product, quotient, size, total
from incal.solvers.odes.series_linear import NoSeriesError, times, with_minus
from incal.solvers.odes.waves import worked
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.real_values import undefined_at

MAX_NUMBER: Final = 90
"""A coefficient with more parts is not worked out."""


class TooLongError(NoSeriesError):
    """A coefficient that nobody would write down"""


type Number = Fraction | Expr
type Letter = tuple[str, int]
"""``("a", 2)`` for ``a_2``"""
type Monomial = tuple[Letter, ...]
type Factor = Mapping[Monomial, Number]
"""``a_2 - \\frac16`` as ``{(a_2): 1, (): -\\frac16}``"""


def number_of(e: Expr) -> Number:
    v = rational_value(e)
    return e if v is None else v


def expr_of(v: Number) -> Expr:
    return num(v) if isinstance(v, Fraction) else v


def _worked(e: Expr) -> Number:
    found = worked(e)
    found = one_root(found) or found
    if size(found) > MAX_NUMBER:
        raise TooLongError
    return number_of(found)


def plus(a: Number, b: Number) -> Number:
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return a + b
    if a == 0 or b == 0:
        return b if a == 0 else a
    return _worked(total(expr_of(a), expr_of(b)))


def by(a: Number, b: Number) -> Number:
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return a * b
    if a in {0, 1} or b in {0, 1}:
        return Fraction(0) if 0 in {a, b} else b if a == 1 else a
    return _worked(product(expr_of(a), expr_of(b)))


def _sum(parts: Sequence[Factor]) -> Factor:
    out: dict[Monomial, Number] = {}
    for p in parts:
        for m, c in p.items():
            out[m] = plus(out[m], c) if m in out else c
    return {m: c for m, c in out.items() if c != 0}


def _product(a: Factor, b: Factor) -> Factor:
    rows = [{tuple(sorted((*m, *n))): by(c, d)} for m, c in a.items() for n, d in b.items()]
    return _sum(rows)


def constant_of(f: Factor) -> Number | None:
    """The number a factor is, if there are no letters in it"""
    if not f:
        return Fraction(0)
    return f[()] if len(f) == 1 and () in f else None


@dataclass(frozen=True)
class Row:
    """``\\sum_i c_i u^{v+i}``, known below the power ``end``"""

    v: int
    c: tuple[Factor, ...]

    @property
    def end(self) -> int:
        return self.v + len(self.c)

    def at(self, k: int) -> Factor:
        return self.c[k - self.v] if self.v <= k < self.end else {}


def _made(v: int, c: Sequence[Factor]) -> Row:
    first = next((i for i, f in enumerate(c) if f), len(c))
    return Row(v + first, tuple(c[first:]))


@dataclass(frozen=True)
class Taylor:
    """``f(t) = \\sum_k \\frac{f^{(k)}(c)}{k!}(t - c)^k``"""

    f: Expr
    t: Sym
    start: Expr
    numbers: tuple[Number, ...]


@dataclass
class Series:
    """Reads expressions in ``x`` and functions of ``x`` as series in ``u = x - at``."""

    x: Sym
    at: Expr
    size: int
    known: dict[Expr, Row]
    used: dict[Expr, Taylor] = field(default_factory=dict)
    """Taylor's formula for the functions, by where they stand"""

    def __post_init__(self) -> None:
        self.nothing = Row(10**6, ())
        rest: list[Factor] = [{} for _ in range(self.size - 1)]
        start = number_of(self.at)
        first: Factor = {(): start} if start != 0 else {}
        self.known[self.x] = _made(0, [first, {(): Fraction(1)}, *rest[1:]])

    def number(self, c: Number) -> Row:
        if c == 0:
            return self.nothing
        return Row(0, ({(): c}, *({} for _ in range(self.size - 1))))

    def of(self, e: Expr) -> Row:
        if e not in self.known:
            self.known[e] = self._read(e)
        return self.known[e]

    def moves(self, e: Expr) -> bool:
        """``x`` or a function of ``x`` is in ``e``"""
        return any(not e.free_of(s) for s in self.known if isinstance(s, Sym))

    def _read(self, e: Expr) -> Row:
        if not self.moves(e):
            return self.number(number_of(neat(e)))
        if isinstance(e, Neg):
            return self.scaled(self.of(e.arg), Fraction(-1))
        if isinstance(e, Add):
            return self.add([self.of(t) for t in e.terms])
        if isinstance(e, Mul):
            out = self.of(e.factors[0])
            for f in e.factors[1:]:
                out = self.times(out, self.of(f))
            return out
        if isinstance(e, Frac):
            return self.times(self.of(e.num), self.inverse(self.of(e.den), e))
        t = Sym("t")
        if isinstance(e, Root) and not self.moves(e.index):
            return self.function(Root(t, e.index), t, self.of(e.radicand), e)
        if isinstance(e, Pow):
            return self._power(e, t)
        if isinstance(e, Apply) and not any(self.moves(a) for a in e.args[:-1]):
            return self.function(Apply(e.fn, (*e.args[:-1], t)), t, self.of(e.args[-1]), e)
        raise NoSeriesError

    def _power(self, e: Pow, t: Sym) -> Row:
        if not self.moves(e.base):
            return self.function(Pow(e.base, t), t, self.of(e.exp), e)
        if self.moves(e.exp):  # x^x = e^{x \ln x}
            inner = product(e.exp, Apply("ln", (e.base,)))
            return self.of(Pow(Const(ConstKind.E), inner))
        n = rational_value(e.exp)
        inside = self.of(e.base)
        if n is not None and n.denominator == 1 and abs(n) <= 2 * self.size:
            out = self.number(Fraction(1))
            for _ in range(abs(int(n))):
                out = self.times(out, inside)
            return out if n >= 0 else self.inverse(out, e)
        return self.function(Pow(t, e.exp), t, inside, e)

    # -- arithmetic --------------------------------------------------------------------
    def add(self, rows: Sequence[Row]) -> Row:
        real = [r for r in rows if r is not self.nothing]
        if not real:
            return self.nothing
        v, end = min(r.v for r in real), min(r.end for r in real)
        return _made(v, [_sum([r.at(k) for r in real]) for k in range(v, max(v, end))])

    def scaled(self, a: Row, c: Number) -> Row:
        if a is self.nothing or c == 0:
            return self.nothing
        return Row(a.v, tuple({m: by(d, c) for m, d in f.items()} for f in a.c))

    def times(self, a: Row, b: Row) -> Row:
        if a is self.nothing or b is self.nothing:
            return self.nothing
        n = min(len(a.c), len(b.c))
        rows = [_sum([_product(a.c[i], b.c[k - i]) for i in range(k + 1)]) for k in range(n)]
        return _made(a.v + b.v, rows)

    def inverse(self, a: Row, of: Expr) -> Row:
        if a is self.nothing or not a.c:
            raise NoSeriesError
        t = Sym("t")
        found = self.function(Frac(ONE, t), t, Row(0, a.c), of)
        if a.v:
            del self.used[of]
        return Row(found.v - a.v, found.c)

    def function(self, f: Expr, t: Sym, u: Row, of: Expr) -> Row:
        """``f(u)`` by Taylor's formula at the value of ``u``"""
        if u.v < 0 or (u is not self.nothing and not u.c and u.v == 0):
            raise NoSeriesError
        start = constant_of(u.at(0)) if u is not self.nothing else Fraction(0)
        if start is None:
            raise NoSeriesError
        many = self.size if u is self.nothing else u.end
        rest = self.nothing if u is self.nothing else _made(1, [u.at(k) for k in range(1, many)])
        numbers = rates(f, t, expr_of(start))
        seen = [next(numbers)]
        out = self.number(seen[0])
        if rest is self.nothing:
            return out
        power, k = self.number(Fraction(1)), 0
        parts = [out, Row(many, ())]
        while (k + 1) * max(rest.v, 1) < many:
            k += 1
            power = self.times(power, rest)
            seen.append(by(next(numbers), Fraction(1, factorial(k))))
            parts.append(self.scaled(power, seen[-1]))
        self.used[of] = Taylor(f, t, expr_of(start), tuple(seen))
        return self.add(parts)


def rates(f: Expr, t: Sym, at: Expr) -> Iterator[Number]:
    """``f(c), f'(c), f''(c), …``, which must all have values"""
    k = 0
    while True:
        try:
            if undefined_at(f, {t: at}) is not None:
                raise NoSeriesError
            yield _worked(substitute(f, {t: at}))
            f = neat(derivative(f, t))
        except UnsupportedError:
            raise NoSeriesError from None
        k += 1


# -- written down ----------------------------------------------------------------------------------
def in_front(c: Number, e: Expr) -> Expr:
    """``\\frac{a_2\\sin 1}{2}``, one fraction"""
    if isinstance(c, Fraction):
        return times(c, e)
    if isinstance(c, Neg):
        return with_minus(in_front(c.arg, e))
    if isinstance(c, Frac):
        return quotient(e if c.num == ONE else product(c.num, e), c.den)
    return product(c, e)


def shown(f: Factor, name: Callable[[Letter], Expr]) -> Expr:
    """``a_2 - \\frac{1}{6}``: the letters first, the ones with a high index before"""
    terms = []
    order = sorted(f, key=lambda m: (not m, len(m), [(s, -k) for s, k in reversed(m)]))
    for m in order:
        letters: list[Expr] = []
        for one in dict.fromkeys(m):
            n = m.count(one)
            letters.append(name(one) if n == 1 else Pow(name(one), Int(n)))
        c = f[m]
        terms.append(in_front(c, product(*letters) if letters else ONE))
    positive = [e for e in terms if not isinstance(e, Neg)]
    return total(*positive, *(e for e in terms if isinstance(e, Neg))) if terms else ZERO


__all__ = [
    "Factor",
    "Letter",
    "Monomial",
    "Number",
    "Row",
    "Series",
    "Taylor",
    "TooLongError",
    "by",
    "constant_of",
    "expr_of",
    "in_front",
    "number_of",
    "plus",
    "rates",
    "shown",
]
