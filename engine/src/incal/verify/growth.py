r"""How a sequence grows: exact expansions as ``n \to \infty`` over the
whole numbers.

``\frac{\sqrt{n+1}}{n^2 \ln n}`` becomes ``n^{-3/2}(\ln n)^{-1} +
\frac{1}{2} n^{-5/2}(\ln n)^{-1} + O(\dots)``: a sum of constants
(:mod:`incal.verify.constants`) times **monomials**, the largest first, and
a bound for the rest. The first term decides the limit of the sequence, its
sign from some ``n`` on, and whether the series of a sequence with one sign
converges (:func:`summable`).

**Monomials** are ``e^{E}`` for a finite sum ``E`` of constants times
infinite monomials: ``n = e^{\ln n}``, ``2^n = e^{n \ln 2}``, ``n^n =
e^{n \ln n}``, ``(\ln n)^{\ln n} = e^{\ln n \ln\ln n}``. Two of them are
compared by the first term of the difference of their ``E``, which is a
comparison of smaller monomials.

**Functions** are expanded by their Taylor series where the argument tends
to a constant, and at infinity by ``\ln(cm(1+\epsilon)) = \ln c + \ln m +
\ln(1+\epsilon)``, ``\arctan u = \frac{\pi}{2} - \arctan\frac{1}{u}``, and
Stirling's series for ``u!``. A power with an exponent that is not constant
is ``e^{v \ln u}``.

**Whole numbers.** ``(-1)^n``, ``\cos\frac{n\pi}{3}`` and
``(-1)^{n(n+1)/2}`` repeat. A sequence with such parts is expanded on each
class ``n = Pm + j`` on its own (:func:`classes`).

Every operation keeps the first few terms; when they cancel, the work is
done again with more. An expression outside this class (``\sin n``, an
unknown function) raises :class:`UnsupportedError`; :mod:`incal.verify.waves`
reads some of them.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from functools import cmp_to_key, lru_cache
from math import lcm
from typing import Any, Final

import mpmath

from incal.algebra import poly
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Expr,
    Frac,
    Int,
    Limit,
    Mul,
    Neg,
    Pow,
    Product,
    Rat,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.constants import (
    ONE,
    PI,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    arctangent,
    exponential,
    inverse,
    logarithm,
    of,
    power,
    sine_cosine,
    special,
)
from incal.verify.polynomial import interpolate, read_polynomial

TERMS: Final = (5, 10, 20)
"""How many terms are kept; the next number when the first ones cancel."""
MAX_WORK: Final = 60_000
"""Products of terms in one expansion."""
MAX_PERIOD: Final = 48


class MoreTermsError(Exception):
    """The terms that were kept cancel, so more are needed."""


class OscillationError(UnsupportedError):
    """``\\sin n``: no expansion on any class of whole numbers."""


# -- monomials ---------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Mono:
    """``e^E``, with the terms of ``E`` from the largest on."""

    log: tuple[tuple[Mono, Num], ...]
    depth: int = 0
    """Not 0 for ``\\ln\\ln\\ln\\ln n``, whose own logarithm is not used."""
    code: int = field(init=False, compare=False, repr=False)
    """The hash, worked out once: a monomial is looked up very often, and each
    has others inside."""

    def __post_init__(self) -> None:
        object.__setattr__(self, "code", hash((self.log, self.depth)))

    def __hash__(self) -> int:
        return self.code


UNIT: Final = Mono(())
_LAST: Final = Mono((), 1)
"""``\\ln\\ln\\ln\\ln n``: smaller than every other infinite monomial."""


def _up(m: Mono) -> Mono:
    return Mono(((m, ONE),))


_L3: Final = _up(_LAST)
_L2: Final = _up(_L3)
_L1: Final = _up(_L2)
N: Final = _up(_L1)
LAST: Final = _LAST
LOGARITHMS: Final = (_L1, _L2, _L3)
"""``\\ln n``, ``\\ln\\ln n``, ``\\ln\\ln\\ln n``."""


@lru_cache(maxsize=1 << 16)
def compare(a: Mono, b: Mono) -> int:
    """1 when ``a`` is larger than ``b`` from some ``n`` on without bound,
    -1 when it is smaller, 0 when they are the same."""
    if a == b:
        return 0
    if _LAST in {a, b}:
        other = b if a == _LAST else a
        size = direction(other) if other != UNIT else 0
        ahead = -1 if size > 0 else 1  # an infinite one is larger than _LAST
        return ahead if a == _LAST else -ahead
    leading = _combined(a.log, b.log, -1)
    return leading[0][1].sign() if leading else 0


def direction(m: Mono) -> int:
    """1 for a monomial that grows without bound, -1 for one that tends to
    0, 0 for 1."""
    if m == _LAST:
        return 1
    return m.log[0][1].sign() if m.log else 0


def _combined(
    a: tuple[tuple[Mono, Num], ...], b: tuple[tuple[Mono, Num], ...], sign: int
) -> tuple[tuple[Mono, Num], ...]:
    found = dict(a)
    for m, c in b:
        found[m] = found.get(m, ZERO) + (c if sign > 0 else -c)
    kept = [(m, c) for m, c in found.items() if not c.is_nothing]
    return tuple(sorted(kept, key=_decreasing))


def _by_size(p: tuple[Mono, Num], q: tuple[Mono, Num]) -> int:
    return compare(q[0], p[0])


_decreasing = cmp_to_key(_by_size)


@lru_cache(maxsize=1 << 16)
def times(a: Mono, b: Mono) -> Mono:
    if _LAST in {a, b}:
        a, b = (_raised(m) if m == _LAST else m for m in (a, b))
    return Mono(_combined(a.log, b.log, 1))


def _raised(_m: Mono) -> Mono:
    raise UnsupportedError("too many logarithms inside each other")


def to_power(m: Mono, r: Num) -> Mono:
    if r == ZERO or m == UNIT:
        return UNIT
    if m == _LAST:
        return _raised(m)
    return Mono(tuple((g, c * r) for g, c in m.log))


def larger(a: Mono | None, b: Mono | None) -> Mono | None:
    if a is None or b is None:
        return b if a is None else a
    return a if compare(a, b) >= 0 else b


# -- expansions ----------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Series:
    """The terms from the largest on, and a monomial that bounds the rest up
    to a constant factor (``None``: there is no rest)."""

    terms: tuple[tuple[Num, Mono], ...]
    rest: Mono | None = None
    size: Any = None
    """The constant factor of that bound, when it is known
    (:mod:`incal.verify.bounded`)."""

    @property
    def is_zero(self) -> bool:
        return not self.terms and self.rest is None

    @property
    def leading(self) -> tuple[Num, Mono]:
        """The first term; its coefficient is known not to be 0."""
        if not self.terms:
            raise MoreTermsError
        self.terms[0][0].settled()
        return self.terms[0]

    def sign(self) -> int:
        """The sign from some ``n`` on."""
        return 0 if self.is_zero else self.leading[0].sign()


NOTHING: Final = Series(())


def constant(c: Num) -> Series:
    return NOTHING if c.is_nothing else Series(((c, UNIT),))


def ordered(parts: dict[Mono, Num]) -> list[tuple[Mono, Num]]:
    """The parts that are not 0, from the largest on."""
    return sorted(((m, c) for m, c in parts.items() if not c.is_nothing), key=_decreasing)


class Work:
    """How many terms are kept, and how much work is left."""

    def __init__(self, terms: int) -> None:
        self.terms = terms
        self.left = MAX_WORK

    @property
    def key(self) -> tuple[int, ...]:
        """What the expansions depend on, besides the expression."""
        return (self.terms,)

    def spend(self, amount: int) -> None:
        self.left -= amount
        if self.left < 0:
            raise UnsupportedError("the expansion takes too much work")

    # -- arithmetic ------------------------------------------------------------------------
    def made(self, parts: dict[Mono, Num], rest: Mono | None) -> Series:
        kept = ordered(parts)
        if rest is not None:
            kept = [(m, c) for m, c in kept if compare(m, rest) > 0]
        if len(kept) > self.terms:
            rest = larger(rest, kept[self.terms][0])
            kept = kept[: self.terms]
        return Series(tuple((c, m) for m, c in kept), rest)

    def add(self, *parts: Series) -> Series:
        out: dict[Mono, Num] = {}
        rest: Mono | None = None
        for s in parts:
            rest = larger(rest, s.rest)
            for c, m in s.terms:
                out[m] = out.get(m, ZERO) + c
        self.spend(len(out))
        return self.made(out, rest)

    def times(self, a: Series, b: Series) -> Series:
        if a.is_zero or b.is_zero:
            return NOTHING
        self.spend(len(a.terms) * len(b.terms) + 1)
        out: dict[Mono, Num] = {}
        for c, m in a.terms:
            for d, k in b.terms:
                p = times(m, k)
                out[p] = out.get(p, ZERO) + c * d
        rest: Mono | None = None
        tops = [s.terms[0][1] if s.terms else s.rest for s in (a, b)]
        for s, other in ((a, tops[1]), (b, tops[0])):
            if s.rest is not None:
                assert other is not None
                rest = larger(rest, times(s.rest, other))
        return self.made(out, rest)

    def scaled(self, a: Series, c: Num) -> Series:
        if c == ZERO:
            return NOTHING
        return Series(tuple((c * d, m) for d, m in a.terms), a.rest)

    def negative(self, a: Series) -> Series:
        return Series(tuple((-d, m) for d, m in a.terms), a.rest, a.size)

    def minus(self, a: Series, b: Series) -> Series:
        return self.add(a, self.negative(b))

    # -- a power series of a small expansion -------------------------------------------------
    def composed(self, eps: Series, coefficient: Callable[[int], Num], growth: Any = 1) -> Series:
        """``\\sum_j c_j \\epsilon^j`` for an ``\\epsilon`` that tends to 0, with
        ``|c_{j+1}| \\le g |c_j|`` or ``|c_j| \\le 1`` for the growth ``g``."""
        out = constant(coefficient(0))
        if eps.is_zero:
            return out
        top = eps.terms[0][1] if eps.terms else eps.rest
        assert top is not None
        if direction(top) >= 0:
            raise MoreTermsError
        current = constant(ONE)
        size = UNIT
        for j in range(1, self.terms + 1):
            current = self.times(current, eps)
            size = times(size, top)
            out = self.add(out, self.scaled(current, coefficient(j)))
            if not current.terms:
                break
        return self.add(out, self.left_out(eps, times(size, top), j + 1, growth))

    def left_out(self, eps: Series, m: Mono, j: int, growth: Any) -> Series:
        """The bound for the terms from ``\\epsilon^j`` on; ``m`` is the
        ``j``-th power of the largest monomial."""
        del eps, j, growth
        return Series((), m)

    def after(self, last: Series, c: Num) -> Series:
        """A bound for a number of the size ``c`` times ``last``."""
        del c
        return Series((), last.terms[0][1] if last.terms else last.rest)

    def small_part(self, s: Series) -> tuple[Num, Mono, Series]:
        """``c``, ``m`` and ``\\epsilon`` with ``s = c m (1 + \\epsilon)``."""
        c, m = s.leading
        back = to_power(m, -ONE)
        d = inverse(c)
        eps = Series(
            tuple((d * e, times(k, back)) for e, k in s.terms[1:]),
            None if s.rest is None else times(s.rest, back),
        )
        return c, m, eps

    def keeps_its_sign(self, s: Series) -> None:
        """From some ``n`` on every expansion does."""

    def inverse(self, s: Series) -> Series:
        if s.is_zero:
            raise UnsupportedError("a division by 0")
        c, m, eps = self.small_part(s)
        series = self.composed(eps, lambda j: of((-1) ** j))
        return self.times(Series(((inverse(c), to_power(m, -ONE)),)), series)

    def power(self, s: Series, r: Num) -> Series:
        """``s^r`` for a constant ``r``; for a negative ``s`` only with a
        whole ``r``."""
        q = r.rational
        if r == ZERO:
            return constant(ONE)
        if s.is_zero:
            if r.sign() > 0:
                return NOTHING
            raise UnsupportedError("a division by 0")
        c, m, eps = self.small_part(s)
        if q is not None:
            front = power(c, q)
        elif c.sign() > 0:
            front = exponential(logarithm(c) * r)
        else:
            raise UnsupportedError("a power of a negative number")

        def binomial(j: int) -> Num:
            out = ONE
            for i in range(j):
                out = (out * (r - of(i))).scaled(Fraction(1, i + 1))
            return out

        series = self.composed(eps, binomial, r)
        return self.times(Series(((front, to_power(m, r)),)), series)

    def logarithm(self, s: Series) -> Series:
        c, m, eps = self.small_part(s) if not s.is_zero else (ZERO, UNIT, NOTHING)
        if c.sign() <= 0:
            raise UnsupportedError("the logarithm of a number that is not positive")
        if m == _LAST:
            _raised(m)
        small = self.composed(eps, lambda j: of(Fraction((-1) ** (j + 1), j)) if j else ZERO)
        large = Series(tuple((k, g) for g, k in m.log))
        return self.add(large, constant(logarithm(c)), small)

    def split(self, s: Series) -> tuple[tuple[tuple[Mono, Num], ...], Num, Series]:
        """The part that grows without bound, the constant and the rest."""
        large: list[tuple[Mono, Num]] = []
        middle = ZERO
        small: list[tuple[Num, Mono]] = []
        for c, m in s.terms:
            way = direction(m)
            if way > 0:
                large.append((m, c.settled()))
            elif way == 0:
                middle = c
            else:
                small.append((c, m))
        if s.rest is not None and direction(s.rest) >= 0:
            raise MoreTermsError
        return tuple(large), middle, Series(tuple(small), s.rest, s.size)

    def exponential(self, s: Series) -> Series:
        large, middle, eps = self.split(s)
        series = self.composed(eps, lambda j: of(Fraction(1, _factorial(j))))
        return self.times(Series(((exponential(middle), Mono(large)),)), series)

    def sine_cosine(self, s: Series) -> tuple[Series, Series]:
        known = tuple((m, c.settled()) for c, m in s.terms if direction(m) > 0)
        if _half_turns(known) is None:  # more terms do not help: \\cos(n!)
            raise OscillationError("an angle that grows without a pattern")
        large, middle, eps = self.split(s)
        turns = _half_turns(large)
        if turns is None:
            raise OscillationError("an angle that grows without a pattern")
        a, b = sine_cosine(middle)
        if turns % 2:
            a, b = -a, -b
        sin = self.composed(eps, lambda j: _wave_coefficient(j) if j % 2 else ZERO)
        cos = self.composed(eps, lambda j: ZERO if j % 2 else _wave_coefficient(j))
        return (
            self.add(self.scaled(cos, a), self.scaled(sin, b)),
            self.add(self.scaled(cos, b), self.negative(self.scaled(sin, a))),
        )

    def arctangent(self, s: Series) -> Series:
        if s.is_zero:
            return NOTHING
        c, m = s.leading
        way = direction(m)
        if way > 0:
            quarter = constant(PI.scaled(Fraction(c.sign(), 2)))
            return self.minus(quarter, self.arctangent(self.inverse(s)))
        if way < 0:
            return self.composed(s, _arctangent_coefficient)
        # arctan(c + e) = arctan c + arctan(e / (1 + c(c + e)))
        _, _, eps = self.split(s)
        below = self.add(constant(ONE), self.scaled(s, c))
        inner = self.arctangent(self.times(eps, self.inverse(below)))
        return self.add(constant(arctangent(c)), inner)

    def digamma(self, u: Series) -> Series:
        """``\\psi(u) = \\ln u - \\frac{1}{2u} - \\sum_k \\frac{B_{2k}}{2k
        u^{2k}}`` for a ``u`` that grows."""
        back = self.inverse(u)
        square = self.times(back, back)
        parts = [self.logarithm(u), self.scaled(back, of(Fraction(-1, 2)))]
        current = square
        for k in range(1, self.terms + 1):
            parts.append(self.scaled(current, of(-_bernoulli(2 * k) / (2 * k))))
            current = self.times(current, square)
        k = self.terms + 1
        parts.append(self.after(current, of(-_bernoulli(2 * k) / (2 * k))))
        return self.add(*parts)

    def factorial(self, u: Series) -> Series:
        """Stirling: ``\\ln u! = u\\ln u - u + \\frac{1}{2}\\ln(2\\pi u) +
        \\sum_k \\frac{B_{2k}}{2k(2k-1)u^{2k-1}}``."""
        large, middle, eps = self.split(u)
        if not large:
            q = middle.rational
            if q is None or q.denominator != 1 or not 0 <= q <= 200 or not eps.is_zero:
                raise UnsupportedError("a factorial of a number that is not whole")
            return constant(of(_factorial(int(q))))
        if u.sign() < 0:
            raise UnsupportedError("a factorial of a negative number")
        log = self.logarithm(u)
        back = self.inverse(u)
        square = self.times(back, back)
        half = of(Fraction(1, 2))
        parts = [
            self.times(u, log),
            self.negative(u),
            self.scaled(log, half),
            constant((logarithm(of(2)) + logarithm(PI)).scaled(Fraction(1, 2))),
        ]
        current = back
        for k in range(1, self.terms + 1):
            b = _bernoulli(2 * k)
            parts.append(self.scaled(current, of(b / (2 * k * (2 * k - 1)))))
            current = self.times(current, square)
        k = self.terms + 1
        parts.append(self.after(current, of(_bernoulli(2 * k) / (2 * k * (2 * k - 1)))))
        return self.exponential(self.add(*parts))


def _factorial(j: int) -> int:
    out = 1
    for i in range(2, j + 1):
        out *= i
    return out


@lru_cache(maxsize=256)
def _bernoulli(k: int) -> Fraction:
    p, q = mpmath.bernfrac(k)
    return Fraction(int(p), int(q))


def _wave_coefficient(j: int) -> Num:
    """Of ``\\epsilon^j`` in the sine (odd ``j``) or the cosine (even ``j``)."""
    return of(Fraction((-1) ** (j // 2), _factorial(j)))


def _arctangent_coefficient(j: int) -> Num:
    return of(Fraction((-1) ** (j // 2), j)) if j % 2 else ZERO


def _half_turns(large: tuple[tuple[Mono, Num], ...]) -> int | None:
    """0 or 1 when the angle ``large`` is ``\\pi`` times a number that is
    even, or odd, at every whole number; ``None`` otherwise."""
    coefficients: dict[int, Fraction] = {}
    for m, c in large:
        k = _exponent_of_n(m)
        parts = c.parts
        if k is None or len(parts) != 1 or parts[0][0] != PI.parts[0][0]:
            return None
        coefficients[k] = parts[0][1]
    top = max(coefficients, default=0)
    return _same_parity([coefficients.get(k, Fraction(0)) for k in range(top + 1)])


def _exponent_of_n(m: Mono) -> int | None:
    """``k`` for ``n^k`` with a whole ``k \\ge 1``."""
    if len(m.log) != 1 or m.log[0][0] != _L1:
        return None
    q = m.log[0][1].rational
    return int(q) if q is not None and q.denominator == 1 and q >= 1 else None


def line_of(large: tuple[tuple[Mono, Num], ...]) -> Num | None:
    """``\\theta`` when the part that grows is ``\\theta n``."""
    return large[0][1] if len(large) == 1 and large[0][0] == N else None


def _same_parity(p: list[Fraction]) -> int | None:
    """The parity of ``p(m)``, the same for every whole ``m``; ``None`` when
    it changes or a value is not whole. (``\\frac{p(m) - p(0)}{2}`` has the
    degree of ``p``, so it is whole everywhere when it is at that many
    successive ``m`` and one more.)"""
    values = [sum(c * m**k for k, c in enumerate(p)) for m in range(len(p) + 1)]
    first = Fraction(values[0])
    if first.denominator != 1:
        return None
    if any((Fraction(v) - first) / 2 % 1 for v in values):
        return None
    return int(first) % 2


# -- reading an expression -------------------------------------------------------------------------
_SHARED_FUNCTIONS: Final = ("factorial", "binomial", "Gamma")
MAX_SHARED: Final = 1000
_SHARED: Final[dict[tuple[Expr, Sym, tuple[int, ...]], tuple[Series, int]]] = {}
"""An expansion depends on nothing but the key; with the work it took."""


class Expander:
    """The expansion of expressions in the whole number ``n``."""

    def __init__(self, n: Sym, terms: int, work: Work | None = None) -> None:
        self.n = n
        self.work = Work(terms) if work is None else work
        self.known: dict[Expr, Series] = {}

    def of(self, e: Expr) -> Series:
        found = self.known.get(e)
        if found is None:
            shared = isinstance(e, Apply) and e.fn in _SHARED_FUNCTIONS
            found = self.known[e] = self._shared(e) if shared else self._read(e)
        return found

    def _shared(self, e: Expr) -> Series:
        """Factorials take long, and the same ones stand in the series at
        every number ``x``: their expansions are kept."""
        key = (e, self.n, self.work.key)
        kept = _SHARED.get(key)
        if kept is not None:
            self.work.spend(kept[1])  # as much as without the store
            return kept[0]
        before = self.work.left
        found = self._read(e)
        if len(_SHARED) >= MAX_SHARED:
            _SHARED.clear()
        _SHARED[key] = found, before - self.work.left
        return found

    def _read(self, e: Expr) -> Series:
        w = self.work
        if isinstance(e, (Int, Rat, Dec)):
            q = rational_value(e)
            assert q is not None
            return constant(of(q))
        if e == self.n:
            return Series(((ONE, N),))
        if isinstance(e, Const):
            return constant(_constant(e))
        if isinstance(e, Neg):
            return w.negative(self.of(e.arg))
        if isinstance(e, Add):
            return w.add(*(self.of(t) for t in e.terms))
        if isinstance(e, Mul):
            out = constant(ONE)
            for f in e.factors:
                out = w.times(out, self.of(f))
            return out
        if isinstance(e, Frac):
            return w.times(self.of(e.num), w.inverse(self.of(e.den)))
        if isinstance(e, Root):
            return self._root(e)
        if isinstance(e, Pow):
            return self._power(e.base, e.exp)
        if isinstance(e, Apply):
            return self._apply(e)
        if isinstance(e, Limit):
            return constant(_inner_limit(e))
        if isinstance(e, (Product, Sum)):
            return self._running(e)
        raise UnsupportedError(f"{type(e).__name__} has no expansion")

    # -- finite products and sums up to n ----------------------------------------------------------
    def _running(self, op: Product | Sum) -> Series:
        """``\\prod_{k=1}^{n} (2k-1)`` and ``\\sum_{k=1}^{n} \\frac{1}{k}``:
        the upper bound is ``pn + q`` with whole ``p > 0`` and ``q``."""
        first = rational_value(op.lower)
        line = read_polynomial(op.upper, self.n)
        if (
            first is None
            or first.denominator != 1
            or line is None
            or len(line) != 2
            or line[1] < 1
            or any(c.denominator != 1 for c in line)
        ):
            raise UnsupportedError("a sum or a product with other bounds")
        found = self._product if isinstance(op, Product) else self._sum
        return found(op.expr, op, first)

    def _product(self, e: Expr, op: Product | Sum, first: Fraction) -> Series:
        """``\\prod_{k=a}^{U} e``: ``\\prod_{k=a}^{U} (k - r) = \\frac{\\Gamma(U
        + 1 - r)}{\\Gamma(a - r)}``."""
        w = self.work
        if e.free_of(op.var):
            return self.of(Pow(e, add(op.upper, num(1 - first))))
        if isinstance(e, Mul):
            out = constant(ONE)
            for f in e.factors:
                out = w.times(out, self._product(f, op, first))
            return out
        if isinstance(e, Frac):
            above, below = (self._product(c, op, first) for c in (e.num, e.den))
            return w.times(above, w.inverse(below))
        if isinstance(e, Pow) and (q := rational_value(e.exp)) is not None:
            return w.power(self._product(e.base, op, first), of(q))
        p = read_polynomial(e, op.var)
        roots = _all_roots(p) if p is not None else None
        if p is None or roots is None:
            raise UnsupportedError("a product of other factors")
        out = self._product(num(p[-1]), op, first)
        for r in roots:
            if r.denominator == 1 and r >= first:
                return NOTHING
            top = w.factorial(w.minus(self.of(op.upper), constant(of(r))))
            out = w.times(out, w.times(top, w.inverse(constant(_gamma(first - r)))))
        return out

    def _sum(self, e: Expr, op: Product | Sum, first: Fraction) -> Series:
        """``\\sum_{k=a}^{U} e`` for a polynomial (the sum is one of the next
        degree) and for ``\\frac{c}{k-r}``, with ``\\psi(U+1-r) - \\psi(a-r)``.
        What has no ``k`` stands in front: ``\\sum_{k=1}^{n} \\frac{k}{n^3} =
        \\frac{1}{n^3} \\sum_{k=1}^{n} k``."""
        w = self.work
        if isinstance(e, Add):
            return w.add(*(self._sum(t, op, first) for t in e.terms))
        if isinstance(e, Neg):
            return w.negative(self._sum(e.arg, op, first))
        k = op.var
        if not e.free_of(self.n):
            outer, inner = _in_front(e, k)
            if inner == e:
                raise UnsupportedError("a sum with the index of the series in each term")
            return w.times(self.of(outer), self._sum(inner, op, first))
        p = read_polynomial(e, k)
        if p is not None:
            xs = [first - 1 + i for i in range(len(p) + 1)]
            ys = [Fraction(0)]
            for x in xs[1:]:
                ys.append(ys[-1] + poly.value(p, x))
            total, upper = NOTHING, self.of(op.upper)
            for c in reversed(interpolate(xs, ys)):
                total = w.add(w.times(total, upper), constant(of(c)))
            return total
        top = rational_value(e.num) if isinstance(e, Frac) else None
        below = read_polynomial(e.den, k) if isinstance(e, Frac) else None
        if top is None or below is None or len(below) != 2:
            raise UnsupportedError("a sum of other terms")
        r = -below[0] / below[1]
        if r.denominator == 1 and r >= first:
            raise UnsupportedError("a division by 0")
        end = w.digamma(w.minus(self.of(op.upper), constant(of(r - 1))))
        start = special("psi", of(first - r), mpmath.digamma)
        return w.scaled(w.minus(end, constant(start)), of(top / below[1]))

    def _root(self, e: Root) -> Series:
        k = rational_value(e.index)
        if k is not None and k.denominator == 1 and k > 0:
            inner = self.of(e.radicand)
            odd = int(k) % 2 == 1
            if odd and inner.sign() < 0:
                w = self.work
                return w.negative(w.power(w.negative(inner), of(1 / k)))
            return self.work.power(inner, of(1 / k))
        return self._power(e.radicand, Frac(Int(1), e.index))

    def _power(self, base: Expr, exp: Expr) -> Series:
        w = self.work
        if base == _E:
            return w.exponential(self.of(exp))
        inner = self.of(base)
        r = self.of(exp)
        if exp.free_of(self.n):
            return w.power(inner, r.terms[0][0] if r.terms else ZERO)
        s = inner.sign()
        if s == 0:
            if r.sign() > 0:
                return NOTHING
            raise UnsupportedError("a power of 0")
        if s > 0:
            return w.exponential(w.times(r, w.logarithm(inner)))
        p = read_polynomial(exp, self.n)
        parity = None if p is None else _same_parity(list(p))
        if parity is None:
            raise OscillationError("a power of a negative number")
        size = w.exponential(w.times(r, w.logarithm(w.negative(inner))))
        return w.negative(size) if parity else size

    def _apply(self, e: Apply) -> Series:
        w = self.work
        fn = e.fn
        if fn == "log":
            base, arg = (w.logarithm(self.of(a)) for a in e.args)
            return w.times(arg, w.inverse(base))
        if fn == "binomial":
            return self._binomial(*e.args)
        if len(e.args) != 1:
            raise UnsupportedError(f"{fn} has no expansion")
        return self.applied(fn, self.of(e.args[0]))

    def applied(self, fn: str, u: Series) -> Series:
        """A function of one variable at an expansion."""
        w = self.work
        if fn == "ln":
            return w.logarithm(u)
        if fn == "exp":
            return w.exponential(u)
        if fn == "abs":
            w.keeps_its_sign(u)
            return w.negative(u) if u.sign() < 0 else u
        if fn == "factorial":
            return w.factorial(u)
        if fn == "Gamma":
            return w.factorial(w.minus(u, constant(ONE)))
        if fn in ("sin", "cos", "tan", "cot", "sec", "csc"):
            sin, cos = w.sine_cosine(u)
            if fn in ("sin", "cos"):
                return sin if fn == "sin" else cos
            top = {"tan": sin, "cot": cos}.get(fn, constant(ONE))
            return w.times(top, w.inverse(cos if fn in ("tan", "sec") else sin))
        if fn in ("sinh", "cosh", "tanh", "coth", "sech", "csch"):
            return self._hyperbolic(fn, u)
        if fn in ("arctan", "arccot"):
            return w.arctangent(u if fn == "arctan" else w.inverse(u))
        if fn in ("arcsin", "arccos"):
            return self._arcsine(fn, u)
        if fn in ("arsinh", "arcosh", "artanh"):
            return self._area(fn, u)
        if u.terms and not u.terms[1:] and u.rest is None and u.terms[0][1] == UNIT:
            f = getattr(mpmath, {"erf": "erf", "Si": "si"}.get(fn, ""), None)
            if f is not None:
                return constant(special(fn, u.terms[0][0], f))
        raise UnsupportedError(f"{fn} has no expansion")

    def _hyperbolic(self, fn: str, u: Series) -> Series:
        w = self.work
        up, down = w.exponential(u), w.exponential(w.negative(u))
        half = of(Fraction(1, 2))
        sinh = w.scaled(w.minus(up, down), half)
        cosh = w.scaled(w.add(up, down), half)
        if fn in ("sinh", "cosh"):
            return sinh if fn == "sinh" else cosh
        top = {"tanh": sinh, "coth": cosh}.get(fn, constant(ONE))
        return w.times(top, w.inverse(cosh if fn in ("tanh", "sech") else sinh))

    def _arcsine(self, fn: str, u: Series) -> Series:
        """``\\arcsin u = \\arctan\\frac{u}{\\sqrt{1-u^2}}``."""
        w = self.work
        under = w.minus(constant(ONE), w.times(u, u))
        if under.is_zero:
            whole = constant(PI.scaled(Fraction(u.sign(), 2)))
        elif under.sign() < 0:
            raise UnsupportedError(f"{fn} of a number above 1")
        else:
            root = w.power(under, of(Fraction(1, 2)))
            whole = w.arctangent(w.times(u, w.inverse(root)))
        if fn == "arcsin":
            return whole
        return w.minus(constant(PI.scaled(Fraction(1, 2))), whole)

    def _area(self, fn: str, u: Series) -> Series:
        w = self.work
        one = constant(ONE)
        if fn == "artanh":
            quotient = w.times(w.add(one, u), w.inverse(w.minus(one, u)))
            return w.scaled(w.logarithm(quotient), of(Fraction(1, 2)))
        if fn == "arsinh" and u.sign() < 0:
            return w.negative(self._area(fn, w.negative(u)))
        square = w.times(u, u)
        under = w.add(square, one) if fn == "arsinh" else w.minus(square, one)
        root = NOTHING if under.is_zero else w.power(under, of(Fraction(1, 2)))
        return w.logarithm(w.add(u, root))

    def _binomial(self, a: Expr, b: Expr) -> Series:
        w = self.work
        top, low = self.of(a), self.of(b)
        q = rational_value(a)
        if q is not None and any(direction(m) > 0 for _, m in low.terms):
            return self._of_number(q, low)
        k = _whole_constant(low)
        if k is None:
            rest = w.minus(top, low)
            k = _whole_constant(rest)
            if k is None:
                parts = (w.factorial(top), w.factorial(low), w.factorial(rest))
                return w.times(parts[0], w.inverse(w.times(parts[1], parts[2])))
        out = constant(of(Fraction(1, _factorial(k))))
        for i in range(k):
            out = w.times(out, w.minus(top, constant(of(i))))
        return out

    def _of_number(self, a: Fraction, low: Series) -> Series:
        """``\\binom{\\alpha}{k} = (-1)^k \\frac{\\Gamma(k - \\alpha)}{k!\\,
        \\Gamma(-\\alpha)}`` for large ``k``; 0 for a whole ``\\alpha \\ge 0``."""
        w = self.work
        if a.denominator == 1 and a >= 0:
            return NOTHING
        sign = w.sine_cosine(w.scaled(low, PI))[1]
        top = w.factorial(w.minus(low, constant(of(a + 1))))
        below = w.times(w.factorial(low), constant(_gamma(-a)))
        return w.times(sign, w.times(top, w.inverse(below)))


_E: Final = Const(ConstKind.E)


def _all_roots(p: poly.Poly) -> list[Fraction] | None:
    """The roots of ``p``, each as often as it counts, when all are
    rational."""
    out: list[Fraction] = []
    while len(p) > 1:
        found = poly.rational_roots(p)
        if not found:
            return None
        for r in found:
            out.append(r)
            p, _ = poly.divide(p, (-r, Fraction(1)))
    return out


def _in_front(e: Expr, k: Sym) -> tuple[Expr, Expr]:
    """``(u, v)`` with ``e = uv`` and no ``k`` in ``u``."""
    if e.free_of(k):
        return e, Int(1)
    if isinstance(e, Mul):
        outer = [f for f in e.factors if f.free_of(k)]
        inner = [f for f in e.factors if not f.free_of(k)]
        parts = [_in_front(f, k) for f in inner]
        return mul(*outer, *(u for u, _ in parts)), mul(*(v for _, v in parts))
    if isinstance(e, Frac):
        (a, b), (c, d) = _in_front(e.num, k), _in_front(e.den, k)
        return Frac(a, c), b if d == Int(1) else Frac(b, d)
    return Int(1), e


def _gamma(q: Fraction) -> Num:
    """``\\Gamma(q)`` for a rational ``q`` that is not 0, -1, -2, ..."""
    if q.denominator > 2:
        return special("Gamma", of(q), mpmath.gamma)
    out = Fraction(1)
    while q > 1:
        q -= 1
        out *= q
    while q < 0:
        out /= q
        q += 1
    root = ONE if q == 1 else power(PI, Fraction(1, 2))
    return root.scaled(out)


def _inner_limit(e: Limit) -> Num:
    """The value of a limit inside an expression."""
    from incal.verify.convergence import far_limit, is_far_limit  # noqa: PLC0415 - a cycle

    found = far_limit(e) if is_far_limit(e) else None
    if found is None or found[0]:
        raise UnsupportedError("a limit without a finite value")
    return found[1]


def _constant(e: Const) -> Num:
    if e.kind is ConstKind.PI:
        return PI
    if e.kind is ConstKind.E:
        return exponential(ONE)
    raise UnsupportedError("a constant that is not a real number")


def _whole_constant(s: Series) -> int | None:
    if s.is_zero:
        return 0
    if len(s.terms) != 1 or s.rest is not None or s.terms[0][1] != UNIT:
        return None
    q = s.terms[0][0].rational
    return int(q) if q is not None and q.denominator == 1 and 0 <= q <= 60 else None


# -- questions about a sequence -----------------------------------------------------------------
def answered[T](n: Sym, question: Callable[[Expander], T]) -> T:
    """The answer of ``question``, asked again with more terms as long as
    those that were kept cancel."""
    for terms in TERMS:
        try:
            return question(Expander(n, terms))
        except MoreTermsError:
            continue
        except (ZeroDivisionError, OverflowError, RecursionError) as error:
            raise UnsupportedError(str(error)) from error
    raise UndecidedError("the leading terms cancel")


def limit(s: Series) -> tuple[int, Num]:
    """``(0, c)`` for the limit ``c``, ``(±1, 0)`` for ``±∞``."""
    if s.is_zero or (not s.terms and s.rest is not None and direction(s.rest) < 0):
        return 0, ZERO
    c, m = s.leading
    way = direction(m)
    if way > 0:
        return c.sign(), ZERO
    return 0, (c if way == 0 else ZERO)


def summable(s: Series) -> bool:
    """Whether ``\\sum |a_n|`` converges for a sequence with this expansion.

    ``\\ln|a_n n|`` against ``\\ln n``, then ``\\ln|a_n n \\ln n|`` against
    ``\\ln\\ln n``, and so on (Bertrand's series ``\\sum \\frac{1}{n^p
    (\\ln n)^q}``, by comparison and the integral test)."""
    if s.is_zero:
        return True
    if not s.terms:
        assert s.rest is not None
        if _summable(s.rest):
            return True
        raise MoreTermsError
    return _summable(s.leading[1])


def _summable(m: Mono) -> bool:
    current = times(m, N)
    for level in LOGARITHMS:
        if not current.log:
            return False  # at least as large as 1/n, 1/(n ln n), ...
        top, c = current.log[0]
        way = c.sign()
        if way > 0:
            return False
        if compare(top, level) >= 0:
            return True
        current = times(current, level)
    raise UndecidedError("too many logarithms to decide")


# -- classes of whole numbers -------------------------------------------------------------------
def classes(e: Expr, n: Sym) -> list[Expr]:
    """``e`` at ``n = Pm + j`` for ``j = 0, \\dots, P-1`` with the least
    ``P`` for which ``(-1)^n`` and ``\\cos\\frac{n\\pi}{3}`` have a fixed
    sign or value on each; the letter for ``m`` is ``n`` again. This is about
    large ``n`` only: ``(-1)^{n!}`` is 1 from ``n = 2`` on."""
    e = _with_late_signs(e, n)
    size = period(e, n)
    if size == 1:
        return [e]
    return [on_class(e, n, size, j) for j in range(size)]


def _with_late_signs(e: Expr, n: Sym) -> Expr:
    """``(-2)^{n!}`` as ``2^{n!}``, and ``(-1)^{3^n}`` as ``-1``."""
    kids = e.children()
    new = tuple(_with_late_signs(c, n) for c in kids)
    e = e if new == kids else e.rebuild(new)
    base = rational_value(e.base) if isinstance(e, Pow) else None
    if not isinstance(e, Pow) or base is None or base >= 0:
        return e
    odd = _late_parity(e.exp, n) if read_polynomial(e.exp, n) is None else None
    if odd is None:
        return e
    size: Expr = Int(1) if base == -1 else Pow(num(-base), e.exp)
    return neg(size) if odd else size


def _late_parity(u: Expr, n: Sym) -> int | None:
    """Whether ``u`` is an even (0) or an odd (1) whole number for all large
    ``n``: ``n!`` and ``2^n`` are even, ``3^n`` is odd."""
    q = rational_value(u)
    if q is not None:
        return int(q % 2) if q.denominator == 1 else None
    if isinstance(u, Neg):
        return _late_parity(u.arg, n)
    if isinstance(u, Add):
        parts = [_late_parity(t, n) for t in u.terms]
        return None if None in parts else sum(p or 0 for p in parts) % 2
    if isinstance(u, Mul):
        parts = [_late_parity(f, n) for f in u.factors]
        unknown = [f for f, p in zip(u.factors, parts, strict=True) if p is None]
        if not all(_is_whole(f, n) for f in unknown):
            return None
        return 0 if 0 in parts else None if unknown else 1
    line = _whole_line(u.children()[-1], n) if isinstance(u, (Apply, Pow)) else None
    if line is None:
        return None
    if isinstance(u, Apply):
        return 0 if u.fn == "factorial" else None
    assert isinstance(u, Pow)
    base = rational_value(u.base)
    return int(base % 2) if base is not None and base > 0 and base.denominator == 1 else None


def _is_whole(u: Expr, n: Sym) -> bool:
    p = read_polynomial(u, n)
    return p is not None and all(c.denominator == 1 for c in p)


def _whole_line(u: Expr, n: Sym) -> tuple[Fraction, Fraction] | None:
    """``(j, k)`` for ``kn + j`` with whole numbers and ``k > 0``."""
    p = read_polynomial(u, n)
    if p is None or len(p) != 2 or p[1] <= 0 or any(c.denominator != 1 for c in p):
        return None
    return p[0], p[1]


def on_class(e: Expr, n: Sym, size: int, j: int) -> Expr:
    place: Expr = mul(Int(size), n)
    return substitute(e, {n: add(place, Int(j)) if j else place})


def period(e: Expr, n: Sym) -> int:
    """The least ``P`` for :func:`classes`."""
    out = 1
    for _, node in e.walk():
        size = _period_of(node, n)
        out = lcm(out, size)
        if out > MAX_PERIOD:
            raise UnsupportedError("a pattern with a long period")
    return out


def _period_of(node: Expr, n: Sym) -> int:
    turns: Expr | None = None
    if isinstance(node, Pow) and not node.exp.free_of(n) and _is_negative(node.base, n):
        turns = node.exp
    elif (
        isinstance(node, Apply)
        and node.fn in ("sin", "cos", "tan", "cot", "sec", "csc")
        and not node.free_of(n)
    ):
        turns = Frac(node.args[0], Const(ConstKind.PI))
    elif isinstance(node, Apply) and node.fn == "binomial":
        a = rational_value(node.args[0])
        if a is not None and (a.denominator > 1 or a < 0) and not node.free_of(n):
            turns = node.args[1]
            p = read_polynomial(turns, n)
            return 1 if p is None or _half_line(p) else 2
    if turns is None:
        return 1
    p = _multiple_of_pi(turns, n) if isinstance(node, Apply) else read_polynomial(turns, n)
    if p is None or len(p) < 2:
        return 1
    denominator = lcm(*(c.denominator for c in p[1:]))
    for size in sorted(_divisors(2 * denominator * (len(p) - 1))):
        if size > MAX_PERIOD:
            break
        if all(_even_change(p, size, j) for j in range(size)):
            return size
    return MAX_PERIOD + 1


def _half_line(p: tuple[Fraction, ...]) -> bool:
    """``2n + 3``: the parity does not change."""
    return all(c.denominator == 1 and c % 2 == 0 for c in p[1:])


def _divisors(k: int) -> set[int]:
    return {d for d in range(1, k + 1) if k % d == 0}


def _even_change(p: tuple[Fraction, ...], size: int, j: int) -> bool:
    """``p(Pm + j) - p(j)`` is an even whole number for every whole ``m``."""

    def value(x: int) -> Fraction:
        return sum((c * x**k for k, c in enumerate(p)), Fraction(0))

    first = value(j)
    return all((value(size * m + j) - first) / 2 % 1 == 0 for m in range(len(p) + 1))


def _is_negative(base: Expr, n: Sym) -> bool:
    q = rational_value(base)
    if q is not None:
        return q < 0
    if isinstance(base, Neg) and base.arg.free_of(n):
        return True
    try:
        return answered(n, lambda x: x.of(base).sign()) < 0
    except (UndecidedError, UnsupportedError):
        return False


def _multiple_of_pi(turns: Expr, n: Sym) -> tuple[Fraction, ...] | None:
    """The polynomial ``p`` for an angle ``\\pi p(n) + c`` with a constant
    ``c`` (as ``p(0) = 0``), or ``None``."""
    angle = turns.num if isinstance(turns, Frac) else turns
    try:
        large = answered(n, lambda x: x.work.split(x.of(angle)))[0]
    except (UndecidedError, UnsupportedError):
        return None
    out: dict[int, Fraction] = {0: Fraction(0)}
    for m, c in large:
        k = _exponent_of_n(m)
        if k is None or len(c.parts) != 1 or c.parts[0][0] != PI.parts[0][0]:
            return None
        out[k] = c.parts[0][1]
    return tuple(out.get(k, Fraction(0)) for k in range(max(out) + 1))


__all__ = [
    "Expander",
    "MoreTermsError",
    "OscillationError",
    "Series",
    "UndecidedError",
    "UnsupportedError",
    "answered",
    "classes",
    "compare",
    "direction",
    "limit",
    "line_of",
    "on_class",
    "period",
    "summable",
]
