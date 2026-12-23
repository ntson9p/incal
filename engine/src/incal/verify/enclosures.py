r"""Intervals that are proven to contain the value of an infinite sum or
product of numbers (ADR-0019 §6).

``\sum_{n=1}^{\infty} \frac{1}{n^2}`` is ``\sum_{n < N} \frac{1}{n^2}``, added
up with interval arithmetic, plus the rest from ``N`` on. For the rest the
term is expanded (:mod:`incal.verify.bounded`) as ``\sum_i c_i m_i(n)`` with an
error of at most ``K r(n)`` for every ``n \ge N``, and each monomial is summed
with its own bound:

* ``n^{-s}(\ln n)^p`` by the Euler–Maclaurin formula, whose error is at most
  ``\frac{|B_{2k}|}{(2k)!}\int_N^\infty |f^{(2k)}|``;
* ``r^n`` exactly, and other monomials that fall at least as fast as some
  ``q^n`` by a geometric series;
* ``\cos(\theta n)`` or ``\sin(\theta n)`` times a monomial by summation by
  parts, ``\sum_{n \ge N} z^n g(n) = \frac{z^N g(N)}{1-z} + \frac{z}{1-z}
  \sum_{n \ge N} z^n (g(n+1) - g(n))``, repeated until the differences are
  small.

A pattern of signs inside another function (``\frac{1}{n + (-1)^n}``) splits
the whole numbers into classes ``n = Pm + j``, whose expansions are added
before they are summed.

An infinite product is ``\prod_{n < N} a_n`` times ``e`` to the sum of the
logarithms from ``N`` on.

The intervals never rest on a series acceleration or on an extrapolation:
:func:`enclosure` gives a proven interval, or ``None``.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from typing import Any, Final

import mpmath
from mpmath import iv

from incal.ir.build import num
from incal.ir.nodes import Apply, BigOperator, Expr, Product, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.bounded import (
    Start,
    TooEarlyError,
    enclosed,
    expander,
    is_exponential,
    shape,
    size_of,
    upper,
)
from incal.verify.constants import ONE, PI, ZERO, Num, UndecidedError, UnsupportedError
from incal.verify.convergence import Verdict, verdict
from incal.verify.evaluate import exact_value
from incal.verify.growth import (
    LOGARITHMS,
    UNIT,
    Expander,
    Mono,
    MoreTermsError,
    N,
    OscillationError,
    Series,
    direction,
    on_class,
    period,
)
from incal.verify.intervals import UnsupportedError as NoIntervalError
from incal.verify.intervals import enclose, point, precision
from incal.verify.waves import Waves, turning, waves

Iv = Any

STARTS: Final = (60, 160, 420, 1200, 3500)
"""Where the rest begins (for each class of ``n``), until the interval is
narrow enough."""
MOST_TERMS: Final = 6000
"""Terms added up one by one."""
TERMS: Final = (10, 18)
ENOUGH: Final = mpmath.mpf(10) ** -18
"""The width of an interval, relative to its value, that needs no more
work."""
SMALLEST: Final = mpmath.mpf(10) ** -30
"""An interval this short is enough even around 0."""
CORRECTIONS: Final = 8
"""Terms with Bernoulli numbers in the Euler–Maclaurin formula."""
DIFFERENCES: Final = (8, 14, 22)
"""How often summation by parts is repeated; the narrowest result counts."""
DEPTH: Final = 300
"""Levels of the continued fraction for ``\\int_z^\\infty t^{a-1}e^{-t}dt``."""

_DUMMY: Final = Sym("")
_GIVE_UP: Final = (UndecidedError, UnsupportedError, NoIntervalError)


# -- monomials -------------------------------------------------------------------------------
class PowerTail:
    """``f(x) = x^{-s}(\\ln x)^p`` from ``N`` on: its derivatives and
    integrals."""

    def __init__(self, s: Num, p: Num, start: Start) -> None:
        self.exact_s, self.exact_p = s, p
        self.s, self.p = enclosed(s), enclosed(p)
        self.at, self.log = iv.mpf(start.at), start.log
        self.rows: list[list[Iv]] = [[iv.mpf(1)]]
        """``f^{(k)} = x^{-s-k} \\sum_i c_{k,i} (\\ln x)^{p-i}``."""

    def row(self, k: int) -> list[Iv]:
        while len(self.rows) <= k:
            j, last = len(self.rows) - 1, self.rows[-1]
            new = [iv.mpf(0)] * (len(last) + 1)
            for i, c in enumerate(last):
                new[i] -= (self.s + j) * c
                new[i + 1] += (self.p - i) * c
            self.rows.append(new)
        return self.rows[k]

    def logs(self, r: Iv) -> Iv:
        """``(\\ln N)^r``."""
        return iv.exp(r * iv.log(self.log))

    def at_start(self, k: int) -> Iv:
        """``f^{(k)}(N)``."""
        total = iv.mpf(0)
        for i, c in enumerate(self.row(k)):
            total += c * self.logs(self.p - i)
        return total * iv.exp(-(self.s + k) * iv.log(self.at))

    def beyond(self, k: int) -> Iv:
        """An upper bound of ``\\int_N^\\infty |f^{(k)}|``."""
        sigma = self.s + k
        total = iv.mpf(0)
        for i, c in enumerate(self.row(k)):
            r = self.p - i
            if bool(c.a == 0) and bool(c.b == 0):
                continue
            height = size_of(c) * self.logs(r)
            if bool(r.b <= 0):
                if not bool(sigma.a > 1):
                    raise UnsupportedError("a derivative that is not integrable")
                total += height * iv.exp((1 - sigma) * iv.log(self.at)) / (sigma - 1)
            else:  # (ln x)^r / x falls once ln x > r
                if not bool(self.log.a >= r.b):
                    raise TooEarlyError
                if not bool(sigma.a > 2):
                    raise UnsupportedError("a derivative that is not integrable")
                total += height * iv.exp((1 - sigma) * iv.log(self.at)) / (sigma - 2)
        return upper(total)

    def falling_bound(self, k: int) -> Iv:
        """``G(N)`` for a ``G \\ge |f^{(k)}|`` that falls from ``N`` on."""
        total = iv.mpf(0)
        for i, c in enumerate(self.row(k)):
            r = self.p - i
            if bool(r.b > 0) and not bool(((self.s + k) * self.log).a >= r.b):
                raise TooEarlyError
            total += size_of(c) * self.logs(r)
        return upper(total * iv.exp(-(self.s + k) * iv.log(self.at)))

    def integral(self) -> Iv:
        """``\\int_N^\\infty f``."""
        way = (self.exact_s - ONE).sign()
        if way == 0:
            if (self.exact_p + ONE).sign() >= 0:
                raise UnsupportedError("a divergent integral")
            return self.logs(self.p + 1) / (-self.p - 1)
        if way < 0:
            raise UnsupportedError("a divergent integral")
        b = self.s - 1
        front = iv.exp(-b * self.log)
        total, factor, p, exact = iv.mpf(0), iv.mpf(1), self.p, self.exact_p
        while exact.sign() > 0:  # by parts, until the exponent is not positive
            total += factor * front * self.logs(p) / b
            factor *= p / b
            p, exact = p - 1, exact - ONE
        if exact.sign() == 0:
            return total + factor * front / b
        return total + factor * self._gamma(p, b) * front * self.logs(p + 1)

    def _gamma(self, p: Iv, b: Iv) -> Iv:
        """``\\int_L^\\infty y^p e^{-by} dy`` over ``e^{-bL}L^{p+1}`` for ``p <
        0``, by the continued fraction of the incomplete gamma function. Its
        coefficients are positive, so any tail in ``[0, \\infty)`` bounds it."""
        a, z = p + 1, b * self.log
        tail = iv.mpf([0, mpmath.inf])
        for k in range(DEPTH, 0, -1):
            tail = (k - a) / (1 + k / (z + tail))
        return 1 / (z + tail)

    def total(self) -> Iv:
        """``\\sum_{n \\ge N} f(n)`` by the Euler–Maclaurin formula."""
        out = self.integral() + self.at_start(0) / 2
        for k in range(1, CORRECTIONS + 1):
            out -= _bernoulli(2 * k) / factorial(2 * k) * self.at_start(2 * k - 1)
        k = 2 * CORRECTIONS
        error = iv.fabs(_bernoulli(k)) / factorial(k) * self.beyond(k)
        return out + iv.mpf([-error.b, error.b])

    def turned(self, theta: Num) -> tuple[Iv, Iv]:
        """``\\sum_{n \\ge N} f(n)\\cos\\theta n`` and the same with sines, by
        summation by parts."""
        angle = enclosed(theta)
        z = iv.mpc(iv.cos(angle), iv.sin(angle))
        first = iv.mpc(iv.cos(angle * self.at), iv.sin(angle * self.at))
        step = 1 / (1 - z)
        most = DIFFERENCES[-1]
        at = [iv.log(self.at + j) for j in range(most)]
        values = [iv.exp(-self.s * u + self.p * iv.log(u)) for u in at]
        half = 2 * iv.fabs(iv.sin(angle / 2))  # |1 - z|
        if not bool(half.a > 0):
            raise UnsupportedError("an angle that is nearly 0")
        best: tuple[Iv, Iv] | None = None
        out, factor = iv.mpc(0, 0), first * step
        for k in range(most + 1):
            if k in DIFFERENCES:
                error = upper((self.falling_bound(k) + self.beyond(k)) / half**k)
                around = iv.mpf([-error.b, error.b])
                found = out.real + around, out.imag + around
                if best is None or found[0].delta < best[0].delta:
                    best = found
            if k < most:
                change = iv.mpf(0)
                for j in range(k + 1):
                    change += (-1) ** (k - j) * comb(k, j) * values[j]
                out = out + factor * change
                factor = factor * z * step
        assert best is not None
        return best


@lru_cache(maxsize=64)
def _bernoulli_parts(k: int) -> tuple[int, int]:
    p, q = mpmath.bernfrac(k)
    return int(p), int(q)


def _bernoulli(k: int) -> Iv:
    p, q = _bernoulli_parts(k)
    return iv.mpf(p) / q


def _power_tail(m: Mono, start: Start) -> PowerTail | None:
    """``m = n^{-s}(\\ln n)^p``."""
    s = p = ZERO
    for g, c in m.log:
        if g == LOGARITHMS[0]:
            s = -c
        elif g == LOGARITHMS[1]:
            p = c
        else:
            return None
    return PowerTail(s, p, start)


def _quickly(m: Mono, start: Start) -> Iv:
    """``\\sum_{n \\ge N} m(n)`` for an ``m`` that falls like a geometric
    series: ``m(n+1) \\le q\\,m(n)``."""
    lead, c = m.log[0]
    if len(m.log) == 1 and lead == N:
        r = iv.exp(enclosed(c))
        return start.value(m) / (1 - r)
    way, first = start.falls(m), start.value(m)
    a, b = (ONE, ZERO) if is_exponential(lead) else shape(lead)
    if a is None or a.sign() == 0:
        raise UnsupportedError("terms that fall too slowly to be bounded here")
    if (a - ONE).sign() >= 0 and b.sign() >= 0:
        whole = first / (1 - iv.exp(way * start.slope(lead)))
        return iv.mpf([first.a, whole.b])
    if b != ZERO:
        raise UnsupportedError("terms that fall too slowly to be bounded here")
    # m(x) <= m(N) e^(-c (x^a - N^a)), and the integral of that over x with
    # y = x^a, where y^q <= z^q e^(q (y-z)/z) for q = 1/a - 1 and z = N^a
    z, q = start.value(lead), 1 / enclosed(a) - 1
    rate = -way - q / z
    if not bool(rate.a > 0):
        raise TooEarlyError
    whole = first + first * iv.exp(q * iv.log(z)) / enclosed(a) / rate
    return iv.mpf([first.a, whole.b])


def tail_of(m: Mono, start: Start) -> Iv:
    """``\\sum_{n \\ge N} m(n)``."""
    if m == UNIT or direction(m) >= 0:
        raise UnsupportedError("terms that do not tend to 0")
    power = _power_tail(m, start)
    return _quickly(m, start) if power is None else power.total()


def tail_bound(m: Mono, start: Start) -> Iv:
    """An upper bound of ``\\sum_{n \\ge N} m(n)``; a factor ``(\\ln\\ln
    n)^q`` with ``q < 0`` is replaced by its first value."""
    if m.log and m.log[-1][0] == LOGARITHMS[2] and m.log[-1][1].sign() < 0:
        short = Mono(m.log[:-1])
        if short.log and short.log[0][0] in LOGARITHMS:
            return upper(tail_of(short, start) * start.value(Mono(m.log[-1:])))
    return upper(tail_of(m, start))


def _around(s: Series, start: Start) -> Iv:
    """What the rest of an expansion adds to the sum."""
    if s.rest is None:
        return iv.mpf(0)
    try:
        error = s.size * tail_bound(s.rest, start)
    except UnsupportedError as late:
        raise MoreTermsError from late
    return iv.mpf([-error.b, error.b])


def _plain_tail(s: Series, start: Start) -> Iv:
    total = _around(s, start)
    for c, m in s.terms:
        total += enclosed(c) * tail_of(m, start)
    return total


def _turning_tail(theta: Num, wave: tuple[Series, Series], start: Start) -> Iv:
    """``\\sum_{n \\ge N} (P(n)\\cos\\theta n + Q(n)\\sin\\theta n)``."""
    total = iv.mpf(0)
    for i, s in enumerate(wave):
        total += _around(s, start)
        for c, m in s.terms:
            if direction(m) >= 0:
                raise UnsupportedError("terms that do not tend to 0")
            power = _power_tail(m, start)
            if power is not None:
                found = power.turned(theta)[i]
            elif len(m.log) == 1 and m.log[0][0] == N:
                found = _damped(theta, enclosed(m.log[0][1]), start)[i]
            else:
                error = _quickly(m, start)
                found = iv.mpf([-error.b, error.b])
            total += enclosed(c) * found
    return total


def _damped(theta: Num, c: Iv, start: Start) -> tuple[Iv, Iv]:
    """``\\sum_{n \\ge N} r^n\\cos\\theta n`` and the same with sines, for ``r =
    e^c < 1``."""
    angle, r = enclosed(theta), iv.exp(c)
    z = iv.mpc(r * iv.cos(angle), r * iv.sin(angle))
    size = iv.exp(c * start.at)
    first = iv.mpc(size * iv.cos(angle * start.at), size * iv.sin(angle * start.at))
    found = first / (1 - z)
    return found.real, found.imag


# -- terms ------------------------------------------------------------------------------------
def number(e: Expr, n: Sym | None = None, at: int = 0) -> Iv | None:
    """An interval around the value of ``e`` (at ``n =`` ``at``)."""
    here = e if n is None else substitute(e, {n: num(Fraction(at))})
    exact = exact_value(here, {})
    if exact is not None:
        return point(exact)
    return enclose(here, _DUMMY, iv.mpf(0))


class _Head:
    """The terms from the first one on, added (or multiplied) one by one."""

    def __init__(self, op: BigOperator, first: int) -> None:
        self.op = op
        self.next = first
        self.product = isinstance(op, Product)
        self.total = iv.mpf(1 if self.product else 0)

    def up_to(self, stop: int) -> Iv | None:
        """The terms before ``stop``."""
        while self.next < stop:
            v = number(self.op.expr, self.op.var, self.next)
            if v is None:
                return None
            self.total = self.total * v if self.product else self.total + v
            self.next += 1
        return self.total


# -- the whole --------------------------------------------------------------------------------
def _attempts(term: Expr, n: Sym) -> Iterator[tuple[int, list[Expr]]]:
    """The term as it is, and on each class of a pattern of signs."""
    yield 1, [turning(term, n)]
    size = period(term, n)
    if size > 1:
        yield size, [on_class(term, n, size, j) for j in range(size)]


def _rest(parts: list[Expr], n: Sym, at: int) -> Iv:
    """``\\sum_{n \\ge N}`` of all parts together."""
    for terms in TERMS:
        x, start = expander(n, terms, at)
        try:
            return _summed(x, parts, start)
        except MoreTermsError:
            continue
    raise TooEarlyError


def _summed(x: Expander, parts: list[Expr], start: Start) -> Iv:
    whole: Waves = waves(x, parts[0])
    for p in parts[1:]:
        whole = whole.plus(waves(x, p))
    total = _plain_tail(whole.plain, start)
    for theta, wave in whole.parts.items():
        if theta != ZERO:
            pair = (wave[0], Series(())) if theta == PI else wave
            total += _turning_tail(theta, pair, start)
    return total


def ends(v: Iv) -> tuple[Any, Any]:
    """The two ends as they are: ``mpmath.mpf(v.a)`` would round them to the
    current precision, and the value could then lie outside."""
    low, high = v._mpi_
    return mpmath.make_mpf(low), mpmath.make_mpf(high)


def _narrow(v: Iv) -> bool:
    size = max(abs(mpmath.mpf(v.a)), abs(mpmath.mpf(v.b)))
    return bool(mpmath.mpf(v.delta) <= max(ENOUGH * size, SMALLEST))


def _enclosed(op: BigOperator, join: Callable[[Iv, Iv], Iv], term: Expr) -> Iv | None:
    lower = rational_value(op.lower)
    if lower is None or lower.denominator != 1:
        return None
    first, n = int(lower), op.var
    best: Iv | None = None
    for size, parts in _attempts(term, n):
        head = _Head(op, first)
        for at in STARTS:
            if at * size > MOST_TERMS or at * size < first:
                continue
            try:
                rest = _rest(parts, n, at)
            except TooEarlyError:
                continue
            except (OscillationError, *_GIVE_UP):
                break
            try:
                total = head.up_to(at * size)
            except _GIVE_UP:
                total = None  # \\binom{1/2}{2001} is not worked out
            if total is None:
                return best
            found = join(total, rest)
            if best is None or found.delta < best.delta:
                best = found
            if _narrow(found):
                return best
        if best is not None:
            break
    return best


@lru_cache(maxsize=512)
def enclosure(op: BigOperator) -> tuple[Any, Any] | None:
    """The ends of an interval that contains the value of a convergent
    infinite sum or product of numbers, or ``None``."""
    if not op.is_infinite or set(op.expr.free_symbols()) - {op.var}:
        return None
    try:
        with precision():
            if isinstance(op, Sum):
                if verdict(op.expr, op.var) is Verdict.DIVERGENT:
                    return None
                found = _enclosed(op, lambda a, b: a + b, op.expr)
            else:
                logs = Apply("ln", (op.expr,))
                if verdict(logs, op.var) is Verdict.DIVERGENT:
                    return None
                found = _enclosed(op, lambda a, b: a * iv.exp(b), logs)
    except (*_GIVE_UP, OscillationError):
        return None
    return None if found is None else ends(found)


__all__ = ["enclosure", "ends", "number"]
