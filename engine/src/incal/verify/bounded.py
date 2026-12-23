r"""Expansions with a proven bound for the rest, from a known ``n`` on.

:mod:`incal.verify.growth` writes a sequence as a sum of monomials and says
of the rest only how fast it grows: ``\frac{1}{n^2+1} = n^{-2} - n^{-4} +
O(n^{-6})``. That is enough for a limit and for convergence. For the *value*
of a series the rest needs a number: here every expansion holds as

    ``|a_n - \sum_i c_i m_i(n)| \le K\,r(n)`` for every whole ``n \ge N``,

with the start ``N`` given at the beginning, ``r`` the monomial of the rest
and ``K`` an upper bound worked out with interval arithmetic
(:attr:`.growth.Series.size`).

:class:`BoundedWork` does the arithmetic of :class:`.growth.Work` and
carries ``K`` along. Three facts are used.

* A monomial ``m = e^{\sum c_i g_i}`` that tends to 0 falls for every ``n \ge
  N`` when its logarithm has a negative slope there; then its largest value is
  ``m(N)`` (:meth:`Start.top`). The ``g_i`` are ``n^a (\ln n)^b``,
  ``\ln\ln n`` and ``e^{cn}``. Their slopes fall behind each other from ``N`` on, so the slope
  at ``N`` decides (:meth:`Start.falls`).
* ``\sum_{i \ge j} |c_i \epsilon^i| \le \frac{C s^j}{1 - \rho s}`` when
  ``|\epsilon| \le s``, ``|c_j| \le C`` and ``|c_{i+1}| \le \rho |c_i|``.
* Stirling's series for ``u > 0`` is wrong by at most the first term left out.

An expansion that needs a larger ``N`` raises :class:`TooEarlyError`.
"""

from __future__ import annotations

from typing import Any, Final

import mpmath
from mpmath import iv

from incal.ir.nodes import Sym
from incal.verify.constants import DIGITS, ONE, Num, UnsupportedError, inverse
from incal.verify.growth import (
    LOGARITHMS,
    NOTHING,
    UNIT,
    Expander,
    Mono,
    N,
    Series,
    Work,
    compare,
    direction,
    larger,
    ordered,
    times,
    to_power,
)

Iv = Any

GUARD: Final = 10
"""Digits of a constant that are not trusted (of :data:`.constants.DIGITS`)."""


class TooEarlyError(Exception):
    """A bound that does not hold yet at the start ``N``."""


def enclosed(c: Num) -> Iv:
    """An interval around a constant."""
    q = c.rational
    if q is not None:
        return iv.mpf(q.numerator) / q.denominator
    with mpmath.workdps(DIGITS):
        v = c.value()
        away = abs(v) * mpmath.mpf(10) ** (GUARD - DIGITS)
        low, high = v - away, v + away
    return iv.mpf([low, high])


def upper(v: Iv) -> Iv:
    """The upper end, as an interval."""
    return iv.mpf(v.b)


def size_of(v: Iv) -> Iv:
    """The largest absolute value in an interval."""
    return upper(iv.fabs(v))


def _positive(v: Iv) -> Iv:
    """The upper end when it is positive, else 0."""
    return upper(v) if bool(v.b > 0) else iv.mpf(0)


class Start:
    """Monomials for every ``n \\ge N``: their values at ``N``, and whether
    they fall from there on."""

    def __init__(self, at: int) -> None:
        self.at = at
        self.log = iv.log(iv.mpf(at))
        self.values: dict[Mono, Iv] = {}
        self.tops: dict[Mono, Iv] = {}

    def value(self, m: Mono) -> Iv:
        """``m(N)``."""
        found = self.values.get(m)
        if found is None:
            found = self.values[m] = self._value(m)
        return found

    def _value(self, m: Mono) -> Iv:
        if m == UNIT:
            return iv.mpf(1)
        if m == N:
            return iv.mpf(self.at)
        if m == LOGARITHMS[0]:
            return self.log
        if m == LOGARITHMS[1]:
            return iv.log(self.log)
        if m == LOGARITHMS[2] or m.depth:
            raise UnsupportedError("too many logarithms inside each other")
        total = iv.mpf(0)
        for g, c in m.log:
            total += enclosed(c) * self.value(g)
        return iv.exp(total)

    # -- slopes ------------------------------------------------------------------------------
    def slope(self, g: Mono) -> Iv:
        """``g'(N)`` for ``n^a (\\ln n)^b``, ``\\ln\\ln n`` and ``e^{cn}``."""
        if is_exponential(g):
            return self.value(g) * enclosed(g.log[0][1])
        a, b = shape(g)
        if a is None:
            return 1 / (iv.mpf(self.at) * self.log)
        return self.value(g) * (enclosed(a) + enclosed(b) / self.log) / self.at

    def behind(self, g: Mono, h: Mono) -> Iv:
        """``\\frac{g'}{h'}`` at ``N`` for a ``g`` that grows more slowly than
        ``h``; it falls from ``N`` on."""
        if is_exponential(h):
            return self._behind_exponential(g, h)
        (a, b), (c, d) = shape(g), shape(h)
        if c is None:
            raise UnsupportedError("nothing grows more slowly than a double logarithm")
        if a is not None:
            # With L = ln n the ratio is n^(a-c) L^(b-d) (aL + b)/(cL + d). The
            # slope of its logarithm over L is
            # (a - c) + (b - d)/L + (ad - bc)/((aL + b)(cL + d)).
            u, v, s, t = (enclosed(x) for x in (a, b, c, d))
            low, high = u * self.log + v, s * self.log + t
            if not (bool(low.a > 0) and bool(high.a > 0)):
                raise TooEarlyError
            if a == c:  # (b - d)(1/L - a/((aL + b)(aL + d))), and b < d
                holds = a.sign() == 0 or (bool(v.a >= 0) and bool((u * self.log).a >= 1))
            else:
                rise = u - s + _positive(v - t) / self.log + _positive((u * t - v * s) / low / high)
                holds = bool(rise.b < 0)
            if not holds:
                raise TooEarlyError
        return self.slope(g) / self.slope(h)

    def _behind_exponential(self, g: Mono, h: Mono) -> Iv:
        """The same for ``h = e^{cn}``: ``\\ln g'`` grows by less than ``c``
        from each ``n`` to the next."""
        c = enclosed(h.log[0][1])
        if is_exponential(g):
            return self.slope(g) / self.slope(h)
        a, b = shape(g)
        most = iv.mpf(0) if a is None else enclosed(a) + iv.fabs(enclosed(b)) + 1
        if not bool((most / self.at).b < c.a):
            raise TooEarlyError
        return self.slope(g) / self.slope(h)

    def falls(self, m: Mono) -> Iv:
        """``c_1 + \\sum_{c_i > 0} c_i \\frac{g_i'}{g_1'}`` at ``N``: when it is
        negative, ``\\ln m`` falls for every ``n \\ge N``, at least as fast as
        this number times ``g_1``."""
        lead, c = m.log[0]
        total = enclosed(c)
        for g, d in m.log[1:]:
            if d.sign() > 0:
                total += enclosed(d) * self.behind(g, lead)
        if not bool(total.b < 0):
            raise TooEarlyError
        return total

    def top(self, m: Mono) -> Iv:
        """The largest value of ``m`` for ``n \\ge N``, for an ``m`` that does
        not grow."""
        found = self.tops.get(m)
        if found is None:
            if m != UNIT:
                if direction(m) > 0:
                    raise UnsupportedError("a monomial that grows has no largest value")
                self.falls(m)
            found = self.tops[m] = upper(self.value(m))
        return found


def is_exponential(g: Mono) -> bool:
    """``e^{cn}`` with ``c > 0``."""
    return len(g.log) == 1 and g.log[0][0] == N and g.log[0][1].sign() > 0


def shape(g: Mono) -> tuple[Num | None, Num]:
    """``(a, b)`` for ``n^a (\\ln n)^b``, ``(None, 0)`` for ``\\ln\\ln n``."""
    zero = ONE - ONE
    if g == LOGARITHMS[1]:
        return None, zero
    a = b = zero
    for h, c in g.log:
        if h == LOGARITHMS[0]:
            a = c
        elif h == LOGARITHMS[1]:
            b = c
        else:
            raise UnsupportedError("a growth that is not bounded here")
    if a.sign() < 0 or (a.sign() == 0 and b.sign() <= 0):
        raise UnsupportedError("a growth that is not bounded here")
    return a, b


class BoundedWork(Work):
    """The arithmetic of expansions with bounds for ``n \\ge N``."""

    def __init__(self, terms: int, start: Start) -> None:
        super().__init__(terms)
        self.start = start

    @property
    def key(self) -> tuple[int, ...]:
        """The bounds hold from the start on, at the current precision."""
        return (self.terms, self.start.at, iv.prec)

    # -- bounds ------------------------------------------------------------------------------
    def ratio(self, m: Mono, k: Mono) -> Iv:
        """The largest value of ``\\frac{m}{k}`` for ``m`` at most as large as
        ``k``."""
        return iv.mpf(1) if m == k else self.start.top(times(m, to_power(k, -ONE)))

    def height(self, s: Series, m: Mono) -> Iv:
        """``C`` with ``|s| \\le C\\,m`` for ``n \\ge N``."""
        total = iv.mpf(0)
        for c, k in s.terms:
            total += size_of(enclosed(c)) * self.ratio(k, m)
        if s.rest is not None:
            total += s.size * self.ratio(s.rest, m)
        return upper(total)

    def keeps_its_sign(self, s: Series) -> None:
        if not s.is_zero:
            _, _, eps = self.small_part(s)
            if not eps.is_zero and not bool(self.height(eps, UNIT).b < 1):
                raise TooEarlyError

    # -- arithmetic --------------------------------------------------------------------------
    def _bounded(self, parts: dict[Mono, Num], rests: list[tuple[Mono, Iv]]) -> Series:
        whole = [(c, m) for m, c in ordered(parts)]
        rest: Mono | None = None
        for m, _ in rests:
            rest = larger(rest, m)
        kept = [(c, m) for c, m in whole if rest is None or compare(m, rest) > 0]
        if len(kept) > self.terms:
            rest = larger(rest, kept[self.terms][1])
            kept = kept[: self.terms]
        if rest is None:
            return Series(tuple(kept))
        size = iv.mpf(0)
        for c, m in whole[len(kept) :]:
            size += size_of(enclosed(c)) * self.ratio(m, rest)
        for m, k in rests:
            size += k * self.ratio(m, rest)
        return Series(tuple(kept), rest, upper(size))

    def add(self, *parts: Series) -> Series:
        out: dict[Mono, Num] = {}
        rests: list[tuple[Mono, Iv]] = []
        for s in parts:
            if s.rest is not None:
                rests.append((s.rest, s.size))
            for c, m in s.terms:
                out[m] = out[m] + c if m in out else c
        self.spend(len(out))
        return self._bounded(out, rests)

    def times(self, a: Series, b: Series) -> Series:
        if a.is_zero or b.is_zero:
            return NOTHING
        self.spend(len(a.terms) * len(b.terms) + 1)
        out: dict[Mono, Num] = {}
        for c, m in a.terms:
            for d, k in b.terms:
                p = times(m, k)
                out[p] = out[p] + c * d if p in out else c * d
        rests: list[tuple[Mono, Iv]] = []
        for s, other in ((a, b), (b, a)):
            if s.rest is not None:
                top = other.terms[0][1] if other.terms else other.rest
                assert top is not None
                rests.append((times(s.rest, top), s.size * self.height(other, top)))
        return self._bounded(out, rests)

    def scaled(self, a: Series, c: Num) -> Series:
        out = super().scaled(a, c)
        if out.rest is None:
            return out
        return Series(out.terms, out.rest, upper(a.size * size_of(enclosed(c))))

    # -- power series ------------------------------------------------------------------------
    def left_out(self, eps: Series, m: Mono, j: int, growth: Any) -> Series:
        top = eps.terms[0][1] if eps.terms else eps.rest
        assert top is not None
        height = self.height(eps, top)
        s = height * self.start.top(top)
        first, rho = iv.mpf(1), iv.mpf(1)
        if isinstance(growth, Num):  # the coefficients of (1 + x)^r
            r = enclosed(growth)
            for i in range(j):
                first *= iv.fabs(r - i) / (i + 1)
            rho = 1 + _positive((iv.fabs(r) + j) / (j + 1) - 1)
        if not bool((rho * s).b < 1):
            raise TooEarlyError
        return Series((), m, upper(size_of(first) * height**j / (1 - rho * s)))

    def after(self, last: Series, c: Num) -> Series:
        top = last.terms[0][1] if last.terms else last.rest
        assert top is not None
        return Series((), top, upper(size_of(enclosed(c)) * self.height(last, top)))

    def small_part(self, s: Series) -> tuple[Num, Mono, Series]:
        c, m, eps = super().small_part(s)
        if eps.rest is None:
            return c, m, eps
        factor = size_of(enclosed(inverse(c)))
        return c, m, Series(eps.terms, eps.rest, upper(s.size * factor))


def expander(n: Sym, terms: int, at: int) -> tuple[Expander, Start]:
    """Reads expressions in ``n`` as expansions with bounds for ``n \\ge``
    ``at``."""
    start = Start(at)
    return Expander(n, terms, BoundedWork(terms, start)), start


__all__ = [
    "BoundedWork",
    "Start",
    "TooEarlyError",
    "enclosed",
    "expander",
    "is_exponential",
    "shape",
    "size_of",
    "upper",
]
