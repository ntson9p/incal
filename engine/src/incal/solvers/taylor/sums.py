r"""Sums of series in the powers of ``t``: terms ``c\,t^m\,F(b t^k)`` with the
known series of ``F`` put in, the index moved and the series with the same
powers added.

:class:`Total` is a finite number of terms and some series ``\sum_{n \ge m} a_n
t^{Kn+M}``. :class:`Reach` is the set of the numbers ``t`` for which they hold.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import REALS, Add, And, Expr, Frac, In, Int, Le, Lt, Mul, Neg, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.present.latex import to_latex
from incal.solvers.taylor.general import ONE, General, Part, added
from incal.solvers.taylor.rewrite import Flat, Written, constant
from incal.solvers.taylor.table import Where, is_negative, minus, standard
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import mp_value

_Q1: Final = Fraction(1)
_DPS: Final = 50
MAX_SEARCH: Final = 80
"""So many powers of ``t`` are looked at for the first terms."""


# -- where a series holds --------------------------------------------------------------------------
@dataclass(frozen=True)
class Reach:
    """``-R < t < R``, with the ends that belong to it; ``radius`` is ``None``
    for all numbers."""

    radius: Expr | None = None
    low: bool = False
    high: bool = False

    def within(self, other: Reach) -> Reach:
        """The numbers in both."""
        if self.radius is None:
            return other
        if other.radius is None:
            return self
        order = _order(self.radius, other.radius)
        if order == 0:
            return replace(self, low=self.low and other.low, high=self.high and other.high)
        return self if order < 0 else other

    def ends(self, a: Expr) -> tuple[Expr, Expr]:
        """``a - R`` and ``a + R``."""
        assert self.radius is not None
        return _written(constant(add(a, neg(self.radius)))), constant(add(a, self.radius))

    def statement(self, x: Sym, a: Expr) -> Expr:
        """The set of the numbers ``x``, for ``t = x - a``."""
        if self.radius is None:
            return In(x, REALS)
        lower, upper = self.ends(a)
        first = Le(lower, x) if self.low else Lt(lower, x)
        return And((first, Le(x, upper) if self.high else Lt(x, upper)))


def _written(e: Expr) -> Expr:
    """``1 - \\sqrt{2}`` for ``-(\\sqrt{2} - 1)``, also over a number."""
    if not isinstance(e, Neg):
        return e
    top = e.arg.num if isinstance(e.arg, Frac) else e.arg
    if not isinstance(top, Add):
        return e
    turned = (t.arg if isinstance(t, Neg) else neg(t) for t in top.terms)
    terms = sorted(turned, key=lambda t: isinstance(t, Neg))
    if isinstance(terms[0], Neg):
        return e
    return Frac(add(*terms), e.arg.den) if isinstance(e.arg, Frac) else add(*terms)


def _order(a: Expr, b: Expr) -> int:
    if a == b:
        return 0
    with mpmath.workdps(_DPS):
        u, v = mp_value(a, {}), mp_value(b, {})
        if u is None or v is None:
            raise UnsupportedError("a radius without a value")
        gap = u - v
        if abs(gap) < mpmath.mpf(10) ** (-_DPS // 2) * abs(u):
            return 0
        return 1 if gap.real > 0 else -1


def reach_of(where: Where, b: Expr, k: int) -> Reach:
    """Where a series in ``u = b t^k`` holds."""
    if where == "all":
        return Reach()
    size = minus(b) if is_negative(b) else b
    radius = constant(Frac(ONE, size)) if size != ONE else ONE
    if k > 1 and radius != ONE:
        radius = _root(radius, k)
    at_one, at_minus_one = where in ("closed", "high"), where in ("closed", "low")
    if is_negative(b):
        at_one, at_minus_one = at_minus_one, at_one
    # at t = R the argument has the sign of b, at t = -R that of b (-1)^k
    return Reach(radius, at_minus_one if k % 2 else at_one, at_one)


def _root(r: Expr, k: int) -> Expr:
    """``\\sqrt[k]{r}``: ``\\sqrt[4]{4} = \\sqrt{2}``."""
    q = rational_value(r)
    if q is not None:
        for d in range(k, 1, -1):
            top, below = _whole_root(q.numerator, d), _whole_root(q.denominator, d)
            if k % d == 0 and top is not None and below is not None:
                r, k = num(Fraction(top, below)), k // d
                break
    return r if k == 1 else constant(Root(r, Int(k)))


def _whole_root(n: int, d: int) -> int | None:
    guess = round(n ** (1 / d))
    return next((c for c in (guess - 1, guess, guess + 1) if c > 0 and c**d == n), None)


# -- a finite part and series ---------------------------------------------------------------------
@dataclass(frozen=True)
class Total:
    """``\\sum_m c_m t^m`` plus series."""

    rest: dict[int, Expr] = field(default_factory=dict)
    parts: tuple[Part, ...] = ()

    def written(self, t: Expr) -> Expr:
        """The terms below the first power of the series, the series, and the
        other terms."""
        first = min((p.exponent(p.first) for p in self.parts), default=0)
        shown = {m: monomial_of(c, m, t) for m, c in sorted(self.rest.items())}
        lower = [e for m, e in shown.items() if m <= first or not self.parts]
        upper = [e for m, e in shown.items() if m > first and self.parts]
        return add(*lower, *(p.series(t) for p in self.parts), *upper)

    def coefficient(self, k: int) -> Expr:
        """The coefficient of ``t^k``."""
        values = [self.rest[k]] if k in self.rest else []
        for p in self.parts:
            n, over = divmod(k - p.start, p.step)
            if not over and n >= p.first:
                values.append(p.at(n))
        values = [v for v in values if rational_value(v) != 0]
        if not values:
            return Int(0)
        whole = values[0] if len(values) == 1 else add(*values)
        return constant(whole) if isinstance(whole, Add) else whole

    def first_terms(self, count: int) -> list[tuple[int, Expr]]:
        """The first terms that are not 0, as ``(power, coefficient)``."""
        out: list[tuple[int, Expr]] = []
        start = min((*self.rest, *(p.exponent(p.first) for p in self.parts)), default=0)
        for k in range(start, start + MAX_SEARCH):
            c = self.coefficient(k)
            if rational_value(c) != 0:
                out.append((k, c))
            if len(out) == count:
                break
        return out


def monomial_of(c: Expr, m: int, t: Expr) -> Expr:
    """``c t^m``: ``-\\frac{x^3}{6}``."""
    letter = Sym("t")
    return substitute(Flat(c, m, ()).written(letter), {letter: t})


def part_of(w: Written) -> Part:
    """``c\\,t^m\\,F(b t^k)`` as one series."""
    assert w.unit is not None
    s, u = standard(w.unit), w.unit
    a = s.a
    b = rational_value(u.b)
    if b is not None:
        a = a.raised(b, s.step, s.start)
    elif is_negative(u.b):
        a = a.raised(Fraction(-1), s.step, s.start).with_power(minus(u.b), s.step, s.start)
    else:
        a = a.with_power(u.b, s.step, s.start)
    q = rational_value(w.c)
    if q is not None:
        a = a.times(q)
    elif is_negative(w.c):
        a = _times(a.times(Fraction(-1)), minus(w.c))
    else:
        a = _times(a, w.c)
    return Part((a,), u.k * s.step, u.k * s.start + w.m, s.first)


def _times(a: General, c: Expr) -> General:
    """Times a number that is not rational: ``\\frac{3\\sqrt{2}}{2}`` is
    ``\\frac{3}{2}`` times ``\\sqrt{2}``."""
    q, front = split(c)
    return a.times(q, front)


def split(c: Expr) -> tuple[Fraction, Expr]:
    """``(q, rest)`` with ``c = q \\cdot rest`` for a rational ``q``."""
    if isinstance(c, Neg):
        q, rest = split(c.arg)
        return -q, rest
    if isinstance(c, Frac):
        (q, above), (p, below) = split(c.num), split(c.den)
        return q / p, above if below == ONE else Frac(above, below)
    if isinstance(c, Mul):
        q = _Q1
        kept: list[Expr] = []
        for f in c.factors:
            r = rational_value(f)
            if r is None:
                kept.append(f)
            else:
                q *= r
        return q, mul(*kept) if kept else ONE
    r = rational_value(c)
    return (_Q1, c) if r is None else (r, ONE)


def alone(terms: Iterable[Written]) -> Total:
    """Every term with its own series."""
    rest: dict[int, Expr] = {}
    parts = []
    for w in terms:
        if w.unit is None:
            _put(rest, w.m, w.c)
        else:
            parts.append(part_of(w))
    return Total(rest, tuple(parts))


def _put(rest: dict[int, Expr], m: int, c: Expr) -> None:
    whole = constant(add(rest[m], c)) if m in rest else c
    if rational_value(whole) == 0:
        rest.pop(m, None)
    else:
        rest[m] = whole


# -- one series for each kind of powers ------------------------------------------------------------
@dataclass(frozen=True)
class Joined:
    """The result of :func:`joined` and what was done."""

    total: Total
    added: bool = False
    """Two series became one."""
    cancelled: bool = False
    """Terms of a series and single terms cancelled or were put together."""


def joined(total: Total) -> Joined:
    """The series with the same powers added, and the first terms put
    together with the single terms."""
    rest = dict(total.rest)
    groups: dict[tuple[int, int], list[Part]] = {}
    for p in total.parts:
        groups.setdefault((p.step, p.start % p.step), []).append(p)
    parts: list[Part] = []
    several = cancelled = False
    for members in groups.values():
        whole = _aligned(members, rest)
        several |= len(members) > 1
        if whole is not None:
            parts.append(whole)
    out = []
    for p in parts:
        q, changed = _absorbed(p, rest)
        cancelled |= changed
        out.append(_shortest(q))
    out.sort(key=lambda p: p.exponent(p.first))
    return Joined(Total(dict(sorted(rest.items())), tuple(out)), several, cancelled)


def _aligned(members: list[Part], rest: dict[int, Expr]) -> Part | None:
    """The series added, with the powers of the first one."""
    start, step = members[0].start, members[0].step
    moved = [p.moved((start - p.start) // step) for p in members]
    first = max(p.first for p in moved)
    for p in moved:
        for n in range(p.first, first):
            _put(rest, p.exponent(n), p.at(n))
    terms: list[General] = []
    for a in (a for p in moved for a in p.terms):
        for i, b in enumerate(terms):
            both = added(b, a)
            if both is not None:
                terms[i] = both
                break
        else:
            terms.append(a)
    kept = tuple(a for a in terms if a.q)
    return _halved(Part(kept, step, start, first)) if kept else None


def _halved(p: Part) -> Part:
    """``\\frac{1 - (-1)^n}{n} t^n`` is 0 for the even ``n``: only ``n = 2k + 1``
    is left, ``\\frac{2}{2k+1} t^{2k+1}``."""
    if len(p.terms) != 2 or p.terms[0].binomials:
        return p
    a, b = p.terms
    if a.sign == b.sign or replace(a, sign=0, q=abs(a.q)) != replace(b, sign=0, q=abs(b.q)):
        return p
    j = 0 if a.q == b.q else 1  # the numbers n that are left: 2k + j
    plain = b if a.sign else a
    first = (p.first - j + 1) // 2
    whole = plain.times(Fraction(2)).stretched(2, j)
    return Part((whole,), 2 * p.step, p.start + p.step * j, first)


def _absorbed(p: Part, rest: dict[int, Expr]) -> tuple[Part, bool]:
    """``-1 + \\sum_{n \\ge 0} \\frac{t^n}{n!} = \\sum_{n \\ge 1}`` and ``1 +
    \\sum_{n \\ge 1} (n+1)t^n = \\sum_{n \\ge 0}``."""
    changed = False
    while (n := p.first - 1) >= -MAX_SEARCH and p.is_defined(n) and p.exponent(n) in rest:
        gap = constant(add(p.at(n), neg(rest[p.exponent(n)])))
        if rational_value(gap) != 0:
            break
        del rest[p.exponent(n)]
        p, changed = replace(p, first=n), True
    for _ in range(MAX_SEARCH):
        e, value = p.exponent(p.first), p.at(p.first)
        if rational_value(value) == 0:
            p = replace(p, first=p.first + 1)
        elif e in rest:
            _put(rest, e, value)
            p, changed = replace(p, first=p.first + 1), True
        else:
            break
    return p, changed


def _shortest(p: Part) -> Part:
    """The index moved so that the series is written in the shortest way."""
    e = p.exponent(p.first)
    low = p.start % p.step
    starts = dict.fromkeys((p.start, low, e, low - p.step, low + p.step))
    short = replace(p, terms=tuple(a.simplified() for a in p.terms))
    found = [q.moved((s - p.start) // p.step) for s in starts for q in (p, short)]
    usable = [q for q in found if q.first >= 0 and q.is_defined(q.first)]
    return min(usable or [p], key=lambda q: _length(q, q.start == p.start))


def _length(p: Part, same: bool) -> tuple[int, int]:
    t = Sym("t")
    signs = sum(a.sign != 0 and a.q < 0 for a in p.terms)
    away = 0 if 0 <= p.start < p.step else 12 if p.start < 0 else 2
    return len(to_latex(p.series(t))) + away + signs, 0 if same else 1


__all__ = [
    "Joined",
    "Reach",
    "Total",
    "alone",
    "joined",
    "monomial_of",
    "part_of",
    "reach_of",
]
