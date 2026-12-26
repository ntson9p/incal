r"""Values of Mellin transforms from their definition (ADR-0022 §7).

.. math:: F(s) = \int_0^\infty x^{s-1}f(x)\,dx

With ``x = e^v`` the integral is one over the whole line,
``\int_{-\infty}^\infty e^{sv}f(e^v)\,dv``, and for a function without corners the sum of
its values on a grid is exact to the working precision. A function with corners or jumps is
integrated piece by piece. A wave that does not become small (``\sin x``) is multiplied by a
smooth step from 1 to 0 far away from 0, which changes the integral by less than the last
digit; its mean (``\frac12`` for ``\sin^2 x``) is integrated separately.

The strip ``a < s < b`` in which the integral exists is measured, too: ``f`` is about
``x^{-a}`` next to 0 and about ``x^{-b}`` for large ``x``, and a wave ``\sin(x^p)`` makes the
right end larger by ``p``. No table of transforms is used here.
"""

from __future__ import annotations

from bisect import bisect_left
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
from itertools import pairwise
from math import lcm
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Lt,
    Mul,
    Neg,
    Piecewise,
    Pow,
    Sym,
)
from incal.ir.subst import free_letters, substitute
from incal.verify.constants import UnsupportedError
from incal.verify.evaluate import mp_value

DIGITS: Final = 30
STRIP_DIGITS: Final = 600
"""``e^{-x} - 1 + x`` at ``10^{-80}`` has 160 zeros after the point."""
FAR: Final = (20, 40, 80)
"""``f`` is measured at ``10^{\\mp 20}``, ``10^{\\mp 40}`` and ``10^{\\mp 80}``: three places
give ``p`` for ``x^p(\\ln x)^q``."""
NEARER: Final = (10, 20, 40)
"""… and here, when its size falls or grows faster than a power"""
TINY: Final = mpmath.mpf(10) ** 300
"""``e^{-10^{300}}`` counts as 0; numbers of this size have no value elsewhere."""
GRIDS: Final = (
    (Fraction(1, 4), mpmath.mpf("0.37")),
    (Fraction(1, 8), mpmath.mpf("0.21")),
    (Fraction(1, 16), mpmath.mpf("0.44")),
    (Fraction(1, 32), mpmath.mpf("0.13")),
)
"""Grids for ``v = \\ln x`` and where they begin: the sums over two of them agree only when
there is no pole on the way."""
SMALL: Final = mpmath.mpf(10) ** -24
LONG: Final = 4000
AGREE: Final = mpmath.mpf(10) ** -13
"""Two grids must give the same value to this precision."""
WIDTH: Final = 12
"""The smooth step ``\\frac12\\operatorname{erfc}\\frac{x-r}{w}``: ``e^{-w^2/4}`` is
``2 \\cdot 10^{-16}``."""
REACH: Final = 80
CORNERS: Final = 64
FAST: Final = 12
MEANS: Final = (mpmath.mpf(1), mpmath.mpf("1.7"), mpmath.mpf("2.9"), mpmath.mpf("5.3"))
"""Places at which the mean of a wave is compared with a power"""

type Number = Any
type Env = Mapping[Sym, Any]
type Strip = tuple[Number, Number]
type Grid = tuple[Fraction, Number]


class NoTransformError(UnsupportedError):
    """The integral exists for no ``s``."""


class PoleError(UnsupportedError):
    """The function is not integrable at a place inside."""


AREAS: Final = Sym("~areas")
"""The letter whose value is the :class:`Areas` of a problem"""


@lru_cache(maxsize=256)
def _hankel(n: Number, u: Number, digits: int) -> tuple[Number, Number] | None:
    """``P`` and ``Q`` with ``J_n(u) = \\sqrt{\\frac{2}{\\pi u}}(P\\cos\\chi - Q\\sin\\chi)`` and
    ``\\chi = u - \\frac{(2n+1)\\pi}{4}``, for a large ``u``"""
    term, parts = mpmath.mpf(1), [mpmath.mpf(1), mpmath.mpf(0)]
    for k in range(1, 4 * digits):
        new = term * (4 * n**2 - (2 * k - 1) ** 2) / (8 * k * u)
        if abs(new) > abs(term):
            return None
        term = new
        parts[k % 2] += -term if k % 4 > 1 else term
        if abs(term) < mpmath.mpf(10) ** (-digits - 5):
            return parts[0], parts[1]
    return None


def _turned(n: Number, u: Number, angle: Number) -> Number:
    """``J_n(u)\\cos(a-u) - Y_n(u)\\sin(a-u)``: the wave ``J_n(u)`` with the angle ``a`` in the
    place of ``u``"""
    parts = _hankel(n, u, mpmath.mp.dps)
    if parts is None:
        more = angle - u
        return mpmath.besselj(n, u) * mpmath.cos(more) - mpmath.bessely(n, u) * mpmath.sin(more)
    a = angle - mpmath.pi * (2 * n + 1) / 4
    wave = parts[0] * mpmath.cos(a) - parts[1] * mpmath.sin(a)
    return mpmath.sqrt(2 / (mpmath.pi * u)) * wave


TURNED: Final = {"~besselj": _turned}


def _value(f: Expr, env: Env) -> Number:
    if AREAS in env and any(isinstance(n, Integral) for _, n in f.walk()):
        found: dict[Sym, Number] = {}
        f = _without_areas(f, env, found)
        env = {**env, **found}
    v = mp_value(f, env, TURNED)
    if v is None:
        v = mp_value(_faded(f, env), env, TURNED)
    if v is None:
        raise UnsupportedError("a function without a value")
    return v


def _faded(f: Expr, env: Env) -> Expr:
    """``f`` with 0 for values that are too small for a number: ``e^{-2x^3}`` at ``10^{150}``"""
    if isinstance(f, Pow):
        b, p = mp_value(f.base, env), mp_value(f.exp, env)
        if b is not None and p is not None and mpmath.im(b) == 0 == mpmath.im(p) and b > 0:
            return Int(0) if p * mpmath.log(b) < -TINY else f
    if isinstance(f, Apply) and f.fn == "erfc":
        u = mp_value(f.args[0], env)
        if u is not None and mpmath.im(u) == 0 and u > mpmath.sqrt(TINY):
            return Int(0)
    children = f.children()
    new = tuple(_faded(c, env) for c in children)
    return f if new == children else f.rebuild(new)


# -- integrals up to x ------------------------------------------------------------------------
def _without_areas(f: Expr, env: Env, found: dict[Sym, Number]) -> Expr:
    """``f`` with a new letter for every ``\\int_x^\\infty`` and ``\\int_0^x``"""
    if isinstance(f, Integral) and env[AREAS].reads(f):
        letter = Sym(f"~area{len(found)}")
        found[letter] = env[AREAS].value(f, env)
        return letter
    children = f.children()
    new = tuple(_without_areas(c, env, found) for c in children)
    return f if new == children else f.rebuild(new)


def _taken_out(f: Expr, e: Expr) -> Expr | None:
    """``g`` for ``f = g e``; ``None`` when ``e`` is not a factor"""
    if f == e:
        return Int(1)
    if isinstance(f, Neg):
        g = _taken_out(f.arg, e)
        return None if g is None else Neg(g)
    if isinstance(f, Frac):
        g = _taken_out(f.num, e)
        return None if g is None else Frac(g, f.den)
    if isinstance(f, Mul):
        for i, x in enumerate(f.factors):
            g = _taken_out(x, e)
            if g is not None:
                return Mul((*f.factors[:i], g, *f.factors[i + 1 :]))
    return None


CHUNK: Final = 12


@dataclass
class Areas:
    """``\\int_x^\\infty g(v)\\,dv`` and ``\\int_0^x g(v)\\,dv`` for many ``x``: from one place
    to the next only the integral between the two is new."""

    x: Sym
    _known: dict[Any, tuple[dict[Number, Number], list[Number]]] = field(default_factory=dict)

    def reads(self, e: Integral) -> bool:
        if e.lower is None or e.upper is None or not e.expr.free_of(self.x):
            return False
        up = e.lower == self.x and e.upper == Const(ConstKind.INF)
        return up or (e.lower == Int(0) and e.upper == self.x)

    def value(self, e: Integral, env: Env) -> Number:
        with mpmath.workdps(DIGITS + 12):
            w = mpmath.log(env[self.x])
            way = 1 if e.lower == self.x else -1
            letters = sorted(free_letters(e.expr) - {e.var}, key=lambda s: s.name)
            key = (e, tuple((s, str(env[s])) for s in letters))
            known, places = self._known.setdefault(key, ({}, []))
            if w in known:
                return known[w]
            inner = {**env}

            def g(v: Number) -> Number:
                more = int(1.5 * abs(v)) if abs(v) > 8 else 0  # e^{-v} - 1 for a small v
                with mpmath.workdps(DIGITS + 12 + more):
                    at = mpmath.exp(v)
                    return _value(e.expr, {**inner, e.var: at}) * at

            # always from a place nearer to the end, where the area is smaller: the other way
            # round a small area is the difference of two large ones, and digits are lost
            i = bisect_left(places, way * w)
            if i == len(places) or places[i] - way * w > CHUNK:
                far = w + way * CHUNK
                known[far] = self._to_the_end(g, far, way)
                places.insert(i, way * far)
            at = way * places[i]
            while abs(at - w) > 2:
                known[at - 2 * way] = known[at] + self._between(g, at - 2 * way, at) * way
                at -= 2 * way
                places.insert(i, way * at)
            known[w] = known[at] + self._between(g, w, at) * way
            places.insert(i, way * w)
            return known[w]

    @staticmethod
    def _between(g: Callable[[Number], Number], a: Number, b: Number) -> Number:
        many = int(abs(b - a) / 2) + 1
        places = [a + (b - a) * k / many for k in range(many + 1)]
        # mpmath stops at a small error, not at a small relative one: so the size is taken out
        size = max(abs(g(v)) for v in (a, (a + b) / 2, b))
        if size == 0:
            return mpmath.mpf(0)
        part, error = mpmath.quad(
            lambda v: g(v) / size, places, error=True, method="gauss-legendre", maxdegree=8
        )
        if error > AGREE * max(1, abs(part)):
            raise UnsupportedError("an integral that does not settle")
        return part * size

    def _to_the_end(self, g: Callable[[Number], Number], a: Number, way: int) -> Number:
        total = mpmath.mpf(0)
        at = a
        for _ in range(LONG // 10):
            part = self._between(g, at, at + 2 * way) * way
            total += part
            at += 2 * way
            if abs(part) <= SMALL * SMALL + SMALL * abs(total) and way * at > 0:
                return total
        raise UnsupportedError("an integral that does not end")


# -- waves ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Waves:
    """``f`` with waves that do not end: ``\\sin(cx^p + d)`` and ``J_n(cx^p + d)`` for one
    ``p``"""

    apart: Expr
    """``f`` with the letter :data:`PHASE` for ``x^p`` in the waves"""
    p: Number
    turn: Number
    """All waves come back after this change of ``x^p``."""
    many: int
    """Places in one turn at which the mean is taken"""


PHASE: Final = Sym("~phase")


def angle_in(e: Expr, x: Sym) -> Expr | None:
    """``u`` for ``\\sin u``, ``\\cos u`` and ``J_n(u)``"""
    if not isinstance(e, Apply) or e.fn not in ("sin", "cos", "besselj"):
        return None
    u = e.args[-1]
    return None if u.free_of(x) or not all(a.free_of(x) for a in e.args[:-1]) else u


def waves(f: Expr, x: Sym, env: Env, end: int) -> Waves | None:
    """``end`` 1: for large ``x``; -1: next to 0"""
    found: dict[Expr, tuple[Number, Number]] = {}
    powers: list[Number] = []
    for _, n in f.walk():
        u = angle_in(n, x)
        if u is None or u in found:
            continue
        p = _slope([_size(u, {**env, x: mpmath.mpf(10) ** (end * k)}) for k in FAR], FAR, end)
        if end * p <= mpmath.mpf(1) / 1000:
            continue  # the angle tends to a number, or changes like \\ln x
        p = _simple(p)
        at = [_value(u, {**env, x: mpmath.mpf(k)}) for k in (1, 2, 3)]
        c = (at[1] - at[0]) / (mpmath.mpf(2) ** p - 1)
        d = at[0] - c
        if abs(at[2] - c * mpmath.mpf(3) ** p - d) > mpmath.mpf(10) ** (10 - mpmath.mp.dps):
            raise UnsupportedError("a wave with another angle")
        found[u] = (c, d)
        powers.append(p)
    if not found:
        return None
    if any(p != powers[0] for p in powers):
        raise UnsupportedError("waves with different powers")
    first = next(iter(found.values()))[0]
    parts = [
        Fraction(str(mpmath.nstr(c / first, 25))).limit_denominator(60) for c, _ in found.values()
    ]
    for q, (c, _) in zip(parts, found.values(), strict=True):
        if abs(c / first - mpmath.mpf(q.numerator) / q.denominator) > mpmath.mpf(10) ** -20:
            raise UnsupportedError("waves that do not come back together")
    unit = lcm(*(q.denominator for q in parts))
    apart = _with_phase(f, {u: _angle(c, d) for u, (c, d) in found.items()})
    highest = max(abs(q) for q in parts) * unit
    many = 8 * int(highest) + 8
    if many > 400:
        raise UnsupportedError("waves with very different speeds")
    return Waves(apart, powers[0], abs(2 * mpmath.pi * unit / first), many)


def _simple(p: Number) -> Number:
    q = Fraction(str(mpmath.nstr(p, 20))).limit_denominator(12)
    near = mpmath.mpf(q.numerator) / q.denominator
    return near if abs(near - p) < mpmath.mpf(1) / 200 else p


@dataclass(frozen=True)
class _Angle:
    c: Number
    d: Number


def _angle(c: Number, d: Number) -> _Angle:
    return _Angle(c, d)


def _with_phase(f: Expr, angles: Mapping[Expr, _Angle]) -> Expr:
    if isinstance(f, Apply) and f.fn in ("sin", "cos") and f.args[0] in angles:
        a = angles[f.args[0]]
        return Apply(f.fn, (Add((Mul((_exact(a.c), PHASE)), _exact(a.d))),))
    if isinstance(f, Apply) and f.fn == "besselj" and f.args[1] in angles:
        n, u = f.args
        a = angles[u]
        if a.c < 0:
            raise UnsupportedError("a Bessel function of a negative number")
        return Apply("~besselj", (n, u, Add((Mul((_exact(a.c), PHASE)), _exact(a.d)))))
    children = f.children()
    new = tuple(_with_phase(c, angles) for c in children)
    return f if new == children else f.rebuild(new)


def _exact(v: Number) -> Expr:
    """The binary number as a fraction"""
    if mpmath.im(v) != 0:
        raise UnsupportedError("a wave with a complex angle")
    man, exp = mpmath.mpf(mpmath.re(v)).man_exp
    return num(Fraction(int(man)) * Fraction(2) ** int(exp))


def _phases(w: Waves, x: Sym, at: Number, env: Env, start: Number = 0) -> list[Number]:
    """``f`` at ``x`` for all phases of its waves"""
    here = {**env, x: at}
    return [_value(w.apart, {**here, PHASE: start + w.turn * k / w.many}) for k in range(w.many)]


def _with_slow_phase(f: Expr, x: Sym) -> Expr:
    """``\\cos(b\\ln x + \\varphi)`` for ``\\cos(b\\ln x)``: this wave gets slower and slower"""
    if isinstance(f, Apply) and f.fn in ("sin", "cos"):
        angle = f.args[0]
        logs = [n for _, n in angle.walk() if isinstance(n, Apply) and n.fn == "ln"]
        return Apply(f.fn, (Add((angle, PHASE)),)) if any(not n.free_of(x) for n in logs) else f
    children = f.children()
    new = tuple(_with_slow_phase(c, x) for c in children)
    return f if new == children else f.rebuild(new)


# -- where the integral exists -------------------------------------------------------------------
def _size(f: Expr, env: Env) -> Number:
    """``|f|``; 0 when all digits of the terms cancel: ``\\coth x - 1`` at ``10^{20}``"""
    if isinstance(f, Add):
        parts = [_value(t, env) for t in f.terms]
        whole = abs(mpmath.fsum(parts))
        noise = max(abs(p) for p in parts) * mpmath.mpf(10) ** (8 - mpmath.mp.dps)
        return whole if whole > noise else mpmath.mpf(0)
    return abs(_value(f, env))


def _slope(sizes: Sequence[Number], places: Sequence[int], end: int) -> Number:
    """``p`` with ``|f| \\approx x^p(\\ln x)^q`` from its sizes at ``10^k``, ``10^{2k}`` and
    ``10^{4k}``"""
    if sizes[-1] == 0:
        return -end * mpmath.inf
    if 0 in sizes:
        raise UnsupportedError("a function that is 0 for a long time")
    a, b, c = (mpmath.log10(v) for v in sizes)
    return end * (c - 2 * b + a) / places[0]


def _edge(f: Expr, x: Sym, env: Env, end: int) -> Number:
    """``p`` with ``|f| \\approx x^p`` next to 0 (``end`` -1) or for large ``x``, with the
    correction for waves; ``\\pm\\infty`` when it falls or grows faster than every power"""
    with mpmath.workdps(STRIP_DIGITS):
        w = waves(f, x, env, end)
        floor = mpmath.mpf(10) ** (60 - STRIP_DIGITS)

        slow = _with_slow_phase(f, x) if w is None else f

        def size(at: Number) -> Number:
            """The size of ``f``, or the mean size for all phases of ``\\cos(b\\ln x)``"""
            if slow == f:
                return _size(f, {**env, x: at})
            rows = [_size(slow, {**env, x: at, PHASE: mpmath.pi * k / 8}) for k in range(8)]
            return mpmath.sqrt(mpmath.fsum(v**2 for v in rows) / 8)

        def sizes(k: int) -> tuple[Number, Number]:
            """The mean and the wave"""
            mean = wave = mpmath.mpf(0)
            for j in range(5):
                at = mpmath.mpf(10) ** (end * k) * (1 + mpmath.mpf(j) / 7)
                if w is None:
                    mean = max(mean, size(at))
                    continue
                rows = _phases(w, x, at, env)
                m = mpmath.fsum(rows) / len(rows)
                top = max(abs(r) for r in rows)
                mean = max(mean, abs(m) if abs(m) > top * floor else 0)
                wave = max(wave, *(abs(r - m) for r in rows))
            return mean, wave

        near = {k: sizes(k) for k in FAR[:2]}
        try:
            table = {**near, FAR[2]: sizes(FAR[2])}
        except UnsupportedError:  # e^{-x^2} at 10^{80} has no value
            table = near

        def edge(which: int) -> Number:
            whole = FAR[2] in table
            p = _slope([table[k][which] for k in FAR], FAR, end) if whole else None
            if p is not None and (abs(p) < FAST or mpmath.isinf(p)):
                return p
            for k in NEARER:
                if k not in table:
                    table[k] = sizes(k)
            q = _slope([table[k][which] for k in NEARER], NEARER, end)
            if abs(q) < FAST:
                raise UnsupportedError("a function without a value far away")
            if p is not None and abs(p) < 1.5 * abs(q):
                return p
            return mpmath.sign(q) * mpmath.inf

        mean = edge(0)
        if w is None or all(row[1] == 0 for row in table.values()):
            return mean
        wave = edge(1) - w.p
        return max(mean, wave) if end > 0 else min(mean, wave)


# -- the integral ------------------------------------------------------------------------------
@dataclass
class Values:
    """Integrals of functions of ``x``, with the values of the functions kept"""

    x: Sym
    principal: bool = False
    """The function may have one simple pole; the integral is its principal value."""
    _strips: dict[Any, Strip] = field(default_factory=dict)
    _cuts: dict[Any, list[Number]] = field(default_factory=dict)
    _grid: dict[Any, dict[int, Number]] = field(default_factory=dict)
    _known: dict[Any, Number] = field(default_factory=dict)
    _areas: Areas = field(init=False)

    def __post_init__(self) -> None:
        self._areas = Areas(self.x)

    def key(self, f: Expr, env: Env) -> Any:
        letters = sorted(free_letters(f) - {self.x}, key=lambda s: s.name)
        return f, tuple((s, str(env[s])) for s in letters if s in env)

    def _env(self, f: Expr, env: Env) -> Env:
        """With the running areas when ``f`` has some"""
        if any(isinstance(n, Integral) for _, n in f.walk()):
            return {**env, AREAS: self._areas}
        return env

    def strip(self, f: Expr, env: Env) -> Strip:
        """``(a, b)``: the integral exists for ``a < s < b``"""
        env = self._env(f, env)
        key = self.key(f, env)
        if key not in self._strips:
            low = high = None
            for g, at in _split(f, self.x):
                if at is not None:
                    continue
                a, b = -_edge(g, self.x, env, -1), -_edge(g, self.x, env, 1)
                low = a if low is None else max(low, a)
                high = b if high is None else min(high, b)
            self._strips[key] = (
                -mpmath.inf if low is None else low,
                mpmath.inf if high is None else high,
            )
        return self._strips[key]

    def at(self, f: Expr, s: Number, env: Env) -> Number:
        """``\\int_0^\\infty x^{s-1}f(x)\\,dx``"""
        env = self._env(f, env)
        key = (self.key(f, env), mpmath.nstr(s, 25))
        if key not in self._known:
            total = mpmath.mpf(0)
            for g, at in _split(f, self.x):
                total += self._impulse(g, at, s, env) if at is not None else self._area(g, s, env)
            self._known[key] = total
        return self._known[key]

    def _impulse(self, g: Expr, u: Expr, s: Number, env: Env) -> Number:
        """``g(x)\\delta(u(x))``"""
        places = self._zeros(u, env)
        total = mpmath.mpf(0)
        for c in places:
            step = c * mpmath.mpf(10) ** -12
            slope = (
                _value(u, {**env, self.x: c + step}) - _value(u, {**env, self.x: c - step})
            ) / (2 * step)
            total += c ** (s - 1) * _value(g, {**env, self.x: c}) / abs(slope)
        return total

    def _area(self, f: Expr, s: Number, env: Env) -> Number:
        low, high = self.strip(f, env)
        if not low < s < high:
            raise NoTransformError("a place outside of the strip")
        inner = self._swapped(f, s, env)
        if inner is not None:
            return inner
        groups = self._apart(f)
        room = min(s - low, high - s, mpmath.mpf(1)) / 3  # not next to an end of a part
        ends = [self.strip(g, env) for g in groups]
        if groups and all(a + room < s < b - room for a, b in ends):
            return mpmath.fsum(self._area(g, s, env) for g in groups)
        for end in (1, -1):
            w = waves(f, self.x, env, end)
            if w is not None and self._stays(w, env, end):
                return self._with_waves(f, w, s, env, end)
        cuts = self.cuts(f, env)
        if not cuts:
            smooth = self._smooth(f, s, env, (low, high), self._pole(f, env))
            if smooth is not None:
                return smooth
        return self._pieces(f, s, env, cuts, (low, high))

    def _swapped(self, f: Expr, s: Number, env: Env) -> Number | None:
        """``cx^p\\int_x^\\infty g(v)\\,dv``: with the other order of integration this is
        ``\\int_0^\\infty g(v)\\int_0^v cx^{s+p-1}\\,dx\\,dv``, and the inner integral is
        ``\\frac{cv^{s+p}}{s+p}`` for ``s + p > 0``; the same for ``\\int_0^x`` and
        ``s + p < 0``."""
        areas = [n for _, n in f.walk() if isinstance(n, Integral)]
        if len(areas) != 1 or not self._areas.reads(areas[0]):
            return None
        (e,) = areas
        front = _taken_out(f, e)
        if front is None:
            return None
        places = [_value(front, {**env, self.x: mpmath.mpf(k)}) for k in (1, 2, 5)]
        if not places[0] or places[1] / places[0] <= 0:
            return None
        p = mpmath.log(places[1] / places[0], 2)
        if abs(places[2] / places[0] - mpmath.mpf(5) ** p) > mpmath.mpf(10) ** -25:
            return None
        g = substitute(e.expr, {e.var: self.x})
        way = 1 if e.lower == self.x else -1
        low, high = self.strip(g, env)
        at = s + p
        if way * at <= 0 or not low < at + 1 < high:
            return None
        return way * places[0] * self.at(g, at + 1, env) / at

    def _apart(self, f: Expr) -> list[Expr]:
        """The terms with a sine or a cosine and the other ones, when there are both"""
        if not isinstance(f, Add):
            return []
        groups: tuple[list[Expr], list[Expr]] = ([], [])
        for t in f.terms:
            wavy = any(angle_in(n, self.x) is not None for _, n in t.walk())
            groups[wavy].append(t)
        if not all(groups):
            return []
        return [Add(tuple(g)) if len(g) > 1 else g[0] for g in groups]

    def _stays(self, w: Waves, env: Env, end: int) -> bool:
        """The wave does not fall like ``e^{-x}``."""
        at = mpmath.mpf(10) ** (3 * end)
        return bool(max(abs(v) for v in _phases(w, self.x, at, env)) > mpmath.mpf(10) ** -40)

    # corners and jumps
    def cuts(self, f: Expr, env: Env) -> list[Number]:
        key = self.key(f, env)
        if key not in self._cuts:
            found: list[Number] = []
            for _, n in f.walk():
                if isinstance(n, Apply) and n.fn in ("step", "abs", "sgn", "rect", "tri"):
                    u = n.args[0]
                    if n.fn == "rect":
                        half = Frac(num(1), num(2))
                        found += self._zeros(Add((u, half)), env) + self._zeros(
                            Add((u, Neg(half))), env
                        )
                    elif n.fn == "tri":
                        for k in (-1, 0, 1):
                            found += self._zeros(Add((u, num(k))), env)
                    else:
                        found += self._zeros(u, env)
                elif isinstance(n, Piecewise):
                    for _, c in n.pieces:
                        for _, r in c.walk():
                            if isinstance(r, (Gt, Lt, Ge, Le)):
                                found += self._zeros(Add((r.lhs, Neg(r.rhs))), env)
            self._cuts[key] = _distinct(found)
        return self._cuts[key]

    def _zeros(self, u: Expr, env: Env) -> list[Number]:
        """Where ``u`` changes its sign, for ``e^{-9} < x < e^9``"""
        if u.free_of(self.x):
            return []
        if isinstance(u, Frac):  # the sign changes at a pole, too
            return _distinct(self._zeros(u.num, env) + self._zeros(u.den, env))

        def g(v: Number) -> Number:
            return mpmath.re(_value(u, {**env, self.x: mpmath.exp(v)}))

        out: list[Number] = []
        before: tuple[Number, Number] | None = None
        for k in range(-9 * 16, 9 * 16 + 1):
            v = mpmath.mpf(k) / 16 + mpmath.mpf("0.0173")
            here = g(v)
            if here == 0:
                out.append(mpmath.exp(v))
            elif before is not None and before[1] * here < 0:
                out.append(mpmath.exp(_bisected(g, before[0], v)))
            before = (v, here)
            if len(out) > CORNERS:
                raise UnsupportedError("a function with many corners")
        return _distinct(out)

    # smooth functions
    def _pole(self, f: Expr, env: Env) -> Number | None:
        """The place where a denominator changes its sign"""
        if not self.principal:
            return None
        found: list[Number] = []
        for _, n in f.walk():
            if isinstance(n, Frac):
                found += self._zeros(n.den, env)
        found = _distinct(found)
        if len(found) > 1:
            raise PoleError("more than one pole")
        return found[0] if found else None

    def _smooth(
        self, f: Expr, s: Number, env: Env, strip: Strip, pole: Number | None
    ) -> Number | None:
        """The sum over a grid, and the same with a grid of half the size; a pole is in the
        middle between two places of the grid, where its two sides cancel."""
        grids: tuple[Grid, ...] = GRIDS
        if pole is not None:
            at = mpmath.log(pole)
            grids = tuple((h, mpmath.mpf("0.5") + at * h.denominator) for h, _ in GRIDS)
        coarse = self._sum(f, s, env, strip, grids[0])
        for fine in grids[1:]:
            better = self._sum(f, s, env, strip, fine)
            if abs(better - coarse) <= AGREE * max(1, abs(better)):
                return better
            coarse = better
        return None

    def _sum(self, f: Expr, s: Number, env: Env, strip: Strip, grid: Grid) -> Number:
        h, first = grid
        known = self._grid.setdefault((self.key(f, env), h), {})
        width = mpmath.mpf(h.numerator) / h.denominator
        total = top = mpmath.mpf(0)
        for way in (-1, 1):
            p = strip[0] if way < 0 else strip[1]
            deep = 12 if mpmath.isinf(p) else 3 + abs(p)
            quiet, k = 0, 0 if way > 0 else -1
            while quiet < 12 / h or abs(k) < 6 / h:
                v = (k + first) * width
                if k not in known:
                    more = int(deep * abs(v) / 2) if way < 0 or not mpmath.isinf(p) else 0
                    with mpmath.workdps(DIGITS + 15 + more):
                        known[k] = _value(f, {**env, self.x: mpmath.exp(v)})
                part = known[k] * mpmath.exp(s * v)
                total += part
                top = max(top, abs(part))
                quiet = quiet + 1 if abs(part) <= SMALL * top else 0
                k += way
                if abs(k) > LONG / h:
                    raise UnsupportedError("a function that falls slowly")
        return total * width

    # functions with corners
    def _pieces(self, f: Expr, s: Number, env: Env, cuts: Sequence[Number], strip: Strip) -> Number:
        """The pieces between the corners, with ``x = e^v``"""
        low = mpmath.mpf(8) if mpmath.isinf(strip[0]) else 62 / (s - strip[0])
        high = mpmath.mpf(8) if mpmath.isinf(strip[1]) else 62 / (strip[1] - s)
        ends = [mpmath.log(c) for c in cuts] or [mpmath.mpf(0)]
        first = _outside(min(ends[0], 0), -low)
        last = _outside(max(ends[-1], 0), high)
        places = [*first[::-1], *ends, *last]
        with mpmath.workdps(DIGITS + 30):

            def g(v: Number) -> Number:
                more = int(3 * abs(v)) if abs(v) > 8 else 0
                with mpmath.workdps(DIGITS + 30 + more):
                    try:
                        return _value(f, {**env, self.x: mpmath.exp(v)}) * mpmath.exp(s * v)
                    except UnsupportedError:
                        if min(abs(v - e) for e in ends) < mpmath.mpf(10) ** -20:
                            return mpmath.mpf(0)
                        raise

            total = mpmath.mpf(0)
            for a, b in pairwise(places):
                part, error = mpmath.quad(g, [a, b], error=True, maxdegree=8)
                if not mpmath.isfinite(part) or error > AGREE * max(1, abs(part)):
                    raise PoleError("an integral that does not settle")
                total += part
        return total

    # waves
    def _with_waves(self, f: Expr, w: Waves, s: Number, env: Env, end: int) -> Number:
        """``f`` times a smooth step in ``z = x^p``, and the mean of the waves for the rest;
        waves next to 0 are waves for large ``\\frac1x``."""
        x, p = self.x, w.p
        speed = self._slowest(w, env, end)
        far, width = REACH / speed, WIDTH / speed  # in z

        def fade(z: Number) -> Number:
            return mpmath.erfc((z - far) / width) / 2

        def at(z: Number) -> Number:
            return z ** (1 / p)

        def g(z: Number) -> Number:
            here = at(z)
            return _value(f, {**env, x: here}) * here**s * fade(z) / (z * abs(p))

        def mean_at(z: Number) -> Number:
            rows = _phases(w, x, at(z), env)
            return mpmath.fsum(rows) / len(rows)

        with mpmath.workdps(DIGITS + 10):
            stop, turns = far + 8 * width, 4 / speed
            cuts = sorted(c**p for c in self.cuts(f, env) if c**p < stop)
            if len(cuts) > 8:
                raise UnsupportedError("a wave with many corners")
            first = min([turns, *cuts])
            total = self._near(f, s, env, first ** (1 / p), end)
            places = sorted({first, *cuts, stop, *_steps(first, stop, turns)})
            for a, b in pairwise(places):
                part, error = mpmath.quad(g, [a, b], error=True, method="gauss-legendre")
                if error > AGREE * max(1, abs(part)):
                    raise UnsupportedError("a wave that does not settle")
                total += part
            means = [mean_at(far * k) for k in MEANS]
            if any(abs(m) > mpmath.mpf(10) ** -25 for m in means):
                law = _power_law(means)

                def mean(z: Number) -> Number:
                    m = mean_at(z) if law is None else law[0] * (z / far) ** law[1]
                    rest = mpmath.erfc((far - z) / width) / 2
                    return m * at(z) ** s * rest / (z * abs(p))

                start = min(turns / 8, far - 6 * width)
                edge = [start, far, stop, 4 * stop, 64 * stop, mpmath.inf]
                slow = law is None  # then the last part in pieces, with z = stop e^t
                part, error = mpmath.quad(mean, edge[:3] if slow else edge, error=True)
                if error > AGREE * max(1, abs(part)):
                    raise UnsupportedError("a mean that does not settle")
                total += part
                if slow:
                    total += self._far(mean, stop, abs(self.strip(f, env)[end > 0] - s) / abs(p))
        return total

    @staticmethod
    def _far(mean: Callable[[Number], Number], stop: Number, rate: Number) -> Number:
        """From ``stop`` to infinity, for a function that falls about like ``z^{-1-rate}``"""

        def g(t: Number) -> Number:
            z = stop * mpmath.exp(t)
            return mean(z) * z

        if mpmath.isinf(rate):
            rate = mpmath.mpf(4)
        total = mpmath.mpf(0)
        for k in range(int(62 / rate / 6) + 1):
            part, error = mpmath.quad(g, [6 * k, 6 * k + 6], error=True, method="gauss-legendre")
            if error > AGREE * max(1, abs(part)):
                raise UnsupportedError("a mean that does not settle")
            total += part
            if abs(part) <= SMALL * abs(total):
                break
        return total

    def _slowest(self, w: Waves, env: Env, end: int) -> Number:
        """The smallest speed of the waves in ``f``: ``\\sin x\\cos 2x`` has 1 and 3."""
        rows = _phases(w, self.x, mpmath.mpf(10) ** end, env)
        n = len(rows)
        top = max(abs(r) for r in rows)
        for k in range(1, n // 2):
            c = mpmath.fsum(
                r * mpmath.expjpi(mpmath.mpf(-2 * k * j) / n) for j, r in enumerate(rows)
            )
            if abs(c) > top * n * mpmath.mpf(10) ** -20:
                return 2 * mpmath.pi * k / w.turn
        raise UnsupportedError("a wave without a speed")

    def _near(self, f: Expr, s: Number, env: Env, first: Number, end: int) -> Number:
        """From 0 to ``first`` (from there on for waves next to 0)"""
        low, high = self.strip(f, env)
        p = low if end > 0 else high
        rate = abs(s - p) if not mpmath.isinf(p) else mpmath.mpf(4)
        with mpmath.workdps(DIGITS + 10):

            def g(v: Number) -> Number:
                """``v > 0``: ``x = e^{\\mp v}\\cdot`` first"""
                with mpmath.workdps(DIGITS + 10 + int(3 * v)):
                    here = first * mpmath.exp(-end * v)
                    return _value(f, {**env, self.x: here}) * here**s

            places = [0, 1, *(mpmath.mpf(k) * 8 for k in range(1, int(62 / rate / 8) + 2))]
            total = mpmath.mpf(0)
            for a, b in pairwise(places):
                total += mpmath.quad(g, [a, b], method="gauss-legendre")
        return total


def _power_law(means: Sequence[Number]) -> tuple[Number, Number] | None:
    """``c`` and ``q`` when the mean is ``ck^q`` at all places ``k`` of :data:`MEANS`"""
    if 0 in means:
        return None
    q = mpmath.log(means[1] / means[0]) / mpmath.log(MEANS[1])
    if mpmath.im(q) != 0:
        return None
    exact = all(
        abs(means[0] * k**q - m) <= mpmath.mpf(10) ** -25 * abs(m)
        for k, m in zip(MEANS, means, strict=True)
    )
    return (means[0], q) if exact else None


def _steps(a: Number, b: Number, by: Number) -> list[Number]:
    many = int((b - a) / by) + 1
    return [a + (b - a) * k / many for k in range(1, many)]


def _outside(start: Number, length: Number) -> list[Number]:
    """Places from ``start`` outwards, with larger and larger gaps"""
    out: list[Number] = []
    gap = mpmath.mpf(2)
    done = mpmath.mpf(0)
    way = mpmath.sign(length)
    while done < abs(length):
        done += gap
        gap *= mpmath.mpf(3) / 2
        out.append(start + way * done)
    return out


def _bisected(g: Callable[[Number], Number], a: Number, b: Number) -> Number:
    low = g(a)
    for _ in range(mpmath.mp.prec + 12):
        m = (a + b) / 2
        here = g(m)
        if here == 0:
            return m
        if low * here < 0:
            b = m
        else:
            a, low = m, here
    return (a + b) / 2


def _distinct(found: Sequence[Number]) -> list[Number]:
    out: list[Number] = []
    for c in sorted(found):
        if not out or abs(c - out[-1]) > mpmath.mpf(10) ** -12 * c:
            out.append(c)
    return out


def _split(f: Expr, x: Sym) -> list[tuple[Expr, Expr | None]]:
    """The function without its impulses, and ``(g, u)`` for every ``g(x)\\delta(u)``"""
    if not any(isinstance(n, Apply) and n.fn == "impulse" for _, n in f.walk()):
        return [(f, None)]
    if isinstance(f, Neg):
        return [(Neg(g), u) for g, u in _split(f.arg, x)]
    if isinstance(f, Add):
        parts = [y for t in f.terms for y in _split(t, x)]
        plain = [g for g, u in parts if u is None]
        rest = [(g, u) for g, u in parts if u is not None]
        whole = Add(tuple(plain)) if len(plain) > 1 else plain[0] if plain else None
        return [*([(whole, None)] if whole is not None else []), *rest]
    if isinstance(f, Frac):
        return [(Frac(g, f.den), u) for g, u in _split(f.num, x)]
    if isinstance(f, Mul):
        for i, y in enumerate(f.factors):
            parts = _split(y, x)
            if parts != [(y, None)]:
                before, after = f.factors[:i], f.factors[i + 1 :]
                return [(Mul((*before, g, *after)), u) for g, u in parts]
    if isinstance(f, Apply) and f.fn == "impulse" and len(f.args) == 1:
        return [(num(1), f.args[0])]
    raise UnsupportedError("an impulse inside of a function")


def at_place(e: Expr, x: Sym, u: Expr) -> Expr:
    return substitute(e, {x: u})


__all__ = [
    "AGREE",
    "DIGITS",
    "Env",
    "NoTransformError",
    "Number",
    "PoleError",
    "Strip",
    "Values",
    "at_place",
]
