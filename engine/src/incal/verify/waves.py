r"""Sequences that swing without a pattern: ``\frac{\sin n}{n}``,
``\frac{\cos^2 n}{n^2}``, ``\frac{2 + \sin n}{n}``.

They have no expansion (:mod:`incal.verify.growth`), but they can be read
in two ways.

**As a sum of waves** (:class:`Waves`): ``a_n = P_0(n) + \sum_\theta
(P_\theta(n)\cos\theta n + Q_\theta(n)\sin\theta n)`` with finitely many
angles ``0 < \theta \le \pi`` (modulo ``2\pi``, up to the sign; the angle
``\pi`` is ``(-1)^n``) and expansions ``P``, ``Q``. Let ``m`` be the largest
monomial of all ``P`` and ``Q``. Then ``\frac{a_n}{m}`` comes close to an almost periodic function
``f(n) \ne 0``, so

* ``a_n \to 0`` exactly when ``m \to 0``;
* ``\sum |a_n|`` converges exactly when ``\sum m`` does (``|f|`` has a
  positive mean value);
* when ``m \to 0``, every wave with ``\theta \ne 0`` converges by
  Dirichlet's test, because its amplitudes are monotone from some ``n`` on,
  and ``\sum a_n`` converges exactly when ``\sum P_0`` does.

**Between two bounds** (:func:`bounds`): ``\sin`` and ``\cos`` lie between
``-1`` and ``1``, and the two ends are carried through the expression.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

import mpmath

from incal.ir.build import mul, num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.verify.constants import (
    DIGITS,
    ONE,
    PI,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    inverse,
    of,
)
from incal.verify.growth import (
    NOTHING,
    Expander,
    Mono,
    MoreTermsError,
    OscillationError,
    Series,
    compare,
    constant,
    direction,
    larger,
    line_of,
    summable,
)
from incal.verify.polynomial import read_polynomial

MAX_POWER: Final = 8
MAX_WAVES: Final = 24
CLOSE: Final = mpmath.mpf(10) ** -20
"""Two angles closer than this, modulo ``2\\pi``, are not told apart."""

Wave = tuple[Series, Series]
"""The factors of ``\\cos\\theta n`` and of ``\\sin\\theta n``."""


class Waves:
    """``P_0(n) + \\sum_\\theta (P_\\theta\\cos\\theta n + Q_\\theta\\sin\\theta n)``."""

    def __init__(self, x: Expander, parts: dict[Num, Wave]) -> None:
        self.x = x
        self.parts = {t: w for t, w in parts.items() if not (w[0].is_zero and w[1].is_zero)}
        if len(self.parts) > MAX_WAVES:
            raise UnsupportedError("too many waves")

    @property
    def plain(self) -> Series:
        """``P_0``."""
        return self.parts.get(ZERO, (NOTHING, NOTHING))[0]

    def swings(self) -> list[Wave]:
        return [w for t, w in self.parts.items() if t != ZERO]

    def plus(self, other: Waves) -> Waves:
        out = dict(self.parts)
        for t, (p, q) in other.parts.items():
            a, b = out.get(t, (NOTHING, NOTHING))
            out[t] = self.x.work.add(a, p), self.x.work.add(b, q)
        return Waves(self.x, out)

    def negative(self) -> Waves:
        w = self.x.work
        flipped = {t: (w.negative(p), w.negative(q)) for t, (p, q) in self.parts.items()}
        return Waves(self.x, flipped)

    def times(self, other: Waves) -> Waves:
        w = self.x.work
        half = of(Fraction(1, 2))
        out: dict[Num, Wave] = {}

        def put(t: Num, p: Series, q: Series) -> None:
            t = _reduced(t)
            if t.sign() < 0:
                t, q = -t, w.negative(q)
            if t in (ZERO, PI):
                q = NOTHING  # \\sin(0) and \\sin(\\pi n)
            a, b = out.get(t, (NOTHING, NOTHING))
            out[t] = w.add(a, w.scaled(p, half)), w.add(b, w.scaled(q, half))

        for s, (p, q) in self.parts.items():
            for t, (u, v) in other.parts.items():
                pu, qv, pv, qu = w.times(p, u), w.times(q, v), w.times(p, v), w.times(q, u)
                put(s - t, w.add(pu, qv), w.minus(qu, pv))
                put(s + t, w.minus(pu, qv), w.add(qu, pv))
        return Waves(self.x, out)

    def check_angles(self) -> None:
        """The angles are different modulo ``2\\pi`` and up to the sign, and
        none is a multiple of ``\\pi`` except 0 and ``\\pi``."""
        angles = list(self.parts)
        with mpmath.workdps(DIGITS):
            turns = [t.value() / (2 * mpmath.pi) for t in angles]
            sums = [2 * t for t, a in zip(turns, angles, strict=True) if a not in (ZERO, PI)]
            for i, s in enumerate(turns):
                for t in turns[:i]:
                    sums += [s - t, s + t]
            if any(abs(v - mpmath.nint(v)) < CLOSE for v in sums):
                raise UndecidedError("two angles that may be the same")

    def largest(self) -> Mono | None:
        """The largest monomial of all factors (``None``: the sequence is 0)."""
        self.check_angles()
        top: Mono | None = None
        rest: Mono | None = None
        for wave in self.parts.values():
            for s in wave:
                if s.terms:
                    top = larger(top, s.terms[0][1])
                rest = larger(rest, s.rest)
        if rest is not None and (top is None or compare(rest, top) >= 0):
            raise MoreTermsError
        return top

    def converges_absolutely(self) -> bool:
        m = self.largest()
        return m is None or summable(Series(((ONE, m),)))

    def converges(self) -> bool:
        m = self.largest()
        if m is None:
            return True
        if direction(m) >= 0:
            return False
        for wave in self.swings():
            for s in wave:
                if s.rest is not None and not summable(Series(((ONE, s.rest),))):
                    raise MoreTermsError
        return summable(self.plain)


def waves(x: Expander, e: Expr) -> Waves:
    """``e`` as a sum of waves."""
    try:
        return Waves(x, {ZERO: (x.of(e), NOTHING)})
    except OscillationError:
        pass
    if isinstance(e, Neg):
        return waves(x, e.arg).negative()
    if isinstance(e, Add):
        out = waves(x, e.terms[0])
        for t in e.terms[1:]:
            out = out.plus(waves(x, t))
        return out
    if isinstance(e, Mul):
        out = waves(x, e.factors[0])
        for f in e.factors[1:]:
            out = out.times(waves(x, f))
        return out
    if isinstance(e, Frac):
        below = Waves(x, {ZERO: (x.work.inverse(x.of(e.den)), NOTHING)})
        return waves(x, e.num).times(below)
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1 and 1 <= k <= MAX_POWER:
            base = waves(x, e.base)
            out = base
            for _ in range(int(k) - 1):
                out = out.times(base)
            return out
    if isinstance(e, Apply) and e.fn in ("sin", "cos"):
        return _wave(x, e)
    raise OscillationError("not a sum of waves")


def turning(e: Expr, n: Sym) -> Expr:
    """``(-q)^{u}`` as ``q^u\\cos(\\pi u)``, for a ``u`` that is whole for
    every ``n``. Below a fraction bar the cosine is 1 or -1, so it can stand
    above it as well."""
    if isinstance(e, Pow) and (q := rational_value(e.base)) is not None and q < 0:
        if not _is_whole(e.exp, n):
            return e
        wave = Apply("cos", (mul(Const(ConstKind.PI), e.exp),))
        return wave if q == -1 else mul(Pow(num(-q), e.exp), wave)
    if isinstance(e, Frac):
        signs: list[Expr] = []
        below: list[Expr] = []
        for f in e.den.factors if isinstance(e.den, Mul) else (e.den,):
            q = rational_value(f.base) if isinstance(f, Pow) else None
            if isinstance(f, Pow) and q is not None and q < 0 and _is_whole(f.exp, n):
                signs.append(turning(Pow(Int(-1), f.exp), n))
                below.append(Pow(num(-q), f.exp))
            else:
                below.append(f)
        if signs:
            e = Frac(mul(e.num, *signs), mul(*below))
    kids = e.children()
    new = tuple(turning(c, n) for c in kids)
    return e if new == kids else e.rebuild(new)


def _is_whole(u: Expr, n: Sym) -> bool:
    """``u`` is a polynomial with whole values, such as ``\\frac{n(n+1)}{2}``."""
    p = read_polynomial(u, n)
    if p is None or len(p) < 2:
        return False
    values = (sum((c * k**i for i, c in enumerate(p)), Fraction(0)) for k in range(len(p)))
    return all(v.denominator == 1 for v in values)


def _reduced(t: Num) -> Num:
    """The angle without whole turns, between ``-\\pi`` and ``\\pi``: ``\\pi + 2``
    and ``2 - \\pi`` are one angle for whole ``n``."""
    if t == ZERO:
        return t
    q = (t * inverse(PI)).rational
    if q is None:
        with mpmath.workdps(DIGITS):
            turns = int(mpmath.nint(t.value() / (2 * mpmath.pi)))
        return t - PI.scaled(Fraction(2 * turns)) if turns else t
    q %= 2
    return PI.scaled(q if q <= 1 else q - 2)


def _wave(x: Expander, e: Apply) -> Waves:
    """``\\sin(\\theta n + \\psi)`` with a ``\\psi`` that has a limit."""
    w = x.work
    angle = x.of(e.args[0])
    if line_of(tuple((m, c) for c, m in angle.terms if direction(m) > 0)) is None:
        raise OscillationError("an angle that does not grow in equal steps")
    large, middle, small = w.split(angle)
    turn = line_of(large)
    if turn is None:
        raise OscillationError("an angle that does not grow in equal steps")
    sin, cos = w.sine_cosine(w.add(constant(middle), small))
    turn = _reduced(turn)
    s = turn.sign()
    wave = (sin, w.scaled(cos, of(s))) if e.fn == "sin" else (cos, w.scaled(sin, of(-s)))
    if turn in (ZERO, PI):
        wave = wave[0], NOTHING
    return Waves(x, {turn if s >= 0 else -turn: wave})


# -- bounds ---------------------------------------------------------------------------------------
Bounds = tuple[Series, Series]

_ENDS: Final = {"sin": (-1, 1), "cos": (-1, 1), "tanh": (-1, 1)}
_INCREASING: Final = ("exp", "ln", "arctan", "arsinh", "sinh", "tanh", "erf")


def bounds(x: Expander, e: Expr) -> Bounds:
    """Two expansions with ``e`` between them from some ``n`` on."""
    try:
        s = x.of(e)
        return s, s
    except OscillationError:
        pass
    w = x.work
    if isinstance(e, Neg):
        low, high = bounds(x, e.arg)
        return w.negative(high), w.negative(low)
    if isinstance(e, Add):
        ends = [bounds(x, t) for t in e.terms]
        return w.add(*(low for low, _ in ends)), w.add(*(high for _, high in ends))
    if isinstance(e, Mul):
        out = bounds(x, e.factors[0])
        for f in e.factors[1:]:
            out = _product(x, out, bounds(x, f))
        return out
    if isinstance(e, Frac):
        return _product(x, bounds(x, e.num), _inverse(x, bounds(x, e.den)))
    if isinstance(e, Root):
        k = rational_value(e.index)
        if k is not None and k > 0:
            return _power(x, bounds(x, e.radicand), 1 / k)
    if isinstance(e, Pow):
        return _general_power(x, e)
    if isinstance(e, Apply) and len(e.args) == 1:
        if e.fn == "abs":
            return _absolute(x, bounds(x, e.args[0]))
        if e.fn in ("sin", "cos"):
            ends_of = _ENDS[e.fn]
            return constant(of(ends_of[0])), constant(of(ends_of[1]))
        if e.fn in _INCREASING:
            low, high = bounds(x, e.args[0])
            return x.applied(e.fn, low), x.applied(e.fn, high)
    raise UnsupportedError("no bounds")


def _general_power(x: Expander, e: Pow) -> Bounds:
    w = x.work
    r = rational_value(e.exp)
    if r is not None:
        return _power(x, bounds(x, e.base), r)
    low, high = bounds(x, e.base)
    if low.sign() <= 0:
        raise UnsupportedError("no bounds for a power of a number that may be negative")
    logs = w.logarithm(low), w.logarithm(high)
    low, high = _product(x, logs, bounds(x, e.exp))
    return w.exponential(low), w.exponential(high)


def _least(x: Expander, *ends: Series) -> Bounds:
    low = high = ends[0]
    for s in ends[1:]:
        if x.work.minus(s, low).sign() < 0:
            low = s
        if x.work.minus(high, s).sign() < 0:
            high = s
    return low, high


def _product(x: Expander, a: Bounds, b: Bounds) -> Bounds:
    if a[0] is a[1]:
        a, b = b, a
    if b[0] is b[1]:
        ends = x.work.times(a[0], b[0]), x.work.times(a[1], b[0])
        return ends if b[0].is_zero or b[0].sign() > 0 else (ends[1], ends[0])
    return _least(x, *(x.work.times(s, t) for s in a for t in b))


def _inverse(x: Expander, a: Bounds) -> Bounds:
    if a[0] is a[1]:
        s = x.work.inverse(a[0])
        return s, s
    if a[0].sign() * a[1].sign() <= 0:
        raise UnsupportedError("a divisor that may be 0")
    return x.work.inverse(a[1]), x.work.inverse(a[0])


def _absolute(x: Expander, a: Bounds) -> Bounds:
    low, high = a
    if low.sign() >= 0:
        return a
    if high.sign() <= 0:
        return x.work.negative(high), x.work.negative(low)
    below = x.work.negative(low)
    try:
        return NOTHING, _least(x, below, high)[1]
    except MoreTermsError:  # both are positive, so their sum is a bound too
        return NOTHING, x.work.add(below, high)


def _power(x: Expander, a: Bounds, r: Fraction) -> Bounds:
    if r == 0:
        return constant(ONE), constant(ONE)
    if r < 0:
        return _inverse(x, _power(x, a, -r))
    if r.denominator == 1 and r % 2 == 0:
        a = _absolute(x, a)
    elif r.denominator != 1 and a[0].sign() < 0:
        raise UnsupportedError("a root of a number that may be negative")
    low, high = (x.work.power(s, of(r)) for s in a)
    return low, high


__all__ = ["Bounds", "Waves", "bounds", "turning", "waves"]
