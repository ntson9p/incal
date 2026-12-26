r"""Checks of Z transforms and of the steps to them (ADR-0022 §6).

A transform is worth what its definition says,

.. math:: X(z) = \sum_{n=0}^\infty x[n]z^{-n}
   \qquad\text{and}\qquad x[n] = \frac{1}{2\pi i}\oint X(z)z^{n-1}\,dz,

or, for a two-sided transform, the sum over all whole numbers. The sum is added up at random
complex numbers ``z`` outside the circle that the sequence needs, and the integral is the
mean of ``X(z)z^n`` over places on a circle, which is exact to the working precision. So two
functions of ``z`` are compared at complex numbers and two sequences at whole numbers, for
random numbers in the place of the letters and random sequences in the place of ``x[n]``. No
table of transforms is used here.
"""

from __future__ import annotations

import math
import random
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    At,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Mul,
    Ne,
    Neg,
    Piecewise,
    Pow,
    Sum,
    Sym,
    Transform,
)
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import impulse, is_inverse, step
from incal.verify.check import seed_for, verify_step
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.draws import Draws, rows_for
from incal.verify.evaluate import mp_piece, mp_value
from incal.verify.fourier_transforms import DiffersError

DIGITS: Final = 40
CONTOUR_DIGITS: Final = 230
"""The terms ``X(z)z^n`` of the mean are large for a large circle."""
RING_DIGITS: Final = 80
"""… and between two circles that are near to each other"""
RADIUS: Final = 2**8
"""The circle for a one-sided transform. All numbers that are drawn are small, so every
pole is inside; a second circle of twice the size is the control."""
ON_CIRCLE: Final = 96
"""Places on it: the mean is wrong by ``x[n+96]r^{-96}``, far below the last digit."""
CLOSE: Final = mpmath.mpf(10) ** -18
ROUGH: Final = mpmath.mpf(10) ** -4
DRAWS: Final = 2
MORE_DRAWS: Final = 4
"""Other numbers for the letters, when a pole is too far away for the first ones"""
PLACES: Final = 5
"""Complex numbers at which two functions of ``z`` are compared, for every draw"""
LAST: Final = 24
"""Two sequences are compared from 0 to here, and farther for ``\\delta[n - 30]``."""
MANY: Final = 6000
"""The largest number of terms of a sum"""

type Number = Any
type Env = Mapping[Sym, Any]

INFINITE: Final = (ConstKind.INF, ConstKind.NEG_INF)


class FarPoleError(UnsupportedError):
    """The circle for ``x[n]`` does not go round all places without a value; with other
    numbers for the letters it may."""


class NoTransformError(UnsupportedError):
    """The sum does not converge anywhere, or no sequence has this transform."""


# -- values of a sequence ----------------------------------------------------------------
def term(f: Expr, env: Env) -> Number | None:
    """``x[n]`` at a whole number: here ``u[0] = 1`` and ``\\delta[0] = 1``, and a factor
    0 makes the product 0 also when the rest has no value (``\\frac1n u[n-1]`` at 0)"""
    return mp_value(_plain(f, env), env)


def _plain(f: Expr, env: Env) -> Expr:
    if isinstance(f, Apply) and f.fn in ("step", "impulse"):
        if len(f.args) > 1:
            raise UnsupportedError("a derivative of an impulse in a sequence")
        u = mp_value(_plain(f.args[0], env), env)
        if u is None or mpmath.im(u) != 0:
            raise UnsupportedError("a step function without a value")
        return Int(int(u >= 0)) if f.fn == "step" else Int(int(u == 0))
    if isinstance(f, Piecewise):
        return _piece(f, env)
    if isinstance(f, (Sum, Transform, Derivative, At)):
        return f
    children = f.children()
    if not children:
        return f
    new = tuple(_plain(c, env) for c in children)
    if isinstance(f, Mul) and Int(0) in new:
        return Int(0)
    if isinstance(f, Frac) and new[0] == Int(0):
        return Int(0)
    return f if new == children else f.rebuild(new)


def _piece(f: Piecewise, env: Env) -> Expr:
    if isinstance(f.pieces[-1][1], Claim):  # "otherwise"
        *_, (rest, _) = f.pieces
    else:
        rest = Int(0)
    found = mp_piece(f, env)
    return _plain(rest if found is None else found, env)


def radius(f: Expr, n: Sym, env: Env, *, side: int = 1, start: int = 700) -> Number:
    """``r`` with ``|x[n]| \\approx r^n`` for large ``n`` (up to powers of ``n``): the sum
    converges for ``|z| > r``. ``side`` -1: ``n`` runs to ``-\\infty``, and the sum converges
    for ``|z| < r`` (``\\infty`` when nothing is there)."""

    def height(k: int) -> Number:
        v = term(f, {**env, n: mpmath.mpf(side * k)})
        if v is None:
            raise UnsupportedError("a sequence without a value")
        return abs(v)

    def growth(first: int) -> Number:
        near = max(height(k) for k in range(first, first + 24))
        far = max(height(k) for k in range(2 * first, 2 * first + 24))
        if near == 0 and far == 0:
            return mpmath.mpf(0)
        if near == 0 or far == 0:
            raise UnsupportedError("a sequence that is 0 for a long time")
        return mpmath.root(far / near, first)

    r = growth(start)
    if r != 0 and not mpmath.mpf(1) / 20 < r < 20:
        later = growth(2 * start)  # \\frac{1}{n!} falls faster than every r^n
        if later < 0.8 * r:
            r = mpmath.mpf(0)
        elif later > 1.25 * r:
            r = mpmath.inf
    if side > 0:
        return r
    return mpmath.inf if r == 0 else 1 / r


def series(
    f: Expr,
    n: Sym,
    z: Number,
    env: Env,
    *,
    first: int = 0,
    step: int = 1,
    known: dict[int, Number] | None = None,
) -> Number:
    """``x[k]z^{-k}`` added up from ``first`` on, upwards or downwards; ``known`` keeps the
    numbers ``x[k]`` for the next ``z``"""
    total = mpmath.mpc(0)
    small, k = 0, first
    limit = -mpmath.mp.prec - 20  # 2^{limit}, with the powers of 2 next to the sizes
    known = {} if known is None else known
    power, ratio = z ** (-first), z ** (-step)
    for count in range(MANY):
        if k not in known:
            known[k] = term(f, {**env, n: mpmath.mpf(k)})
        v = known[k]
        if v is None:
            raise UnsupportedError(f"a sequence without a value at {k}")
        x = v * power
        power *= ratio
        total += x
        small = small + 1 if mpmath.mag(x) <= limit + max(0, mpmath.mag(total)) else 0
        if small >= 40 and count >= 60:
            return total
        k += step
    raise NoTransformError("a sum that does not converge fast enough")


# -- expressions with transforms -----------------------------------------------------------
@dataclass
class Reader:
    """Values of expressions with transforms, for numbers in the place of the letters"""

    two_sided: bool = False
    ring: tuple[Number, Number] | None = None
    """For a two-sided inverse transform: ``r_1 < |z| < r_2``"""

    def value(self, e: Expr, env: Env) -> Number:
        """The value of ``e``: :class:`UnsupportedError` when it has none"""
        found: dict[Sym, Number] = {}
        plain = self._without(e, env, found)
        v = term(plain, {**env, **found})
        if v is None:
            raise UnsupportedError("an expression without a value")
        return v

    def _without(self, e: Expr, env: Env, found: dict[Sym, Number]) -> Expr:
        """``e`` with a new letter for every transform, derivative and sum"""
        if isinstance(e, (Transform, Derivative, At, Sum)):
            letter = Sym(f"~{len(found)}", Domain.COMPLEX)
            found[letter] = mpmath.mpc(0)  # keeps the name
            found[letter] = self._remembered(e, env)
            return letter
        children = e.children()
        if not children or isinstance(e, Piecewise):
            return e
        new = tuple(self._without(c, env, found) for c in children)
        return e if new == children else e.rebuild(new)

    def _remembered(self, e: Expr, env: Env) -> Number:
        """The value of ``e``, worked out once for the same numbers and the same precision"""
        letters = sorted(free_letters(e), key=lambda s: s.name)
        key = (e, mpmath.mp.prec, tuple((s, env[s]) for s in letters if s in env))
        if key not in self._values:
            self._values[key] = self._structure(e, env)
        return self._values[key]

    def _structure(self, e: Expr, env: Env) -> Number:
        if isinstance(e, Transform):
            at = self.value(e.target, env)
            inner = {s: v for s, v in env.items() if s != e.var}
            if is_inverse(e.kind):
                return self.member(e.expr, e.var, at, inner)
            return self.transformed(e.expr, e.var, at, inner)
        if isinstance(e, At):
            return self.value(e.expr, {**env, e.var: self.value(e.point, env)})
        if isinstance(e, Derivative):
            return self._slope(e, env)
        assert isinstance(e, Sum)
        inner = {s: v for s, v in env.items() if s != e.var}
        low, up = _is_infinite(e.lower), _is_infinite(e.upper)
        if low and up:
            right = self._sum(e.expr, e.var, 0, 1, inner)
            return right + self._sum(e.expr, e.var, -1, -1, inner)
        if low:
            return self._sum(e.expr, e.var, self._whole(e.upper, env), -1, inner)
        if not up:
            first, last = self._whole(e.lower, env), self._whole(e.upper, env)
            if last - first > MANY:
                raise UnsupportedError("a sum with many terms")
            rows = (
                self.value(e.expr, {**inner, e.var: mpmath.mpf(k)}) for k in range(first, last + 1)
            )
            return mpmath.fsum(rows)
        return self._sum(e.expr, e.var, self._whole(e.lower, env), 1, inner)

    def _whole(self, e: Expr, env: Env) -> int:
        v = self.value(e, env)
        if mpmath.im(v) or mpmath.re(v) != int(mpmath.re(v)):
            raise UnsupportedError("a bound that is no whole number")
        return int(mpmath.re(v))

    def _sum(self, f: Expr, n: Sym, first: int, step: int, env: Env) -> Number:
        return series(f, n, mpmath.mpc(1), env, first=first, step=step)

    def transformed(self, f: Expr, n: Sym, z: Number, env: Env) -> Number:
        """``X(z)``"""
        letters = free_letters(f)
        key = (f, n, tuple(sorted((s.name, str(v)) for s, v in env.items() if s in letters)))
        known = self._terms.setdefault(key, {})
        out = series(f, n, z, env, known=known)
        if self.two_sided:
            out += series(f, n, z, env, first=-1, step=-1, known=known)
        return out

    def _slope(self, e: Derivative, env: Env) -> Number:
        """The derivative for ``z``, term by term or from the values on a small circle"""
        at = env.get(e.var)
        if at is None or not at:
            raise UnsupportedError("a derivative at an unknown place")
        x = e.expr
        if (
            isinstance(x, Transform)
            and x.target == e.var
            and not is_inverse(x.kind)
            and e.var not in free_letters(x.expr)
        ):  # z^{-n} becomes -nz^{-n-1}
            falls = (add(x.var, num(j)) for j in range(e.order))
            inner = {s: v for s, v in env.items() if s != x.var}
            new = self.transformed(mul(x.expr, *falls), x.var, at, inner)
            return new * (-1) ** e.order / at**e.order
        rho, many = abs(at) / 4000, 16  # a pole may be near
        places = [mpmath.unitroots(many)[k] for k in range(many)]
        rows = (self.value(e.expr, {**env, e.var: at + rho * w}) * w ** (-e.order) for w in places)
        return mpmath.fsum(rows) * mpmath.factorial(e.order) / (many * rho**e.order)

    # the inverse transform
    def member(self, f: Expr, z: Sym, n: Number, env: Env) -> Number:
        """``x[n]`` for ``X(z)``"""
        if mpmath.im(n) or mpmath.re(n) != int(mpmath.re(n)):
            raise UnsupportedError("a sequence at a number that is not whole")
        values = self._members(f, z, env)
        k = int(mpmath.re(n))
        if k not in values:
            raise UnsupportedError("a place that is far away")
        return values[k]

    def _members(self, f: Expr, z: Sym, env: Env) -> dict[int, Number]:
        letters = free_letters(f)
        needed = {s: v for s, v in env.items() if s != z and s in letters}
        key = (f, z, tuple(sorted((s.name, str(v)) for s, v in needed.items())))
        if key not in self._known:
            self._known[key] = self._from_circle(f, z, needed)
        return self._known[key]

    _known: dict[Any, dict[int, Number]] = field(default_factory=dict)
    _terms: dict[Any, dict[int, Number]] = field(default_factory=dict)
    _values: dict[Any, Number] = field(default_factory=dict)

    def _from_circle(self, f: Expr, z: Sym, env: Env) -> dict[int, Number]:
        if not self.two_sided:
            inner, outer = (
                _mean(lambda w: self.value(f, {**env, z: w}), mpmath.mpf(r), ON_CIRCLE)
                for r in (RADIUS, 2 * RADIUS)
            )
            for k in range(-20, 0):
                size = abs(inner[k])
                if size > ROUGH and abs(inner[k] - outer[k]) < ROUGH * size:
                    raise UnsupportedError("a function that grows, or a pole that is far away")
            for k in range(-20, 60):
                if abs(inner[k] - outer[k]) > CLOSE * max(1, abs(inner[k])):
                    raise FarPoleError("a transform with a pole that is far away")
            return {k: v if k >= 0 else mpmath.mpc(0) for k, v in inner.items()}
        if self.ring is None:
            raise UnsupportedError("a two-sided transform without its region")
        low, high = self.ring
        if low == 0 and mpmath.isinf(high):
            low, high = mpmath.mpf(1), mpmath.mpf(3)
        elif low == 0:
            low = high / 4
        elif mpmath.isinf(high):
            high = 4 * low
        many = 125 + int(58 / mpmath.log(high / low) * 2)  # the next copy is 10^{-25} of x[n]
        many += -many % 64  # halves of halves: see _waves
        r = mpmath.sqrt(low * high)
        return _mean(lambda w: self.value(f, {**env, z: w}), r, min(many, 1024), RING_DIGITS)


def _mean(
    f: Callable[[Number], Number], r: Number, many: int, digits: int = CONTOUR_DIGITS
) -> dict[int, Number]:
    """``x[n]`` for ``-20 \\le n \\le 60``; for a two-sided sequence also farther left"""
    first = -20 if digits == CONTOUR_DIGITS else -60
    with mpmath.workdps(digits):
        turn = [mpmath.expjpi(mpmath.mpf(2 * k) / many) for k in range(many)]
        waves = _waves([f(r * w) for w in turn], turn)
        return {n: waves[n % many] * r**n / many for n in range(first, 61)}


def _waves(heights: Sequence[Number], turn: Sequence[Number]) -> list[Number]:
    """``\\sum_k h_kw^{kn}`` for every ``n``, from the same sums of the even and the odd ``k``"""
    many, step = len(heights), len(turn) // len(heights)
    if many % 2:
        return [
            mpmath.fsum(h * turn[k * n % many * step] for k, h in enumerate(heights))
            for n in range(many)
        ]
    even, odd = _waves(heights[::2], turn), _waves(heights[1::2], turn)
    half = many // 2
    far = [turn[n * step] * odd[n] for n in range(half)]  # w^{half} = -1
    return [even[n] + far[n] for n in range(half)] + [even[n] - far[n] for n in range(half)]


def _is_infinite(e: Expr) -> bool:
    inner = e.arg if isinstance(e, Neg) else e
    return isinstance(inner, Const) and inner.kind in INFINITE


def _is_endless(e: Expr) -> bool:
    return isinstance(e, Sum) and (_is_infinite(e.lower) or _is_infinite(e.upper))


def _number(e: Expr, env: Env) -> Number:
    v = mp_value(e, env)
    if v is None:
        raise UnsupportedError("a circle without a value")
    return v


# -- the solution ------------------------------------------------------------------------------
@dataclass
class Checker:
    """Checks the steps of a solution with Z transforms."""

    kind: str
    """The kind of the transform that is asked for"""
    n: Sym
    """The variable of the sequence"""
    z: Sym
    """The variable of its transform"""
    conditions: tuple[Expr, ...] = ()
    names: Mapping[str, str] = field(default_factory=dict)
    """The names of values and of what they are the transforms of: ``X``: ``x``, and
    ``x``: ``X`` for an inverse transform"""
    values: Mapping[tuple[str, int], Expr] = field(default_factory=dict)
    """Given values of sequences: ``y[0] = 1``"""
    two_sided: bool = False
    causal: bool = False
    """Sequences without a formula are 0 for ``n < 0``."""
    region: tuple[Expr | None, Expr | None] | None = None
    """``r_1 < |z| < r_2`` for a two-sided inverse transform"""

    def derivation(self, d: Derivation) -> Derivation:
        return replace(d, steps=tuple(self.step(x) for x in d.steps))

    def step(self, x: Step) -> Step:
        if not x.rule_id.startswith("z."):
            return verify_step(x, conditions=self.conditions)
        children = tuple(self.step(c) for c in x.children)
        return replace(x, children=children, verification=self.holds(x.before, x.after))

    def holds(self, a: Expr, b: Expr) -> Verification:
        """Both sides are the same."""
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        return self._said(lambda: self._holds(a, b))

    def answer(self, goal: Transform, value: Expr, region: Sequence[Expr]) -> Verification:
        """The value of the transform, and for ``X(z)`` also where it exists."""
        found = self.holds(goal, value)
        if found.status is VStatus.FAILED or is_inverse(goal.kind):
            return found
        where = self._said(lambda: self._region(goal, tuple(region)))
        return where if where.status in (VStatus.FAILED, VStatus.UNKNOWN) else found

    def none(self, goal: Transform) -> bool:
        """The sum converges nowhere (``n!``), or no sequence has this transform (``z^2``)."""
        draws = Draws(self.conditions, random.Random(seed_for(goal, goal)), whole=True)
        letters = self._letters([goal])
        try:
            with mpmath.workdps(DIGITS):
                env = self._draw(letters, draws)
                if is_inverse(goal.kind):
                    return self._grows(goal, env)
                slow = radius(goal.expr, goal.var, env, start=300)
                if mpmath.isinf(slow):
                    return True
                fast = radius(goal.expr, goal.var, env, start=1200)
                return bool(fast > 2 * slow > 0)
        except NoTransformError:
            return True
        except (UnsupportedError, UndecidedError, ZeroDivisionError, ValueError, OverflowError):
            return False

    def _grows(self, goal: Transform, env: Env) -> bool:
        """``X(z)`` of a sequence that begins at 0 tends to ``x[0]`` for large ``|z|``."""
        reader = Reader()
        for k in range(8):
            turn = mpmath.expjpi((2 * k + mpmath.mpf("0.3")) / 8)
            near, far = (
                abs(reader.value(goal.expr, {**env, goal.var: r * turn}))
                for r in (mpmath.mpf(10) ** 5, mpmath.mpf(10) ** 10)
            )
            if far > 1 and far > near * mpmath.mpf("1.2"):
                return True
        return False

    @staticmethod
    def _said(way: Callable[[], int]) -> Verification:
        try:
            with mpmath.workdps(DIGITS):
                seen = way()
        except DiffersError as why:
            return Verification(VStatus.FAILED, str(why))
        except (UnsupportedError, UndecidedError) as unknown:
            return Verification(VStatus.UNKNOWN, str(unknown))
        except (ZeroDivisionError, ValueError, OverflowError, TypeError) as unknown:
            return Verification(VStatus.UNKNOWN, f"a value that is not known: {unknown}")
        return Verification(VStatus.NUMERIC, f"the same values at {seen} places")

    def _reader(self, env: Env) -> Reader:
        if self.region is None:
            return Reader(self.two_sided)
        low, high = self.region
        ends = [None if e is None else mp_value(e, env) for e in (low, high)]
        ring = (abs(ends[0]) if ends[0] else mpmath.mpf(0), abs(ends[1]) if ends[1] else mpmath.inf)
        return Reader(self.two_sided, ring)

    def _holds(self, a: Expr, b: Expr) -> int:
        if isinstance(a, Eq) and isinstance(b, Eq):
            return self._holds(a.lhs, b.lhs) + self._holds(a.rhs, b.rhs)
        if isinstance(a, Eq) or isinstance(b, Eq):
            raise UnsupportedError("an equation next to an expression")
        rng = random.Random(seed_for(a, b))
        draws = Draws(self.conditions, rng, whole=True)
        unknown = self._unknown(a, b)
        found = free_letters(a) | free_letters(b)
        seen = done = 0
        for number in range(DRAWS + MORE_DRAWS):
            bodies = {name: self._body(rng, name) for name in unknown}
            sides = [self._with_bodies(e, bodies) for e in (a, b)]
            letters = self._letters(sides)
            env = self._draw(letters, draws)
            try:
                if self.z in found:
                    seen += self._same_functions(sides, env, rng)
                else:
                    seen += self._same_sequences(sides, env)
            except FarPoleError:
                if number + 1 - done > MORE_DRAWS or not letters:
                    raise
                continue
            done += 1
            if done == DRAWS or not (letters or bodies):
                break
        return seen

    def _same_functions(self, sides: Sequence[Expr], env: Env, rng: random.Random) -> int:
        reader = self._reader(env)
        low, high = self._circles(sides, env)
        for _ in range(PLACES):
            size = low * (mpmath.mpf(rng.randint(250, 420)) / 100)
            if not mpmath.isinf(high):  # between the two circles
                part = mpmath.mpf(rng.randint(35, 65)) / 100
                size = low ** (1 - part) * high**part
            z = size * mpmath.expjpi(mpmath.mpf(rng.randint(-97, 97)) / 100)
            point = {**env, self.z: z}
            u, v = (reader.value(e, point) for e in sides)
            same(u, v, f"{self.z.name} = {mpmath.nstr(z, 6)}")
        return PLACES

    def _circles(self, sides: Sequence[Expr], env: Env) -> tuple[Number, Number]:
        """Where all sums in the two sides converge"""
        low, high = mpmath.mpf(1) / 4, mpmath.inf
        for e in sides:
            for _, x in e.walk():
                if isinstance(x, Transform) and not is_inverse(x.kind):
                    inner = {s: v for s, v in env.items() if s != x.var}
                    low = max(low, 1.1 * radius(x.expr, x.var, inner, start=120))
                    if self.two_sided:
                        r = radius(x.expr, x.var, inner, side=-1, start=120)
                        high = min(high, r)
        inner_circle, outer_circle = self.region or (None, None)
        if inner_circle is not None:
            low = max(low, abs(_number(inner_circle, env)))
        if outer_circle is not None:
            high = min(high, abs(_number(outer_circle, env)))
        if not mpmath.isinf(high):
            low = low / 1.1
            if low >= high:
                raise NoTransformError("a sequence whose two sums have no common place")
        return low, high

    def _same_sequences(self, sides: Sequence[Expr], env: Env) -> int:
        reader = self._reader(env)
        whole = [abs(x.value) for e in sides for _, x in e.walk() if isinstance(x, Int)]
        last = min(max([LAST, *(k + 8 for k in whole if k <= 45)]), 55)
        first = -LAST if self.two_sided else 0
        for k in range(first, last + 1):
            point = {**env, self.n: mpmath.mpf(k)}
            u, v = (reader.value(e, point) for e in sides)
            same(u, v, f"{self.n.name} = {k}")
        return last + 1 - first

    # where the transform exists
    def _region(self, goal: Transform, said: tuple[Expr, ...]) -> int:
        """The said region is the largest one."""
        draws = Draws(self.conditions, random.Random(seed_for(goal, goal.target)), whole=True)
        circles = [c for c in said if not c.free_of(self.z)]
        checked = 0
        letters = [s for s in self._letters([goal.expr, *said]) if s != self.z]
        for _ in range(rows_for(letters)):
            env = self._draw(letters, draws)
            low, high = self._claimed(circles, env)
            r = radius(goal.expr, goal.var, env)
            if not _near(low, r):
                raise DiffersError(f"the sum converges for |z| > {mpmath.nstr(r, 6)}")
            if self.two_sided:
                r = radius(goal.expr, goal.var, env, side=-1)
                if not (mpmath.isinf(r) and mpmath.isinf(high)) and not _near(high, r):
                    raise DiffersError(f"the sum converges for |z| < {mpmath.nstr(r, 6)}")
            checked += 1
        return checked

    def _claimed(self, said: Sequence[Expr], env: Env) -> tuple[Number, Number]:
        low, high = mpmath.mpf(0), mpmath.inf
        for c in said:
            if isinstance(c, Ne) and c.rhs == Int(0):
                continue
            chain = c.items if isinstance(c, And) else (c,)
            for x in chain:
                if not isinstance(x, (Gt, Lt)):
                    raise UnsupportedError("a region that is not read")
                small, large = (x.rhs, x.lhs) if isinstance(x, Gt) else (x.lhs, x.rhs)
                if small.free_of(self.z):
                    low = max(low, _number(small, env))
                else:
                    high = min(high, _number(large, env))
        return low, high

    # numbers for letters and sequences
    def _letters(self, parts: Sequence[Expr]) -> list[Sym]:
        found = {s for e in parts for s in free_letters(e)} - {self.z, self.n}
        return sorted(found, key=lambda s: s.name)

    @staticmethod
    def _draw(letters: Sequence[Sym], draws: Draws) -> dict[Sym, Number]:
        rng = draws.rng

        def size(s: Sym) -> Fraction:
            if s.domain is Domain.INTEGER:
                return Fraction(rng.randint(-3, 5))
            return Fraction(rng.randint(3, 22), rng.randint(7, 13))

        point = draws.row(letters, size)
        if point is None:
            raise UnsupportedError("no numbers for the letters")
        return {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}

    def _unknown(self, *parts: Expr) -> list[str]:
        found = {
            n.fn for e in parts for _, n in e.walk() if isinstance(n, Apply) and not n.is_known
        }
        return sorted({self.names.get(name, name) for name in found})

    def _body(self, rng: random.Random, name: str) -> Expr:
        """``(a + bn)c^n``, with the given values at the first places; for an inverse
        transform its sum"""
        a, b = (num(Fraction(rng.randint(1, 9), rng.randint(2, 5))) for _ in range(2))
        c = num(Fraction(rng.randint(2, 6), 7))
        if is_inverse(self.kind):
            w = self.z  # az/(z - c) + b/(z + c)
            return Add((Frac(Mul((a, w)), Add((w, Neg(c)))), Frac(b, Add((w, c)))))
        free = Mul((Add((a, Mul((b, self.n)))), Pow(c, self.n)))
        out: list[Expr] = [free]
        for (called, k), value in self.values.items():
            if called == name:
                gap = Add((value, Neg(substitute(free, {self.n: Int(k)}))))
                out.append(Mul((gap, impulse(Add((self.n, Int(-k)))))))
        body = out[0] if len(out) == 1 else Add(tuple(out))
        return Mul((body, step(self.n))) if self.causal else body

    def _with_bodies(self, e: Expr, bodies: Mapping[str, Expr]) -> Expr:
        if not bodies:
            return e
        if isinstance(e, Derivative) and is_inverse(self.kind):
            y = e.expr
            if isinstance(y, Apply) and y.fn in bodies and y.args == (self.z,):
                return _slope_of(bodies[y.fn], e.order)
        if isinstance(e, Apply) and not e.is_known:
            (u,) = e.args
            u = self._with_bodies(u, bodies)
            inner = self.z if is_inverse(self.kind) else self.n
            if e.fn in self.names:
                return Transform(self.kind, bodies[self.names[e.fn]], inner, u)
            return substitute(bodies[e.fn], {inner: u})
        children = e.children()
        new = tuple(self._with_bodies(c, bodies) for c in children)
        return e if new == children else e.rebuild(new)


def _slope_of(body: Expr, k: int) -> Expr:
    """The derivative of order ``k`` of ``\frac{az}{z-c} + \frac{b}{z+c}``: ``(-1)^kk!\\left(
    \frac{ac}{(z-c)^{k+1}} + \frac{b}{(z+c)^{k+1}}\right)``"""
    assert isinstance(body, Add)
    first, second = body.terms
    assert isinstance(first, Frac)
    assert isinstance(second, Frac)
    assert isinstance(first.num, Mul)
    assert isinstance(first.den, Add)
    a, c = first.num.factors[0], first.den.terms[1]  # c has its sign
    front = num((-1) ** k * math.factorial(k))
    return Mul(
        (
            front,
            Add(
                (
                    Neg(Frac(Mul((a, c)), Pow(first.den, Int(k + 1)))),
                    Frac(second.num, Pow(second.den, Int(k + 1))),
                )
            ),
        )
    )


def _near(said: Number, r: Number) -> bool:
    if said == 0 or r == 0:
        return bool(said == r)
    return bool(abs(mpmath.log(said / r)) < mpmath.mpf("0.02"))


def same(u: Number, v: Number, where: str) -> None:
    if abs(u - v) > CLOSE * max(1, abs(u)):
        raise DiffersError(f"another value at {where}: {mpmath.nstr(u, 8)}, {mpmath.nstr(v, 8)}")


__all__ = [
    "DIGITS",
    "Checker",
    "DiffersError",
    "Env",
    "NoTransformError",
    "Number",
    "Reader",
    "same",
]
