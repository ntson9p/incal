r"""Decimal values of the solution with given starting values (ADR-0020 §4, P5.13):
``y(1) \approx 1.5341`` for ``y' = \sin(xy)`` with ``y(0) = 1``.

The equations are solved for the highest derivatives, ``z' = F(x, z)`` with ``z = (y, y',
…)``, and followed from the starting place with the midpoint rule, extrapolated to step
length 0 (Gragg, Bulirsch, Stoer). The length of a step is halved until two extrapolations of
different order agree.

A solution can end: ``y = \frac{1}{1 - x}`` grows without bound, and ``y' = \sqrt{y - x}``
has no value for ``y < x``. So the parts of ``F`` that must not be 0 or negative are looked at
on the whole way, and no value is given behind a place where one of them fails.

:func:`check_values` follows the solution twice, in different ways, and compares each decimal
with both results."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import frac, neg, sub
from incal.ir.nodes import Apply, Approx, Expr, Int, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.iteration import places_of
from incal.verify.odes import Ode, jet, real_value, sides
from incal.verify.real_values import Need, needs

DIGITS: Final = 34
FIRST: Final = mpmath.mpf(1) / 4
"""The length that the first step tries."""
SHORTEST: Final = mpmath.mpf(2) ** -70
MAX_STEPS: Final = 600
LEVELS: Final = 11
"""The number of extrapolations: the last one has the order 22."""
EASY: Final = 7
"""A step that needs no more extrapolations is followed by a longer one."""
HUGE: Final = mpmath.mpf(10) ** 12
"""A solution with larger values is not followed."""

type State = tuple[Mpc, ...]


class EndsError(Exception):
    """The solution does not reach the place, or it cannot be followed there."""


@dataclass(frozen=True)
class Way:
    """How a solution is followed: how small the error of a step has to be, and the length of
    the longest step."""

    error: Mpc
    longest: Mpc


QUICK: Final = Way(mpmath.mpf(10) ** -17, mpmath.mpf(1))
SHARP: Final = Way(mpmath.mpf(10) ** -21, mpmath.mpf(3) / 10)


# -- the equations solved for the highest derivatives ----------------------------------------------
@dataclass(frozen=True)
class Motion:
    """``z' = F(x, z)``"""

    x: Sym
    letters: tuple[Sym, ...]
    """``y, y', …`` without the highest derivatives, one function after the other."""
    rates: tuple[Expr, ...]
    walls: tuple[Need, ...]
    """What the parts of ``F`` need to have a real value."""

    def slopes(self, x: Mpc, z: State) -> State | None:
        env = {self.x: x, **dict(zip(self.letters, z, strict=True))}
        out = []
        for e in self.rates:
            v = real_value(e, env)
            if v is None or abs(v) > HUGE**2:
                return None
            out.append(v)
        return tuple(out)

    def signs(self, x: Mpc, z: State) -> tuple[int, ...] | None:
        """The signs of what must not be 0, or not negative; ``None`` where a need fails."""
        env = {self.x: x, **dict(zip(self.letters, z, strict=True))}
        out = []
        for need in self.walls:
            v = real_value(need.expr, env)
            if v is None:
                return None
            sign = 0 if abs(v) < SHORTEST else 1 if v > 0 else -1
            if sign < 0 and need.kind != "not zero":
                return None
            out.append(sign)
        return tuple(out)


def highest_of(ode: Ode) -> list[Expr]:
    """The highest derivative of each function, from the equations. They must be linear in
    these derivatives."""
    tops = [jet(name, n) for name, n in zip(ode.names, ode.orders, strict=True)]
    return _solved([sub(lhs, rhs) for lhs, rhs in sides(ode)], tops)


def motion_of(ode: Ode) -> Motion:
    """The equations as ``z' = F(x, z)``"""
    if ode.letters:
        raise UnsupportedError("an equation with letters")
    highest = highest_of(ode)
    letters: list[Sym] = []
    rates: list[Expr] = []
    for name, n, top in zip(ode.names, ode.orders, highest, strict=True):
        letters += [jet(name, k) for k in range(n)]
        rates += [*(jet(name, k) for k in range(1, n)), top]
    found: dict[Need, None] = {}
    for e in rates:
        for _, node in e.walk():
            for need in needs(node):
                if need.expr.free_symbols() and need.kind != "whole":
                    found[need] = None
    return Motion(ode.x, tuple(letters), tuple(rates), tuple(found))


def _solved(gaps: Sequence[Expr], tops: Sequence[Sym]) -> list[Expr]:
    """The highest derivatives, one after the other (Gauss)."""
    left, out = list(gaps), dict[Sym, Expr]()
    for top in tops:
        i, value = _first_with(left, top)
        del left[i]
        left = [substitute(e, {top: value}) for e in left]
        out = {s: substitute(e, {top: value}) for s, e in out.items()} | {top: value}
    if any(free_letters(e) & {*tops} for e in out.values()):
        raise UnsupportedError("equations that cannot be solved for the highest derivatives")
    return [out[top] for top in tops]


def _first_with(gaps: Sequence[Expr], top: Sym) -> tuple[int, Expr]:
    """The first equation with ``top`` in it, solved for it."""
    for i, gap in enumerate(gaps):
        if gap.free_of(top):
            continue
        factor = derivative(gap, top)
        if not factor.free_of(top):
            raise UnsupportedError("an equation that is not linear in the highest derivative")
        rest = substitute(gap, {top: Int(0)})
        value = neg(rest) if factor == Int(1) else neg(frac(rest, factor))
        return i, value
    raise UnsupportedError("equations that cannot be solved for the highest derivatives")


# -- following a solution --------------------------------------------------------------------------
def start_of(ode: Ode) -> tuple[Mpc, State]:
    """The starting place and the values there, which must fix the solution."""
    places = {g.at for g in ode.given}
    if len(places) != 1:
        raise UnsupportedError("values at several places")
    known = {(g.name, g.order): g.value for g in ode.given}
    wanted = [(name, k) for name, n in zip(ode.names, ode.orders, strict=True) for k in range(n)]
    if set(known) != set(wanted):
        raise UnsupportedError("values that do not fix the solution")
    values = [real_value(e, {}) for e in (*places, *(known[p] for p in wanted))]
    numbers = [v for v in values if v is not None]
    if len(numbers) < len(values):
        raise UnsupportedError("a starting value that is no number")
    return numbers[0], tuple(numbers[1:])


def follow(
    motion: Motion, start: tuple[Mpc, State], places: Sequence[Mpc], way: Way = QUICK
) -> Iterator[State]:
    """The values at the places, which lie on one side of the starting place, in their order;
    :class:`EndsError` when the solution does not go on."""
    x, z = start
    signs = motion.signs(x, z)
    if signs is None:
        raise EndsError
    if motion.slopes(x, z) is None:
        raise EndsError
    side = 1 if places[-1] > x else -1
    length, count = min(FIRST, way.longest), 0
    for place in places:
        while (rest := abs(place - x)) > 0:
            count += 1
            if count > MAX_STEPS:
                raise EndsError
            own = min(length, rest)
            found = _step(motion, x, z, side * own, way)
            passed = None if found is None else _signs_on(motion, signs, found[2])
            if found is None or passed is None:
                length = own / 2
                if length < SHORTEST:
                    raise EndsError
                continue
            signs = passed
            z = found[0]
            x = place if own == rest else x + side * own
            if max(abs(v) for v in z) > HUGE:
                raise EndsError
            if found[1] <= EASY:
                length = min(2 * max(own, length), way.longest)
        yield z


def _signs_on(
    motion: Motion, before: tuple[int, ...], nodes: Sequence[tuple[Mpc, State]]
) -> tuple[int, ...] | None:
    """The signs after a step; ``None`` when one of them changes on the way. What is 0 at the
    starting place, ``\\sqrt x`` at 0, can have any sign next to it."""
    if not motion.walls:
        return before
    signs = list(before)
    for x, z in nodes:
        own = motion.signs(x, z)
        if own is None:
            return None
        for i, s in enumerate(own):
            if signs[i] == 0:
                signs[i] = s
            elif s != signs[i]:
                return None
    return tuple(signs)


def _step(
    motion: Motion, x: Mpc, z: State, h: Mpc, way: Way
) -> tuple[State, int, list[tuple[Mpc, State]]] | None:
    """The values after a step of the length ``h``, the number of extrapolations, and the
    places in between; ``None`` when they do not settle."""
    first = motion.slopes(x, z)
    if first is None:
        return None
    before: list[State] = []
    for j in range(LEVELS):
        found = _midpoints(motion, x, z, h, 2 * (j + 1), first)
        if found is None:
            return None
        end, nodes = found
        row = [end]
        for k, low in enumerate(before, 1):
            ratio = mpmath.mpf(j + 1) / (j + 1 - k)
            c = 1 / (ratio * ratio - 1)
            row.append(tuple(a + (a - b) * c for a, b in zip(row[-1], low, strict=True)))
        if j > 1:
            size = max(1, *(abs(v) for v in row[-1]))
            gap = max(abs(a - b) for a, b in zip(row[-1], row[-2], strict=True))
            if gap <= way.error * size:
                return row[-1], j, nodes
        before = row
    return None


def _midpoints(  # noqa: PLR0917 - the parts of a step
    motion: Motion, x: Mpc, z: State, h: Mpc, count: int, first: State
) -> tuple[State, list[tuple[Mpc, State]]] | None:
    """``count`` steps of the midpoint rule, and Gragg's last step."""
    d = h / count
    old, new = z, tuple(a + d * s for a, s in zip(z, first, strict=True))
    nodes = [(x + d, new)]
    for i in range(1, count):
        slopes = motion.slopes(x + i * d, new)
        if slopes is None:
            return None
        old, new = new, tuple(a + 2 * d * s for a, s in zip(old, slopes, strict=True))
        nodes.append((x + (i + 1) * d, new))
    last = motion.slopes(x + h, new)
    if last is None:
        return None
    end = tuple((a + b + d * s) / 2 for a, b, s in zip(old, new, last, strict=True))
    return end, nodes


# -- decimals --------------------------------------------------------------------------------------
def values_at(ode: Ode, places: Sequence[Fraction]) -> list[tuple[Fraction, State]]:
    """The solution at the places, in their order, as far as it goes."""
    out: list[tuple[Fraction, State]] = []
    with mpmath.workdps(DIGITS):
        motion, start = motion_of(ode), start_of(ode)
        numbers = [mpmath.mpf(p.numerator) / p.denominator for p in places]
        try:
            for place, z in zip(places, follow(motion, start, numbers), strict=True):
                out.append((place, z))
        except EndsError:
            pass
    return out


def check_values(ode: Ode, claims: Sequence[Expr]) -> Verification:
    """Each ``y(1) \\approx 1.5341`` is the value of the solution, rounded."""
    wanted: list[tuple[str, Fraction, Fraction, int]] = []
    for c in claims:
        if not isinstance(c, Approx) or not isinstance(c.lhs, Apply) or len(c.lhs.args) != 1:
            raise UnsupportedError("a value of another form")
        at, value = places_of(c.lhs.args[0]), places_of(c.rhs)
        if at is None or value is None or c.lhs.fn not in ode.names:
            raise UnsupportedError("a value of another form")
        wanted.append((c.lhs.fn, at[0], *value))
    with mpmath.workdps(DIGITS):
        motion, start = motion_of(ode), start_of(ode)
        places = sorted({w[1] for w in wanted})
        numbers = [mpmath.mpf(p.numerator) / p.denominator for p in places]
        if not (numbers[0] > start[0] or numbers[-1] < start[0]):
            raise UnsupportedError("places on both sides of the starting place")
        if numbers[0] < start[0]:
            places.reverse()
            numbers.reverse()
        for way in (QUICK, SHARP):
            try:
                found = dict(zip(places, follow(motion, start, numbers, way), strict=True))
            except EndsError:
                return Verification(VStatus.FAILED, "the solution ends before a place")
            for name, place, rounded, digits in wanted:
                v = found[place][motion.letters.index(jet(name, 0))]
                half = mpmath.mpf(1) / (2 * mpmath.mpf(10) ** digits)
                gap = abs(v - mpmath.mpf(rounded.numerator) / rounded.denominator)
                if gap > half * (1 + mpmath.mpf(10) ** -6):
                    return Verification(VStatus.FAILED, f"another value at {place}")
    return Verification(VStatus.NUMERIC, "the solution followed in two ways")


__all__ = [
    "EndsError",
    "Motion",
    "check_values",
    "follow",
    "highest_of",
    "motion_of",
    "start_of",
    "values_at",
]
