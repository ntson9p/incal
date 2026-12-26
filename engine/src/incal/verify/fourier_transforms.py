r"""Checks of Fourier transforms and of the steps to them (ADR-0022 §3).

Both sides of a step are generalized functions of ``\omega`` (or of ``t``, for an inverse
transform). They are the same when they have the same values, compared at random numbers in
every part of the line, and the same impulses (:mod:`incal.verify.spectra`). Letters such as
``a > 0`` get random numbers that fit the conditions, functions without a formula random bell
curves. The values are exact to :data:`~incal.verify.spectra.DIGITS` digits, or those of a
quadrature with 13 digits.
"""

from __future__ import annotations

import random
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import pairwise
from typing import Any, Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Integral,
    Mul,
    Neg,
    Pow,
    Sym,
    Transform,
)
from incal.ir.subst import free_letters, substitute
from incal.ir.transforms import is_inverse
from incal.verify.check import conditions_hold, seed_for, verify_step
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.intervals import UnsupportedError as NoDerivativeError
from incal.verify.intervals import derivative
from incal.verify.spectra import DIGITS, GrowsError, NoValueError, Signal, Spike, meaning, signal

EXACT: Final = mpmath.mpf(10) ** -16
ROUGH: Final = mpmath.mpf(10) ** -10
"""How well two values have to agree when one of them comes from a quadrature."""
SPIKES: Final = mpmath.mpf(10) ** -7
DRAWS: Final = 2
"""The number of choices for the letters and for functions without a formula."""
MAX_DRAWS: Final = 200
IN_EACH_PART: Final = 2
LEAST: Final = 6
"""The number of places at which two functions are compared, at least."""

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)

type Mpf = Any
type Mpc = Any


class DiffersError(Exception):
    """Two sides are not the same; the text says how."""


def worst(found: Sequence[Verification]) -> Verification:
    """The weakest of several results"""
    return min(found, key=lambda v: _ORDER.index(v.status))


@dataclass
class Checker:
    """Checks the steps of a solution with Fourier transforms."""

    kind: str
    """The kind of the transform that is asked for"""
    t: Sym
    """The variable of the function"""
    w: Sym
    """The variable of its transform"""
    conditions: tuple[Expr, ...] = ()
    names: Mapping[str, str] = field(default_factory=dict)
    """The names of values and of what they are the transforms of: ``F``: ``f``, and
    ``f``: ``F`` for an inverse transform"""

    @property
    def inner(self) -> Sym:
        """The variable of the functions that are transformed"""
        return self.w if is_inverse(self.kind) else self.t

    # the solution
    def derivation(self, d: Derivation) -> Derivation:
        return replace(d, steps=tuple(self.step(x) for x in d.steps))

    def step(self, x: Step) -> Step:
        if not x.rule_id.startswith("fourier."):  # a derivative, an integral
            return verify_step(x, conditions=self.conditions)
        children = tuple(self.step(c) for c in x.children)
        return replace(x, children=children, verification=self.holds(x.before, x.after))

    def holds(self, a: Expr, b: Expr) -> Verification:
        """Both sides are the same."""
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        try:
            with mpmath.workdps(DIGITS):
                seen = self._holds(a, b)
        except DiffersError as why:
            return Verification(VStatus.FAILED, str(why))
        except (UnsupportedError, UndecidedError) as unknown:
            return Verification(VStatus.UNKNOWN, str(unknown))
        except (ZeroDivisionError, ValueError, OverflowError, TypeError) as unknown:
            return Verification(VStatus.UNKNOWN, f"a value that is not known: {unknown}")
        return Verification(VStatus.NUMERIC, f"the same values at {seen} places")

    def grows(self, goal: Transform) -> bool:
        """The function grows too fast for a transform, like ``e^{2t}``."""
        letters = sorted(free_letters(goal) - {self.t, self.w}, key=lambda s: s.name)
        try:
            with mpmath.workdps(DIGITS):
                env = self._draw(letters, random.Random(seed_for(goal, goal)))
                outer = self.t if is_inverse(self.kind) else self.w
                signal(goal, outer, env).value(mpmath.mpf("0.37"))
        except GrowsError:
            return True
        except (UnsupportedError, UndecidedError, ZeroDivisionError, ValueError, OverflowError):
            return False
        return False

    def meaning(self, goal: Transform) -> str:
        """Why the integral of the definition has no value (:func:`~.spectra.meaning`)"""
        letters = sorted(free_letters(goal.expr) - {goal.var}, key=lambda s: s.name)
        with mpmath.workdps(DIGITS):
            env = self._draw(letters, random.Random(seed_for(goal, goal)))
            return meaning(goal.expr, goal.var, env)

    def _holds(self, a: Expr, b: Expr) -> int:
        if isinstance(a, Eq) and isinstance(b, Eq):
            return self._holds(a.lhs, b.lhs) + self._holds(a.rhs, b.rhs)
        if isinstance(a, Eq) or isinstance(b, Eq):
            raise UnsupportedError("an equation next to an expression")
        if isinstance(a, Integral) and a.lower is None:
            return self._antiderivative(a, b)
        found = free_letters(a) | free_letters(b)
        x = self.w if self.w in found else self.t
        seen = 0
        rng = random.Random(seed_for(a, b))
        unknown = self._unknown(a, b)
        for number in range(DRAWS):
            bodies = {name: _body(rng, self.inner) for name in unknown}
            sides = [self._with_bodies(e, bodies) for e in (a, b)]
            letters = sorted(
                {s for e in sides for s in free_letters(e)} - {x}, key=lambda s: s.name
            )
            env = self._draw(letters, rng)
            seen += self._same(signal(sides[0], x, env), signal(sides[1], x, env), rng)
            if not letters and not bodies:
                break
            assert number < DRAWS
        return seen

    def _antiderivative(self, area: Integral, value: Expr) -> int:
        """``\\int te^{-i\\omega t}\\,dt``: the derivative of the value is what stands under
        the integral."""
        x = area.var
        try:
            slope = derivative(value, x)
        except NoDerivativeError as why:
            raise UnsupportedError(str(why)) from None
        rng = random.Random(seed_for(area, value))
        env = self._draw(
            sorted((free_letters(slope) | free_letters(area.expr)) - {x}, key=lambda s: s.name),
            rng,
        )
        return self._same(signal(slope, x, env), signal(area.expr, x, env), rng)

    # numbers for letters
    def _draw(self, letters: Sequence[Sym], rng: random.Random) -> dict[Sym, Mpf]:
        free = [s for s in letters if s in (self.t, self.w)]
        names = set(letters)
        said = tuple(c for c in self.conditions if free_letters(c) <= names)
        for _ in range(MAX_DRAWS):
            point = {s: Fraction(rng.randint(3, 40), rng.randint(7, 13)) for s in letters}
            for s in free:
                point[s] *= rng.choice((1, -1))
            if rng.random() < 0.4:
                point = {s: v if rng.random() < 0.6 else -v for s, v in point.items()}
            if not said or conditions_hold(said, point):
                return {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}
        raise UnsupportedError("no numbers for the letters")

    # comparing
    def _same(self, a: Signal, b: Signal, rng: random.Random) -> int:
        _same_spikes(a.spikes, b.spikes)
        close = EXACT if a.exact and b.exact else ROUGH
        seen = 0
        for p in _places(a, b, rng):
            try:
                u, v = _value(a, p), _value(b, p)
                if (u is None) != (v is None):
                    raise DiffersError(f"one side has no value at {mpmath.nstr(p, 6)}")
                if u is None or v is None:
                    continue
            except GrowsError:
                raise
            except (UnsupportedError, ZeroDivisionError, ValueError):
                continue
            if abs(u - v) > close * max(1, abs(u)):
                raise DiffersError(f"another value at {mpmath.nstr(p, 6)}")
            seen += 1
        if seen < LEAST:
            raise UnsupportedError("too few places with a value")
        return seen

    # functions without a formula
    def _unknown(self, *parts: Expr) -> list[str]:
        found = {
            n.fn for e in parts for _, n in e.walk() if isinstance(n, Apply) and not n.is_known
        }
        return sorted({self.names.get(name, name) for name in found})

    def _with_bodies(self, e: Expr, bodies: Mapping[str, Expr]) -> Expr:
        """``e`` with a formula for every unknown function and for its transform"""
        if not bodies:
            return e
        if isinstance(e, Apply) and not e.is_known:
            (u,) = e.args
            u = self._with_bodies(u, bodies)
            if e.fn in self.names:
                return Transform(self.kind, bodies[self.names[e.fn]], self.inner, u)
            return substitute(bodies[e.fn], {self.inner: u})
        children = e.children()
        new = tuple(self._with_bodies(c, bodies) for c in children)
        return e if new == children else e.rebuild(new)


def _body(rng: random.Random, t: Sym) -> Expr:
    """``(a + bt)e^{-c(t-d)^2}``"""
    a, b, c, d = (num(Fraction(rng.randint(1, 9), rng.randint(2, 5))) for _ in range(4))
    moved = Add((t, Neg(d)))
    bell = Pow(Const(ConstKind.E), Neg(Mul((c, Pow(moved, num(2))))))
    return Mul((Add((a, Mul((b, t)))), bell))


def _same_spikes(a: Sequence[Spike], b: Sequence[Spike]) -> None:
    left = list(b)
    for x in a:
        same = [
            y
            for y in left
            if y.order == x.order and abs(y.at - x.at) < mpmath.mpf(10) ** -12 * max(1, abs(x.at))
        ]
        if not same or abs(same[0].c - x.c) > SPIKES * max(1, abs(x.c)):
            raise DiffersError(f"another impulse at {mpmath.nstr(x.at, 6)}")
        left.remove(same[0])
    if left:
        raise DiffersError(f"another impulse at {mpmath.nstr(left[0].at, 6)}")


def _value(f: Signal, at: Mpf) -> Mpc | None:
    """``None`` where none of the cases holds"""
    try:
        return f.value(at)
    except NoValueError:
        return None


def _places(a: Signal, b: Signal, rng: random.Random) -> list[Mpf]:
    """Random places in every part of the line"""
    cuts = sorted({*a.breaks(), *b.breaks()})
    if len(cuts) > 40:
        raise UnsupportedError("a function in very many pieces")
    if not cuts:
        cuts = [mpmath.mpf(0)]
    ends = [cuts[0] - 4, *cuts, cuts[-1] + 4]
    count = max(IN_EACH_PART, -(-(LEAST + 2) // (len(ends) - 1)))
    return [
        low + (high - low) * mpmath.mpf(rng.randint(3, 97)) / 100
        for low, high in pairwise(ends)
        for _ in range(count)
        if high - low > mpmath.mpf(10) ** -9
    ]


__all__ = ["Checker", "DiffersError", "worst"]
