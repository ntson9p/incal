r"""Constants with which a family of solutions has given values (P5.11): ``C_1`` and ``C_2``
for which ``y = C_1\tan(C_1x + C_2)`` has ``y(2) = 1`` and ``y'(2) = 3``.

They are looked for in five ways, from the fastest to the slowest: with formulas for both
of them (for more than two constants: one after the other, as long as a derivative has only
one new constant in it); with a formula for one of them, when the square of what is left is
a polynomial in the other one, as ``(y')^2 = y^2(2y + C_1^2)`` is; with a formula for one
of them, and the equation that is left for the other one by the secant method; by Newton's
method for both, from random places; and with the formula for one of them and all zeros of
the equation that is left. Then more random places follow.
What is found has to be put into the solution by the caller; when nothing is found, there
can still be such constants, though a search that fails is rare."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from fractions import Fraction
from functools import cached_property, partial
from itertools import product
from typing import Final

import mpmath

from incal.algebra.simplify import simplified
from incal.ir.build import neg, power, sub
from incal.ir.nodes import Apply, Expr, Neg, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_search import isolate, polynomial, real_roots, shorter, to_mp, zeros
from incal.verify.odes import Branch, real_value

FEW: Final = 2
GUESSES: Final = 10
"""Places from which Newton's method starts, first and when the others found nothing."""
SEARCHES: Final = 5
ROUGH: Final = 20
"""Digits of the first search."""
PAIR: Final = 2
PLACES: Final = 5
SCALES: Final = (
    Fraction(1, 4),
    Fraction(4),
    Fraction(64),
    *(Fraction(1, 16**k) for k in range(1, 6)),
)
"""The first number for a constant. The next ones are a sixteenth of it apart."""
EDGE: Final = mpmath.mpf(10) ** -45
"""A little next to the edge of the numbers for which a constant has a value"""
LONG: Final = 45
"""Parts of an expression that is too long to be solved for a constant."""

type Env = Mapping[Sym, Mpc]
type Found = dict[Sym, Mpc]


class Family:
    """One part of an answer with its derivatives and its constants."""

    def __init__(self, part: Branch, order: int) -> None:
        self.constants = part.constants
        self.rows = [shorter(e) for e in part.derivatives(order)]
        self.is_relation = part.formula is None
        if self.is_relation:
            self.rows[0] = shorter(sub(part.lhs, part.rhs))
        self.letters = [Sym(f"w#{i}") for i in range(order + 1)]
        rows = self.rows if self.is_relation else self.with_the_value()
        self.short = [_simple(r) for r in rows]
        """The rows as short as they get, only to find constants with. What is found is put
        into the ``rows``."""
        self.solved: dict[tuple[Expr, Sym, Sym], tuple[Expr, ...]] = {}

    def with_the_value(self) -> list[Expr]:
        """The derivatives with the letter for ``y`` in the place of the root ``y`` is:
        ``\\frac{C_1x + C_2}{y}`` for the slope of ``y = \\sqrt{\\frac{(C_1x + C_2)^2 -
        2}{C_1}}`` can be solved for ``C_2``."""
        value, y = self.rows[0], self.letters[0]
        root, sign = (value.arg, neg(y)) if isinstance(value, Neg) else (value, y)
        if not isinstance(root, Root) or rational_value(root.index) != 2:
            return self.rows
        put: dict[Expr, Expr] = {root: sign, root.radicand: power(y, 2)}
        return [value, *(substitute(r, put) for r in self.rows[1:])]

    def goals(self, wanted: Sequence[Mpc]) -> list[Mpc]:
        """What the rows have to be; for a relation, the first one is 0."""
        return [mpmath.mpf(0), *wanted[1:]] if self.is_relation else [*wanted]

    def ways(
        self, goals: Sequence[Mpc], env: Env, number: Callable[[], Mpc]
    ) -> tuple[Iterator[Found], ...]:
        """The searches, one after the other; an answer without constants needs none."""
        if not self.constants:
            return (iter(({},)),)
        few, more = (self.by_newton(goals, env, number, n) for n in (FEW, GUESSES))
        if len(self.constants) > PAIR:
            return self.in_turn(goals, env, {}), few, more
        one = self.by_secant(goals, env, number)
        return self.by_formula(goals, env), one, few, self.by_zeros(goals, env), more

    def by_formula(self, goals: Sequence[Mpc], env: Env) -> Iterator[Found]:
        own = {**env, **dict(zip(self.letters, goals, strict=False))}
        if len(self.constants) == 1:
            (c,) = self.constants
            for i in (1, 0):
                for s in self.isolated(self.short[i], c, self.letters[i]):
                    v = real_value(s, own)
                    if v is not None:
                        yield {c: v}
            return
        for c, s, d, t in self.pairs:
            w = real_value(t, own)
            v = None if w is None else real_value(s, {**own, d: w})
            if w is not None and v is not None:
                yield {c: v, d: w}
        yield from self.by_square(goals, own)

    @cached_property
    def pairs(self) -> list[tuple[Sym, Expr, Sym, Expr]]:
        """A formula for one constant with the other one in it, and a formula for that one"""
        return [(c, s, d, t) for c, s, d, rest, i in self.halves for t in self.last(rest, d, i)]

    @cached_property
    def open(self) -> list[tuple[Sym, Expr, Sym, Expr, int]]:
        """A formula for one constant, and what is left for the other one, without a formula"""
        return [half for half in self.halves if not self.last(half[3], half[2], half[4])]

    @cached_property
    def halves(self) -> list[tuple[Sym, Expr, Sym, Expr, int]]:
        return [
            (c, s, d, _simple(substitute(self.short[1 - i], {c: s})), 1 - i)
            for i, c in product((1, 0), self.constants)
            for s in self.isolated(self.short[i], c, self.letters[i])
            for d in self.constants
            if d != c
        ]

    def last(self, rest: Expr, d: Sym, i: int) -> tuple[Expr, ...]:
        return self.isolated(rest, d, self.letters[i])

    def by_square(self, goals: Sequence[Mpc], own: Env) -> Iterator[Found]:
        """``C_1`` from ``(y')^2 = y^2(2y + C_1^2)``, however ``y'`` is written: a polynomial of
        degree 2 through its values at a few numbers for which it has values"""
        for c, s, d, rest, i in self.open:
            for scale in SCALES:
                start, step = to_mp(scale), to_mp(scale) / 16
                squares: list[Mpc] = []
                for k in range(PLACES):
                    v = real_value(rest, {**own, d: start + k * step})
                    if v is None:
                        break
                    squares.append(v * v)
                if len(squares) < PLACES:
                    continue
                size = max(squares) or mpmath.mpf(1)
                line = polynomial([v / size for v in squares])
                if line is None or not PAIR <= len(line) <= PAIR + 1:
                    break
                for t in real_roots([*line[:-1], line[-1] - goals[i] ** 2 / size]):
                    for near in (0, -EDGE, EDGE):  # \arccos 1, where y' = 0
                        w = (start + t * step) * (1 + near)
                        v = real_value(s, {**own, d: w})
                        if v is not None:
                            yield {c: v, d: w}
                            break
                break

    def in_turn(self, goals: Sequence[Mpc], env: Env, found: Found) -> Iterator[Found]:
        """``C_1`` from ``y'' = -\\frac{1}{x + C_1}``, then ``C_2`` from ``y'``, then ``C_3``"""
        left = [c for c in self.constants if c not in found]
        if not left:
            yield found
            return
        for i in reversed(range(len(self.short))):
            new = [c for c in left if not self.short[i].free_of(c)]
            if len(new) != 1:
                continue
            (c,) = new
            own = {**env, **found, self.letters[i]: goals[i]}
            formulas = self.isolated(self.short[i], c, self.letters[i])
            values: Iterable[Mpc | None] = (real_value(s, own) for s in formulas)
            if not formulas:
                values = zeros(partial(_distance, self.short[i], c, own, goals[i]))
            for v in values:
                if v is not None:
                    yield from self.in_turn(goals, env, {**found, c: v})
            return

    def by_secant(
        self, goals: Sequence[Mpc], env: Env, number: Callable[[], Mpc]
    ) -> Iterator[Found]:
        own = {**env, **dict(zip(self.letters, goals, strict=False))}
        for _ in range(FEW):
            for c, s, d, rest, i in self.open:
                start = number()
                ends = (start, start + mpmath.mpf(1) / 64)
                gap = partial(_gap, rest, d, own, goals[i])
                try:
                    w = mpmath.findroot(gap, ends, tol=mpmath.mpf(10) ** -60, maxsteps=40)
                except (ValueError, ZeroDivisionError, OverflowError):
                    continue
                v = real_value(s, {**own, d: w})
                if v is not None:
                    yield {c: v, d: w}

    def by_zeros(self, goals: Sequence[Mpc], env: Env) -> Iterator[Found]:
        own = {**env, **dict(zip(self.letters, goals, strict=False))}
        for c, s, d, rest, i in self.open:
            for w in zeros(partial(_distance, rest, d, own, goals[i])):
                v = real_value(s, {**own, d: w})
                if v is not None:
                    yield {c: v, d: w}

    def by_newton(
        self, goals: Sequence[Mpc], env: Env, number: Callable[[], Mpc], guesses: int
    ) -> Iterator[Found]:
        many = len(self.constants)

        def gaps(*found: Mpc) -> list[Mpc]:
            own = {**env, **dict(zip(self.constants, found, strict=True))}
            out = []
            for r, wanted in zip(self.rows[:many], goals, strict=False):
                v = real_value(r, own)
                if v is None:
                    raise ZeroDivisionError
                out.append(v - wanted)
            return out

        for _ in range(guesses):
            guess = [number() for _ in self.constants]
            try:
                with mpmath.workdps(ROUGH):
                    near = mpmath.findroot(gaps, guess, tol=mpmath.mpf(10) ** -16, maxsteps=16)
                found = mpmath.findroot(gaps, [*near], tol=mpmath.mpf(10) ** -60, maxsteps=10)
            except (ValueError, ZeroDivisionError, OverflowError, TypeError):
                continue  # TypeError: a matrix with nan in it has no pivot
            yield dict(zip(self.constants, found, strict=True))

    def with_the_other(self, value: Expr, d: Sym, env: Env, y: Mpc, near: Mpc) -> Mpc | None:
        """``C_1`` close to ``near`` with which the solution goes through ``y``, when the other
        constant has the number in ``env``"""
        own = {**env, self.letters[0]: y}
        exact = [real_value(e, own) for e in self.isolated(value, d, self.letters[0])]
        known = [v for v in exact if v is not None]
        if known:
            return min(known, key=lambda v: abs(v - near))
        ends = (near, near * (1 + mpmath.mpf(2) ** -20) + mpmath.mpf(2) ** -40)
        try:
            return mpmath.findroot(partial(_gap, value, d, own, y), ends, maxsteps=30)
        except (ValueError, ZeroDivisionError, OverflowError, TypeError):
            return None

    def isolated(self, e: Expr, c: Sym, target: Sym) -> tuple[Expr, ...]:
        """The formulas for a constant, which are the same for all starting values."""
        key = (e, c, target)
        if key not in self.solved:
            long = sum(1 for _ in e.walk()) > LONG
            try:
                found = () if long or e.free_of(c) else isolate(e, c, target)
                self.solved[key] = tuple(map(_simple, found))
            except UnsupportedError:
                self.solved[key] = ()
        return self.solved[key]


def _simple(e: Expr) -> Expr:
    """``e`` worked out, when that is shorter and brings no function in: ``\\frac{1}{\\sinh x} = t``
    is solved for ``x``, ``\\operatorname{csch} x = t`` is not."""
    e = shorter(e)
    other = simplified(e)
    known, new = ({n.fn for _, n in f.walk() if isinstance(n, Apply)} for f in (e, other))
    return min(e, other, key=lambda f: sum(1 for _ in f.walk())) if new <= known else e


def _distance(e: Expr, d: Sym, env: Env, wanted: Mpc, w: Mpc) -> Mpc | None:
    v = real_value(e, {**env, d: w})
    return None if v is None else v - wanted


__all__ = ["SEARCHES", "Family"]


def _gap(e: Expr, d: Sym, env: Env, wanted: Mpc, w: Mpc) -> Mpc:
    v = _distance(e, d, env, wanted, w)
    if v is None:
        raise ZeroDivisionError
    return v
