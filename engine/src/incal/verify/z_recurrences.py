r"""Checks of recurrences that are solved with the Z transform (ADR-0022 §3).

The steps: the transform of each side is compared for random sequences, the equations for
``Y(z)`` hold for the formula that was found and only for this one, and the last step is an
inverse transform.

The answer is checked without transforms: its values are put into the recurrence at 40 places
and more, beyond every step and impulse, and compared with the given values. Without inputs,
steps and impulses there is a proof for every ``n`` too (:mod:`incal.verify.recurrences`)."""

from __future__ import annotations

import random
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add
from incal.ir.nodes import Apply, Domain, Eq, Expr, Int, Sym, Transform
from incal.ir.sequences import elements
from incal.ir.subst import free_letters, substitute
from incal.verify.check import equivalent, seed_for
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.draws import Draws
from incal.verify.recurrences import Recurrence, satisfied, shift, worst
from incal.verify.z_transforms import DIGITS, Checker, DiffersError, Env, Number, Reader, same

PLACES: Final = 40
"""The recurrence is compared at so many places after the last step or impulse."""
_SHOWN: Final = (VStatus.PASSED, VStatus.NUMERIC)
_INVERSE: Final = "inverse_z_transform"


@dataclass
class RecurrenceChecker(Checker):
    """Checks the steps of a recurrence that is solved with the Z transform."""

    rec: Recurrence | None = None
    image: tuple[str, Expr] | None = None
    """``Y`` and its formula in ``z``"""
    first: Mapping[Expr, Expr] = field(default_factory=dict)
    """``y[-1]``: its value"""
    fixed: Mapping[Sym, Expr] = field(default_factory=dict)
    """The constants that values at other places fix"""
    ahead: int = 0
    at_rest: bool = False

    def holds(self, a: Expr, b: Expr) -> Verification:
        if a == b or not isinstance(a, Eq) or not isinstance(b, Eq):
            return super().holds(a, b)
        assert self.rec is not None
        assert self.image is not None
        before, after = (self._has_image(e) for e in (a, b))
        if before and after:
            return worst([self._for_image(e) for e in (a, b)])
        if after:
            goals = [
                e if e == Int(0) else Transform(self.kind, e, self.n, self.z) for e in _both(a)
            ]
            pairs = zip(goals, _both(b), strict=True)
            return worst([super(RecurrenceChecker, self).holds(x, y) for x, y in pairs])
        if before:
            if a.rhs != self.image[1] or b.lhs != self.rec.element(self.rec.names[0], self.n):
                return Verification(VStatus.UNKNOWN, "not the transform of the sequence")
            return super().holds(Transform(_INVERSE, a.rhs, self.z, self.n), b.rhs)
        if elements(a) and elements(b) and len(elements(b)) > 1:
            put: dict[Expr, Expr] = {self.n: add(self.n, Int(self.ahead))}
            return super().holds(substitute(a, put), b)
        return self._with_constants(a, b)

    def _has_image(self, e: Expr) -> bool:
        assert self.image is not None
        return any(isinstance(x, Apply) and x.fn == self.image[0] for _, x in e.walk())

    def _for_image(self, eq: Eq) -> Verification:
        """The equation holds for the formula of ``Y(z)``, and only for it."""
        assert self.image is not None
        eq = substitute(eq, dict(self.first))  # type: ignore[assignment]
        name, formula = self.image
        shown = next(x for _, x in eq.walk() if isinstance(x, Apply) and x.fn == name)
        put: dict[Expr, Expr] = {shown: formula}
        found = super().holds(*(substitute(e, put) for e in _both(eq)))
        if found.status not in _SHOWN:
            return found
        other: dict[Expr, Expr] = {shown: add(formula, Int(1))}
        changed = super().holds(*(substitute(e, other) for e in _both(eq)))
        if changed.status is not VStatus.FAILED:
            return Verification(VStatus.UNKNOWN, "an equation without the transform")
        return found

    def _with_constants(self, a: Eq, b: Eq) -> Verification:
        """A given value becomes an equation for the constants, or they get their values."""
        put: dict[Expr, Expr] = {c: v for c, v in self.fixed.items()}
        if a.lhs == b.lhs:
            return super().holds(substitute(a.rhs, put), b.rhs)
        found = []
        for c in sorted(free_letters(b), key=lambda s: s.name):
            if c in self.fixed:
                other = {**put, c: add(self.fixed[c], Int(1))}
                changed = equivalent(substitute(b.lhs, other), substitute(b.rhs, other))
                if changed.status is not VStatus.FAILED:
                    return Verification(VStatus.UNKNOWN, "an equation without the constant")
        left, right = substitute(b.lhs, put), substitute(b.rhs, put)
        found.append(equivalent(left, right, conditions=self.conditions))
        return worst(found)

    def _body(self, rng: random.Random, name: str) -> Expr:
        """Only an input is 0 for ``n < 0``, and ``y`` when the system is at rest."""
        assert self.rec is not None
        keeps = self.causal and name in self.rec.names and not self.at_rest
        plain = replace(self, causal=False) if keeps else self
        return Checker._body(plain, rng, name)


def _both(eq: Eq) -> tuple[Expr, Expr]:
    return eq.lhs, eq.rhs


# -- the answer --------------------------------------------------------------------------------
@dataclass(frozen=True)
class Answer:
    """``y[n] = …`` for ``n \\ge 0``, and what is known before 0"""

    formula: Expr
    earlier: Mapping[int, Expr] = field(default_factory=dict)
    """``y[-1]`` and ``y[-2]`` as they were used"""
    at_rest: bool = False
    constants: tuple[Sym, ...] = ()
    others_fix: bool = False
    """Values at other places than the first ones fix the solution (:func:`fixes_one`)."""


def solves(rec: Recurrence, answer: Answer, conditions: tuple[Expr, ...] = ()) -> Verification:
    """The formula with the values before 0 is the solution of ``rec``; with constants: all
    solutions."""
    try:
        with mpmath.workdps(DIGITS):
            seen = _at_places(rec, answer, conditions)
    except DiffersError as why:
        return Verification(VStatus.FAILED, str(why))
    except (UnsupportedError, UndecidedError) as unknown:
        return Verification(VStatus.UNKNOWN, str(unknown))
    except (ZeroDivisionError, ValueError, OverflowError, TypeError) as unknown:
        return Verification(VStatus.UNKNOWN, f"a value that is not known: {unknown}")
    found = Verification(VStatus.NUMERIC, f"the recurrence at {seen} places")
    proof = _for_every_n(rec, answer, conditions)
    return found if proof is None or proof.status is not VStatus.PASSED else proof


def _for_every_n(
    rec: Recurrence, answer: Answer, conditions: tuple[Expr, ...]
) -> Verification | None:
    """A proof for the places from 0 on; the ones before were compared"""
    (eq,) = rec.equations
    parts = (eq, answer.formula)
    if rec.inputs or any(
        isinstance(x, Apply) and x.fn in ("step", "impulse") for p in parts for _, x in p.walk()
    ):
        return None
    try:
        whole = replace(rec, start=0)
        return satisfied(whole, eq, {rec.names[0]: answer.formula}, conditions)
    except (UnsupportedError, UndecidedError):
        return None


def _at_places(rec: Recurrence, answer: Answer, conditions: tuple[Expr, ...]) -> int:
    (eq,), (name,), n = rec.equations, rec.names, rec.n
    checker = Checker("z_transform", n, Sym("~z", Domain.COMPLEX), conditions, causal=True)
    rng = random.Random(seed_for(eq, answer.formula))
    shifts = [shift(e, n) for e in elements(eq) if e.fn == name]
    low, high = min(shifts), max(shifts)
    whole = [abs(x.value) for p in (eq, answer.formula) for _, x in p.walk() if isinstance(x, Int)]
    last = max([PLACES, *(k + PLACES for k in whole if k <= PLACES)])
    # every place at which all elements are known
    first = -low if not answer.at_rest and not any(k < 0 for k in answer.earlier) else 0
    first = max(first, 0) if low < 0 else first
    seen = 0
    draws = Draws(checker.conditions, rng, whole=True)
    for _ in range(2):
        bodies = {x: checker._body(rng, x) for x in rec.inputs}
        parts = [eq, answer.formula, *answer.earlier.values(), *(i.value for i in rec.initial)]
        letters = sorted({s for p in parts for s in free_letters(p)} - {n}, key=lambda s: s.name)
        env = checker._draw(letters, draws)
        values = _Values(answer, checker, bodies, env, n)
        with mpmath.workdps(DIGITS + _places_before_the_point(values, last + max(high, 0))):
            values = _Values(answer, checker, bodies, env, n)
            for k in range(first, last + 1):
                sides = [values.of(side, k, name) for side in _both(eq)]
                same(sides[0], sides[1], f"{n.name} = {k}")
            for i in rec.initial:
                u = values.of(i.value, 0, name)
                same(values.element(i.place), u, f"the given value at {i.place}")
            _fixes_all(rec, answer, values, high - low)
        seen += last + 1 - first
    return seen


def _places_before_the_point(values: _Values, last: int) -> int:
    """How many digits large elements need: ``3^{46}`` has 22 before the point."""
    size = max(abs(values.element(k)) for k in (last // 2, last))
    if not mpmath.isfinite(size):
        raise UnsupportedError("an element without a value")
    return max(0, int(mpmath.log10(size)) + 1) if size > 1 else 0


@dataclass
class _Values:
    """The elements of the answer as numbers"""

    answer: Answer
    checker: Checker
    bodies: Mapping[str, Expr]
    env: Env
    n: Sym
    known: dict[int, Number] = field(default_factory=dict)

    def element(self, k: int) -> Number:
        if k not in self.known:
            self.known[k] = self._element(k)
        return self.known[k]

    def _element(self, k: int) -> Number:
        if k >= 0:
            return self._number(self.answer.formula, k)
        if k in self.answer.earlier:
            return self._number(self.answer.earlier[k], k)
        if self.answer.at_rest:
            return mpmath.mpf(0)
        raise UnsupportedError("an element that is not known")

    def _number(self, e: Expr, k: int) -> Number:
        e = self.checker._with_bodies(e, self.bodies)
        return Reader().value(e, {**self.env, self.n: mpmath.mpf(k)})

    def of(self, e: Expr, k: int, name: str) -> Number:
        """One side of the recurrence at ``n = k``"""
        put: dict[Expr, Expr] = {}
        env = dict(self.env)
        for i, x in enumerate(x for x in elements(e) if x.fn == name):
            letter = Sym(f"~y{i}", Domain.COMPLEX)
            put[x] = letter
            env[letter] = self.element(k + shift(x, self.n))
        inner = self.checker._with_bodies(substitute(e, put), self.bodies)
        return Reader().value(inner, {**env, self.n: mpmath.mpf(k)})


def _fixes_all(rec: Recurrence, answer: Answer, values: _Values, order: int) -> None:
    """The constants reach every solution: the first ``order`` elements depend on each of them,
    and as many values are given as there are other solutions."""
    if answer.at_rest:
        if answer.constants:
            raise UnsupportedError("constants for a system at rest")
        return
    free = len(answer.constants)
    first = sorted([*(k for k in answer.earlier if k < 0), *range(order)])[:order]
    known = {i.place for i in rec.initial} & set(first)
    if not free and (answer.others_fix or len(known) == order):
        return
    if free + len(known) != order:
        raise UnsupportedError("another number of constants")
    rows = [_change(values, c, first) for c in answer.constants]
    rank = _rank(rows)
    if rank < free:
        raise UnsupportedError("constants that depend on each other")


def fixes_one(
    general: Expr,
    constants: tuple[Sym, ...],
    n: Sym,
    places: tuple[int, ...],
    conditions: tuple[Expr, ...] = (),
) -> bool:
    """Values at these places fix every constant of ``C_1 + C_2 2^n``."""
    if len(places) != len(constants):
        return False
    rng = random.Random(seed_for(general, n))
    checker = Checker("z_transform", n, Sym("~z", Domain.COMPLEX), conditions)
    try:
        with mpmath.workdps(DIGITS):
            letters = sorted({*free_letters(general), *constants} - {n}, key=lambda s: s.name)
            env = checker._draw(letters, Draws(conditions, rng, whole=True))
            values = _Values(Answer(general), checker, {}, env, n)
            rows = [_change(values, c, places) for c in constants]
            return _rank(rows) == len(constants)
    except (UnsupportedError, UndecidedError, ZeroDivisionError, ValueError, OverflowError):
        return False


def _change(values: _Values, c: Sym, places: Sequence[int]) -> list[Number]:
    """How the elements change with ``c``"""
    env = {**values.env, c: values.env[c] + 1}
    other = _Values(values.answer, values.checker, values.bodies, env, values.n)
    return [other.element(k) - values.element(k) for k in places]


def _rank(rows: list[list[Number]]) -> int:
    m, rank = [list(r) for r in rows], 0
    for j in range(len(m[0]) if m else 0):
        best = max(range(rank, len(m)), key=lambda i: abs(m[i][j]), default=None)
        if best is None or abs(m[best][j]) < mpmath.mpf(10) ** -20:
            continue
        m[rank], m[best] = m[best], m[rank]
        for i in range(rank + 1, len(m)):
            q = m[i][j] / m[rank][j]
            m[i] = [a - q * b for a, b in zip(m[i], m[rank], strict=True)]
        rank += 1
    return rank


__all__ = ["Answer", "RecurrenceChecker", "fixes_one", "solves"]
