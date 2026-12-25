r"""Checking Euler's method, the improved Euler method and the Runge–Kutta method (ADR-0020 §2,
P5.13).

The whole method is done again here, from the equation as the reader wrote it, with one general
scheme for the three methods (the numbers :data:`SCHEMES`, called a Butcher tableau): the slopes
``k_j = f(x + c_j h, y + h \sum a_{jl} k_l)`` and then ``y + h \sum b_j k_j``. A value is rounded
to :data:`PLACES` places when it is not a decimal with so many places, and the method goes on
with the rounded value.

Every number in the steps, in the table and in the answer must be the one found here, and every
line ``y_1 = 1 + 0.1 \cdot (0 + 1)`` must have the value that the step says. ``=`` stands only
for a value that is exact.

:func:`value_of_solution` follows the solution itself, in two ways, to say how large the error
of the method is."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.nodes import Add, Apply, Approx, Dec, Eq, Expr, Int, Mul, Neg, Rat, Sym, Table, Tuple
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.check import SymbolicCheck, equivalent
from incal.verify.evaluate import Mpc
from incal.verify.intervals import UnsupportedError, rounded
from incal.verify.iteration import places_of, value_step
from incal.verify.ode_numbers import QUICK, SHARP, follow, highest_of, motion_of, start_of
from incal.verify.ode_steps import verify_ode_steps
from incal.verify.odes import Ode, jet, real_value, worst

PLACES: Final = 8
DIGITS: Final = 50
CLEAN: Final = 30
"""The digits after the point that are surely right."""
SAME: Final = mpmath.mpf(10) ** -35
"""Two values that differ by less are the same number."""
CLOSE: Final = mpmath.mpf(10) ** -13
"""How well the two ways to follow the solution agree."""

_F = Fraction
Scheme = tuple[tuple[tuple[Fraction, ...], ...], tuple[Fraction, ...]]
SCHEMES: Final[dict[str, Scheme]] = {
    "euler": (((),), (_F(1),)),
    "improved_euler": (((), (_F(1),)), (_F(1, 2), _F(1, 2))),
    "runge_kutta": (
        ((), (_F(1, 2),), (_F(0), _F(1, 2)), (_F(0), _F(0), _F(1))),
        (_F(1, 6), _F(1, 3), _F(1, 3), _F(1, 6)),
    ),
}

Number = Fraction | Mpc


@dataclass(frozen=True)
class Way:
    """From ``start`` in ``count`` steps of the length ``step`` to ``end``"""

    start: Expr
    value: Expr
    step: Expr
    count: int
    end: Expr


@dataclass(frozen=True)
class Shown:
    """A value as it is shown, and the value before it was rounded"""

    q: Fraction
    raw: Number


@dataclass(frozen=True)
class Slope:
    x: Expr
    y: Shown
    k: Shown


# -- the method, done again --------------------------------------------------------------------
class Own:
    """The values of the method."""

    def __init__(self, ode: Ode, task: str, way: Way) -> None:
        ((name,), (given,)) = ode.names, ode.given
        if equivalent(given.at, way.start).status is VStatus.FAILED:
            raise AssertionError("another starting place")
        if equivalent(given.value, way.value).status is VStatus.FAILED:
            raise AssertionError("another starting value")
        self.x, self.y = ode.x, jet(name, 0)
        (self.f,) = highest_of(ode)
        self.way = way
        self.h = _number(way.step)
        inner, last = SCHEMES[task]
        self.whole = len(inner) == 1
        self.values = [_shown(_number(way.value))]
        self.slopes: list[tuple[Slope, ...]] = []
        for i in range(way.count):
            found: list[Slope] = []
            for row in inner:
                y = self._moved(i, row, found) if row else self.values[i]
                x = self.place(i + sum(row, _F(0)))
                found.append(Slope(x, y, _shown(self._slope(x, y.q))))
            self.slopes.append(tuple(found))
            self.values.append(self._moved(i, last, found))

    def place(self, i: Fraction | int) -> Expr:
        i = _F(i)
        way = Mul(
            (Rat(i.numerator, i.denominator) if i.denominator > 1 else _int(i), self.way.step)
        )
        e = Add((self.way.start, way))
        q = rational_value(e)
        return e if q is None else _node(q)

    def _moved(self, i: int, row: Sequence[Fraction], found: Sequence[Slope]) -> Shown:
        """``y + h \\sum a_l k_l``. The slope of Euler's method is no line of its own, so it is
        not rounded."""
        way: Number = _F(0)
        for a, s in zip(row, found, strict=True):
            way = _plus(way, _times(s.k.raw if self.whole else s.k.q, a))
        return _shown(_plus(self.values[i].q, _times(self.h, way)))

    def _slope(self, x: Expr, y: Fraction) -> Number:
        return _number(substitute(self.f, {self.x: x, self.y: _node(y)}))


def _int(q: Fraction) -> Expr:
    return Int(int(q)) if q >= 0 else Neg(Int(int(-q)))


def _node(q: Fraction) -> Expr:
    if q.denominator == 1:
        return _int(q)
    return Rat(q.numerator, q.denominator) if q > 0 else Neg(Rat(-q.numerator, q.denominator))


def _number(e: Expr) -> Number:
    q = rational_value(e)
    if q is not None:
        return q
    v = real_value(e, {})
    if v is None:
        raise UnsupportedError("no value")
    return v


def _times(a: Number, b: Number) -> Number:
    return a * b if isinstance(a, Fraction) and isinstance(b, Fraction) else _mp(a) * _mp(b)


def _plus(a: Number, b: Number) -> Number:
    return a + b if isinstance(a, Fraction) and isinstance(b, Fraction) else _mp(a) + _mp(b)


def _mp(q: Number) -> Mpc:
    return mpmath.mpf(q.numerator) / q.denominator if isinstance(q, Fraction) else q


def _shown(v: Number) -> Shown:
    if isinstance(v, Fraction):
        return Shown(rounded(v, PLACES), v)
    # halves are rounded away from 0, also when they come from a root: \sqrt{6.25} = 2.5
    n = int(mpmath.nint(v * mpmath.mpf(10) ** CLEAN))
    return Shown(rounded(_F(n, 10**CLEAN), PLACES), v)


# -- the steps ---------------------------------------------------------------------------------
_FIRST: Final = ("num.ode_function", "num.ode_count")
_LAST: Final = ("num.ode_table", "num.ode_value")


class _Checks:
    """Each step against the values found here."""

    def __init__(self, own: Own, ode: Ode, d: Derivation, symbolic: SymbolicCheck | None) -> None:
        self.own, self.ode, self.d, self.symbolic = own, ode, d, symbolic
        self.last = d.start
        self.done = 0
        self.in_equation = set[Fraction]().union(*(_decimals(s.after) for s in d.steps[:2]))

    def steps(self) -> tuple[Step, ...]:
        rules = [s.rule_id for s in self.d.steps]
        free = rules[:1] if rules[:1] == ["ode.solve-slope"] else []
        start = [r for r in rules if r == "num.ode_start"]
        many = [r for r in rules if r == "num.ode_step"]
        if (
            rules != [*free, *_FIRST, *start, *many, *_LAST]
            or not 0 < len(many) <= self.own.way.count
        ):
            raise AssertionError("steps in another order")
        return tuple(self._step(s) for s in self.d.steps)

    def _step(self, s: Step) -> Step:
        name = s.rule_id.partition(".")[2].replace("-", "_")
        if name == "ode_step":
            children = self._slopes(s)
            found = self._one_step(s)
            return replace(s, children=children, verification=found)
        found = {
            "solve_slope": self._solve_slope,
            "ode_function": self._function,
            "ode_count": self._count,
            "ode_start": self._start,
            "ode_table": self._table,
            "ode_value": self._value,
        }[name](s)
        return replace(s, verification=found)

    def _solve_slope(self, s: Step) -> Verification:
        (done,) = verify_ode_steps(
            Derivation(s.before, s.after, (s,), 0.0), self.ode, (), self.symbolic
        ).steps
        assert s.before == self.last
        self.last = s.after
        assert done.verification is not None
        return done.verification

    def _function(self, s: Step) -> Verification:
        """``f(x, y)`` is what the equation gives for ``y'``."""
        assert s.before == self.last
        self.last = s.after
        assert isinstance(s.after, Eq) and isinstance(s.after.lhs, Apply)
        y = Sym(self.ode.names[0])
        assert s.after.lhs.args == (self.own.x, y)
        return equivalent(substitute(s.after.rhs, {y: self.own.y}), self.own.f)

    def _count(self, s: Step) -> Verification:
        """The number of the steps, their length or the last place, worked out"""
        assert isinstance(s.before, Eq) and isinstance(s.after, Eq)
        assert s.before.lhs == s.after.lhs and isinstance(s.after.lhs, Sym)
        way, said = self.own.way, dict(s.bindings)
        n = Int(way.count)
        for key, value in (("start", way.start), ("end", way.end), ("h", way.step), ("n", n)):
            one = said[key]
            assert isinstance(one, Eq)
            assert _is(one.rhs, value)
        names = [e.lhs for k in ("n", "h") if isinstance(e := said[k], Eq)]
        asked = dict(zip(names, (n, way.step), strict=True))
        wanted = asked.get(s.after.lhs, way.end)
        assert _is(s.after.rhs, wanted)
        assert _is(way.end, self.own.place(way.count))
        return equivalent(s.before.rhs, s.after.rhs)

    def _start(self, s: Step) -> Verification:
        assert isinstance(s.before, Eq)
        assert _is(s.before.rhs, self.own.way.value)
        return self._line(s, self._name("y", 0), self.own.values[0], _decimals(self.own.way.value))

    def _slopes(self, s: Step) -> tuple[Step, ...]:
        """``k_1``, ``k_2``, …, unless the slope is part of the line itself"""
        found = self.own.slopes[self.done]
        if not s.children:
            assert len(found) == 1
            return ()
        assert len(found) == len(s.children)
        out = []
        for j, (child, own) in enumerate(zip(s.children, found, strict=True)):
            assert child.rule_id == "num.ode_slope" and isinstance(child.before, Eq)
            name = child.before.lhs
            assert isinstance(name, Sym) and name.name.endswith(f"_{j + 1}")
            point = dict(child.bindings)["point"]
            assert isinstance(point, Tuple)
            x, y = point.items
            assert _is(x, own.x)
            assert _shown_as(y) == own.y.q
            known = {abs(own.y.q), *_decimals(x), *self.in_equation}
            out.append(replace(child, verification=self._line(child, name, own.k, known)))
        return tuple(out)

    def _one_step(self, s: Step) -> Verification:
        self.done += 1
        self.last = s.after
        i, said = self.done, dict(s.bindings)
        after, at = said["next"], said["point"]
        assert isinstance(after, Eq) and isinstance(at, Eq) and isinstance(at.rhs, Tuple)
        assert after.lhs == self._name("x", i) and _is(after.rhs, self.own.place(i))
        x, y = at.rhs.items
        assert _is(x, self.own.place(i - 1))
        assert _shown_as(y) == self.own.values[i - 1].q
        slopes = {abs(k.k.q) for k in self.own.slopes[i - 1]}
        h = rational_value(self.own.way.step)
        known = {abs(self.own.values[i - 1].q), *slopes, *_decimals(x), *self.in_equation}
        if h is not None:
            known.add(abs(h))
        return self._line(s, self._name("y", i), self.own.values[i], known)

    def _table(self, s: Step) -> Verification:
        table = s.after
        assert s.before == self.last
        assert isinstance(table, Table) and len(table.header) == 3
        index = [rational_value(row[0]) for row in table.rows]
        assert all(i is not None and i.denominator == 1 for i in index)
        assert index == sorted({*index}, key=lambda i: i or 0)
        assert index[0] == 0 and index[-1] == self.own.way.count
        for i, (_, x, y) in zip(index, table.rows, strict=True):
            assert i is not None
            assert _is(x, self.own.place(i))
            assert _shown_as(y) == self.own.values[int(i)].q
        return Verification(VStatus.PASSED, "every value of the table computed again")

    def _value(self, s: Step) -> Verification:
        """The answer is the last value, at the place asked for."""
        said, own, end = s.after, self.own, dict(s.bindings)["end"]
        assert isinstance(end, Eq) and end.lhs == self._name("x", own.way.count)
        assert _is(end.rhs, own.way.end)
        assert isinstance(s.before, (Eq, Approx))
        assert s.before.lhs == self._name("y", own.way.count)
        assert isinstance(said, Approx) and isinstance(said.lhs, Apply)
        (at,) = said.lhs.args
        assert said.lhs.fn == self.ode.names[0] and _is(at, own.way.end)
        assert _shown_as(said.rhs) == _shown_as(s.before.rhs) == own.values[-1].q
        return Verification(VStatus.PASSED, "the last value of the method")

    # -- lines ---------------------------------------------------------------------------------
    def _name(self, letter: str, i: int) -> Sym:
        return Sym(f"{self.own.x.name if letter == 'x' else self.ode.names[0]}_{i}")

    def _line(self, s: Step, name: Sym, own: Shown, known: set[Fraction]) -> Verification:
        """``y_1 = 1 + 0.1 \\cdot 2`` becomes ``y_1 = 1.2``: the value is the one found here, the
        line has this value, and its decimals are ``known``: a wrong last digit of a slope
        could give the same value."""
        before, after = s.before, s.after
        assert isinstance(before, Eq) and isinstance(after, (Eq, Approx))
        assert before.lhs == name == after.lhs
        said = _shown_as(after.rhs)
        assert said == own.q
        assert _decimals(before.rhs) <= known
        if isinstance(after, Eq):
            exact = isinstance(own.raw, Fraction)
            assert own.raw == said if exact else _gap(own.raw, said) < SAME
        found = value_step(before, after)
        if found is not None:
            return found
        v = _number(before.rhs)
        assert _gap(v, said) <= mpmath.mpf(10) ** -PLACES / 2 + SAME
        return Verification(VStatus.NUMERIC, f"the value with {DIGITS} digits")


def _gap(v: Number, said: Fraction) -> Mpc:
    return abs(_mp(v) - _mp(said))


def _decimals(e: Expr) -> set[Fraction]:
    return {Fraction(n.text) for _, n in e.walk() if isinstance(n, Dec)}


def _shown_as(e: Expr) -> Fraction:
    """A number with at most 8 decimal places"""
    found = places_of(e)
    assert found is not None and found[1] <= PLACES
    return found[0]


def _is(a: Expr, b: Expr) -> bool:
    x, y = rational_value(a), rational_value(b)
    if x is not None and y is not None:
        return x == y
    gap = real_value(Add((a, Neg(b))), {})
    return gap is not None and abs(gap) < SAME


def verify_table(
    d: Derivation, ode: Ode, task: str, way: Way, symbolic: SymbolicCheck | None = None
) -> tuple[Derivation, Verification]:
    """Every step of the method, and the answer"""
    with mpmath.workdps(DIGITS):
        try:
            own = Own(ode, task, way)
            steps = _Checks(own, ode, d, symbolic).steps()
            assert d.start == ode.equations[0] and d.result == steps[-1].after
        except (AssertionError, KeyError, ValueError, UnsupportedError) as err:
            return d, Verification(VStatus.FAILED, f"not the values of the method: {err}")
    checks = [v for s in steps for one in s.walk() if (v := one.verification) is not None]
    found = worst(checks)
    how = "every value computed again from the equation"
    return replace(d, steps=steps), Verification(found.status, how)


def value_of_solution(ode: Ode, end: Expr) -> Mpc:
    """The value of the solution itself, found in two ways; ``EndsError`` when it does not go
    so far."""
    with mpmath.workdps(DIGITS):
        motion, start, at = motion_of(ode), start_of(ode), real_value(end, {})
        if at is None:
            raise UnsupportedError("no place")
        ((a, *_), (b, *_)) = (
            next(iter(follow(motion, start, [at], way))) for way in (QUICK, SHARP)
        )
        if abs(a - b) > CLOSE * max(1, abs(a)):
            raise UnsupportedError("two ways with two values")
        return a


__all__ = ["PLACES", "Way", "value_of_solution", "verify_table"]
