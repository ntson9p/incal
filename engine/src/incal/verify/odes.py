r"""Differential equations and the check that an answer solves them (ADR-0020
§5).

**The equation in letters.** ``y, y', y'', …`` become the letters ``y#0, y#1, y#2,
…`` (:func:`in_letters`); a derivative of an expression, ``\frac{d}{dx}(xy')``, is
worked out with the chain rule. The answer is put into this expression:

* ``y = f(x, C)``: ``f, f', f'', …`` by the verifier's own derivative;
* a relation ``G(x, y) = C``: ``y' = -G_x/G_y``, and the derivatives of it.

The sides of the equation must then agree at random points at which the answer has
real values, exactly where all values are rational. Constants and other letters are
drawn like ``x``. An answer that holds only on one side of a curve (``y =
\frac{(x + C)^2}{4}`` solves ``y' = \sqrt y`` for ``x > -C``) needs that condition.

**Values**: ``y(0) = 1`` is checked by putting the point into the answer.

Whether the answer has *every* solution: :mod:`incal.verify.ode_solutions`.
"""

from __future__ import annotations

import random
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, frac, mul, neg, sub
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Rat,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.both_sides import BothSides, insides
from incal.verify.check import SymbolicCheck, conditions_hold, equivalent, seed_for
from incal.verify.evaluate import Mpc, exact_value, mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.open_integrals import as_letters, have_values, open_integrals
from incal.verify.real_values import undefined_part

DIGITS: Final = 40
MORE: Final = 4
"""Where large numbers cancel, values are compared with this many times the digits."""
ROUNDING: Final = 20
"""The last digits of the largest number that count as rounding."""
CLOSE: Final = mpmath.mpf(10) ** -20
SAMPLES: Final = 8
DRAWS: Final = 240
HALVES: Final = 24
"""Steps towards the place where a condition stops to hold."""
ENOUGH: Final = 4
"""Points with real values that an agreement needs."""
SHORT: Final = 2
"""The length of an interval in which places are chosen on purpose."""
SCALES: Final = (1, 1, 3, 12, 60)

Point = Mapping[Sym, Fraction]


@dataclass(frozen=True)
class Given:
    """``y'(0) = 1``: a derivative (``order`` 0: the function) of ``name`` at a
    point."""

    name: str
    order: int
    at: Expr
    value: Expr


@dataclass(frozen=True)
class Ode:
    """One or more differential equations for functions of ``x``."""

    names: tuple[str, ...]
    x: Sym
    equations: tuple[Eq, ...]
    orders: tuple[int, ...]
    """The order of the highest derivative of each function."""
    given: tuple[Given, ...] = ()
    conditions: tuple[Expr, ...] = ()
    """Conditions in the input: ``x > 0``, ``y > 0``, ``k > 0``."""
    notation: tuple[str, ...] = ()
    """Print hint of the derivatives: ``("prime",)`` for ``y'``, ``("dot",)``
    for ``\\dot{y}``, else ``\\frac{dy}{dx}``."""
    called: bool = False
    """The functions are written ``f(x)``, not ``y``."""

    @property
    def order(self) -> int:
        return max(self.orders)

    @property
    def functions(self) -> tuple[Apply, ...]:
        return tuple(self.function(name) for name in self.names)

    def function(self, name: str) -> Apply:
        """``y``, standing for ``y(x)``."""
        hints = () if self.called else ("dependent",)
        return Apply(name, (self.x,), Meta(hints=hints))

    def derivative(self, name: str, order: int = 1) -> Expr:
        """``y'``; the function itself for order 0."""
        f = self.function(name)
        return Derivative(f, self.x, order, Meta(hints=self.notation)) if order else f

    def about(self, name: str, equation: Eq) -> Ode:
        """The question about another function that is ``equation``: ``u`` after a
        substitution, also with another variable, ``v\\frac{dv}{dy} = 2y``."""
        found = [
            n
            for _, n in equation.walk()
            if isinstance(n, Derivative) and isinstance(n.expr, Apply) and n.expr.fn == name
        ]
        x = found[0].var if found else self.x
        assert isinstance(x, Sym)
        order = max((n.order for n in found), default=1)
        kept = tuple(c for c in self.conditions if not any(c.contains(f) for f in self.functions))
        notation = self.notation
        if x != self.x:
            kept, notation = tuple(c for c in kept if c.free_of(self.x)), ()
        return Ode((name,), x, (equation,), (order,), (), kept, notation)

    @property
    def letters(self) -> tuple[Sym, ...]:
        """The numbers in the input that are not known: ``k``, ``y_0``."""
        parts: list[Expr] = [*self.equations, *self.conditions]
        parts += [e for g in self.given for e in (g.at, g.value)]
        found = {s for p in parts for s in free_letters(p)} - {self.x}
        return tuple(sorted(found, key=lambda s: s.name))


# -- the equation in letters -----------------------------------------------------------------------
def jet(name: str, order: int) -> Sym:
    """The letter for ``y^{(order)}`` (a name that a user cannot write)."""
    return Sym(f"{name}#{order}")


def _jet_parts(s: Sym) -> tuple[str, int] | None:
    name, mark, order = s.name.partition("#")
    return (name, int(order)) if mark and order.isdigit() else None


def in_letters(e: Expr, ode: Ode) -> Expr:
    """``e`` with ``y, y', …`` as independent letters."""
    found: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Derivative):
            if n.var != ode.x:
                raise UnsupportedError("a derivative in another variable")
            inner = n.expr
            if isinstance(inner, Apply) and inner in ode.functions:
                found[n] = jet(inner.fn, n.order)
                continue
            inner = in_letters(inner, ode)
            for _ in range(n.order):
                inner = total_derivative(inner, ode.x)
            found[n] = inner
        elif isinstance(n, Apply) and n in ode.functions:
            found[n] = jet(n.fn, 0)
    return substitute(e, found)


def total_derivative(e: Expr, x: Sym) -> Expr:
    """``\\frac{d}{dx}`` of an expression in ``x`` and the letters."""
    parts = [derivative(e, x)]
    for s in sorted(e.free_symbols(), key=lambda s: s.name):
        place = _jet_parts(s)
        if place is not None:
            parts.append(mul(derivative(e, s), jet(place[0], place[1] + 1)))
    return add(*[p for p in parts if p != Int(0)] or [Int(0)])


def sides(ode: Ode) -> tuple[tuple[Expr, Expr], ...]:
    """The sides of each equation in letters."""
    return tuple((in_letters(eq.lhs, ode), in_letters(eq.rhs, ode)) for eq in ode.equations)


# -- the answer ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Branch:
    """One part of an answer about ``y``: ``y = formula``, or the relation ``lhs
    = rhs`` in ``x`` and the letter ``y#0``."""

    name: str
    x: Sym
    statement: Eq
    formula: Expr | None
    lhs: Expr
    rhs: Expr
    constants: tuple[Sym, ...]

    def derivatives(self, order: int) -> tuple[Expr, ...]:
        """``y, y', …`` in ``x`` and the constants, and in ``y`` for a relation."""
        if self.formula is not None:
            out = [self.formula]
            for _ in range(order):
                out.append(derivative(out[-1], self.x))
            return tuple(out)
        y = jet(self.name, 0)
        gap = sub(self.lhs, self.rhs)
        slope = neg(frac(derivative(gap, self.x), derivative(gap, y)))
        out = [y, slope]
        for _ in range(order - 1):
            e = out[-1]
            out.append(add(derivative(e, self.x), mul(derivative(e, y), slope)))
        return tuple(out[: order + 1])


def _parts(answer: Expr) -> tuple[Expr, ...]:
    if isinstance(answer, Or):
        return tuple(p for item in answer.items for p in _parts(item))
    return (answer,)


def branches(ode: Ode, answer: Expr) -> tuple[Branch, ...]:
    """The parts of an answer: ``y = \\pm f \\text{ or } y = 0`` has three."""
    if len(ode.names) != 1 or isinstance(answer, And):
        raise UnsupportedError("an answer for several functions")
    name, y = ode.names[0], ode.functions[0]
    known = {ode.x, *ode.letters}
    out = []
    for item in _parts(answer):
        if not isinstance(item, Eq):
            raise UnsupportedError("a part of an answer that is no equation")
        lhs, rhs = in_letters(item.lhs, ode), in_letters(item.rhs, ode)
        own = jet(name, 0)
        formula = rhs if item.lhs == y and rhs.free_of(own) else None
        letters = {s for e in (lhs, rhs) for s in free_letters(e)} - known - {own}
        constants = tuple(sorted(letters, key=lambda s: s.name))
        out.append(Branch(name, ode.x, item, formula, lhs, rhs, constants))
    return tuple(out)


# -- it solves the equation ------------------------------------------------------------------------
def solves(
    ode: Ode,
    branch: Branch,
    conditions: Sequence[Expr] = (),
    symbolic: SymbolicCheck | None = None,
) -> Verification:
    """The branch solves the equation at every point where it has real values
    and the ``conditions`` hold."""
    for side in (branch.lhs, branch.rhs):
        nothing = without_real_value(side)
        if nothing is not None:
            return nothing
    found = _holds_everywhere(ode, branch, conditions, symbolic)
    if found.status is not VStatus.FAILED or not _is_curve(branch):
        return found
    return _any_real([solves(ode, b, conditions, symbolic) for b in _curves(branch)])


def _holds_everywhere(
    ode: Ode, branch: Branch, conditions: Sequence[Expr], symbolic: SymbolicCheck | None
) -> Verification:
    values = branch.derivatives(ode.order)
    ways = _constant_at_point(branch, values) if branch.formula is None else ({},)
    found = [_solves_with(ode, branch, values, own, conditions, symbolic) for own in ways]
    if open_integrals((branch.lhs, branch.rhs), ode.x):
        found.append(have_values((branch.lhs, branch.rhs), ode.x, (*ode.conditions, *conditions)))
        return worst(found)
    return _any_real(found)


def without_real_value(e: Expr, *, functions: bool = False) -> Verification | None:
    """The verdict on ``2\\sqrt{y} = x + 2\\sqrt{-1}``: numbers without a real value can cancel
    in every check, and say nothing to a reader. With ``functions`` also ``\\sqrt{-c^2}``."""
    if undefined_part(e, functions=functions, in_complex=False) is None:
        return None
    return Verification(VStatus.FAILED, "a part without a real value")


def _any_real(found: Sequence[Verification]) -> Verification:
    """The verdict on all values that a letter can have, as far as they are real: a
    relation with a square in it holds for one of the two."""
    real = [v for v in found if v.status is not VStatus.UNKNOWN]
    return worst(real or found)


def _is_curve(branch: Branch) -> bool:
    """A relation that holds on some curves only, because it has no constant that can be
    any number: ``\\frac{y}{x} = -1``."""
    return branch.formula is None and all(s.domain is not Domain.REAL for s in branch.constants)


def _curves(branch: Branch) -> tuple[Branch, ...]:
    """The formulas for ``y`` of such a relation."""
    from incal.verify.ode_search import isolate  # noqa: PLC0415 - imports this module

    y = jet(branch.name, 0)
    if branch.rhs.free_of(y):
        found = isolate(branch.lhs, y, branch.rhs)
    else:
        found = isolate(sub(branch.lhs, branch.rhs), y, Int(0))
    return tuple(replace(branch, formula=f, lhs=y, rhs=f) for f in found)


def _solves_with(  # noqa: PLR0917 - the parts of the check
    ode: Ode,
    branch: Branch,
    values: tuple[Expr, ...],
    own: Mapping[Expr, Expr],
    conditions: Sequence[Expr],
    symbolic: SymbolicCheck | None,
) -> Verification:
    values = tuple(substitute(v, own) for v in values)
    put: dict[Expr, Expr] = {jet(branch.name, k): v for k, v in enumerate(values)}
    letters = {ode.x, *ode.letters, *(s for v in values for s in free_letters(v))}
    written = [
        substitute(substitute(in_letters(c, ode), own), put) for c in (*ode.conditions, *conditions)
    ]  # those with a constant that this branch does not have are about another one
    known = tuple(c for c in written if free_letters(c) <= letters)
    # a root or a logarithm has only some values, so the relation has to hold as well
    gap = None if not own else substitute(sub(branch.lhs, branch.rhs), own)
    found = []
    for lhs, rhs in sides(ode):
        a, b = substitute(lhs, put), substitute(rhs, put)
        if branch.formula is not None:
            # y = 0 is no solution of y' = y\sqrt{y - 1}, although 0\cdot i = 0
            nothing = without_real_value(a, functions=True) or without_real_value(b, functions=True)
            if nothing is not None:
                return nothing
        zero = gap or Int(0)
        a, b, zero, *rest = as_letters((a, b, zero, *known, *values), ode.x)
        at = tuple(rest[: len(known)])
        own_gap = None if gap is None else zero
        found.append(agreement(a, b, ode.x, rest[len(known) :], at, symbolic, own_gap))
    return worst(found)


def agreement(  # noqa: PLR0917 - the parts of the check
    a: Expr,
    b: Expr,
    x: Sym,
    values: Sequence[Expr],
    conditions: tuple[Expr, ...] = (),
    symbolic: SymbolicCheck | None = None,
    gap: Expr | None = None,
) -> Verification:
    """``a = b`` wherever the ``values`` are real, the conditions hold and ``gap`` is 0."""
    exact = None if gap is not None and not _is_rational(gap) else _exact(a, b, conditions)
    if exact is None:
        exact = _numeric(a, b, values, conditions, gap)
    if exact.status is not VStatus.FAILED:
        exact = _fails_near_a_limit(a, b, x, values, conditions, gap) or exact
    if exact.status is VStatus.NUMERIC and symbolic is not None and symbolic(a, b):
        return Verification(VStatus.PASSED, f"{exact.method}; symbolic check")
    return exact


def worst(found: Sequence[Verification]) -> Verification:
    order = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
    return min(found, key=lambda v: order.index(v.status))


def _constant_at_point(branch: Branch, values: tuple[Expr, ...]) -> tuple[Mapping[Expr, Expr], ...]:
    """A constant of a relation at a point ``(x, y)``: the values that it can have
    there; no value is needed when the derivatives have no constant."""
    from incal.verify.ode_search import isolate  # noqa: PLC0415 - imports this module

    left = [c for c in branch.constants if any(not v.free_of(c) for v in values)]
    if not left:
        return ({},)
    gap = sub(branch.lhs, branch.rhs)
    # with two constants, the point and one of them give the other one
    for c in (*(c for c in branch.constants if c not in left), *left):
        try:
            apart = branch.lhs.free_of(c)
            found = isolate(branch.rhs, c, branch.lhs) if apart else isolate(gap, c, Int(0))
        except UnsupportedError as unknown:
            reason = unknown
            continue
        return tuple({c: v} for v in found)
    raise reason


def affine_root(e: Expr, c: Sym) -> Expr | None:
    """The ``c`` with ``e = 0`` when ``e`` is ``a + bc``."""
    at = [substitute(e, {c: Int(k)}) for k in (0, 1, 3, -2)]
    slope = sub(at[1], at[0])
    for k, there in ((3, at[2]), (-2, at[3])):  # |c| is a line for c > 0 only
        line = equivalent(there, add(at[0], mul(Int(k), slope)))
        if line.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return None
    if equivalent(slope, Int(0)).status is not VStatus.FAILED:
        return None
    return neg(frac(at[0], slope))


def _exact(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> Verification | None:
    """Exact agreement at random points, for rational functions."""
    if not (_is_rational(a) and _is_rational(b)):
        return None
    agreed = 0
    for point in draws(a, b, seed_for(a, b), *conditions):
        if conditions and not conditions_hold(conditions, point):
            continue
        va, vb = exact_value(a, point), exact_value(b, point)
        if va is None or vb is None:
            continue
        if va != vb:
            return Verification(VStatus.FAILED, f"the equation does not hold {_where(point)}")
        agreed += 1
        if agreed == SAMPLES:
            return Verification(VStatus.PASSED, f"exact values at {agreed} points")
    return None


def _is_rational(e: Expr) -> bool:
    nodes = [n for _, n in e.walk()]
    return all(isinstance(n, (Add, Mul, Neg, Frac, Pow, Int, Rat, Sym)) for n in nodes) and all(
        (q := rational_value(n.exp)) is not None and q.denominator == 1
        for n in nodes
        if isinstance(n, Pow)
    )


def _numeric(
    a: Expr,
    b: Expr,
    values: Sequence[Expr],
    conditions: tuple[Expr, ...],
    gap: Expr | None = None,
) -> Verification:
    """Agreement at random points at which ``y, y', …`` are real, and ``gap`` is 0."""
    agreed = 0
    about = (a, b, *values, *conditions, *([gap] if gap else []))
    letters = sorted({s for e in about for s in free_letters(e)}, key=lambda s: s.name)
    both = BothSides(insides(about, letters), letters)
    with mpmath.workdps(DIGITS):
        for point in draws(a, b, seed_for(a, b), *about[2:]):
            if agreed >= SAMPLES and both.is_enough():
                break
            if conditions and not conditions_hold(conditions, point):
                continue
            env = {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items()}
            if agreed >= SAMPLES and not both.is_new(env):
                continue
            if gap is not None and not _agree(gap, Int(0), values, point):
                continue
            same = _agree(a, b, values, point)
            if same is None:
                continue
            if not same:
                return Verification(VStatus.FAILED, f"the equation does not hold {_where(point)}")
            agreed += 1
            both.add(env)
    if agreed < ENOUGH:
        return Verification(VStatus.UNKNOWN, f"the answer has real values at {agreed} points only")
    return Verification(VStatus.NUMERIC, f"{DIGITS}-digit values at {agreed} points")


def _fails_near_a_limit(  # noqa: PLR0917 - the parts of the check
    a: Expr,
    b: Expr,
    x: Sym,
    values: Sequence[Expr],
    conditions: tuple[Expr, ...],
    gap: Expr | None = None,
) -> Verification | None:
    """A place next to the limit of a condition such as ``x > -C`` where the equation does
    not hold: random places miss a limit that is a little wrong."""
    own = [c for c in conditions if not c.free_of(x)]
    if not own:
        return None
    with mpmath.workdps(DIGITS):
        for c in own:
            tried = 0
            for point in draws(a, b, seed_for(a, b), *values, *conditions, *([gap] if gap else [])):
                for near in _next_to_limit(c, conditions, x, point):
                    if gap is not None and not _agree(gap, Int(0), values, near):
                        continue
                    same = _agree(a, b, values, near)
                    if same is False:
                        return Verification(
                            VStatus.FAILED, f"the equation does not hold {_where(near)}"
                        )
                    tried += same is not None
                if tried >= SAMPLES:
                    break
    return None


def _next_to_limit(
    c: Expr, conditions: tuple[Expr, ...], x: Sym, point: Point
) -> Iterator[dict[Sym, Fraction]]:
    """Places at which the conditions hold, close to one where ``c`` stops to hold."""
    if not conditions_hold((c,), point):
        return
    for far in (Fraction(1), Fraction(8), Fraction(64)):
        for side in (far, -far):
            inside, outside = point[x], point[x] + side
            if conditions_hold((c,), {**point, x: outside}):
                continue
            for _ in range(HALVES):
                middle = (inside + outside) / 2
                if conditions_hold((c,), {**point, x: middle}):
                    inside = middle
                else:
                    outside = middle
            for step in (Fraction(1, 30), Fraction(1, 1000), Fraction(1, 10**5)):
                near = {**point, x: inside - step * (1 if side > 0 else -1)}
                if conditions_hold(conditions, near):
                    yield near
            return


def _agree(a: Expr, b: Expr, values: Sequence[Expr], point: Point) -> bool | None:
    """``a = b`` at the point; None where ``y, y', …`` are not all real, or where the
    numbers are so large that rounding hides the gap."""
    first = _gap(a, b, values, point)
    if first is None or first[0]:
        return None if first is None else True
    with mpmath.workdps(MORE * DIGITS):
        second = _gap(a, b, values, point)
        if second is None or second[0]:
            return None if second is None else True
        return None if second[1] <= mpmath.mpf(10) ** (ROUNDING - MORE * DIGITS) else False


def _gap(a: Expr, b: Expr, values: Sequence[Expr], point: Point) -> tuple[bool, Mpc] | None:
    """Whether ``a`` and ``b`` are close, and their gap as a part of the largest number
    that occurs."""
    env = {s: mpmath.mpf(q.numerator) / q.denominator for s, q in point.items()}
    if any(real_value(v, env) is None for v in values):
        return None
    va, vb = mp_value(a, env), mp_value(b, env)
    if va is None or vb is None:
        return None
    if close(va, vb):
        return True, mpmath.mpf(0)
    return False, abs(va - vb) / _largest(a, b, env)


def _largest(a: Expr, b: Expr, env: Mapping[Sym, Mpc]) -> Mpc:
    """The largest number that occurs in the two expressions."""
    parts = dict.fromkeys(n for e in (a, b) for _, n in e.walk())
    values = (mp_value(n, env) for n in parts)
    return max(abs(v) for v in values if v is not None and mpmath.isfinite(v))


def draws(a: Expr, b: Expr, seed: int, *others: Expr) -> Iterator[dict[Sym, Fraction]]:
    """Random values for the letters; with ``k > 0`` among the others, positive ones for
    ``k``."""
    found = {s for e in (a, b, *others) for s in free_letters(e)}
    letters = sorted(found, key=lambda s: s.name)
    rng = random.Random(seed)
    signs = signs_said(others)
    for i in range(DRAWS):
        point = {s: draw(rng, s, SCALES[i % len(SCALES)]) for s in letters}
        yield {s: abs(q) * signs[s] if s in signs else q for s, q in point.items()}


def short_interval(conditions: Iterable[Expr], x: Sym) -> tuple[Fraction, Fraction] | None:
    """``(0, 1)`` for ``0 < x < 1``, where few random numbers are; None for a long interval."""
    lows, highs = [], []
    for c in conditions:
        for item in c.items if isinstance(c, And) else (c,):
            if not isinstance(item, (Lt, Le, Gt, Ge)):
                continue
            a, b = (item.lhs, item.rhs) if isinstance(item, (Lt, Le)) else (item.rhs, item.lhs)
            low, high = rational_value(a), rational_value(b)
            if b == x and low is not None:
                lows.append(low)
            if a == x and high is not None:
                highs.append(high)
    if not lows or not highs or not 0 < min(highs) - max(lows) < SHORT:
        return None
    return max(lows), min(highs)


def signs_said(conditions: Iterable[Expr]) -> dict[Sym, int]:
    """The letters that are said to be positive or negative: ``k > 0``"""
    return {
        c.lhs: 1 if isinstance(c, Gt) else -1
        for c in conditions
        if isinstance(c, (Gt, Lt)) and isinstance(c.lhs, Sym) and c.rhs == Int(0)
    }


def draw(rng: random.Random, s: Sym, scale: int = 1) -> Fraction:
    if s.domain in (Domain.INTEGER, Domain.NATURAL):
        return Fraction(rng.randint(-6, 6))
    q = Fraction(rng.randint(1, 40), rng.randint(7, 13)) * scale
    if s.domain is Domain.NEGATIVE:
        return -q
    return q if s.domain is Domain.POSITIVE or rng.random() < 0.6 else -q


def real_value(e: Expr, env: Mapping[Sym, Mpc]) -> Mpc | None:
    """The value of ``e`` if it is a real number."""
    v = mp_value(e, env)
    if v is None or not mpmath.isfinite(v):
        return None
    if abs(mpmath.im(v)) > CLOSE * max(1, abs(v)):
        return None
    return mpmath.re(v)


def not_zero(ode: Ode) -> Sym | None:
    """The letter for ``y`` when the equation has no value for ``y = 0``, as ``y'' =
    \\frac{(y')^2}{y}``"""
    y = jet(ode.names[0], 0)
    values = [undefined_part(substitute(e, {y: Int(0)})) for pair in sides(ode) for e in pair]
    return y if any(v is not None for v in values) else None


def close(a: Mpc, b: Mpc, size: Mpc = 1) -> bool:
    return bool(abs(a - b) <= CLOSE * max(1, abs(a), abs(b), size))


def _where(point: Point) -> str:
    return "at " + ", ".join(f"{s.name}={v}" for s, v in point.items())


# -- the given values ------------------------------------------------------------------------------
def fits(ode: Ode, branch: Branch, symbolic: SymbolicCheck | None = None) -> Verification:
    """The branch has the given values."""
    found = [Verification(VStatus.PASSED, "no values are given")]
    for g in ode.given:
        if branch.formula is not None:
            value = substitute(branch.derivatives(g.order)[g.order], {ode.x: g.at})
        elif g.order == 0:
            put: dict[Expr, Expr] = {ode.x: g.at, jet(branch.name, 0): g.value}
            a, b = substitute(branch.lhs, put), substitute(branch.rhs, put)
            nothing = without_real_value(a) or without_real_value(b)
            found.append(nothing or equivalent(a, b, symbolic, ode.conditions))
            continue
        else:
            first = next((h for h in ode.given if h.order == 0 and h.at == g.at), None)
            if first is None:
                raise UnsupportedError("a slope of a relation without its point")
            put = {ode.x: g.at, jet(branch.name, 0): first.value}
            value = substitute(branch.derivatives(g.order)[g.order], put)
        found.append(equivalent(value, g.value, symbolic, ode.conditions))
    return worst(found)


__all__ = [
    "Branch",
    "Given",
    "Ode",
    "affine_root",
    "agreement",
    "branches",
    "close",
    "draw",
    "draws",
    "fits",
    "in_letters",
    "jet",
    "not_zero",
    "real_value",
    "sides",
    "solves",
    "total_derivative",
    "without_real_value",
    "worst",
]
