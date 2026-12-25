r"""Checks of formulas with rounded numbers (ADR-0020 §4, P5.13): ``y \approx
C_1e^{-0.6823x} + e^{0.3412x}(C_2\cos 1.1615x + C_3\sin 1.1615x)`` for ``y''' + y' + y = 0``,
whose characteristic equation ``r^3 + r + 1 = 0`` has no simple roots.

A decimal with ``k`` places stands for *one* accurate number, at most ``\frac{1}{2}
10^{-k}`` from it. This number is found again here, with :data:`DIGITS` digits:

* a decimal in an exponent or in an angle is the real or the imaginary part of a root of the
  characteristic equation, which is read from the equation itself;
* a decimal in front of a function is what the starting values say.

The formula with the accurate numbers must then solve the equation at random places, up to
:data:`CLOSE`; its constants must be all solutions of a linear equation, or it must have the
starting values, which fix one solution."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import Apply, Approx, Dec, Eq, Expr, Pow, Sym
from incal.ir.subst import free_letters, substitute
from incal.verify.check import conditions_hold
from incal.verify.evaluate import Mpc, mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.ode_series import operator_of
from incal.verify.odes import Ode, draws, in_letters, jet, real_value, sides

DIGITS: Final = 60
CLOSE: Final = mpmath.mpf(10) ** -30
SAME: Final = mpmath.mpf(10) ** -40
PLACES: Final = 6
TRIES: Final = 60
ZERO: Final = num(0)
WRONG: Final = Verification(VStatus.FAILED, "a decimal that is not a rounded value")


# -- the characteristic equation -------------------------------------------------------------------
def polynomial_of(ode: Ode) -> Poly:
    """``r^3 + r + 1`` for ``y''' + y' + y = f(x)``; for a Cauchy-Euler equation the one for the
    powers ``x^r``, or ``(x - a)^r``."""
    ((lhs, rhs),) = sides(ode)
    name, x = ode.names[0], ode.x
    rows = [derivative(add(lhs, mul(num(-1), rhs)), jet(name, k)) for k in range(ode.order + 1)]
    terms = [mul(c, ode.derivative(name, k)) for k, c in enumerate(rows)]
    left = replace(ode, equations=(Eq(add(*terms), ZERO),), given=())
    op = operator_of(left, ZERO)
    degree = poly.degree(op.lead)
    if degree > 0:  # c(x - a)^m in front of the highest derivative
        a = -op.lead[-2] / (degree * op.lead[-1])
        op = operator_of(left, num(a)) if a else op
    shifts = op.shifts
    if len(shifts) == 1:
        return shifts[0][1]
    out: list[Fraction] = [Fraction(0)] * (ode.order + 1)
    for shift, q in shifts:
        falling: Poly = (Fraction(1),)
        for j in range(-shift):
            falling = poly.mul(falling, (Fraction(-j), Fraction(1)))
        if shift > 0 or q != poly.scale(falling, q[-1]):
            raise UnsupportedError(f"an equation in {x.name} of another kind")
        out[-shift] = q[-1]
    return tuple(out)


def roots_of(p: Poly) -> list[Mpc]:
    """The different roots"""
    plain = poly.squarefree(poly.trim(p))
    if poly.degree(plain) < 1:
        return []
    with mpmath.workdps(2 * DIGITS):
        c = [mpmath.mpf(v.numerator) / v.denominator for v in reversed(plain)]
        try:
            return list(mpmath.polyroots(c, maxsteps=500, extraprec=8 * DIGITS))
        except mpmath.NoConvergence as gone:
            raise UnsupportedError("roots that were not found") from gone


def is_rounded(shown: Dec, v: Mpc) -> bool:
    """``0.6823`` for ``0.68232780…``"""
    digits = shown.text.partition(".")[2]
    said = Fraction(shown.text)
    half = mpmath.mpf(10) ** -len(digits) / 2
    return bool(abs(mpmath.mpf(said.numerator) / said.denominator - v) <= half)


def sizes_of(p: Poly) -> list[Mpc]:
    """The real and the imaginary parts of the roots without their signs, each once"""
    out: list[Mpc] = []
    for r in roots_of(p):
        for v in (abs(mpmath.re(r)), abs(mpmath.im(r))):
            if v > SAME and all(abs(v - w) > SAME for w in out):
                out.append(v)
    return out


# -- the numbers of a formula ----------------------------------------------------------------------
def _decimals(e: Expr) -> Iterator[tuple[tuple[int, ...], Dec, bool]]:
    """Every decimal, and whether it is in an exponent or in an angle"""
    for path, n in e.walk():
        if isinstance(n, Dec):
            above = [(e.at(path[:i]), path[i]) for i in range(len(path))]
            inside = any(isinstance(a, Apply) or (isinstance(a, Pow) and i) for a, i in above)
            yield path, n, inside


def number_of(v: Mpc) -> Expr:
    """A number with all its digits"""
    scale = 10**DIGITS
    return num(Fraction(int(mpmath.nint(v * scale)), scale))


def accurate(ode: Ode, formula: Expr) -> tuple[Expr, dict[Sym, Dec]] | None:
    """The formula with the accurate roots in it, and with letters for the decimals in front of
    the functions; ``None`` when a decimal is not a rounded root."""
    found = list(_decimals(formula))
    sizes = sizes_of(polynomial_of(ode)) if any(inside for *_, inside in found) else []
    front: dict[Sym, Dec] = {}
    for path, shown, inside in found:
        if inside:
            own = [v for v in sizes if is_rounded(shown, v)]
            if len(own) != 1:
                return None
            formula = formula.replace_at(path, number_of(own[0]))
        else:
            letter = Sym(f"K#{len(front)}")
            front[letter] = shown
            formula = formula.replace_at(path, letter)
    return formula, front


def are_roots(p: Poly, said: Sequence[Expr]) -> bool:
    """``-0.6823`` and ``0.3412 \\pm 1.1615i`` are the different roots of ``p``, each once."""
    with mpmath.workdps(DIGITS):
        left, sizes = roots_of(p), sizes_of(p)
        for e in said:
            for path, shown, _ in list(_decimals(e)):
                own = [v for v in sizes if is_rounded(shown, v)]
                if len(own) != 1:
                    return False
                e = e.replace_at(path, number_of(own[0]))  # noqa: PLW2901 - the same root
            v = mp_value(e, {})
            near = [] if v is None else [r for r in left if abs(r - v) < CLOSE]
            if len(near) != 1:
                return False
            left.remove(near[0])
    return not left


# -- the check -------------------------------------------------------------------------------------
def solves_about(
    ode: Ode, said: Expr, conditions: Sequence[Expr] = (), within: Ode | None = None
) -> Verification:
    """``y \\approx …`` is all solutions, or the one with the given values. An equation on the
    way is looked at only where the question ``within`` has values."""
    if len(ode.names) != 1 or ode.letters:
        raise UnsupportedError("an equation of another kind")
    if not isinstance(said, Approx) or said.lhs != ode.functions[0]:
        raise UnsupportedError("a statement of another form")
    with mpmath.workdps(DIGITS):
        found = accurate(ode, said.rhs)
        if found is None:
            return WRONG
        formula, front = found
        constants = sorted(free_letters(formula) - {ode.x, *front}, key=lambda s: s.name)
        if ode.given:
            if constants:
                return Verification(VStatus.FAILED, "a constant that the values fix")
            fitted = _fitted(ode, formula, front)
            if fitted is None:
                return WRONG
            formula = fitted
        elif front:
            raise UnsupportedError("a decimal in front of a function")
        return _solves(ode, formula, constants, conditions, within or ode)


def _rates(e: Expr, x: Sym, order: int) -> list[Expr]:
    out = [e]
    for _ in range(order):
        out.append(derivative(out[-1], x))
    return out


def _value(e: Expr, env: dict[Sym, Mpc]) -> Mpc:
    v = real_value(e, env)
    if v is None:
        raise UnsupportedError("a place without a value")
    return v


def _fitted(ode: Ode, formula: Expr, front: dict[Sym, Dec]) -> Expr | None:
    """The formula with the accurate numbers in front, from the starting values."""
    v = front_numbers(ode, formula, tuple(front))
    if v is None or any(not is_rounded(d, w) for d, w in zip(front.values(), v, strict=True)):
        return None
    return substitute(formula, {k: number_of(w) for k, w in zip(front, v, strict=True)})


def front_numbers(ode: Ode, formula: Expr, front: Sequence[Sym]) -> list[Mpc] | None:
    """The numbers for the letters ``front`` with which the formula has the starting values.
    All of them are given at one place, so that they fix one solution."""
    n, at = ode.order, ode.given[0].at
    orders = sorted(g.order for g in ode.given)
    if orders != list(range(n)) or any(g.at != at for g in ode.given):
        raise UnsupportedError("values that are not starting values")
    ((lhs, rhs),) = sides(ode)
    place = _value(at, {})
    top = derivative(add(lhs, mul(num(-1), rhs)), jet(ode.names[0], n))
    if abs(_value(top, {ode.x: place})) < CLOSE:
        raise UnsupportedError("a singular place")
    rows = _rates(formula, ode.x, n - 1)
    nothing: dict[Sym, Mpc] = dict.fromkeys(front, mpmath.mpf(0))
    a = mpmath.matrix(n, max(len(front), 1))
    b = mpmath.matrix(n, 1)
    for i, g in enumerate(ode.given):
        row = rows[g.order]
        b[i] = _value(g.value, {}) - _value(row, {ode.x: place, **nothing})
        for j, k in enumerate(front):
            slope = derivative(row, k)
            if free_letters(slope) & set(front):
                raise UnsupportedError("a formula that is not linear in its numbers")
            a[i, j] = _value(slope, {ode.x: place})
    v = mpmath.matrix(0, 1)
    if front:
        try:
            v = mpmath.lu_solve(a, b)
        except (ZeroDivisionError, ValueError) as gone:
            raise UnsupportedError("numbers that the values do not fix") from gone
        b = b - a * v
    size = 1 + max(abs(_value(g.value, {})) for g in ode.given)
    return list(v) if max(abs(x) for x in b) < CLOSE * size else None


def _solves(
    ode: Ode, formula: Expr, constants: Sequence[Sym], conditions: Sequence[Expr], within: Ode
) -> Verification:
    ((lhs, rhs),) = sides(ode)
    n, x, name = ode.order, ode.x, ode.names[0]
    lhs, rhs = in_letters(lhs, ode), in_letters(rhs, ode)
    rows = _rates(formula, x, n)
    slopes = [[derivative(row, c) for c in constants] for row in rows[:n]]
    if constants and (len(constants) != n or any(free_letters(s) - {x} for r in slopes for s in r)):
        return Verification(VStatus.FAILED, "not every solution")
    ((_, asked),) = sides(within)
    seen = 0
    for _, point in zip(range(TRIES), draws(lhs, rhs, 1, formula, x, *conditions), strict=False):
        if not conditions_hold(tuple(conditions), point):
            continue
        env = {s: mpmath.mpf(v.numerator) / v.denominator for s, v in point.items()}
        own = {jet(name, k): real_value(e, env) for k, e in enumerate(rows)}
        env = {s: v for s, v in env.items() if s == x}
        if real_value(asked, env) is None and free_letters(asked) <= {x}:
            continue  # the equation has no value there
        if any(v is None for v in own.values()):
            return Verification(VStatus.FAILED, "a place without a value")
        env |= own
        size = 1 + max(abs(v) for v in own.values() if v is not None)
        if abs(_value(lhs, env) - _value(rhs, env)) > CLOSE * size:
            return Verification(VStatus.FAILED, "the equation does not hold")
        if constants and not _independent(slopes, env):
            return Verification(VStatus.FAILED, "not every solution")
        seen += 1
        if seen == PLACES:
            return Verification(VStatus.NUMERIC, f"the accurate numbers at {seen} places")
    return Verification(VStatus.UNKNOWN, "too few places")


def _independent(slopes: Sequence[Sequence[Expr]], env: dict[Sym, Mpc]) -> bool:
    """The factors of the constants are independent solutions."""
    m = mpmath.matrix([[_value(s, env) for s in row] for row in slopes])
    for j in range(m.cols):  # a column with small numbers is not a small one
        largest = max(abs(m[i, j]) for i in range(m.rows))
        if not largest:
            return False
        for i in range(m.rows):
            m[i, j] /= largest
    return bool(abs(mpmath.det(m)) > mpmath.mpf(10) ** -20)


__all__ = [
    "DIGITS",
    "are_roots",
    "front_numbers",
    "is_rounded",
    "number_of",
    "polynomial_of",
    "roots_of",
    "sizes_of",
    "solves_about",
]
