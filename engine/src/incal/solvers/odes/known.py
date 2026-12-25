r"""Linear equations of order 2 with one solution that is easy to see (P5.11):
``(1 - x^2)y'' - 2xy' + 2y = 0`` has the solution ``y_1 = x``. With ``y = uy_1`` the
equation for ``u'`` is of the first order, which gives the second solution. There is no
method that finds a first solution for every such equation, so simple functions are
tried: polynomials, powers, exponentials, and a few with a sine or a cosine."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from fractions import Fraction
from math import gcd
from typing import Final

import mpmath

from incal.core.steps import Step
from incal.ir.build import frac, num, power
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Frac, Int, Meta, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    E,
    Question,
    Solution,
    minus,
    neat,
    product,
    quotient,
    same,
    total,
)
from incal.solvers.odes.higher import split
from incal.solvers.odes.higher_form import Linear, linear_form
from incal.solvers.odes.relation import exponential
from incal.solvers.odes.variation import variation
from incal.solvers.odes.waves import in_front
from incal.verify.evaluate import mp_value
from incal.verify.intervals import derivative

HIGHEST: Final = 6
"""The degree of the polynomials that are tried."""
PLACES: Final = tuple(mpmath.mpf(k) / 16 for k in (7, 21, 37))
CLOSE: Final = mpmath.mpf(10) ** -10


def known_solution(q: Question) -> Iterator[Solution]:
    """The solutions from one that is found by trying."""
    form = linear_form(q) if q.order == 2 else None
    if form is None or form.a[0] == ZERO:
        return
    seen = _seen(form)
    if seen is None:
        return
    base = q.ode.names[0].partition("_")[0]
    simple = form.g == ZERO or same(form.g, ZERO)
    h, p = (q.ode.names[0] if simple else f"{base}_h"), f"{base}_p"
    equation = form.equation_for(h, ZERO)
    steps = [*form.steps] if simple else [*form.steps, split(form, equation, h, p)]
    found = _second(form, equation, base, seen)
    if found is None:
        return
    other, more = found
    constants = q.names.constants(2)
    basis = (seen, other)
    y_h = total(*(in_front(c, y) for c, y in zip(constants, basis, strict=True)))
    functions = [form.named(n).function(n) for n in (h, p)]
    said = {"y_h": functions[0]}
    whole = q.fact("general-part", equation, Eq(functions[0], y_h), said, key="general-part-known")
    steps += [*more, whole]
    if simple:
        yield Solution((Eq(q.said(q.y), y_h),), tuple(steps), constants)
        return
    part = variation(replace(form, steps=()), basis, form.equation_for(p, form.g), p)
    if part is None:
        return
    last = Eq(q.said(q.y), total(y_h, part[0]))
    both = Eq(q.said(q.y), total(*functions))
    done = q.fact("sum", both, last, {"y_h": functions[0], "y_p": functions[1]})
    yield Solution((last,), (*steps, part[1], done), constants)


def _second(
    form: Linear, equation: Eq, base: str, seen: Expr
) -> tuple[Expr, tuple[Step, ...]] | None:
    """``y_2 = y_1\\int\\frac{e^{-\\int p\\,dx}}{y_1^2}\\,dx``, up to a number in front"""
    q, x = form.q, form.q.x
    names = q.names.copy()
    one, two = (Apply(f"{base}_{i}", (x,), Meta(hints=("dependent",))) for i in (1, 2))
    u = Apply(names.new("u v w").name, (x,), Meta(hints=("dependent",)))
    slope = neat(quotient(form.a[1], form.a[2]))
    under = q.antiderivative(slope, x)
    if under is None:
        return None
    rate = neat(quotient(exponential(neat(minus(under[0]))), Pow(seen, Int(2))))
    whole = q.antiderivative(rate, x)
    if whole is None:
        return None
    other = _without_number(_joined_waves(neat(product(whole[0], seen))))
    named = Eq(one, seen)
    first = q.fact("known-solution", equation, named, {"y_1": one})
    du = Derivative(u, x, 1, Meta(hints=("prime",)))
    said: dict[str, Expr | str | int] = {"y_1": one, "u": u, "p": slope, "du": du}
    middle = replace(
        q.fact("reduce", equation, Eq(du, rate), said, under[1]), bindings=(("y1", named),)
    )
    last = q.fact("second-solution", middle.after, Eq(two, other), {**said, "y_2": two}, whole[1])
    return other, (first, middle, last)


def _joined_waves(e: Expr) -> Expr:
    """``\\cos x`` for ``\\cot x\\sin x``, and ``\\sin x`` for ``\\tan x\\cos x``"""
    if isinstance(e, Neg):
        return minus(_joined_waves(e.arg))
    if isinstance(e, Frac):
        return quotient(_joined_waves(e.num), e.den)
    if not isinstance(e, Mul):
        return e
    left = list(e.factors)
    for one, other, both in (("cot", "sin", "cos"), ("tan", "cos", "sin")):
        for f in e.factors:
            if isinstance(f, Apply) and f.fn == one and Apply(other, f.args) in left:
                left.remove(f)
                left[left.index(Apply(other, f.args))] = Apply(both, f.args)
    return product(*left)


def _without_number(e: Expr) -> Expr:
    """``\\frac{1}{x}`` for ``-\\frac{1}{2x}``"""
    if isinstance(e, Neg):
        return _without_number(e.arg)
    if isinstance(e, Mul):
        return product(*(f for f in e.factors if rational_value(f) is None))
    if isinstance(e, Frac):
        return quotient(_without_number(e.num), _without_number(e.den))
    return ONE if rational_value(e) is not None else e


# -- the solution that is seen ---------------------------------------------------------------------
def _seen(form: Linear) -> Expr | None:
    """A simple function that solves the equation with 0 on the right side."""
    x = form.q.x
    found = _polynomial(form)
    if found is not None:
        return found
    for e in _simple(x):
        if _solves(form, e):
            return e
    return None


def _simple(x: Sym) -> Iterator[Expr]:
    square = power(x, num(2))
    for k in (1, -1, 2, -2, 3, -3):
        yield Pow(E, product(num(k), x))
    for k in (1, -1):
        yield Pow(E, neat(frac(product(num(k), x), num(2))))
    yield Frac(ONE, x)
    yield Frac(ONE, square)
    yield Root(x, num(2))
    yield Frac(ONE, Root(x, num(2)))
    for e in (frac(square, num(2)), square):
        yield Pow(E, e)
        yield Pow(E, minus(e))
    waves = [Apply(fn, (x,)) for fn in ("sin", "cos")]
    yield from waves
    for below in (x, Root(x, num(2))):
        yield from (Frac(w, below) for w in waves)
    for k in (1, -1):
        yield Frac(Pow(E, product(num(k), x)), x)
    for fn in ("sin", "cos"):
        yield Apply(fn, (square,))
    yield Apply("ln", (x,))
    yield Apply("tan", (x,))


def _solves(form: Linear, e: Expr) -> bool:
    """Tried with numbers first, which is fast."""
    x = form.q.x
    try:
        rows = [e, derivative(e, x)]
        rows.append(derivative(rows[1], x))
    except (ValueError, ArithmeticError):
        return False
    value = total(*(product(a, r) for a, r in zip(form.a, rows, strict=True)))
    others = sorted(free_letters(value) - {x}, key=lambda s: s.name)
    env = {s: mpmath.mpf(17 + 12 * i) / 11 for i, s in enumerate(others)}
    for at in PLACES:
        v = mp_value(value, {**env, x: at})
        if v is None or abs(v) > CLOSE:
            return False
    return same(value, ZERO)


def _polynomial(form: Linear) -> Expr | None:
    """``3x^2 - 1`` for ``(1 - x^2)y'' - 2xy' + 6y = 0``: the numbers in it solve linear
    equations, one for every ``x``."""
    x = form.q.x
    if any(free_letters(e) - {x} for e in form.a):
        return None
    rows: list[tuple[Fraction, list[Fraction]]] = []
    for k in range(2, 30):
        t = Fraction(k, 3) if k % 3 else Fraction(-k, 3)
        values = [rational_value(neat(substitute(e, {x: num(t)}))) for e in form.a]
        known = [v for v in values if v is not None]
        if len(known) == 3:
            rows.append((t, known))
        if len(rows) == HIGHEST + 3:
            break
    if len(rows) < HIGHEST + 3:
        return None
    for n in range(1, HIGHEST + 1):
        found = _nullvector([[_of_power(a, t, j) for j in range(n + 1)] for t, a in rows])
        if found is not None:
            e = _written(found, x)
            if _solves(form, e):
                return e
    return None


def _of_power(a: Sequence[Fraction], t: Fraction, j: int) -> Fraction:
    """The left side for ``y = x^j`` at a place."""
    rows = (t**j, j * t ** (j - 1) if j else 0, j * (j - 1) * t ** (j - 2) if j > 1 else 0)
    return sum((Fraction(c) * r for c, r in zip(a, rows, strict=True)), Fraction(0))


def _nullvector(rows: list[list[Fraction]]) -> list[Fraction] | None:
    """The numbers ``c`` with ``\\sum c_j r_j = 0`` for every row, the last of them 1."""
    n = len(rows[0]) - 1
    rows = [row[:] for row in rows]
    for j in range(n):
        best = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if best is None:
            return None
        rows[j], rows[best] = rows[best], rows[j]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v - row[j] * w for v, w in zip(row, rows[j], strict=True)]
    if any(row[n] for row in rows[n:]):
        return None
    return [*(-rows[j][n] for j in range(n)), Fraction(1)]


def _written(c: Sequence[Fraction], x: Sym) -> Expr:
    """With whole numbers: ``3x^2 - 1``"""
    whole = 1
    for v in c:
        whole = whole * v.denominator // gcd(whole, v.denominator)
    terms = [
        product(num(v * whole), ONE if not j else x if j == 1 else Pow(x, Int(j)))
        for j, v in reversed(list(enumerate(c)))
        if v
    ]
    return total(*terms)


__all__ = ["known_solution"]
