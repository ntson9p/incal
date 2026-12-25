r"""Linear equations of order 2 with one solution that is easy to see (P5.11):
``(1 - x^2)y'' - 2xy' + 2y = 0`` has the solution ``y_1 = x``. With ``y = uy_1`` the
equation for ``u'`` is of the first order, which gives the second solution. There is no
method that finds a first solution for every such equation, so simple functions are
tried: polynomials, powers, exponentials, and a few with a sine or a cosine. When the factors
are polynomials, two solutions can be found at once
(:mod:`incal.solvers.odes.known_shapes`)."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import replace
from fractions import Fraction
from math import gcd
from typing import Final

import mpmath

from incal.core.steps import Step
from incal.ir.build import frac, num, power
from incal.ir.nodes import (
    And,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import as_poly
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    E,
    Question,
    Solution,
    functions,
    minus,
    neat,
    one_fraction,
    product,
    quotient,
    same,
    size,
    terms_of,
    total,
)
from incal.solvers.odes.higher import split
from incal.solvers.odes.higher_form import Linear, linear_form
from incal.solvers.odes.known_shapes import Shapes, nullvector, shapes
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
    """The solutions from one that is found by trying, or from two of the same kind. The
    engines are asked for an integral last."""
    form = linear_form(q) if q.order == 2 else None
    if form is None or form.a[0] == ZERO:
        return
    base = q.ode.names[0].partition("_")[0]
    simple = form.g == ZERO or same(form.g, ZERO)
    h, p = (q.ode.names[0] if simple else f"{base}_h"), f"{base}_p"
    equation = form.equation_for(h, ZERO)
    seen = _seen(form)
    rules = replace(q, ctx=replace(q.ctx, fallback=None), integrals={}, missing=[])
    first = None if seen is None else _second(rules, form, equation, base, seen)
    if first is not None:
        yield from _whole(form, equation, (h, p), first)
    other = shapes(form.a, q.x)
    if other is not None and len(other.solutions) == 2:
        yield from _whole(form, equation, (h, p), _pair(q, equation, base, other))
    if first is None and (seen is not None or other is not None):
        seen = seen or (other.solutions[0] if other is not None else None)
        assert seen is not None
        last = _second(q, form, equation, base, seen)
        if last is not None:
            yield from _whole(form, equation, (h, p), last)


type Basis = tuple[tuple[Expr, Expr], tuple[Step, ...]]
"""Two independent solutions of the equation with 0 on the right side, and the steps to them"""


def _whole(form: Linear, equation: Eq, names: tuple[str, str], found: Basis) -> Iterator[Solution]:
    """All solutions, also of the equation with ``g(x)`` on the right side."""
    q, (h, p) = form.q, names
    basis, more = found
    simple = h == q.ode.names[0]
    steps = [*form.steps] if simple else [*form.steps, split(form, equation, h, p)]
    constants = q.names.copy().constants(2)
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


def _pair(q: Question, equation: Eq, base: str, found: Shapes) -> Basis:
    """Both solutions of ``x^2y'' + x^2y' - 2y = 0`` at once: ``\\frac{x - 2}{x}`` and
    ``\\frac{(x + 2)e^{-x}}{x}``"""
    one, two = (Apply(f"{base}_{i}", (q.x,), Meta(hints=("dependent",))) for i in (1, 2))
    y_1, y_2 = found.solutions
    a, b = found.forms
    said: dict[str, Expr | str | int] = {"y_1": one, "y_2": two, "form": a, "other": b}
    waves = any(isinstance(n, Apply) and n.fn == "Q" for _, n in a.walk())
    key = "known-pair-waves" if waves else "known-pair-one" if a == b else "known-pair"
    step = q.fact("known-pair", equation, And((Eq(one, y_1), Eq(two, y_2))), said, key=key)
    return (y_1, y_2), (step,)


def _second(q: Question, form: Linear, equation: Eq, base: str, seen: Expr) -> Basis | None:
    """``y_2 = y_1\\int\\frac{e^{-\\int p\\,dx}}{y_1^2}\\,dx``, up to a number in front"""
    x = q.x
    names = q.names.copy()
    one, two = (Apply(f"{base}_{i}", (x,), Meta(hints=("dependent",))) for i in (1, 2))
    u = Apply(names.new("u v w").name, (x,), Meta(hints=("dependent",)))
    slope = neat(quotient(form.a[1], form.a[2]))
    under = q.antiderivative(slope, x)
    if under is None:
        return None
    power_of = under[0]
    if _is_half_power(seen, x):  # y_1 has values for x > 0 only
        power_of = substitute(power_of, {Apply("abs", (x,)): x})
    rate = neat(quotient(exponential(neat(minus(power_of))), Pow(seen, Int(2))))
    whole = q.antiderivative(rate, x)
    if whole is None:
        return None
    other = _multiplied_out(whole[0], seen, x)
    if other is None:
        other = _without_number(_joined_waves(neat(product(whole[0], seen))))
    named = Eq(one, seen)
    first = q.fact("known-solution", equation, named, {"y_1": one})
    du = Derivative(u, x, 1, Meta(hints=("prime",)))
    said: dict[str, Expr | str | int] = {"y_1": one, "u": u, "p": slope, "du": du}
    middle = replace(
        q.fact("reduce", equation, Eq(du, rate), said, under[1]), bindings=(("y1", named),)
    )
    last = q.fact("second-solution", middle.after, Eq(two, other), {**said, "y_2": two}, whole[1])
    return (seen, other), (first, middle, last)


def _multiplied_out(whole: Expr, seen: Expr, x: Sym) -> Expr | None:
    """``1 - x\\cot x`` for ``(\\tan x - x)\\cot x``, and for the equation of Legendre one
    logarithm and a polynomial: the terms for which ``y_1`` drops out stand alone."""
    terms = terms_of(whole)
    if len(terms) < 2:
        return None
    fractions = [t for t in terms if not functions(t) and not _has_root(t, x)]
    others = [t for t in terms if t not in fractions]
    if len(fractions) > 1:
        terms = (*others, neat(one_fraction(total(*fractions), x)))
    alone: list[Expr] = []
    rest: list[Expr] = []
    for t in terms:
        value = neat(product(t, seen))
        is_short = size(value) < size(seen) or as_poly(value, x) is not None
        is_alone = is_short and not isinstance(value, Frac)
        (alone if is_alone else rest).append(value if is_alone else t)
    if not alone or not rest:
        return None
    left = _joined_waves(neat(product(total(*rest), seen)))
    return total(*alone, left) if isinstance(left, Neg) else total(left, *alone)


def _has_root(e: Expr, x: Sym) -> bool:
    return any(isinstance(n, Root) and not n.free_of(x) for _, n in e.walk())


def _is_half_power(e: Expr, x: Sym) -> bool:
    """``\\sqrt x`` or ``x^{\\frac{3}{2}}`` is in it."""
    return any(
        (isinstance(n, Root) and n.radicand == x)
        or (isinstance(n, Pow) and n.base == x and (rational_value(n.exp) or 1).denominator == 2)
        for _, n in e.walk()
    )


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
    for fn in ("tan", "cot"):
        yield Apply(fn, (x,))
    yield from (Frac(ONE, w) for w in waves)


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
        found = nullvector([[_of_power(a, t, j) for j in range(n + 1)] for t, a in rows])
        if found is not None:
            e = _written(found, x)
            if _solves(form, e):
                return e
    return None


def _of_power(a: Sequence[Fraction], t: Fraction, j: int) -> Fraction:
    """The left side for ``y = x^j`` at a place."""
    rows = (t**j, j * t ** (j - 1) if j else 0, j * (j - 1) * t ** (j - 2) if j > 1 else 0)
    return sum((Fraction(c) * r for c, r in zip(a, rows, strict=True)), Fraction(0))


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
