r"""Second-order recurrences whose coefficients change with ``n`` (P5.8).

* ``a_{n+2} = \frac{a_n}{(n+1)(n+2)}``: with ``b_n = n!\,a_n`` the coefficients are
  numbers, ``b_{n+2} = b_n``.
* ``a_{n+2} = (n+1)a_{n+1} + (n+1)a_n`` (the number of derangements): with ``b_n =
  a_{n+1} - (n+1)a_n`` it becomes two recurrences of the first order, ``b_{n+1} = -b_n``
  and ``a_{n+1} = (n+1)a_n + b_n``.

Both substitutions come from the coefficients in ``a_{n+2} = A(n)a_{n+1} + B(n)a_n +
g(n)``. ``b_n = \frac{a_n}{h(n)}`` with ``h(n+1) = \rho(n)h(n)`` has the coefficients
``\frac{A(n)}{\rho(n+1)}`` and ``\frac{B(n)}{\rho(n)\rho(n+1)}``. ``b_n = a_{n+1} -
r(n)a_n`` has ``b_{n+1} = s(n)b_n + g(n)`` when ``r(n+1) + s(n) = A(n)`` and ``-r(n)s(n) =
B(n)``.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product
from typing import Final

from incal.algebra import poly
from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.recurrences.common import (
    Linear,
    Names,
    Solution,
    Solve,
    cancelled,
    fact,
    flat,
    formula,
    inner_problem,
    moved,
    problem_of,
    substituted,
    times,
    worked,
)
from incal.verify.polynomial import read_polynomial
from incal.verify.recurrences import Initial, Recurrence, element_value, one_fraction

MAX_FACTORS: Final = 4
Factors = dict[int, int]
"""``{1: 2, 3: -1}`` for ``\\frac{(n+1)^2}{n+3}``"""


@dataclass(frozen=True)
class _Second:
    """``a_{n+2} = A(n)a_{n+1} + B(n)a_n + g(n)`` with two values given."""

    rec: Recurrence
    name: str
    one: Expr
    two: Expr
    rest: Expr
    names: Names
    ctx: Context
    solve: Solve

    @property
    def start(self) -> int:
        return self.rec.initial[0].place

    def element(self, name: str, up: int = 0) -> Expr:
        return self.rec.element(name, shifted(self.rec.n, up))


def solve_second(
    rec: Recurrence, lin: Linear, names: Names, ctx: Context, solve: Solve
) -> Solution | None:
    """Steps to the closed form, or ``None``."""
    places = [i.place for i in rec.initial]
    if lin.order != 2 or len(places) != 2 or places[1] != places[0] + 1:
        return None
    n, low = rec.n, lin.low
    top = lin.coefficients[lin.high]

    def over(e: Expr) -> Expr:
        value = moved(worked(Frac(e, top)), n, -low)
        return Int(0) if rational_value(value) == 0 else value

    f = _Second(
        rec,
        lin.name,
        over(neg(lin.coefficient(low + 1))),
        over(neg(lin.coefficients[low])),
        over(lin.right),
        names,
        ctx,
        solve,
    )
    parts = (times(f.one, f.element(f.name, 1)), times(f.two, f.element(f.name)), f.rest)
    shown = Eq(f.element(f.name, 2), flat(*parts))
    (eq,) = rec.equations
    steps = []
    if shown != eq:
        steps.append(fact("rec.standard", "rec-solved", eq, shown))
        f = replace(f, rec=replace(rec, equations=(shown,)))
    for method in (_by_scaling, _by_differences):
        found = method(f)
        if found is not None:
            return found.after(steps)
    return None


# -- coefficients as factors ----------------------------------------------------------------------
def _factors(e: Expr, f: _Second) -> tuple[Fraction, Factors] | None:
    """``c \\prod (n+a)^k`` with whole numbers ``a`` and ``k``."""
    value = Fraction(1)
    found: Factors = {}
    for side, sign in zip(one_fraction(e), (1, -1), strict=True):
        p = read_polynomial(side, f.rec.n)
        if p is None or not p:
            return None
        value *= p[-1] ** sign
        p = poly.monic(p)
        for root in poly.rational_roots(p) or ():
            if root.denominator != 1:
                return None
            while poly.degree(p) > 0 and not poly.value(p, root):
                p = poly.divide(p, (-root, Fraction(1)))[0]
                found[-int(root)] = found.get(-int(root), 0) + sign
        if poly.degree(p) > 0:
            return None
    return value, {a: k for a, k in sorted(found.items()) if k}


def _written(c: Fraction, found: Factors, f: _Second) -> Expr:
    """``c \\prod (n+a)^k``"""
    parts: tuple[list[Expr], list[Expr]] = ([], [])
    for a, k in found.items():
        parts[k < 0].extend([shifted(f.rec.n, a)] * abs(k))
    top, below = (mul(*p) if p else Int(1) for p in parts)
    e = mul(num(c), top) if c != 1 else top
    return worked(Frac(e, below) if parts[1] else e)


# -- coefficients that are numbers after a substitution -------------------------------------------
def _by_scaling(f: _Second) -> Solution | None:
    """``b_n = n!\\,a_n``"""
    rho = _scale(f)
    if not rho or any(a + f.start < 1 for a in rho):
        return None
    n = f.rec.n
    h: list[Expr] = []
    under: list[Expr] = []
    for a, k in rho.items():
        (h if k > 0 else under).extend([Apply("factorial", (shifted(n, a - 1),))] * abs(k))
    scale = cancelled(Frac(mul(*h) if h else Int(1), mul(*under))) if under else mul(*h)
    old = f.element(f.name)
    whole = isinstance(scale, Frac) and scale.num == Int(1)
    meaning = times(scale.children()[1], old) if whole else Frac(old, scale)
    one, two, rest = (
        cancelled(e)
        for e in (
            Frac(f.one, _written(Fraction(1), {a + 1: k for a, k in rho.items()}, f)),
            Frac(
                f.two,
                mul(
                    *(_written(Fraction(1), {a + i: k for a, k in rho.items()}, f) for i in (0, 1))
                ),
            ),
            Int(0) if f.rest == Int(0) else Frac(f.rest, moved(scale, n, 2)),
        )
    )
    if not one.free_of(n) or not two.free_of(n):
        return None
    name = f.names.new("b c d u v")
    rhs = flat(times(one, f.element(name, 1)), times(two, f.element(name)), rest)
    return _through(f, name, meaning, Eq(f.element(name, 2), rhs), scale)


def _scale(f: _Second) -> Factors | None:
    """``\\rho(n)`` as factors."""
    if f.one != Int(0):
        found = _factors(f.one, f)
        return None if found is None else {a - 1: k for a, k in found[1].items()}
    whole = _factors(f.two, f)
    if whole is None:
        return None
    left, out = dict(whole[1]), {}
    while left:
        a = min(left)
        k = left.pop(a)
        if left.get(a + 1, 0) * k <= 0:
            return None
        left[a + 1] -= k
        left = {b: m for b, m in left.items() if m}
        out[a] = k
    return out


def _through(f: _Second, name: str, meaning: Expr, eq: Eq, scale: Expr) -> Solution | None:
    first = [Initial(name, i.place, _at(f, meaning, i.place)) for i in f.rec.initial]
    inner = inner_problem(f.rec, [eq], first)
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    back = _times_scale(solved.formulas[name], scale)
    return substituted(f.rec, "changing-factors", (name, meaning), inner, solved, back)


def _times_scale(e: Expr, scale: Expr) -> Expr:
    if isinstance(scale, Frac) and scale.num == Int(1):
        if isinstance(e, Frac):
            return Frac(e.num, times(e.den, scale.den))
        return e if e == Int(0) else Frac(e, scale.den)
    return times(e, scale)


def _at(f: _Second, meaning: Expr, place: int) -> Expr:
    """``b_n = \\dots`` at a number, with the first values put in."""
    here = element_value(f.rec, meaning, place)
    given = {i.place: i.value for i in f.rec.initial}
    values: dict[Expr, Expr] = {
        e: given[int(rational_value(e.args[0]) or 0)] for e in elements(here)
    }
    return cancelled(substitute(here, values))


# -- two recurrences of the first order ------------------------------------------------------------
def _by_differences(f: _Second) -> Solution | None:
    """``b_n = a_{n+1} - r(n)a_n``"""
    for r in _candidates(f):
        s = worked(sub(f.one, moved(r, f.rec.n, 1)))
        if worked(add(f.two, mul(r, s))) != Int(0):
            continue
        found = _in_two_steps(f, r, s)
        if found is not None:
            return found
    return None


def _candidates(f: _Second) -> Iterator[Expr]:
    """``r(n)`` divides ``B(n)``: products of some of its factors with a number."""
    whole = _factors(f.two, f)
    if whole is None or sum(abs(k) for k in whole[1].values()) > MAX_FACTORS:
        return
    numbers = _numbers(whole[0])
    ranges = [range(min(k, 0), max(k, 0) + 1) for k in whole[1].values()]
    choices = [dict(zip(whole[1], ks, strict=True)) for ks in product(*ranges)]
    for chosen in sorted(choices, key=lambda c: sum(abs(k) for k in c.values())):
        for c in numbers:
            yield _written(c, {a: k for a, k in chosen.items() if k}, f)


def _numbers(c: Fraction) -> list[Fraction]:
    """The rational numbers that may stand in front."""
    top = [d for d in range(1, abs(c.numerator) + 1) if c.numerator % d == 0]
    below = [d for d in range(1, c.denominator + 1) if c.denominator % d == 0]
    sizes = sorted({Fraction(a, b) for a in top for b in below}, key=lambda q: (abs(q - 1), q))
    return [q * sign for q in sizes[:MAX_NUMBERS] for sign in (1, -1)]


MAX_NUMBERS: Final = 12


def _in_two_steps(f: _Second, r: Expr, s: Expr) -> Solution | None:
    name = f.names.new("b c d u v")
    meaning = flat(f.element(f.name, 1), neg(times(r, f.element(f.name))))
    eq = Eq(f.element(name, 1), flat(times(s, f.element(name)), f.rest))
    first = f.rec.initial[0]
    start = Initial(name, first.place, _at(f, meaning, first.place))
    inner = inner_problem(f.rec, [eq], [start])
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    value = solved.formulas[name]
    lower = Eq(f.element(f.name, 1), flat(times(r, f.element(f.name)), value))
    last = replace(f.rec, equations=(lower,), initial=(first,))
    done = f.solve(last, f.names, f.ctx)
    if done is None:
        return None
    new = formula(f.rec, name, meaning)
    problem = problem_of(inner)
    params = {"new": new}
    bindings = ((name, meaning),)
    said = formula(f.rec, name, value)
    one = fact("rec.substitution", "rec-difference", problem_of(f.rec), problem, params)
    two = fact("rec.inner", "rec-inner", problem, said, children=solved.steps)
    three = fact("rec.lower", "rec-lower", said, problem_of(last), params)
    answer = formula(f.rec, f.name, done.formulas[f.name])
    four = fact("rec.inner", "rec-inner-lower", problem_of(last), answer, children=done.steps)
    steps = (replace(one, bindings=bindings), two, replace(three, bindings=bindings), four)
    conditions = (*solved.conditions, *done.conditions)
    return Solution({f.name: done.formulas[f.name]}, steps, (), conditions)


__all__ = ["solve_second"]
