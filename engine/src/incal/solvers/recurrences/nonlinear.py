r"""Recurrences that a substitution makes linear (P5.7).

* ``a_{n+1} = \frac{a_n}{1 + a_n}``: ``b_n = \frac{1}{a_n}``.
* ``a_{n+1} = \frac{\alpha a_n + \beta}{\gamma a_n + \delta}``: with the fixed points ``u``
  and ``v``, ``b_n = \frac{a_n - u}{a_n - v}`` is geometric; with one fixed point,
  ``b_n = \frac{1}{a_n - u}`` is arithmetic.
* ``a_{n+1}^2 = a_n^2 + 1``: ``b_n = a_n^2``.
* ``a_{n+1} = a_n^2`` and ``\sqrt{a_n}``: ``a_n = a_0^{2^n}``; with a factor,
  ``b_n = \kappa a_n`` takes it away, and ``a_{n+1} = \alpha a_n^2 + \beta a_n + \gamma``
  becomes ``b_{n+1} = b_n^2`` or ``b_n^2 - 2`` where the numbers allow it.
* ``a_{n+2} = a_{n+1} a_n`` with first values that are powers of one number:
  ``b_n = \log_2 a_n``.

A first element that is not given is called ``C``.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from math import gcd
from typing import Final

from incal.algebra.factorials import shifted
from incal.algebra.simplify import tidy
from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Ge,
    Int,
    Mul,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.recurrences.common import (
    Names,
    RecurrenceError,
    Solution,
    Solve,
    fact,
    flat,
    formula,
    inner_problem,
    lettered,
    positive_first,
    problem_of,
    read_linear,
    shortest,
    substituted,
    times,
    value_of,
    worked,
)
from incal.solvers.recurrences.exact import (
    Basis,
    Radical,
    angle,
    constant_of,
    expression,
    quadratic,
)
from incal.solvers.recurrences.linear import Part, collected, write
from incal.solvers.sums.forms import size
from incal.verify.check import equivalent
from incal.verify.constants import ONE, Num, UndecidedError, UnsupportedError, inverse, of
from incal.verify.constants import power as power_of
from incal.verify.evaluate import exact_value
from incal.verify.exponential_polynomials import Complex
from incal.verify.recurrences import Initial, Recurrence, one_fraction, satisfied, value_at
from incal.verify.recurrences import product as _product

ZERO_EXPR: Final = Int(0)
CLOSE: Final = 1e-9
_NONE: Final = Sym("n#")
MAX_POWER: Final = 200
_SURE: Final = (VStatus.PASSED, VStatus.NUMERIC)


@dataclass(frozen=True)
class _Next:
    """``a_{n+1} = R(a_n)``: ``rhs`` is ``R`` with the letter ``x``."""

    rec: Recurrence
    name: str
    x: Sym
    rhs: Expr
    low: int
    names: Names
    ctx: Context
    solve: Solve

    @property
    def n(self) -> Sym:
        return self.rec.n

    @property
    def start(self) -> int:
        return self.rec.initial[0].place

    @property
    def value(self) -> Expr:
        return self.rec.initial[0].value

    def element(self, name: str, up: int = 0) -> Expr:
        return self.rec.element(name, shifted(self.n, self.low + up))

    def inner(self, name: str, rhs: Expr, value: Expr) -> Recurrence:
        """``b_{n+1} = …`` with the first value of ``b``."""
        eq = Eq(self.element(name, 1), rhs)
        return inner_problem(self.rec, [eq], [Initial(name, self.start, value)])


def solve_nonlinear(rec: Recurrence, names: Names, ctx: Context, solve: Solve) -> Solution | None:
    """Steps to the closed form by a substitution, or ``None``."""
    (eq,) = rec.equations
    parts, letters = lettered(rec, eq)
    places = sorted(j for _, j in letters)
    if len(places) < 2:
        return None
    if len(rec.initial) == 1 and len(places) == 2:
        value = rec.initial[0].value
        if satisfied(rec, eq, {rec.names[0]: value}).status is VStatus.PASSED:
            said = formula(rec, rec.names[0], value)
            stays = fact("rec.result", "rec-same-value", problem_of(rec), said, {"value": value})
            return Solution({rec.names[0]: value}, (stays,))
    if places[-1] - places[0] > 1:
        if len(rec.initial) < places[-1] - places[0]:
            return None
        return _by_logarithms(rec, names, ctx, solve)
    steps: list[Step] = []
    whole = rec
    constants: tuple[Sym, ...] = ()
    if not rec.initial:
        constants = names.constants(1)
        whole = replace(rec, initial=(Initial(rec.names[0], rec.start, constants[0]),))
        steps.append(
            fact(
                "rec.name-first",
                "rec-name-first",
                eq,
                problem_of(whole),
                {"constant": constants[0]},
            )
        )
    name = rec.names[0]
    low, high = places
    old, top = letters[name, low], letters[name, high]
    squares = _by_squares(whole, eq, names, ctx, solve)
    if squares is not None:
        limits = tuple(Ge(c, ZERO_EXPR) for c in constants)
        return replace(squares.after(steps), constants=constants, conditions=limits)
    rhs = _solved(eq, parts, top, rec.element(name, shifted(rec.n, high)), old, rec, low)
    if rhs is None:
        return None
    shown = Eq(
        rec.element(name, shifted(rec.n, high)),
        substitute(rhs, {old: rec.element(name, shifted(rec.n, low))}),
    )
    if shown != eq:
        steps.append(fact("rec.standard", "rec-solved", eq, shown))
        whole = replace(whole, equations=(shown,))
    f = _Next(whole, name, old, rhs, low, names, ctx, solve)
    ways = (_reciprocal, _fractional, _by_the_logarithm, _by_power, _by_quadratic, _by_newton)
    for method in ways:
        found = method(f)
        if found is not None:
            kept = _where_first(found, f) if constants else found
            return replace(kept.after(steps), constants=constants)
    return None


def _where_first(found: Solution, f: _Next) -> Solution:
    """``C \\ge 0`` for ``a_{n+1} = \\sqrt{a_n}``"""
    if any(isinstance(e, Root) and not e.free_of(f.x) for _, e in f.rhs.walk()):
        return replace(found, conditions=(*found.conditions, Ge(f.value, ZERO_EXPR)))
    return found


def _by_the_logarithm(f: _Next) -> Solution | None:
    found = _monomial(f.rhs, f.x)
    if found is None or found[0] == Int(1):
        return None
    return _by_logarithms(f.rec, f.names, f.ctx, f.solve)


def _solved(  # noqa: PLR0917 - the parts of the relation
    eq: Eq, d: Expr, top: Sym, element: Expr, old: Sym, rec: Recurrence, low: int
) -> Expr | None:
    """``R`` in ``a_{n+1} = R(a_n)``."""
    known: dict[Expr, Expr] = {rec.element(old.name.partition("#")[0], shifted(rec.n, low)): old}
    for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if one == element and other.free_of(element):
            return substitute(other, known)
    d, _ = one_fraction(d)
    none, one_, two = (substitute(d, {top: Int(k)}) for k in (0, 1, 2))
    slope = worked(sub(one_, none))
    if equivalent(add(none, mul(Int(2), slope)), two).status is not VStatus.PASSED:
        return None
    return Frac(worked(neg(none)), slope) if slope != Int(1) else worked(neg(none))


# -- fractions -------------------------------------------------------------------------------------
def _fraction(rhs: Expr, x: Sym) -> tuple[Expr, Expr, Expr, Expr] | None:
    """``(\\alpha, \\beta, \\gamma, \\delta)`` for ``\\frac{\\alpha x + \\beta}{\\gamma x +
    \\delta}``."""
    top, below = one_fraction(rhs)
    out: list[Expr] = []
    for side in (top, below):
        rest = worked(substitute(side, {x: ZERO_EXPR}))
        slope = worked(sub(substitute(side, {x: Int(1)}), rest))
        if equivalent(side, add(mul(slope, x), rest)).status is not VStatus.PASSED:
            return None
        out += [slope, rest]
    a, b, c, d = out
    if c == ZERO_EXPR or equivalent(mul(a, d), mul(b, c)).status in _SURE:
        return None
    return a, b, c, d


def _reciprocal(f: _Next) -> Solution | None:
    """``b_n = \\frac{1}{a_n}`` for ``a_{n+1} = \\frac{\\alpha a_n}{\\gamma a_n +
    \\delta}``"""
    found = _fraction(f.rhs, f.x)
    if found is None or found[1] != ZERO_EXPR or f.value == ZERO_EXPR:
        return None
    a, _, c, d = found
    name = f.names.new("b c d u v")
    old = f.rec.element(f.name, f.n)
    slope, rest = worked(Frac(d, a)), worked(Frac(c, a))
    rhs = flat(times(slope, f.element(name)), rest)
    inner = f.inner(name, rhs, value_of(Frac(Int(1), f.value), f.n))
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    back = _one_over(solved.formulas[name])
    return substituted(f.rec, "reciprocal", (name, Frac(Int(1), old)), inner, solved, back)


def _one_over(e: Expr) -> Expr:
    """``\\frac{C}{1 + nC}`` for ``n + \\frac{1}{C}``"""
    top, below = one_fraction(e)
    if any(isinstance(x, (Apply, Root)) for _, x in e.walk()):
        return Frac(Int(1), e)
    top = worked(top) if below != Int(1) else top
    q = rational_value(below)
    if q is not None and q < 0:
        top, below = worked(neg(top)), worked(neg(below))
    return below if top == Int(1) else Frac(below, top)


def _fractional(f: _Next) -> Solution | None:
    """The method of the fixed points."""
    found = _fraction(f.rhs, f.x)
    if found is None:
        return None
    exact = [constant_of(e, f.n) for e in found]
    known = [c for c in exact if c is not None]
    if len(known) != 4:
        return None
    a, b, c, d = known
    letter = Sym(f.names.new("x t s r"))
    equation = Eq(letter, substitute(f.rhs, {f.x: letter}))
    try:
        points = _fixed_points(a, b, c, d)
    except (UndecidedError, UnsupportedError):
        return None
    if points is None:
        return None
    steps = [_points_step(f, equation, letter, points)]
    if any(equivalent(f.value, expression(p)).status in _SURE for p in points):
        value = f.value
        said = formula(f.rec, f.name, value)
        steps.append(fact("rec.result", "rec-stays", problem_of(f.rec), said, {"value": value}))
        return Solution({f.name: value}, tuple(steps))
    if len(points) == 1:
        return _one_point(f, points[0], (a, c), steps)
    u, v = points
    one, two = a - c * v, a - c * u  # the powers of the denominator and of b
    k = two * inverse(one)
    name = f.names.new("b c d w z")
    old = f.rec.element(f.name, f.n)
    ue, ve = expression(u), expression(v)
    meaning = Frac(_minus(old, ue), _minus(old, ve))
    inner = f.inner(
        name,
        times(expression(k), f.element(name)),
        value_of(Frac(_minus(f.value, ue), _minus(f.value, ve)), f.n),
    )
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    back = _from_points(f, u, v, one, two)
    params = {"one": ue, "two": ve}
    done = substituted(f.rec, "two-points", (name, meaning), inner, solved, back, params)
    return done.after(steps)


def _fixed_points(a: Num, b: Num, c: Num, d: Num) -> tuple[Num, ...] | None:
    """The solutions of ``c x^2 + (d - a) x - b = 0``, the attracting one
    first."""
    found = quadratic(-b, d - a, c)
    if any(not x.is_real for x in found):
        return None
    points = [x.value.re for x in found]
    if len(points) == 2:
        u, v = points
        sizes = [abs(float((a - c * p).value())) for p in (u, v)]
        points = [u, v] if sizes[0] < sizes[1] else [v, u]
        if sizes[0] == sizes[1]:
            points.sort(key=lambda p: -float(p.value()))
    return tuple(points)


def _points_step(f: _Next, equation: Eq, letter: Sym, points: Sequence[Num]) -> Step:
    said = [Eq(letter, expression(p)) for p in points]
    after: Expr = said[0] if len(said) == 1 else Or(tuple(said))
    solved = solve_equation(equation, letter, f.ctx)
    children = () if solved is None else solved.steps
    key = "rec-fixed-points" if len(points) > 1 else "rec-one-fixed-point"
    return fact(
        "rec.fixed-points",
        key,
        f.rec.equations[0],
        after,
        {"equation": equation},
        children=children,
    )


def _minus(e: Expr, value: Expr) -> Expr:
    """``a_n + 1`` for ``a_n - (-1)``"""
    if value == ZERO_EXPR:
        return e
    minus = worked(neg(value)) if rational_value(value) is not None else neg(value)
    return worked(sub(e, value)) if rational_value(e) is not None else add(e, minus)


def _one_point(f: _Next, u: Num, parts: tuple[Num, Num], steps: list[Step]) -> Solution | None:
    """``b_n = \\frac{1}{a_n - u}`` with ``b_{n+1} = b_n + \\frac{\\gamma}{\\alpha -
    \\gamma u}``"""
    a, c = parts
    change = c * inverse(a - c * u)
    name = f.names.new("b c d w z")
    old, ue = f.rec.element(f.name, f.n), expression(u)
    meaning = Frac(Int(1), _minus(old, ue))
    rhs = flat(f.element(name), expression(change))
    first = value_of(Frac(Int(1), _minus(f.value, ue)), f.n)
    inner = f.inner(name, rhs, first)
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    whole = flat(ue, _one_over(solved.formulas[name]))
    plain = all(s == f.n for s in whole.free_symbols()) and u.rational is not None
    back = shortest(whole) if plain else whole
    done = substituted(f.rec, "one-point", (name, meaning), inner, solved, back, {"one": ue})
    return done.after(steps)


def _from_points(f: _Next, u: Num, v: Num, one: Num, two: Num) -> Expr:
    """``a_n = \\frac{u - v b_n}{1 - b_n}`` for ``b_n = b_0 (\\frac{two}{one})^n``,
    over the powers of ``one`` and ``two``."""
    n = f.n
    since = f.start
    first = constant_of(f.value, n)
    if first is None:
        x, y = (_minus(f.value, expression(p)) for p in (u, v))
        q = [one.rational, two.rational]
        rows = []
        for p in (u, ONE):
            left = times(expression(p), y)
            right = times(expression(-(v if p is u else ONE)), x)
            rows.append((left, right))
        powers = [Pow(expression(r), shifted(n, -since)) for r in _whole(q, one, two)]
        tops = [
            flat(*(_with_power(c, w) for c, w in zip(row, powers, strict=True) if c != ZERO_EXPR))
            for row in rows
        ]
        return Frac(positive_first(tops[0]), positive_first(tops[1]))
    b0 = (first - u) * inverse(first - v)
    ones, twos = _whole([one.rational, two.rational], one, two)
    one_root, two_root = Radical(Complex(ones), 1), Radical(Complex(twos), 1)
    back = _whole_power(ones, -since), _whole_power(twos, -since)
    lines = [(p * back[0], q * back[1]) for p, q in ((u, -(v * b0)), (ONE, -b0))]
    rationals = [c.rational for line in lines for c in line]
    if all(q is not None for q in rationals):
        scales = [of(_clear([q for q in rationals if q is not None]))]
    else:
        scales = [_whole_power(ones, k) for k in (0, 1, 2, -1, -2)]
        scales += [inverse(c) for line in lines for c in line if not c.is_nothing]
    ways = []
    for scale in scales:
        sides = []
        for line in lines:
            parts = [
                Part(expression(c * scale), Basis(r, 0))
                for c, r in zip(line, (one_root, two_root), strict=True)
                if not c.is_nothing
            ]
            sides.append(write(parts, n))
        ways.append(sides)
    top, below = min(ways, key=lambda sides: _unevenness(sides, n))
    if one_root.is_rational and two_root.is_rational:
        return shortest(Frac(worked(top), worked(below)))
    return Frac(positive_first(top), positive_first(below))


def _unevenness(sides: Sequence[Expr], n: Sym) -> tuple[int, int]:
    """How many different powers there are, then the length."""
    powers = {
        x.exp for e in sides for _, x in e.walk() if isinstance(x, Pow) and not x.exp.free_of(n)
    }
    return len(powers), sum(size(e) for e in sides)


def _whole(q: list[Fraction | None], one: Num, two: Num) -> tuple[Num, Num]:
    """``one : two`` in whole numbers without a common factor, ``one``
    positive."""
    x, y = q
    if x is None or y is None:
        return one, two
    ratio = y / x
    return of(ratio.denominator), of(ratio.numerator)


def _clear(found: list[Fraction]) -> Fraction:
    below = 1
    for q in found:
        below = below * q.denominator // gcd(below, q.denominator)
    top = gcd(*(int(q * below) for q in found))
    return Fraction(below, top or 1)


def _whole_power(c: Num, k: int) -> Num:
    out = ONE
    step = c if k >= 0 else inverse(c)
    for _ in range(abs(k)):
        out = out * step
    return out


def _with_power(c: Expr, power: Pow) -> Expr:
    if power.base == Int(1):
        return c
    if isinstance(c, Neg):
        return neg(_with_power(c.arg, power))
    return power if c == Int(1) else mul(c, power)


# -- powers ----------------------------------------------------------------------------------------
EXPONENTS: Final = tuple(
    Fraction(p, q) for q in (1, 2, 3, 4) for p in range(-4, 7) if p and gcd(p, q) == 1 and p != q
)


def _monomial(rhs: Expr, x: Sym) -> tuple[Expr, Fraction] | None:
    """``(c, p)`` for ``c x^p`` with ``p \\ne 0, 1``."""
    c = worked(substitute(rhs, {x: Int(1)}))
    two = _size_at(rhs, c, x, 4)
    for p in EXPONENTS:
        if two is None or abs(two - 4 ** float(p)) > CLOSE * two:
            continue
        if equivalent(rhs, mul(c, Pow(x, num(p)))).status in _SURE:
            return c, p
    return None


def _size_at(rhs: Expr, c: Expr, x: Sym, value: int) -> float | None:
    """``\\frac{R(4)}{R(1)}`` at ``n = 3``."""
    letters = {s for e in (rhs, c) for s in e.free_symbols()} - {x}
    if len(letters) > 1:
        return None
    at = {s: Fraction(3) for s in letters}
    found = [value_at(e, at | more) for e, more in ((rhs, {x: Fraction(value)}), (c, {}))]
    if any(v is None for v in found) or not found[1]:
        return None
    ratio = found[0] / found[1]
    return float(ratio) if ratio > 0 else None


def _by_power(f: _Next) -> Solution | None:
    """``a_n = a_0^{p^n}`` for ``a_{n+1} = a_n^p``, also with a constant
    factor."""
    found = _monomial(f.rhs, f.x)
    if found is None or not found[0].free_of(f.n) or f.value == ZERO_EXPR:
        return None
    c, p = found
    if p.denominator != 1 and (sign := _sign(f.value, f.n)) is not None and sign < 0:
        return None
    if c == Int(1):
        first = f.rec.element(f.name, Int(f.start))
        power = worked(Pow(num(p), shifted(f.n, -f.start)))
        shown = formula(f.rec, f.name, Pow(first, power))
        params = {"power": num(p), "first": first}
        steps = [fact("rec.power", "rec-power", f.rec.equations[0], shown, params)]
        value = _raised(f.value, power)
        last = formula(f.rec, f.name, value)
        known = {"first": Eq(first, f.value)}
        steps.append(fact("rec.result", "rec-first-value", shown, last, known))
        return Solution({f.name: value}, tuple(steps))
    exact = constant_of(c, f.n)
    if exact is None or (exact.sign() < 0 and p != 2):
        return None
    try:
        kappa = exact if p == 2 else power_of(exact, 1 / (p - 1))
    except (UndecidedError, UnsupportedError):
        return None
    name = f.names.new("b c d u v")
    old = f.rec.element(f.name, f.n)
    rhs = _in_powers_of(f.element(name), p)
    front = expression(kappa)
    inner = f.inner(name, rhs, value_of(mul(front, f.value), f.n))
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    back = _scaled_back(inverse(kappa), solved.formulas[name])
    new = (name, times(front, old))
    return substituted(f.rec, "scaled", new, inner, solved, back, {"factor": front})


def _raised(e: Expr, power: Expr) -> Expr:
    """``3^{2^n}``, ``\\frac{1}{2^{2^n}}``"""
    if e == Int(1):
        return e
    if isinstance(e, Frac) and e.num == Int(1):
        return Frac(Int(1), Pow(e.den, power))
    return Pow(e, power)


def _in_powers_of(e: Expr, p: Fraction) -> Expr:
    return Root(e, Int(2)) if p == Fraction(1, 2) else Pow(e, num(p))


def _sign(e: Expr, n: Sym) -> int | None:
    c = constant_of(e, n)
    return None if c is None else c.sign()


# -- logarithms ------------------------------------------------------------------------------------
def _by_logarithms(rec: Recurrence, names: Names, ctx: Context, solve: Solve) -> Solution | None:
    """``b_n = \\log_2 a_n`` when every number is a power of 2."""
    (eq,) = rec.equations
    numbers = [i.value for i in rec.initial] + [
        e for _, e in _factors(eq) if rational_value(e) is not None
    ]
    base = _common_base([q for e in numbers if (q := rational_value(e)) is not None])
    if base is None or any(rational_value(i.value) is None for i in rec.initial):
        return None
    (old,) = rec.names
    name = names.new("b c d u v")
    sides = [_logarithm(side, base, rec, name) for side in (eq.lhs, eq.rhs)]
    if any(x is None for x in sides):
        return None
    lhs, rhs = (x for x in sides if x is not None)
    given = []
    for i in rec.initial:
        k = _logarithm(i.value, base, rec, name)
        assert k is not None
        given.append(Initial(name, i.place, k))
    inner = inner_problem(rec, [Eq(lhs, rhs)], given)
    if read_linear(inner, inner.equations[0]) is None:
        return None
    solved = solve(inner, names, ctx)
    if solved is None:
        return None
    whole = solved.formulas[name]
    back = Int(1) if whole == ZERO_EXPR else Pow(num(base), whole)
    new = (name, Apply("log", (num(base), rec.element(old, rec.n))))
    return substituted(rec, "logarithm", new, inner, solved, back, {"base": num(base)})


def _factors(e: Expr) -> list[tuple[object, Expr]]:
    """The factors, and what stands in a power as its base."""
    if isinstance(e, (Eq, Mul, Frac)):
        return [x for c in e.children() for x in _factors(c)]
    if isinstance(e, (Pow, Root)):
        return _factors(e.children()[0])
    return [((), e)]


def _common_base(found: Sequence[Fraction]) -> Fraction | None:
    """2 for 8, 4 and ``\\frac{1}{2}``."""
    base: Fraction | None = None
    for q in found:
        if q <= 0:
            return None
        if q == 1:
            continue
        root = _primitive(q if q > 1 else 1 / q)
        if base is not None and root != base:
            return None
        base = root
    return base


def _primitive(q: Fraction) -> Fraction:
    for k in range(60, 1, -1):
        a, b = (round(x ** (1 / k)) for x in (q.numerator, q.denominator))
        if a**k == q.numerator and b**k == q.denominator:
            return Fraction(a, b)
    return q


def _logarithm(e: Expr, base: Fraction, rec: Recurrence, name: str) -> Expr | None:
    """``\\log_k`` of a product of powers, with ``b_n`` for ``\\log_k a_n``."""
    if isinstance(e, Apply) and e.fn in rec.names:
        return rec.element(name, e.args[0])
    q = rational_value(e)
    if q is not None:
        if q <= 0:
            return None
        k = 0
        while q > 1 and q.denominator <= base.numerator**60 and k < MAX_POWER:
            q, k = q / base, k + 1
        while q < 1 and k > -MAX_POWER:
            q, k = q * base, k - 1
        return Int(k) if q == 1 else None
    kids = [_logarithm(c, base, rec, name) for c in e.children()[:1]]
    if isinstance(e, Mul):
        kids = [_logarithm(c, base, rec, name) for c in e.factors]
        return None if None in kids else flat(*(k for k in kids if k is not None))
    if isinstance(e, Frac):
        a, b = (_logarithm(c, base, rec, name) for c in (e.num, e.den))
        return None if a is None or b is None else flat(a, _negative(b))
    if not kids or kids[0] is None:
        return None
    if isinstance(e, Pow) and not elements(e.exp):
        return _scaled(e.exp, kids[0])
    if isinstance(e, Root):
        return _scaled(Frac(Int(1), e.index), kids[0])
    return None


def _scaled(k: Expr, e: Expr) -> Expr:
    """``k \\cdot e``: a term with an element, or an exponent."""
    if e == Int(1):
        return k
    return flat(*(times(k, t) for t in e.terms)) if isinstance(e, Add) else times(k, e)


def _negative(e: Expr) -> Expr:
    return add(*(neg(t) for t in e.terms)) if isinstance(e, Add) else neg(e)


# -- squares ---------------------------------------------------------------------------------------
def _by_squares(
    rec: Recurrence, eq: Eq, names: Names, ctx: Context, solve: Solve
) -> Solution | None:
    """``b_n = a_n^2`` for ``a_{n+1} = \\sqrt{a_n^2 + 1}``."""
    (old,) = rec.names
    squared = eq
    for one, other in ((eq.lhs, eq.rhs), (eq.rhs, eq.lhs)):
        if isinstance(one, Apply) and isinstance(other, Root) and other.index == Int(2):
            squared = Eq(Pow(one, Int(2)), other.radicand)
    name = names.new("b c d u v")
    new: dict[Expr, Expr] = {
        Pow(e, Int(2)): rec.element(name, e.args[0]) for e in elements(eq) if e.fn == old
    }
    put = Eq(substitute(squared.lhs, new), substitute(squared.rhs, new))
    if any(e.fn == old for e in elements(put)):
        names.used.discard(name)
        return None
    if squared == eq and not rec.positive:
        raise RecurrenceError("recurrence-sign", element=rec.element(old, rec.n))
    (given,) = rec.initial
    sign = _sign(given.value, rec.n)
    if sign is not None and sign < 0:
        return None
    first = Initial(name, given.place, worked(Pow(given.value, Int(2))))
    inner = inner_problem(rec, [put], [first])
    solved = solve(inner, names, ctx)
    if solved is None:
        return None
    value = solved.formulas[name]
    root = Root(value, Int(2))
    back = collected(root, rec.n) or tidy(root)
    meaning = Pow(rec.element(old, rec.n), Int(2))
    return substituted(rec, "squares", (name, meaning), inner, solved, back)


def _by_quadratic(f: _Next) -> Solution | None:
    """``\\alpha x^2 + \\beta x + \\gamma`` as ``y^2`` or ``y^2 - 2`` with ``y = \\alpha x +
    \\frac{\\beta}{2}``"""
    values = [exact_value(f.rhs, {f.x: Fraction(k)}) for k in (0, 1, 2)]
    if not f.rhs.free_of(f.n) or any(v is None for v in values):
        return None
    v0, v1, v2 = (v for v in values if v is not None)
    a = (v2 - 2 * v1 + v0) / 2
    b, c = v1 - v0 - a, v0
    whole = add(mul(num(a), Pow(f.x, Int(2))), mul(num(b), f.x), num(c))
    if not a or equivalent(f.rhs, whole).status is not VStatus.PASSED:
        return None
    left = a * c + b / 2 - b * b / 4
    if left not in (0, -2):
        return None
    if a == 1 and not b:
        return _two_powers(f) if left == -2 else None
    name = f.names.new("b c d u v")
    old = f.rec.element(f.name, f.n)
    rhs: Expr = Pow(f.element(name), Int(2))
    if left:
        rhs = add(rhs, neg(Int(2)))
    half = num(b / 2)
    inner = f.inner(name, rhs, value_of(add(mul(num(a), f.value), half), f.n))
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    back = flat(_scaled_back(of(1 / a), solved.formulas[name]), num(-b / (2 * a)))
    new = (name, flat(times(num(a), old), half))
    return substituted(f.rec, "square", new, inner, solved, positive_first(back))


def _scaled_back(c: Num, e: Expr) -> Expr:
    """``c \\cdot e`` with the numbers together."""
    front = expression(c)
    if isinstance(e, Mul) and isinstance(e.factors[0], Int):
        rest = e.factors[1:]
        return times(value_of(mul(front, e.factors[0]), _NONE), mul(*rest) if rest[1:] else rest[0])
    if isinstance(e, Frac) and isinstance(front, Frac):
        return Frac(_product(front.num, e.num), _product(front.den, e.den))
    return times(front, e)


def _two_powers(f: _Next) -> Solution | None:
    """``a_n = t^{2^n} + t^{-2^n}`` or ``2\\cos(2^n \\theta)`` for ``a_{n+1} = a_n^2 -
    2``"""
    first = constant_of(f.value, f.n)
    if first is None:
        return None
    power = worked(Pow(Int(2), shifted(f.n, -f.start)))
    d = first * first - of(4)
    if d.sign() > 0:
        root = power_of(d, Fraction(1, 2))
        t, other = ((first + s).scaled(Fraction(1, 2)) for s in (root, -root))
        if first.sign() < 0:
            t, other = other, t
        value: Expr = add(Pow(expression(t), power), Pow(expression(other), power))
        start = Eq(f.value, add(expression(t), expression(other)))
        step = fact(
            "rec.two-powers",
            "rec-two-powers",
            problem_of(f.rec),
            formula(f.rec, f.name, value),
            {"start": start},
        )
        return Solution({f.name: value}, (step,))
    at = _arc(first)
    turned = _turned(power, at)
    value = Int(2) if d.sign() == 0 and first.sign() > 0 else mul(Int(2), Apply("cos", (turned,)))
    start = Eq(f.value, mul(Int(2), Apply("cos", (at,))))
    said, params = formula(f.rec, f.name, value), {"start": start}
    step = fact("rec.two-powers", "rec-two-cosines", problem_of(f.rec), said, params)
    return Solution({f.name: value}, (step,))


def _arc(first: Num) -> Expr:
    """The angle ``\\theta`` with ``2\\cos\\theta = a_0``."""
    half = first.scaled(Fraction(1, 2))
    if half.sign() == 0:
        return Frac(Const(ConstKind.PI), Int(2))
    if (ONE - half * half).is_nothing:
        return Int(0) if half.sign() > 0 else Const(ConstKind.PI)
    at = angle(Radical(Complex(half, power_of(ONE - half * half, Fraction(1, 2))), 1))
    if any(isinstance(e, Apply) for _, e in at.walk()):
        return Apply("arccos", (expression(half),))
    front, pi = at.children()
    assert isinstance(front, Frac)
    return Frac(pi if front.num == Int(1) else mul(front.num, pi), front.den)


def _turned(power: Expr, at: Expr) -> Expr:
    if isinstance(at, Frac):
        top = power if at.num == Int(1) else mul(power, at.num)
        return Frac(top, at.den)
    return mul(power, at)


def _by_newton(f: _Next) -> Solution | None:
    """``b_n = \\frac{a_n - \\sqrt{s}}{a_n + \\sqrt{s}}`` with ``b_{n+1} = b_n^2`` for
    ``a_{n+1} = \\frac{1}{2}(a_n + \\frac{s}{a_n})``."""
    value = exact_value(f.rhs, {f.x: Fraction(1)})
    first = constant_of(f.value, f.n)
    if value is None or first is None or first.sign() == 0 or not f.rhs.free_of(f.n):
        return None
    s = 2 * value - 1
    whole = mul(num(Fraction(1, 2)), add(f.x, Frac(num(s), f.x)))
    if s <= 0 or equivalent(f.rhs, whole).status is not VStatus.PASSED:
        return None
    root = power_of(of(s), Fraction(1, 2))
    if first.sign() < 0:
        root = -root
    if (first - root).is_nothing:
        return None
    e = expression(root)
    old, x = f.rec.element(f.name, f.n), expression(root if root.sign() > 0 else -root)
    name = f.names.new("b c d w z")
    meaning = Frac(*((sub(old, x), add(old, x)) if root.sign() > 0 else (add(old, x), sub(old, x))))
    begin = expression((first - root) * inverse(first + root))
    inner = f.inner(name, Pow(f.element(name), Int(2)), begin)
    solved = f.solve(inner, f.names, f.ctx)
    if solved is None:
        return None
    b = solved.formulas[name]
    back = mul(e, Frac(add(Int(1), b), sub(Int(1), b)))
    new = (name, meaning)
    return substituted(f.rec, "newton", new, inner, solved, back, {"root": e})


__all__ = ["solve_nonlinear"]
