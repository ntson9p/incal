r"""Rational equations (docs/06 §4): the unknown in a denominator, as in
``\frac{x+1}{x-2} = 3`` or ``x + \frac{1}{x} = 2``.

1. state where the equation is defined (``eq.state_domain``): no
   denominator may be 0, so ``x \neq a`` for each rational root ``a`` of a
   denominator, and ``d \neq 0`` for a factor ``d`` with real roots that
   are not rational (a factor with no real root needs nothing);
2. multiply both sides by the least common denominator and cancel
   (``eq.clear_denominators``), which leaves a polynomial equation;
3. solve it by the other methods, under the conditions, and keep the
   solutions that satisfy them (:mod:`.conditions`).

The least common denominator is the product of the factors of the
denominators, each to its highest power, times the least common multiple
of their integer contents: factors ``x - a`` for rational roots and one
factor for the rest, all primitive with integer coefficients.

Each side must be a rational function of ``x`` with rational
coefficients; anything else (a root, a logarithm, a letter) is left to
other methods.
"""

from __future__ import annotations

import math
from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import mul, num
from incal.ir.nodes import Add, And, Eq, Expr, Frac, Int, Mul, Ne, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, equation, is_polynomial, polynomial
from incal.solvers.equation.conditions import Solver, finish, solve_statement, under
from incal.solvers.integral.common import as_poly

MAX_DEGREE = 12
"""Sides (numerator or denominator) of a higher degree are not read."""

X: poly.Poly = (Fraction(0), Fraction(1))

Rational = tuple[poly.Poly, poly.Poly]
"""A rational function ``N / D``: numerator, nonzero denominator."""


def solve_rational(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an equation with ``x`` in a denominator, or ``None``."""
    written = _denominators(goal, x)
    if not written:
        return None
    left, right = read_rational(goal.lhs, x), read_rational(goal.rhs, x)
    if left is None or right is None:
        return None
    number, factors = _lcd(written)
    lcd = poly.scale(_expand(factors), Fraction(number))
    new_left, new_right = _times(left, lcd), _times(right, lcd)
    if new_left is None or new_right is None:
        return None
    conditions = _conditions(factors, x)
    s = Steps(goal)
    params: dict[str, Param] = {"x": x, "lcd": _lcd_expr(number, factors, x)}
    if conditions:
        condition = conditions[0] if len(conditions) == 1 else And(conditions)
        s.go(
            under(conditions, goal), "eq.state_domain", "eq-state-domain", {"condition": condition}
        )
    cleared = equation(new_left, new_right, x)
    key = "eq-clear-denominators" if conditions else "eq-clear-denominators-nonzero"
    s.go(under(conditions, cleared), "eq.clear_denominators", key, params)
    if not finish(s, cleared, conditions, x, ctx, solve=solve_statement(solve)):
        return None
    return s.derivation()


# -- reading ----------------------------------------------------------------------------------
def read_rational(e: Expr, x: Sym) -> Rational | None:
    """``e`` as ``N / D`` with rational coefficients, or ``None``."""
    found = _read(e, x)
    if found is None:
        return None
    n, d = found
    if max(poly.degree(n), poly.degree(d)) > MAX_DEGREE:
        return None
    return found


def _read(e: Expr, x: Sym) -> Rational | None:
    one: poly.Poly = (Fraction(1),)
    q = rational_value(e)
    if q is not None:
        return poly.trim([q]), one
    if e == x:
        return X, one
    if isinstance(e, Neg):
        inner = _read(e.arg, x)
        return None if inner is None else (poly.scale(inner[0], Fraction(-1)), inner[1])
    if isinstance(e, Add):
        total: Rational = ((), one)
        for t in e.terms:
            part = _read(t, x)
            if part is None:
                return None
            total = _add(total, part)
        return total
    if isinstance(e, Mul):
        product: Rational = (one, one)
        for f in e.factors:
            part = _read(f, x)
            if part is None:
                return None
            product = (poly.mul(product[0], part[0]), poly.mul(product[1], part[1]))
        return product
    if isinstance(e, Frac):
        top, bottom = _read(e.num, x), _read(e.den, x)
        if top is None or bottom is None or not bottom[0]:
            return None
        return poly.mul(top[0], bottom[1]), poly.mul(top[1], bottom[0])
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        base = _read(e.base, x)
        if base is None or n is None or n.denominator != 1 or abs(n) > MAX_DEGREE:
            return None
        k = int(abs(n))
        if n < 0:
            if not base[0]:
                return None
            return poly.power(base[1], k), poly.power(base[0], k)
        return poly.power(base[0], k), poly.power(base[1], k)
    return None


def _add(a: Rational, b: Rational) -> Rational:
    if a[1] == b[1]:
        return poly.add(a[0], b[0]), a[1]
    return poly.add(poly.mul(a[0], b[1]), poly.mul(b[0], a[1])), poly.mul(a[1], b[1])


def _denominators(goal: Eq, x: Sym) -> list[poly.Poly] | None:
    """The denominators as written (``\\frac{a}{d}``, ``d^{-n}``), numbers
    included; ``None`` if one with ``x`` is not a polynomial, and an empty
    list when none has ``x``."""
    found: list[poly.Poly] = []
    has_x = False
    raised: set[tuple[int, ...]] = set()  # fractions read with the power they are raised to
    for path, n in goal.walk():
        d: Expr | None = None
        power = 1
        if path in raised:
            continue
        if isinstance(n, Mul):
            product = _product_denominator(n, x)
            if product is not None:  # \frac{1}{x} \cdot \frac{1}{x} has the denominator x^2
                found.append(product)
                has_x = True
                raised.update((*path, i) for i in range(len(n.factors)))
            continue
        if isinstance(n, Frac):
            d = n.den
        elif isinstance(n, Pow):
            k = rational_value(n.exp)
            if k is not None and k < 0 and k.denominator == 1:
                d, power = n.base, int(-k)
            elif k is not None and k > 0 and k.denominator == 1 and isinstance(n.base, Frac):
                # \left(\frac{4}{x}\right)^2 has the denominator x^2
                d, power = n.base.den, int(k)
                raised.add((*path, 0))
        if d is None:
            continue
        if d.free_of(x):
            q = rational_value(d)
            if q is not None and q.denominator == 1 and q:
                found.append((Fraction(abs(q)),))
            continue
        p = as_poly(d, x) if is_polynomial(d, x) else None
        if p is None or not p:
            return None
        if poly.degree(p) >= 1:
            has_x = True
        found.append(poly.power(p, power))
    return found if has_x else []


def _product_denominator(e: Mul, x: Sym) -> poly.Poly | None:
    """The denominator of a product with two or more factors that have
    ``x`` in a denominator (``\\frac{1}{x} \\cdot \\frac{2}{x + 1}``): the
    product of theirs, each a polynomial; ``None`` for any other product
    (its factors are then read on their own). Fractions inside a factor
    are still read on their own."""
    dens: list[poly.Poly] = []
    for f in e.factors:
        if isinstance(f, Frac):
            d, k = f.den, 1
        elif isinstance(f, Pow):
            n = rational_value(f.exp)
            if n is None or n >= 0 or n.denominator != 1:
                continue
            d, k = f.base, int(-n)
        else:
            continue
        if d.free_of(x):
            continue
        p = as_poly(d, x) if is_polynomial(d, x) else None
        if p is None or not p:
            return None
        dens.append(poly.power(p, k))
    if len(dens) < 2:
        return None
    product: poly.Poly = (Fraction(1),)
    for q in dens:
        product = poly.mul(product, q)
    return product


# -- the least common denominator ----------------------------------------------------------------
Factors = list[tuple[poly.Poly, int]]


def _lcd(written: list[poly.Poly]) -> tuple[int, Factors]:
    """The integer and the factors (primitive, positive leading
    coefficient, each to its highest power) of the least common
    denominator, ``x`` first, then ``x - a`` by ``a``, then the rest."""
    number = 1
    powers: dict[poly.Poly, int] = {}
    for d in written:
        q = tuple(Fraction(c) for c in poly.integer_coefficients(d))
        content = d[-1] / q[-1]
        if content.denominator == 1:
            number = math.lcm(number, abs(content.numerator))
        for f, k in _factor(q):
            powers[f] = max(powers.get(f, 0), k)

    def key(f: poly.Poly) -> tuple[int, Fraction]:
        if f == X:
            return (0, Fraction(0))
        if poly.degree(f) == 1:
            return (1, -f[0] / f[1])
        return (2, Fraction(poly.degree(f)))

    return number, [(f, powers[f]) for f in sorted(powers, key=key)]


def _factor(q: poly.Poly) -> Factors:
    """``q`` (primitive, integer coefficients) as ``x^k``, the factors
    ``x - a`` of its rational roots, and what is left."""
    out: dict[poly.Poly, int] = {}
    rest = q
    k = next(i for i, c in enumerate(rest) if c)
    if k:
        out[X] = k
        rest = rest[k:]
    while poly.degree(rest) >= 1:
        roots = poly.rational_roots(rest)
        if not roots:
            break
        rho = min(roots, key=lambda v: (abs(v), v < 0, v.denominator))
        linear = (Fraction(-rho.numerator), Fraction(rho.denominator))
        rest, remainder = poly.divide(rest, linear)
        assert not remainder
        out[linear] = out.get(linear, 0) + 1
    if poly.degree(rest) >= 1:
        r = tuple(Fraction(c) for c in poly.integer_coefficients(rest))
        out[r] = out.get(r, 0) + 1
    return list(out.items())


def _expand(factors: Factors) -> poly.Poly:
    out: poly.Poly = (Fraction(1),)
    for f, k in factors:
        out = poly.mul(out, poly.power(f, k))
    return out


def _lcd_expr(number: int, factors: Factors, x: Sym) -> Expr:
    parts: list[Expr] = [] if number == 1 else [Int(number)]
    for f, k in factors:
        base = x if f == X else polynomial(f, x)
        parts.append(base if k == 1 else Pow(base, Int(k)))
    return mul(*parts) if parts else Int(1)


def _times(side: Rational, lcd: poly.Poly) -> poly.Poly | None:
    """``side · lcd``, a polynomial; ``None`` if it is not one."""
    n, d = side
    product, remainder = poly.divide(poly.mul(n, lcd), d)
    return None if remainder else product


def _conditions(factors: Factors, x: Sym) -> tuple[Expr, ...]:
    """``x \\neq a`` for the rational roots, ``d \\neq 0`` for a factor with
    other real roots; the order of :func:`_lcd`."""
    out: list[Expr] = []
    for f, _ in factors:
        if poly.degree(f) == 1:
            out.append(Ne(x, num(-f[0] / f[1])))
        elif poly.count_real_roots(f) > 0:
            out.append(Ne(polynomial(f, x), Int(0)))
    return tuple(out)
