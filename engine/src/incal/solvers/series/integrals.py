r"""Series of fractions ``\frac{r^n}{an + b}`` as integrals.

``\frac{1}{an+b} = \int_0^1 t^{an+b-1} \, dt``. Under the integral sign the
series is geometric, so ``\sum_n r^n \sum_j \frac{c_j}{an + b_j}`` is the
integral of a rational function over ``[0, 1]``. For ``r = 1`` the ``c_j``
add up to 0, and the numerator is 0 at ``t = 1`` too.
"""

from __future__ import annotations

from collections.abc import Iterable
from fractions import Fraction
from math import lcm
from typing import TYPE_CHECKING, Final

from incal.algebra import poly
from incal.algebra.terms import read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Eq, Expr, Frac, Int, Integral, Mul, Neg, Pow, Sum, Sym
from incal.ir.normal import rational_value
from incal.solvers.integral.common import fresh_symbol
from incal.solvers.series.general import power, read_general
from incal.solvers.series.terms import tidy_term
from incal.solvers.sums.common import Chain
from incal.solvers.sums.forms import COMBINED

if TYPE_CHECKING:
    from incal.solvers.series.values import Solver

MAX_LINES: Final = 4
MAX_DEGREE: Final = 12


def by_integral(solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    found = _integrand(op)
    if found is None:
        return
    front, top, below, params, t = found
    integral = Integral(_fraction(top, below, t), t, Int(0), Int(1))
    chain = Chain(op)
    after: Expr = integral if front == Int(1) else _times(front, integral)
    chain.go(after, "sum.as_integral", "value-as-integral", params)
    d = solver.definite(integral)
    if d is None:
        return
    path = next(p for p, e in chain.current.walk() if e == integral)
    chain.inside(path, d)
    yield chain


def _times(front: Expr, body: Expr) -> Expr:
    if isinstance(front, Neg):
        return Neg(body if front.arg == Int(1) else Mul((front.arg, body)))
    return Mul((front, body))


Found = tuple[Expr, poly.Poly, poly.Poly, dict[str, Param], Sym]


def _integrand(op: Sum) -> Found | None:
    """The constant in front, the numerator and the denominator."""
    n = op.var
    lower = rational_value(op.lower)
    lines: list[tuple[Fraction, int, int]] = []
    front: Expr | None = None
    ratio: Expr | None = None
    for part in read_sum(op.expr, COMBINED):
        g = read_general(write_sum([part]), n)
        if g is None or not g.is_rational or g.base is None or g.base[2] != 1:
            return None
        a, b, _ = g.base
        c = rational_value(g.c)
        if c is None:
            if front is not None and g.c != front:
                return None
            front, c = g.c, Fraction(1)
        elif front is not None:
            return None
        if ratio is not None and g.r != ratio:
            return None
        ratio = g.r
        lines.append((c * g.top[0], a, b))
    r = None if ratio is None else rational_value(ratio)
    if r is None or lower is None or not 0 < len(lines) <= MAX_LINES or abs(r) > 1:
        return None
    a = lcm(*(line[1] for line in lines))
    m = int(lower)
    top: dict[int, Fraction] = {}
    for c, own, b in lines:
        k = a // own
        e = a * m + b * k - 1
        if not 0 <= e <= MAX_DEGREE:
            return None
        top[e] = top.get(e, Fraction(0)) + c * k * r**m
    if r == 1 and sum(top.values()) != 0:
        return None
    numerator = poly.trim([top.get(i, Fraction(0)) for i in range(max(top) + 1)])
    denominator = poly.trim([Fraction(1), *[Fraction(0)] * (a - 1), -r])
    shared = poly.gcd(numerator, denominator)
    if poly.degree(shared) > 0:
        numerator = poly.divide(numerator, shared)[0]
        denominator = poly.divide(denominator, shared)[0]
    front_value, numerator, denominator = _scaled(numerator, denominator)
    t = fresh_symbol(op.expr, ("t", "u", "v", "s"))
    own, b = lines[0][1], lines[0][2]
    place = add(mul(Int(own), n) if own != 1 else n, num(Fraction(b))) if b else mul(Int(own), n)
    exponent = tidy_term(add(place, Int(-1)))
    identity = Eq(Frac(Int(1), tidy_term(place)), Integral(power(t, exponent), t, Int(0), Int(1)))
    params: dict[str, Param] = {
        "identity": identity,
        "ratio": tidy_term(mul(num(r), Pow(t, Int(a)))) if a > 1 else tidy_term(mul(num(r), t)),
    }
    whole = tidy_term(mul(num(front_value), front) if front is not None else num(front_value))
    return whole, numerator, denominator, params, t


def _scaled(top: poly.Poly, below: poly.Poly) -> tuple[Fraction, poly.Poly, poly.Poly]:
    """Whole coefficients without a common divisor, and the number in front."""
    out: list[poly.Poly] = []
    front = Fraction(1)
    for p, sign in ((top, 1), (below, -1)):
        whole = tuple(Fraction(c) for c in poly.integer_coefficients(p))
        lowest = next(c for c in whole if c)
        if (lowest if sign == -1 else whole[-1]) < 0:
            whole = tuple(-c for c in whole)
        front *= (p[-1] / whole[-1]) ** sign
        out.append(whole)
    return front, out[0], out[1]


def _fraction(top: poly.Poly, below: poly.Poly, t: Sym) -> Expr:
    above, low = _written(top, t), _written(below, t)
    return above if low == Int(1) else Frac(above, low)


def _written(p: poly.Poly, t: Sym) -> Expr:
    terms = [
        num(c) if i == 0 else tidy_term(mul(num(c), power(t, Int(i)))) for i, c in enumerate(p) if c
    ]
    if p[-1] > 0:
        terms.reverse()
    return add(*terms) if terms else Int(0)


__all__ = ["by_integral"]
