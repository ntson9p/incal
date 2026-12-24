r"""The general term of a series, read as a product (ADR-0019 §8).

:func:`factors_of` splits ``a_n`` into factors with exponents, and the
forms that name a series are read from them: ``c r^n`` (geometric), ``c
n^{-p}``, a sign ``(-1)^n`` in front. The quotient of neighbours and the
``n``-th root are simplified factor by factor, with ``\frac{n^n}{(n+1)^n}``
written as ``\left(\frac{n}{n+1}\right)^n``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra.factorials import (
    cancel_factorials,
    difference,
    has_combinatorial,
    polynomial_binomial,
)
from incal.algebra.simplify import CANCEL
from incal.algebra.terms import Term, expand, normalize, read_sum, write_sum
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Product,
    Rat,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.sums.forms import COMBINED
from incal.verify.constants import number_expr
from incal.verify.polynomial import read_polynomial
from incal.verify.tendency import sign_at

PI: Final = Const(ConstKind.PI)
INF: Final = Const(ConstKind.INF)

Factor = tuple[Expr, Expr]
"""A base and its exponent."""


def tidy_term(e: Expr) -> Expr:
    """``e`` simplified as a quotient."""
    return normalize(cancel_factorials(e), CANCEL)


def next_term(a: Expr, n: Sym) -> Expr:
    """``a_{n+1}``, with ``2(n+1)+1`` worked out."""
    return _worked(substitute(a, {n: add(n, Int(1))}), n)


def _worked(e: Expr, n: Sym) -> Expr:
    """Sums of numbers and multiples of ``n`` put together."""
    if isinstance(e, Add) and linear(e, n) is not None:
        return normalize(e, COMBINED)
    if (
        isinstance(e, Mul)
        and linear(e, n) is not None
        and any(isinstance(f, Add) for f in e.factors)
    ):
        return normalize(e, COMBINED)
    kids = e.children()
    new = tuple(_worked(c, n) for c in kids)
    return e if new == kids else e.rebuild(new)


def linear(e: Expr, n: Sym) -> tuple[Fraction, Fraction] | None:
    """``(\\alpha, \\beta)`` with ``e = \\alpha n + \\beta``."""
    p = read_polynomial(e, n)
    if p is None or len(p) > 2:
        return None
    return (p[1] if len(p) > 1 else Fraction(0)), (p[0] if p else Fraction(0))


# -- factors ----------------------------------------------------------------------------------
def factors_of(e: Expr) -> tuple[Fraction, list[Factor]] | None:
    """A rational number and factors ``(base, exponent)``, with the powers
    of equal bases put together; ``None`` for a sum of several terms."""
    terms = read_sum(e, CANCEL)
    if len(terms) != 1:
        return None
    t: Term = terms[0]
    out: list[Factor] = []
    for base, x in t.factors:
        if isinstance(x, Fraction):
            inner, k = _flat(base)
            out.append((inner, num(k * x)))
        else:
            out.append((base, x))
    return t.coef, out


def _flat(base: Expr) -> tuple[Expr, Fraction]:
    """``\\sqrt[3]{n^2}`` as ``n`` with the exponent ``\\frac{2}{3}`` (``n`` is
    positive)."""
    k = None
    if isinstance(base, Pow):
        k, inside = rational_value(base.exp), base.base
    elif isinstance(base, Root):
        index = rational_value(base.index)
        k, inside = (1 / index if index else None), base.radicand
    if k is None:
        return base, Fraction(1)
    inner, more = _flat(inside)
    return inner, k * more


@dataclass(frozen=True, slots=True)
class Geometric:
    """``c r^n``."""

    c: Expr
    r: Expr
    visible: bool
    """The term is written with one power, as ``c r^n``, ``\\frac{c}{b^n}``
    or ``c r^{n-1}``."""


def geometric(a: Expr, n: Sym) -> Geometric | None:
    found = factors_of(a)
    if found is None or a.free_of(n):
        return None
    coef, factors = found
    ratio: list[Expr] = []
    front: list[Expr] = [num(coef)]
    for base, exp in factors:
        if exp.free_of(n) and base.free_of(n):
            front.append(_power(base, exp))
            continue
        line = _line(exp, n)
        if not base.free_of(n) or line is None:
            return None
        ratio.append(_power(base, num(line[0])))
        front.append(_power(base, line[1]))
    r = tidy_term(mul(*ratio))
    moving = [node for _, node in a.walk() if isinstance(node, Pow) and not node.exp.free_of(n)]
    return Geometric(tidy_term(mul(*front)), r, len(moving) == 1)


def _line(exp: Expr, n: Sym) -> tuple[Fraction, Expr] | None:
    """``(\\alpha, \\beta)`` with ``exp = \\alpha n + \\beta``; ``\\beta`` may
    have letters in it."""
    slope, rest = Fraction(0), []
    for t in read_sum(expand(exp), COMBINED):
        if t.factors == ((n, Fraction(1)),):
            slope += t.coef
        elif write_sum([t]).free_of(n):
            rest.append(t)
        else:
            return None
    return slope, write_sum(rest) if rest else Int(0)


def _power(base: Expr, exp: Expr) -> Expr:
    k = rational_value(exp)
    if k == 1:
        return base
    if k == 0:
        return Int(1)
    if k is not None and k.numerator == 1:
        return Root(base, num(Fraction(k.denominator)))
    return Pow(base, exp)


def geometric_expr(g: Geometric, n: Sym) -> Expr:
    """``c r^n`` as it is written."""
    power: Expr = Pow(g.r, n)
    c = rational_value(g.c)
    if c is None or c > 0:
        return power if c == 1 else mul(g.c, power)
    return Neg(power) if c == -1 else Neg(mul(num(-c), power))


@dataclass(frozen=True, slots=True)
class PowerForm:
    """``\\frac{c}{n^p}``."""

    c: Expr
    p: Expr
    visible: bool


def power_form(a: Expr, n: Sym) -> PowerForm | None:
    if a.free_of(n):
        return None
    found = factors_of(a)
    if found is None:
        return None
    coef, factors = found
    front: list[Expr] = [num(coef)]
    p: Expr | None = None
    for base, exp in factors:
        if not exp.free_of(n):
            return None
        if base == n and p is None:
            p = tidy_term(neg(exp))
        elif base.free_of(n):
            front.append(_power(base, exp))
        else:
            return None
    if p is None:
        return None
    c = tidy_term(mul(*front))
    places = [node for _, node in a.walk() if node == n]
    return PowerForm(c, p, len(places) == 1)


def over_power(c: Expr, n: Sym, p: Expr) -> Expr:
    """``\\frac{c}{n^p}``, or ``c n^{-p}`` for a negative ``p``."""
    v = rational_value(p)
    if v == 0:
        return c
    if v is not None and v < 0:
        power = _power(n, num(-v))
        return power if c == Int(1) else mul(c, power)
    below = _power(n, p)
    if isinstance(c, (Frac, Rat)) and (q := rational_value(c)) is not None:
        size = Frac(num(Fraction(abs(q.numerator))), mul(num(Fraction(q.denominator)), below))
        return Neg(size) if q < 0 else size
    if isinstance(c, Frac):
        return Frac(c.num, mul(c.den, below))
    if isinstance(c, Neg):
        return Neg(over_power(c.arg, n, p))
    return Frac(c, below)


# -- signs -------------------------------------------------------------------------------------
def with_signs(a: Expr, n: Sym) -> Expr:
    """``\\cos(n\\pi)`` as ``(-1)^n`` and ``\\sin\\frac{(2n+1)\\pi}{2}`` too;
    ``\\sin(n\\pi)`` is 0."""
    if isinstance(a, Apply) and a.fn in ("sin", "cos") and not a.free_of(n):
        turns = linear(normalize(Frac(a.args[0], PI), CANCEL), n)
        if turns is not None and turns[0].denominator == 1:
            place = turns[1] if a.fn == "cos" else turns[1] - Fraction(1, 2)
            if place.denominator == 2:
                return Int(0)
            if place.denominator == 1:
                sign: Expr = Pow(Int(-1), n) if turns[0] % 2 else Int(1)
                return neg(sign) if place % 2 else sign
    kids = a.children()
    new = tuple(with_signs(c, n) for c in kids)
    return a if new == kids else a.rebuild(new)


def size_of(a: Expr, n: Sym) -> Expr:
    """``|a_n|`` with the signs ``(-1)^{\\dots}`` and minus signs left out;
    the other factors keep an absolute value when they are not positive for
    the first few ``n``."""
    return _join(_sizes(a, n))


def _join(e: Expr) -> Expr:
    if isinstance(e, Mul):
        kept = [f for f in e.factors if f != Int(1)]
        return mul(*kept) if kept else Int(1)
    return e


def _sizes(a: Expr, n: Sym) -> Expr:
    if isinstance(a, Neg):
        return _sizes(a.arg, n)
    if isinstance(a, Mul):
        return _join(Mul(tuple(_sizes(f, n) for f in a.factors)))
    if isinstance(a, Frac):
        return Frac(_sizes(a.num, n), _sizes(a.den, n))
    v = rational_value(a)
    if v is not None:
        return num(abs(v))
    if isinstance(a, Pow):
        base = rational_value(a.base)
        if base is not None and base < 0:
            return Int(1) if base == -1 else Pow(num(-base), a.exp)
        if isinstance(a.base, (Neg, Mul, Frac)):
            inner = _sizes(a.base, n)
            if inner != a.base and not (isinstance(inner, Apply) and inner.fn == "abs"):
                return Int(1) if inner == Int(1) else Pow(inner, a.exp)
    signs = {sign_at(a, n, k) for k in range(20, 26)}
    if signs == {1} or (signs <= {0, 1} and None not in signs and _is_square(a)):
        return a
    if isinstance(a, Apply) and a.fn == "abs":
        return a
    if signs == {-1} and isinstance(a, Add):
        return normalize(Neg(a), COMBINED)
    return Apply("abs", (a,))


def _is_square(a: Expr) -> bool:
    k = rational_value(a.exp) if isinstance(a, Pow) else None
    return k is not None and k.denominator == 1 and k % 2 == 0


# -- quotients and roots -------------------------------------------------------------------------
def gathered_powers(e: Expr, n: Sym) -> Expr:
    """``n^n (n+1)^{-n}`` as ``\\left(\\frac{n}{n+1}\\right)^n``: the powers
    with a multiple of ``n`` in the exponent put together."""
    found = factors_of(e)
    if found is None:
        return e
    coef, factors = found
    slopes = [
        line[0]
        for base, exp in factors
        if not base.free_of(n) and not exp.free_of(n) and (line := linear(exp, n)) is not None
    ]
    if not slopes:
        return e
    unit = _unit(slopes)
    above: list[Expr] = []
    below: list[Expr] = []
    fixed: list[Factor] = []
    others: list[Factor] = []
    for base, exp in factors:
        line = linear(exp, n)
        if exp.free_of(n):
            fixed.append((base, exp))
        elif line is None or base.free_of(n):
            others.append((base, exp))
        else:
            side = above if line[0] > 0 else below
            side.append(_power(base, num(abs(line[0]) / unit)))
            fixed.append((base, num(line[1])))
    rest = tidy_term(mul(num(coef), *(_power(b, x) for b, x in (*fixed, *others))))
    top, low = (mul(*side) if side else Int(1) for side in (above, below))
    base = tidy_term(top if low == Int(1) else Frac(top, low))
    whole = Pow(base, tidy_term(mul(num(unit), n)))
    if rest == Int(1):
        return whole
    if isinstance(rest, Frac):
        return Frac(whole if rest.num == Int(1) else mul(rest.num, whole), rest.den)
    return mul(rest, whole)


def _unit(slopes: list[Fraction]) -> Fraction:
    """The largest number that all are whole multiples of."""
    d = lcm(*(s.denominator for s in slopes))
    return Fraction(gcd(*(abs(int(s * d)) for s in slopes)), d)


def neighbour_quotient(a: Expr, n: Sym) -> Expr:
    """``\\frac{a_{n+1}}{a_n}``, simplified."""
    return gathered_powers(tidy_term(Frac(_split_off(next_term(a, n), a, n), a)), n)


def _split_off(b: Expr, a: Expr, n: Sym) -> Expr:
    """``b = a_{n+1}`` written with the products and binomial coefficients of
    ``a_n``: ``\\prod_{k=1}^{n+1} f(k) = f(n+1) \\prod_{k=1}^{n} f(k)`` and
    ``\\binom{\\alpha}{n+1} = \\binom{\\alpha}{n} \\frac{\\alpha-n}{n+1}``."""
    new: dict[Expr, Expr] = {}
    for _, e in a.walk():
        after = next_term(e, n)
        if isinstance(e, Product) and not e.upper.free_of(n) and e.lower.free_of(n):
            line = linear(e.upper, n)
            if line is None or line[0].denominator != 1 or not 0 < line[0] <= MAX_NEW:
                continue
            tops = (tidy_term(add(e.upper, Int(i + 1))) for i in range(int(line[0])))
            new[after] = mul(e, *(tidy_term(substitute(e.expr, {e.var: t})) for t in tops))
        elif isinstance(e, Apply) and e.fn == "binomial" and e.args[0].free_of(n):
            top, low = e.args
            if linear(low, n) is None or difference(after.children()[1], low) != 1:
                continue
            step = Frac(tidy_term(add(top, neg(low))), tidy_term(add(low, Int(1))))
            new[after] = mul(e, step)
            new[Apply("abs", (after,))] = mul(size_of(step, n), Apply("abs", (e,)))
    return substitute(b, new) if new else b


MAX_NEW: Final = 4
"""The most new factors of a product from one term to the next."""


def without_binomials(e: Expr, n: Sym) -> Expr:
    """``\\frac{(n+1)(n+2)}{2}`` for ``\\binom{n+2}{2}`` and ``\\binom{n+2}{n}``."""
    if isinstance(e, Apply) and e.fn == "binomial" and not e.free_of(n):
        top, low = e.args
        other = tidy_term(add(top, neg(low)))
        found = polynomial_binomial(Apply("binomial", (top, other)) if other.free_of(n) else e)
        return e if found is None else found
    kids = e.children()
    new = tuple(without_binomials(c, n) for c in kids)
    return e if new == kids else e.rebuild(new)


def nth_root(a: Expr, n: Sym) -> Expr | None:
    """``\\sqrt[n]{a_n}`` for a product of powers whose exponents are
    multiples of ``n``, with roots of what is left."""
    found = factors_of(a)
    if found is None:
        return None
    coef, factors = found
    if coef <= 0:
        return None
    parts: list[Expr] = []
    left: list[Expr] = [] if coef == 1 else [num(coef)]
    for base, exp in factors:
        if exp.free_of(n):
            left.append(_power(base, exp))
            continue
        share = tidy_term(Frac(exp, n))
        line = linear(exp, n)
        if line is not None:
            parts.append(_power(base, num(line[0])))
            if line[1]:
                left.append(_power(base, num(line[1])))
        elif isinstance(share, (Frac, Add)):
            return None
        else:
            parts.append(_power(base, share))
    if not parts:
        return None
    root = gathered_powers(tidy_term(mul(*parts)), n)
    if left:
        rest = tidy_term(mul(*left))
        if rest != Int(1):
            root = mul(root, Root(rest, n))
    return root


def has_power_of(a: Expr, n: Sym) -> bool:
    """A number to a power with ``n`` in it, a factorial, or a product up to
    ``n`` such as ``\\prod_{k=1}^{n} 3k``."""
    return has_combinatorial(a) or any(
        (isinstance(e, Pow) and not e.exp.free_of(n))
        or (isinstance(e, Product) and not e.upper.free_of(n))
        for _, e in a.walk()
    )


__all__ = [
    "INF",
    "PI",
    "Geometric",
    "PowerForm",
    "factors_of",
    "gathered_powers",
    "geometric",
    "geometric_expr",
    "has_power_of",
    "linear",
    "neighbour_quotient",
    "next_term",
    "nth_root",
    "number_expr",
    "over_power",
    "power_form",
    "size_of",
    "tidy_term",
    "with_signs",
    "without_binomials",
]
