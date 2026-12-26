"""How functions of ``z`` and sequences are written."""

from __future__ import annotations

from fractions import Fraction
from math import gcd, lcm

from incal.algebra.terms import expand, place_of
from incal.core.rules import Context
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Const, Expr, Frac, Int, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.solvers.laplace.common import Work, facing, power, split_constant
from incal.solvers.laplace.forms import factors_of, first_positive
from incal.solvers.laplace.fractions import (
    Rational,
    divided,
    gone,
    polynomial,
    read_fraction,
    written,
)
from incal.solvers.odes.common import neat, over_one_line, terms_of
from incal.solvers.z.common import ONE, ZERO, E, depends, minus, product, quotient, tidy, total
from incal.verify.transform_terms import Reader


def size(e: Expr) -> int:
    return sum(1 for _ in e.walk())


def settled(v: Expr, z: Sym) -> Expr:
    """A function of ``z``: ``\\frac{z(2z - 1)}{2(z^2 - z + 1)}``"""
    return arranged(_settled(v, z), z)


def arranged(e: Expr, z: Sym) -> Expr:
    """``\\frac{\\sqrt 3z}{2}`` for ``\\frac{z\\sqrt 3}{2}``, ``az\\sin b``, ``e^{-2}`` for
    ``\\frac{1}{e^2}``"""
    children = e.children()
    new = tuple(arranged(c, z) for c in children)
    e = e if new == children else e.rebuild(new)
    if isinstance(e, Frac) and e.num == ONE:
        if e.den == E:
            return Pow(E, Int(-1))
        if isinstance(e.den, Pow) and e.den.base == E:
            return Pow(E, tidy(minus(e.den.exp)))
    if isinstance(e, Mul):
        ranked = sorted(e.factors, key=lambda x: _rank(x, z))
        if ranked != list(e.factors):
            return Mul(tuple(ranked), e.meta)
    return e


def _rank(x: Expr, z: Sym) -> tuple[int, str]:
    base = x.base if isinstance(x, Pow) and not isinstance(x.base, Add) else x
    if rational_value(base) is not None and rational_value(x) is not None:
        return 0, ""
    if isinstance(x, Root) and not free_letters(x):
        return 1, ""
    if base == E and isinstance(x, Pow) and free_letters(x.exp) and not depends(x, z):
        return 4, ""  # Tze^{-aT}
    if isinstance(base, (Sym, Const)) and base != z:
        return 2, place_of(base.name) if isinstance(base, Sym) else ""
    if base == z:
        return 3, ""
    if isinstance(base, Apply) and not depends(base, z):
        return 4, ""
    return 5, ""


def _settled(v: Expr, z: Sym) -> Expr:
    if isinstance(v, Add):
        return total(*(_settled(x, z) for x in v.terms))
    if isinstance(v, Neg):
        return minus(_settled(v.arg, z))
    if not _is_rational(v, z):
        return _around(v, z)
    if not free_letters(v) - {z}:
        found = rational(v, z)
        if found is not None:
            return found
    out = facing(neat(v), z)
    if _has_inner_fraction(out, z):
        other = facing(quotient(*over_one_line(out)), z)
        if not _has_inner_fraction(other, z):
            out = other
    whole = _with_powers_out(out, z)
    return whole if whole is not None and size(whole) <= size(out) else out


def _with_powers_out(v: Expr, z: Sym) -> Expr | None:
    """``z(z\\cos b - 1)`` for ``z^2\\cos b - z`` above the line"""
    above, below = (v.num, v.den) if isinstance(v, Frac) else (v, ONE)
    p = polynomial(above, z, Reader(z, ()))
    if not p:
        return None
    low = next(k for k, c in enumerate(p) if not gone(c))
    lead = p[-1]
    ratios = [neat(quotient(c, lead)) for c in p[low:]]
    front = ONE
    alike = all(rational_value(c) is not None for c in ratios)
    if alike and not free_letters(lead) and rational_value(lead) is None and len(ratios) > 1:
        p, front = [*p[:low], *ratios], lead  # \sqrt2 z(z - 1)
    inner = facing(written(p[low:], z), z)
    inner, sign = first_positive(inner)
    out = quotient(product(front, power(z, Int(low)), inner), below)
    return minus(out) if sign else out


def _is_rational(v: Expr, z: Sym) -> bool:
    return not any(
        (isinstance(x, Apply) and depends(x, z)) or (isinstance(x, Pow) and depends(x.exp, z))
        for _, x in v.walk()
    )


def _around(v: Expr, z: Sym) -> Expr:
    """``z e^{1/z}``: a rational factor next to functions of ``z``"""
    if not isinstance(v, (Mul, Frac)):
        return _inside(v, z)
    above, below = (v.num, v.den) if isinstance(v, Frac) else (v, ONE)
    plain = [x for x in factors_of(above) if _is_rational(x, z)]
    other = [x for x in factors_of(above) if not _is_rational(x, z)]
    if not _is_rational(below, z):
        return tidy(v)
    front = settled(quotient(product(*plain), below), z)
    return tidy(product(front, *(_inside(x, z) for x in other)))


def _inside(e: Expr, z: Sym) -> Expr:
    """``\\ln\\frac{z}{z-2}``: what stands inside of a function"""
    if isinstance(e, Apply):
        return e.rebuild(tuple(settled(x, z) for x in e.args))
    if isinstance(e, Pow) and depends(e.exp, z):
        return Pow(e.base, settled(e.exp, z))
    return e


def rational(v: Expr, z: Sym) -> Expr | None:
    """A quotient of polynomials with numbers. Below the line stand factors like
    ``z - \\frac12``, so that one sees the poles; above the line stand whole numbers."""
    r = read_fraction(Work(z, z, Context(variable=z)), v)
    if r is None or any(rational_value(c) is None for c in (*r.top, r.lead)):
        return None
    if not r.top:
        return ZERO
    top = list(r.top)
    factors = []
    for f in r.factors:
        times = f.times
        while times:
            q, rest = divided(top, f.coefficients())
            if rest:
                break
            top, times = q, times - 1
        if times:
            factors.append(power(facing(written(f.coefficients(), z), z), Int(times)))
    return _over(Rational(top, r.lead), factors, z)


def _over(r: Rational, below: list[Expr], z: Sym) -> Expr:
    values = [(rational_value(c) or Fraction(0)) / (rational_value(r.lead) or 1) for c in r.top]
    low = next(k for k, c in enumerate(values) if c)
    values = values[low:]
    unit = Fraction(
        gcd(*(abs(c.numerator) for c in values if c)), lcm(*(c.denominator for c in values))
    )
    sign = values[-1] < 0
    inner = written([num(c / unit * (-1 if sign else 1)) for c in values], z)
    power_ = power(z, Int(low))
    if inner == ONE or not isinstance(inner, Add):
        above = product(Int(unit.numerator), inner, power_)
    else:
        above = product(Int(unit.numerator), power_, inner)
    out = quotient(above, product(Int(unit.denominator), *below))
    return minus(out) if sign else out


def _has_inner_fraction(e: Expr, z: Sym) -> bool:
    """A fraction inside a sum that has ``z``: ``z(z - \\frac12)``"""
    return any(
        isinstance(x, Add) and depends(x, z) and any(isinstance(y, Frac) for _, y in x.walk())
        for _, x in e.walk()
    )


def one_function(v: Expr, z: Sym) -> Expr:
    """``\\frac{2z^2}{(z-1)^3}`` for ``\\frac{z(z+1)}{(z-1)^3} + \\frac{z}{(z-1)^2}``: one
    fraction when it is not longer than the sum"""
    if not isinstance(v, Add):
        if not _is_rational(v, z) and any(isinstance(x, Add) for x in _tops(v)):
            v = tidy(expand(v))
        if not isinstance(v, Add):
            return settled(v, z)
    if not _is_rational(v, z):
        return _by_function(v, z)
    parts = _like(v, z)
    apart = total(*(settled(x, z) for x in parts))
    if not isinstance(apart, Add):
        return apart
    whole = settled(quotient(*over_one_line(apart)), z)
    return whole if size(whole) <= size(apart) + 1 else apart


def _tops(v: Expr) -> tuple[Expr, ...]:
    return factors_of(v.num if isinstance(v, Frac) else v)


def _by_function(v: Add, z: Sym) -> Expr:
    """``z - z(z-1)\\ln\\frac{z}{z-1}``: one factor for every logarithm and exponential"""
    out: list[tuple[Expr, list[Expr]]] = []
    for x in terms_of(expand(v)):
        above, below = (x.num, x.den) if isinstance(x, Frac) else (x, ONE)
        above, sign = (above.arg, True) if isinstance(above, Neg) else (above, False)
        functions = [y for y in factors_of(above) if not _is_rational(y, z)]
        if not _is_rational(below, z):
            return tidy(v)
        rest = quotient(product(*(y for y in factors_of(above) if y not in functions)), below)
        front = minus(rest) if sign else rest
        g = product(*functions)
        for h, fronts in out:
            if g == h:
                fronts.append(front)
                break
        else:
            out.append((g, [front]))
    terms = []
    for g, fronts in out:
        front = settled(tidy(total(*fronts)), z)
        whole = settled(quotient(*over_one_line(front)), z) if isinstance(front, Add) else front
        terms.append(tidy(product(whole, g)))
    return total(*terms)


def _like(v: Add, z: Sym) -> list[Expr]:
    """``\\frac{3z}{z-1}`` for ``\\frac{z}{z-1} + \\frac{2z}{z-1}``"""
    out: list[tuple[Expr, Expr]] = []
    for x in v.terms:
        c, g = split_constant(x, z)
        for i, (d, h) in enumerate(out):
            if g == h:
                out[i] = (neat(total(d, c)), h)
                break
        else:
            out.append((c, g))
    return [product(c, g) for c, g in out if c != ZERO]


__all__ = ["one_function", "rational", "settled", "size"]
