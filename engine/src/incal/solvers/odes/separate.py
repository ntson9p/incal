r"""``g(x, y) = h(x) \cdot k(y)``: reading an expression as such a product."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import simplified
from incal.algebra.terms import expand, is_positive
from incal.ir.build import PI, frac, num, power
from incal.ir.nodes import (
    Add,
    Apply,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    E,
    evaluated,
    factors_of,
    linear_in,
    minus,
    neat,
    over_one_line,
    product,
    quotient,
    same,
    total,
    whole_number,
)

PLACES: Final[tuple[Expr, ...]] = (
    ZERO,
    ONE,
    Int(2),
    num(-1),
    frac(PI, Int(4)),
    frac(ONE, Int(2)),
    Int(3),
)
"""Where one variable is put when an expression does not come apart as it is written."""

Pair = tuple[Expr, Expr]


def separate(g: Expr, x: Sym, y: Sym) -> Pair | None:
    """``(h, k)`` with ``g = h(x) k(y)``; numbers and other letters are in ``h``."""
    found = _split(g, x, y)
    if found is None:
        for way in (closed_form, simplified):
            found = found or _split(way(g), x, y)
    found = found or _by_places(g, x, y)
    return None if found is None else _numbers_left(found, y)


def is_product(g: Expr, x: Sym, y: Sym) -> bool:
    """``g`` can be read as ``h(x) k(y)`` in the form in which it is written."""
    return _split(g, x, y) is not None


def mixed_root(g: Expr, x: Sym, y: Sym) -> Expr | None:
    """``\\sqrt{xy}``, which is ``\\sqrt x \\sqrt y`` only for ``x, y \\ge 0``"""
    for _, n in g.walk():
        inside = n.radicand if isinstance(n, Root) else n.base if isinstance(n, Pow) else None
        if inside is None or inside.free_of(x) or inside.free_of(y):
            continue
        exponent = _exponent(n)
        if exponent is None or exponent.denominator % 2 == 0:
            return n
        if isinstance(n, Pow) and exponent.denominator > 1:
            return n
    return None


def has_even_root(e: Expr, x: Sym) -> bool:
    """``\\sqrt x`` or ``x^{\\frac{3}{2}}``, which have no value for ``x < 0``"""
    powers = [_exponent(n) for _, n in e.walk() if not n.free_of(x)]
    return any(k is not None and k.denominator % 2 == 0 for k in powers)


def where_real(e: Expr, x: Sym) -> Expr | None:
    """``x > -1`` for ``\\frac{1}{\\sqrt{x + 1}}``, ``|x| < 1`` for ``\\sqrt{1 - x^2}``, nothing for
    ``\\sqrt{x^2 + 1}``, and ``x > 0`` when the roots do not say more."""
    always = False
    for _, n in e.walk():
        k = None if n.free_of(x) else _exponent(n)
        if k is None or k.denominator % 2:
            continue
        inside = n.radicand if isinstance(n, Root) else n.base if isinstance(n, Pow) else ZERO
        if is_positive(inside):
            always = True
            continue
        whole = expand(inside)
        found = _bound(whole, x)
        if found is not None:
            return found
        letter = Sym("square#x")
        found = _bound(substitute(whole, {Pow(x, Int(2)): letter}), letter)
        if found is not None:  # x^2 > 4
            end = rational_value(found.rhs)
            if end is not None and end > 0:
                return type(found)(
                    Apply("abs", (x,)), closed_form(Root(num(end))) or Root(num(end))
                )
        return Gt(x, ZERO)
    return None if always else Gt(x, ZERO)


def _bound(e: Expr, x: Sym) -> Gt | Lt | None:
    """``x > -\\frac{b}{a}`` for ``ax + b > 0``"""
    line = linear_in(e, x)
    a, b = (None, None) if line is None else map(rational_value, line)
    if not a or b is None:
        return None
    return Gt(x, num(-b / a)) if a > 0 else Lt(x, num(-b / a))


def _exponent(n: Expr) -> Fraction | None:
    if isinstance(n, Pow):
        return rational_value(n.exp)
    index = rational_value(n.index) if isinstance(n, Root) else None
    return 1 / index if index else None


def _split(e: Expr, x: Sym, y: Sym) -> Pair | None:
    if e.free_of(y):
        return e, ONE
    if e.free_of(x):
        return ONE, e
    if isinstance(e, Neg):
        inner = _split(e.arg, x, y)
        return None if inner is None else (minus(inner[0]), inner[1])
    if isinstance(e, Add):
        return _split_sum([_split(t, x, y) for t in e.terms], y)
    if isinstance(e, Mul):
        return _together([_split(f, x, y) for f in e.factors])
    if isinstance(e, Frac):
        above, below = _split(e.num, x, y), _split(e.den, x, y)
        if above is None or below is None:
            return None
        return quotient(above[0], below[0]), quotient(above[1], below[1])
    if isinstance(e, Pow):
        return _split_power(e, x, y)
    if isinstance(e, Apply) and e.fn == "exp":
        return _split_exponent(E, e.args[0], x, y)
    if isinstance(e, Root):
        inner = _split(e.radicand, x, y)
        if inner is None or not (e.index.free_of(x) and e.index.free_of(y)):
            return None
        h, k = inner
        return _root(h, e.index), _root(k, e.index)
    return None


def _root(e: Expr, index: Expr) -> Expr:
    """``\\frac{1}{\\sqrt x}`` for ``\\sqrt{\\frac{1}{x}}``: both have values for the same ``x``."""
    if isinstance(e, Frac) and is_positive(e.num):
        above = ONE if e.num == ONE else Root(e.num, index)
        return Frac(above, Root(e.den, index))
    n = rational_value(e.exp) if isinstance(e, Pow) and rational_value(index) == 2 else None
    if isinstance(e, Pow) and n is not None and n > 0 and n % 2 == 0:  # \\sqrt{x^2} = |x|
        size = e.base if is_positive(e.base) else Apply("abs", (e.base,))
        return size if n == 2 else Pow(size, num(n / 2))
    return ONE if e == ONE else Root(e, index)


def _split_sum(parts: Sequence[Pair | None], y: Sym) -> Pair | None:
    """``x - xy^2 = x(1 - y^2)`` and ``y^2\\cos x + y^2 = (\\cos x + 1)y^2``"""
    known = [_numbers_left(p, y) for p in parts if p is not None]
    if len(known) != len(parts):
        return None
    if all(k == known[0][1] for _, k in known):
        return total(*(h for h, _ in known)), known[0][1]
    ratios = [neat(quotient(h, known[0][0])) for h, _ in known]
    if any(rational_value(r) is None for r in ratios):
        return None
    return known[0][0], total(*(product(r, k) for r, (_, k) in zip(ratios, known, strict=True)))


def _split_power(e: Pow, x: Sym, y: Sym) -> Pair | None:
    if e.exp.free_of(x) and e.exp.free_of(y):
        inner = _split(e.base, x, y)
        return None if inner is None else (Pow(inner[0], e.exp), Pow(inner[1], e.exp))
    if e.base.free_of(x) and e.base.free_of(y):
        return _split_exponent(e.base, e.exp, x, y)
    return None


def _split_exponent(base: Expr, u: Expr, x: Sym, y: Sym) -> Pair | None:
    """``e^{x - y} = e^x \\cdot e^{-y}``"""
    if isinstance(u, Neg) and isinstance(u.arg, Add):
        u = minus(u.arg)
    if not isinstance(u, Add) or any(not (t.free_of(x) or t.free_of(y)) for t in u.terms):
        return None
    with_y = [t for t in u.terms if not t.free_of(y)]
    others = [t for t in u.terms if t.free_of(y)]
    return power(base, total(*others)), power(base, total(*with_y))


def _together(parts: Sequence[Pair | None]) -> Pair | None:
    known = [p for p in parts if p is not None]
    if len(known) != len(parts):
        return None
    return product(*(h for h, _ in known)), product(*(k for _, k in known))


def _by_places(g: Expr, x: Sym, y: Sym) -> Pair | None:
    """``g(x, y) = \\frac{g(x, y_0) g(x_0, y)}{g(x_0, y_0)}`` for a product."""
    for y0 in PLACES:
        h = _value(g, y, y0)
        if not _is_good(h, x):
            continue
        for x0 in PLACES:
            scale = _value(h, x, x0)
            if not _is_good(scale, x):
                continue
            k = neat(quotient(_value(g, x, x0), scale))
            return (h, k) if _is_good(k, y) and same(g, product(h, k)) else None
        return None
    return None


def _value(g: Expr, v: Sym, at: Expr) -> Expr:
    return neat(evaluated(substitute(g, {v: at})))


def _is_good(e: Expr, v: Sym) -> bool:
    """Not 0 and without a division by 0."""
    if any(isinstance(n, Frac) and same(n.den, ZERO) for _, n in e.walk()):
        return False
    return not same(e, ZERO)


def _numbers_left(pair: Pair, y: Sym) -> Pair:
    """Factors without ``y`` belong to ``h``: ``y' = 3y \\cdot x`` gives ``3x``."""
    h, k = pair
    outside, inside = _constant_factor(k, y)
    return neat(product(outside, h)), _own_factor(neat(inside), y)


def _own_factor(k: Expr, y: Sym) -> Expr:
    """``y(\\ln y - 1)`` for ``y\\ln y - y``, and ``-\\frac{y^2}{1 + y}`` for ``\\frac{y}{1 + y} -
    y``"""
    if isinstance(k, Add) and any(isinstance(n, Frac) and not n.den.free_of(y) for n in k.terms):
        above, below = over_one_line(k)
        above = neat(expand(above))
        k = k if isinstance(above, Add) else neat(quotient(above, below))
    if not isinstance(k, Add) or not all(y in _written_factors(t) for t in k.terms):
        return k
    return product(y, total(*(neat(quotient(t, y)) for t in k.terms)))


def _written_factors(t: Expr) -> tuple[Expr, ...]:
    """The factors, with ``y`` for ``y^2``."""
    if isinstance(t, Neg):
        return _written_factors(t.arg)
    if isinstance(t, Frac):
        return _written_factors(t.num) if not t.den.free_symbols() else ()
    whole = [f.base for f in factors_of(t) if isinstance(f, Pow) and (whole_number(f.exp) or 0) > 0]
    return (*factors_of(t), *whole)


def _constant_factor(k: Expr, y: Sym) -> Pair:
    if k.free_of(y):
        return k, ONE
    if isinstance(k, Neg):
        c, rest = _constant_factor(k.arg, y)
        return minus(c), rest
    if isinstance(k, Mul):
        parts = [_constant_factor(f, y) for f in k.factors]
        return product(*(c for c, _ in parts)), product(*(r for _, r in parts))
    if isinstance(k, Frac):
        (a, above), (b, below) = _constant_factor(k.num, y), _constant_factor(k.den, y)
        return quotient(a, b), quotient(above, below)
    under = k.radicand if isinstance(k, Root) else None
    if isinstance(k, Root) and isinstance(under, Frac) and is_positive(under.num):
        return Root(under.num, k.index), Frac(ONE, Root(under.den, k.index))
    return ONE, k


__all__ = ["has_even_root", "is_product", "mixed_root", "separate", "where_real"]
