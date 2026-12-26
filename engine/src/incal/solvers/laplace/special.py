r"""Rows of the longer tables: transforms of functions that are not sums of the basic
ones. Each value is checked with a quadrature of the defining integral.

==================================  ====================================================
``\operatorname{erf}(c\sqrt{t})``   ``\frac{c}{s\sqrt{s+c^2}}``
``\operatorname{erfc}(c/\sqrt{t})`` ``\frac{e^{-2c\sqrt{s}}}{s}``
``\operatorname{erf}(ct)``          ``\frac{e^{s^2/(4c^2)}\operatorname{erfc}(s/(2c))}{s}``
``\operatorname{Si}(ct)``           ``\frac{\arctan(c/s)}{s}``
``\ln(ct)``                         ``-\frac{\ln(s/c)+\gamma}{s}``
``e^{-ct^2}``                       ``\frac{\sqrt\pi e^{s^2/(4c)}\operatorname{erfc}(s/(2\sqrt c))}{2\sqrt c}``
``\frac{1}{t+a}``                   ``-e^{as}\operatorname{Ei}(-as)``
``\frac{\cos(c\sqrt t)}{\sqrt t}``  ``\sqrt{\frac{\pi}{s}}e^{-c^2/(4s)}``
``\sin(c\sqrt t)``                  ``\frac{c\sqrt\pi e^{-c^2/(4s)}}{2s^{3/2}}``
``\frac{e^{-c/t}}{\sqrt t}``        ``\sqrt{\frac{\pi}{s}}e^{-2\sqrt{cs}}``
``\frac{e^{-c/t}}{t\sqrt t}``       ``\sqrt{\frac{\pi}{c}}e^{-2\sqrt{cs}}``
``J_n(ct)``                         ``\frac{(\sqrt{s^2+c^2}-s)^n}{c^n\sqrt{s^2+c^2}}``
``\frac{J_n(ct)}{t}``               ``\frac{(\sqrt{s^2+c^2}-s)^n}{nc^n}``
``J_0(c\sqrt t)``                   ``\frac{e^{-c^2/(4s)}}{s}``
==================================  ====================================================
"""  # noqa: E501 - a table

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Pow, Root
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    E,
    Work,
    factors_of,
    is_letter_free,
    minus,
    product,
    quotient,
    root,
    split_constant,
    square,
    tidy,
    total,
)
from incal.solvers.laplace.table import single
from incal.verify.constants import UnsupportedError

HALF: Final = Fraction(1, 2)
EULER: Final = Const(ConstKind.EULER)


def special(w: Work, p: Expr, g: Expr) -> Expr | None:
    """The transform of ``t^p g(t)``."""
    q = rational_value(p)
    if q is None:
        return None
    if isinstance(g, Apply) and len(g.args) == 1:
        return _function(w, q, g)
    if isinstance(g, Apply) and g.fn == "besselj" and g.args[0].free_of(w.t):
        return _bessel(w, q, *g.args)
    if isinstance(g, Pow) and g.base == E:
        return _exponential(w, q, g.exp)
    if isinstance(g, Frac) and g.num == ONE and q in (0, 1):
        return _reciprocal(w, q, g.den)
    return None


def letters_under_roots(w: Work, f: Expr) -> None:
    """``\\sqrt{at}`` needs ``a > 0``."""
    for _, n in f.walk():
        inside = n.radicand if isinstance(n, Root) else None
        if isinstance(n, Pow) and (rational_value(n.exp) or Fraction(0)).denominator == 2:
            inside = n.base
        if inside is None or inside.free_of(w.t):
            continue
        c, _ = split_constant(inside, w.t)
        if not is_letter_free(c):
            w.is_positive(c)


def _inside(w: Work, u: Expr) -> tuple[Expr, Fraction] | None:
    """``u = c t^p``"""
    x = single(w, u)
    if x is None or x.rate != ZERO or x.wave or x.start is not None:
        return None
    p = rational_value(x.p)
    return None if p is None else (x.c, p)


def _function(w: Work, q: Fraction, g: Apply) -> Expr | None:
    s = w.s
    found = _inside(w, g.args[0])
    if found is None:
        return None
    c, p = found
    if p == HALF and g.fn in ("sin", "cos", "sinh", "cosh"):
        return _wave_of_root(w, q, g.fn, c)
    if q != 0 or not w.is_positive(minus(c) if g.fn == "Ei" else c):
        return None
    angle = Apply("arctan", (quotient(c, s),))
    match g.fn, p:
        case "erf", Fraction(numerator=1, denominator=2):
            return quotient(c, product(s, root(tidy(total(s, square(c))))))
        case "erfc", Fraction(numerator=-1, denominator=2):
            return quotient(Pow(E, tidy(minus(product(Int(2), c, root(s))))), s)
        case "erf", Fraction(numerator=1, denominator=1):
            return quotient(_bell(c, s), s)
        case "Si", Fraction(numerator=1, denominator=1):
            return quotient(angle, s)
        case "Ci", Fraction(numerator=1, denominator=1):
            ratio = tidy(quotient(total(Pow(s, Int(2)), square(c)), square(c)))
            return minus(quotient(Apply("ln", (ratio,)), product(Int(2), s)))
        case "Ei", Fraction(numerator=1, denominator=1):
            ratio = tidy(quotient(total(s, minus(c)), minus(c)))
            return minus(quotient(Apply("ln", (ratio,)), s))
        case "ln", Fraction(numerator=1, denominator=1):
            log = Apply("ln", (tidy(quotient(s, c)),))
            return minus(quotient(total(log, EULER), s))
        case _:
            return None


def _bessel(w: Work, q: Fraction, n: Expr, u: Expr) -> Expr | None:
    s = w.s
    found = _inside(w, u)
    if found is None or not w.is_positive(found[0]):
        return None
    c, p = found
    order = rational_value(n)
    if order is None and not w.is_positive(n):
        return None
    if p == HALF and q == 0 and order == 0:
        up = tidy(minus(quotient(square(c), product(Int(4), s))))
        return quotient(Pow(E, up), s)
    if p != 1 or q not in (0, -1):
        return None
    if order is not None and (order < 0 or (order == 0 and q == -1)):
        return None
    wide = root(tidy(total(Pow(s, Int(2)), square(c))))
    top = ONE if order == 0 else tidy(Pow(total(wide, minus(s)), n))
    front = ONE if order == 0 else tidy(Pow(c, n))
    return quotient(top, tidy(product(front, wide)) if q == 0 else tidy(product(n, front)))


def _bell(c: Expr, s: Expr) -> Expr:
    """``e^{s^2/(4c^2)}\\operatorname{erfc}(s/(2c))``"""
    up = tidy(quotient(Pow(s, Int(2)), product(Int(4), square(c))))
    return product(Pow(E, up), Apply("erfc", (tidy(quotient(s, product(Int(2), c))),)))


def _wave_of_root(w: Work, q: Fraction, fn: str, c: Expr) -> Expr | None:
    s = w.s
    up = tidy(quotient(square(c), product(Int(4), s)))
    e = Pow(E, up if fn in ("sinh", "cosh") else minus(up))
    if fn in ("cos", "cosh") and q == -HALF:
        return product(root(quotient(PI, s)), e)
    if fn in ("sin", "sinh") and q == 0:
        below = product(Int(2), Pow(s, num(Fraction(3, 2))))
        return tidy(quotient(product(c, root(PI), e), below))
    return None


def _exponential(w: Work, q: Fraction, u: Expr) -> Expr | None:
    s = w.s
    found = _inside(w, u)
    if found is None:
        return None
    c, p = tidy(minus(found[0])), found[1]
    if not w.is_positive(c):
        return None
    if p == 2 and q == 0:
        width = positive_root(c)
        return tidy(quotient(product(root(PI), _bell(width, s)), product(Int(2), width)))
    if p == -1 and q == -HALF:
        return product(root(quotient(PI, s)), Pow(E, _root_exponent(c, s)))
    if p == -1 and q == -3 * HALF:
        return product(root(PI), quotient(ONE, positive_root(c)), Pow(E, _root_exponent(c, s)))
    return None


def _root_exponent(c: Expr, s: Expr) -> Expr:
    """``-2\\sqrt{cs}``"""
    return tidy(minus(product(Int(2), positive_root(c), root(s))))


def positive_root(c: Expr) -> Expr:
    """``\\frac{a}{2}`` for ``\\frac{a^2}{4}`` and ``a > 0``"""
    if isinstance(c, Frac):
        return tidy(quotient(positive_root(c.num), positive_root(c.den)))
    out: list[Expr] = []
    inside: list[Expr] = []
    for x in factors_of(c):
        n = rational_value(x.exp) if isinstance(x, Pow) else None
        if isinstance(x, Pow) and n is not None and n.denominator == 1 and n % 2 == 0:
            out.append(tidy(Pow(x.base, num(n / 2))))
        else:
            inside.append(x)
    return tidy(product(*out, root(product(*inside)))) if inside else product(*out)


def _reciprocal(w: Work, q: Fraction, below: Expr) -> Expr | None:
    """``\\frac{1}{t+a}`` and ``\\frac{t}{t^2+a^2}``"""
    s = w.s
    power = 1
    if isinstance(below, Pow) and below.exp == Int(2):
        below, power = below.base, 2
    if not isinstance(below, Add):
        return None
    try:
        k, a = w.reader().line(below)
    except UnsupportedError:
        return _with_square(w, q, below) if power == 1 else None
    if q != 0 or not is_letter_free(k) or not w.is_positive(k):
        return None
    a = tidy(quotient(a, k))
    if not w.is_positive(a):
        return None
    up = tidy(product(a, s))
    e1 = product(Pow(E, up), Apply("Ei", (minus(up),)))
    if power == 1:
        return tidy(quotient(minus(e1), k))
    return tidy(quotient(total(quotient(ONE, a), product(s, e1)), square(k)))


def _with_square(w: Work, q: Fraction, below: Add) -> Expr | None:
    s = w.s
    t2 = [x for x in below.terms if x == Pow(w.t, Int(2))]
    rest = [x for x in below.terms if x not in t2]
    if len(t2) != 1 or any(not x.free_of(w.t) for x in rest):
        return None
    c = tidy(total(*rest))
    if not w.is_positive(c):
        return None
    a = positive_root(c)
    u = tidy(product(a, s))
    si = tidy(total(quotient(PI, Int(2)), minus(Apply("Si", (u,)))))
    ci = Apply("Ci", (u,))
    if q == 0:
        top = total(product(ci, Apply("sin", (u,))), product(si, Apply("cos", (u,))))
        return quotient(top, a)
    return total(product(si, Apply("sin", (u,))), minus(product(ci, Apply("cos", (u,)))))


__all__ = ["EULER", "special"]
