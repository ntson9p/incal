r"""The short form of a transform: ``-\frac{\pi}{\sin\pi s}`` for ``\frac{\pi}{\sin(\pi(s+1))}``."""

from __future__ import annotations

from fractions import Fraction
from math import factorial, lcm
from typing import TypeGuard

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.laplace.common import facing
from incal.solvers.mellin.common import (
    ONE,
    PI,
    ZERO,
    Work,
    factors,
    less,
    minus,
    neat,
    product,
    quotient,
    root,
    tidy,
    total,
)

HALF = Fraction(1, 2)
WAVES = ("sin", "cos", "tan", "cot")


def settled(w: Work, v: Expr) -> Expr:
    """The value with small angles, joined powers, common factors in front, and without
    ``\\Gamma`` of numbers"""
    from incal.solvers.mellin.joining import joined  # noqa: PLC0415 - imports this module

    v = without_gammas(_waves(w, v))
    return ordered(facing(tidy(joined(w, v)), w.s))


def ordered(e: Expr) -> Expr:
    """``3 - s`` for ``-s + 3``, ``2^{2-s}`` for ``2^{-(s-2)}`` and ``\\frac{F(s)}{2^{s+1}}``
    for ``2^{-(s+1)}F(s)``"""
    children = e.children()
    if children:
        new = tuple(ordered(c) for c in children)
        e = e if new == children else e.rebuild(new)
    if isinstance(e, Add) and isinstance(e.terms[0], Neg):
        at = next((i for i, t in enumerate(e.terms) if not isinstance(t, Neg)), None)
        if at is not None:
            return Add((e.terms[at], *e.terms[:at], *e.terms[at + 1 :]), e.meta)
    if isinstance(e, Neg) and isinstance(e.arg, Frac) and isinstance(e.arg.num, Add):
        terms = e.arg.num.terms
        if any(isinstance(t, Neg) for t in terms):  # -\frac{s-1}{2} = \frac{1-s}{2}
            return Frac(ordered(Add(tuple(minus(t) for t in terms))), e.arg.den)
    if isinstance(e, Frac) and isinstance(e.num, Frac):
        return quotient(e.num.num, product(e.num.den, e.den))
    if isinstance(e, Pow) and isinstance(e.exp, Neg) and isinstance(e.exp.arg, Add):
        terms = e.exp.arg.terms
        if any(isinstance(t, Neg) for t in terms):
            return Pow(e.base, ordered(Add(tuple(minus(t) for t in terms))), e.meta)
    if isinstance(e, Mul):
        below = [f for f in e.factors if _is_below(f)]
        if below:
            unders = [Pow(f.base, f.exp.arg) for f in below if isinstance(f.exp, Neg)]
            return quotient(product(*(f for f in e.factors if f not in below)), product(*unders))
    return e


def _is_below(f: Expr) -> TypeGuard[Pow]:
    return isinstance(f, Pow) and isinstance(f.exp, Neg) and isinstance(f.exp.arg, Add)


def line(e: Expr, s: Sym) -> tuple[Expr, Expr] | None:
    """``k`` and ``m`` for ``ks + m``"""
    m = neat(substitute(e, {s: ZERO}))
    k = neat(less(substitute(e, {s: ONE}), m))
    if s in free_letters(k) or s in free_letters(m):
        return None
    return (k, m) if neat(less(e, total(product(k, s), m))) == ZERO else None


def angle_of(k: Expr, m: Fraction, s: Sym) -> Expr:
    """``\\frac{\\pi(2s+1)}{4}`` for ``\\pi(\\frac s2 + \\frac14)``"""
    n = rational_value(k)
    if n is None:
        return tidy(product(PI, total(product(k, s), num(m))))
    below = lcm(n.denominator, m.denominator)
    inside = total(product(num(n * below), s), num(m * below))
    return tidy(quotient(product(PI, inside), Int(below)))


def _waves(w: Work, e: Expr) -> Expr:
    children = e.children()
    if not children:
        return e
    new = tuple(_waves(w, c) for c in children)
    e = e if new == children else e.rebuild(new)
    if not (isinstance(e, Apply) and e.fn in WAVES and w.s in free_letters(e)):
        return e
    found = line(neat(quotient(e.args[0], PI)), w.s)
    if found is None:
        return e
    k, m_ = found
    m = rational_value(m_)
    if m is None:
        return e
    sign, fn = 1, e.fn
    if w.side(k) < 0:
        k, m = neat(minus(k)), -m
        sign = 1 if fn == "cos" else -1
    whole = m.numerator // m.denominator
    m -= whole
    if fn in ("sin", "cos") and whole % 2:
        sign = -sign
    if m >= Fraction(1, 2):
        m -= Fraction(1, 2)
        fn, turned = {
            "sin": ("cos", 1),
            "cos": ("sin", -1),
            "tan": ("cot", -1),
            "cot": ("tan", -1),
        }[fn]
        sign *= turned
    out = Apply(fn, (angle_of(k, m, w.s),))
    return out if sign > 0 else minus(out)


def without_gammas(e: Expr) -> Expr:
    """``\\Gamma(3) = 2``, ``\\Gamma(\\frac12) = \\sqrt\\pi``"""
    put: dict[Expr, Expr] = {}
    for _, n in e.walk():
        if isinstance(n, Apply) and n.fn == "Gamma":
            at = rational_value(n.args[0])
            if at is not None and at.denominator in (1, 2) and at > -8:
                put[n] = _gamma_value(at) or n
        elif isinstance(n, Pow) and n.base == ONE:
            put[n] = ONE
    return substitute(e, put) if put else e


def _gamma_value(at: Fraction) -> Expr | None:
    if at.denominator == 1:
        return num(factorial(int(at) - 1)) if at > 0 else None
    front = Fraction(1)
    while at > HALF:
        at -= 1
        front *= at
    while at < HALF:
        front /= at
        at += 1
    return tidy(product(num(front), root(PI)))


def shorter_gammas(e: Expr) -> Expr:
    """``\\Gamma(s)`` for ``\\frac{\\Gamma(s+1)}{s}``"""
    if not isinstance(e, (Frac, Mul)):
        return e
    items = factors(e)
    for i, (g, under) in enumerate(items):
        if under or not (isinstance(g, Apply) and g.fn == "Gamma"):
            continue
        for j, (d, low) in enumerate(items):
            if low and neat(less(g.args[0], total(d, ONE))) == ZERO and free_letters(d):
                rest = [x for n, x in enumerate(items) if n not in (i, j)]
                new = [(Apply("Gamma", (d,)), False), *rest]
                above = product(*(x for x, b in new if not b))
                return shorter_gammas(quotient(above, product(*(x for x, b in new if b))))
    return e


__all__ = ["angle_of", "line", "ordered", "settled", "shorter_gammas", "without_gammas"]
