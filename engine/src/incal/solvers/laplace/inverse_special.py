r"""Rows of the longer tables, from right to left. Each value is checked with the
transform of the function that is found.

=================================  ======================================================
``\frac{e^{-a\sqrt s}}{s}``        ``\operatorname{erfc}\left(\frac{a}{2\sqrt t}\right)``
``\frac{e^{-a\sqrt s}}{\sqrt s}``  ``\frac{e^{-a^2/(4t)}}{\sqrt{\pi t}}``
``e^{-a\sqrt s}``                  ``\frac{a e^{-a^2/(4t)}}{2\sqrt\pi t^{3/2}}``
``\frac{e^{-a/s}}{\sqrt s}``       ``\frac{\cos 2\sqrt{at}}{\sqrt{\pi t}}``
``\frac{e^{-a/s}}{s\sqrt s}``      ``\frac{\sin 2\sqrt{at}}{\sqrt{\pi a}}``
``\frac{1}{s\sqrt{s+a}}``          ``\frac{\operatorname{erf}\sqrt{at}}{\sqrt a}``
``\frac{1}{\sqrt s(s-a)}``         ``\frac{e^{at}\operatorname{erf}\sqrt{at}}{\sqrt a}``
``\frac{\arctan(a/s)}{s}``         ``\operatorname{Si}(at)``
``\frac{\ln s}{s}``                ``-\ln t - \gamma``
``\frac{\ln(s-a)}{s}``            ``\ln|a| - \operatorname{Ei}(at)``
``\frac{\ln(s^2+a^2)}{s}``        ``2\ln a - 2\operatorname{Ci}(at)``
``\frac{1}{\sqrt{s^2+a^2}}``       ``J_0(at)``
``\frac{s}{(s^2+a^2)^{3/2}}``      ``tJ_0(at)``
``\frac{1}{(s^2+a^2)^{3/2}}``      ``\frac{tJ_1(at)}{a}``
``\frac{e^{-a/s}}{s}``             ``J_0(2\sqrt{at})``
``\frac{(\sqrt{s^2+a^2}-s)^n}{\sqrt{s^2+a^2}}``  ``a^nJ_n(at)``
=================================  ======================================================
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from typing import Final

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Mul, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import (
    ONE,
    PI,
    ZERO,
    E,
    Work,
    exponential,
    minus,
    neat,
    product,
    quotient,
    root,
    square,
    terms_of,
    tidy,
    total,
)
from incal.solvers.laplace.fractions import Factor, read_fraction, written
from incal.solvers.laplace.special import positive_root
from incal.verify.constants import UnsupportedError
from incal.verify.transform_terms import Reader

HALF: Final = Fraction(1, 2)


def _parts(f: Expr, sign: int = 1) -> Iterator[tuple[Expr, Fraction]]:
    """The factors with their powers: ``\\sqrt{s+1}`` has the power ``\\frac12``."""
    if isinstance(f, Mul):
        for x in f.factors:
            yield from _parts(x, sign)
    elif isinstance(f, Frac):
        yield from _parts(f.num, sign)
        yield from _parts(f.den, -sign)
    elif isinstance(f, Root):
        n = rational_value(f.index)
        yield f.radicand, sign / n if n else Fraction(sign)
    elif isinstance(f, Pow) and f.base != E:
        n = rational_value(f.exp)
        yield (f, Fraction(sign)) if n is None else (f.base, sign * n)
    elif f != ONE:
        yield f, Fraction(sign)


def special(w: Work, f: Expr) -> Expr | None:
    s = w.s
    p = Fraction(0)
    rest: list[tuple[Expr, Fraction]] = []
    for x, n in _parts(f):
        if x == s:
            p += n
        else:
            rest.append((x, n))
    if len(rest) == 2:
        return _bessel(w, p, rest)
    if len(rest) != 1:
        return None
    (x, n) = rest[0]
    if isinstance(x, Pow) and x.base == E and n == 1:
        return _exponential(w, p, x.exp)
    if isinstance(x, Add):
        return _root_of_line(w, p, x, n) or _root_of_square(w, p, x, n)
    if isinstance(x, Apply) and x.fn == "ln" and n == 1 and p == -1:
        return _logarithm(w, x.args[0])
    if isinstance(x, Apply) and x.fn == "arctan" and n == 1 and p == -1:
        a = _over_s(w, x.args[0])
        return None if a is None else Apply("Si", (tidy(product(a, w.t)),))
    return None


def _square_and(w: Work, x: Expr) -> Expr | None:
    """``a`` for ``s^2 + a^2``"""
    if not isinstance(x, Add):
        return None
    left = [t for t in x.terms if t != Pow(w.s, Int(2))]
    if len(left) != len(x.terms) - 1 or any(not t.free_of(w.s) for t in left):
        return None
    c = tidy(total(*left))
    return positive_root(c) if w.is_positive(c) else None


def _root_of_square(w: Work, p: Fraction, x: Expr, n: Fraction) -> Expr | None:
    a = _square_and(w, x)
    if a is None or p not in (0, 1) or n not in (-HALF, -3 * HALF) or (p == 1 and n == -HALF):
        return None
    at = tidy(product(a, w.t))
    if n == -HALF:
        return Apply("besselj", (Int(0), at))
    if p == 1:
        return product(w.t, Apply("besselj", (Int(0), at)))
    return quotient(product(w.t, Apply("besselj", (Int(1), at))), a)


def _bessel(w: Work, p: Fraction, rest: list[tuple[Expr, Fraction]]) -> Expr | None:
    """``\\frac{(\\sqrt{s^2+a^2}-s)^n}{\\sqrt{s^2+a^2}}``"""
    for (x, n), (y, m) in (rest, rest[::-1]):
        a = _square_and(w, x)
        if a is None or p != 0 or n != -HALF or m < 1 or m.denominator != 1:
            continue
        if isinstance(y, Add) and set(y.terms) == {root(x), minus(w.s)}:
            order = Int(int(m))
            wave = Apply("besselj", (order, tidy(product(a, w.t))))
            return product(tidy(Pow(a, order)), wave)
    return None


def _logarithm(w: Work, u: Expr) -> Expr | None:
    """``\\frac{\\ln u}{s}`` for a quotient of polynomials ``u``: the logarithm of each factor
    has a row of its own."""
    r = read_fraction(w, u)
    if r is None:
        return None
    above = read_fraction(w, quotient(ONE, written(r.top, w.s)))
    if above is None:
        return None
    ratio = neat(quotient(above.lead, r.lead))
    out: list[Expr] = [] if ratio == ONE else [Apply("ln", (ratio,))]
    for side, sign in ((above, 1), (r, -1)):
        for x in side.factors:
            row = _factor_row(w, x)
            if row is None:
                return None
            out += [tidy(product(Int(sign * x.times), y)) for y in terms_of(row)]
    return neat(total(*out)) if out else None


def _factor_row(w: Work, x: Factor) -> Expr | None:
    """The function with the transform ``\\frac{\\ln(s-a)}{s}`` or ``\\frac{\\ln(s^2+a^2)}{s}``"""
    t = w.t
    if x.gamma is not None:
        if x.at != ZERO or not w.is_positive(x.gamma):
            return None
        turning = Apply("Ci", (tidy(product(positive_root(x.gamma), t)),))
        return total(_ln(x.gamma), minus(product(Int(2), turning)))
    if x.at == ZERO:
        return total(minus(Apply("ln", (t,))), minus(Const(ConstKind.EULER)))
    front = x.at if w.is_positive(x.at) else tidy(minus(x.at))
    if not w.is_positive(front):
        return None
    return total(_ln(front), minus(Apply("Ei", (tidy(product(x.at, t)),))))


def _ln(c: Expr) -> Expr:
    return ZERO if c == ONE else Apply("ln", (c,))


def _term(w: Work, u: Expr) -> tuple[Expr, Fraction] | None:
    """``u = c s^p``"""
    from incal.solvers.laplace.common import joined  # noqa: PLC0415 - next to its use

    try:
        terms = joined(Reader(w.s, (*w.conditions, *w.needs)).read(u))
    except UnsupportedError:
        return None
    if len(terms) != 1:
        return None
    x = terms[0]
    p = rational_value(x.p)
    return None if p is None or x.wave or x.rate != ZERO or x.start is not None else (x.c, p)


def _over_s(w: Work, u: Expr) -> Expr | None:
    found = _term(w, u)
    return found[0] if found is not None and found[1] == -1 else None


def _exponential(w: Work, p: Fraction, u: Expr) -> Expr | None:
    t = w.t
    found = _term(w, u)
    if found is None:
        return None
    c, q = found
    if q == HALF:
        a = tidy(minus(c))
        if not w.is_positive(a):
            return None
        bell = Pow(E, tidy(minus(quotient(square(a), product(Int(4), t)))))
        if p == -1:
            return Apply("erfc", (tidy(quotient(a, product(Int(2), root(t)))),))
        if p == -HALF:
            return quotient(bell, root(product(PI, t)))
        if p == 0:
            below = product(Int(2), root(PI), Pow(t, num(Fraction(3, 2))))
            return quotient(product(a, bell), below)
        return None
    if q == -1:
        falling = w.is_positive(tidy(minus(c)))
        a = tidy(minus(c)) if falling else c
        if not falling and not w.is_positive(c):
            return None
        angle = tidy(product(Int(2), positive_root(a), root(t)))
        if p == -1 and falling:
            return Apply("besselj", (Int(0), angle))
        if p == -HALF:
            return quotient(Apply("cos" if falling else "cosh", (angle,)), root(product(PI, t)))
        if p == -3 * HALF:
            wave = Apply("sin" if falling else "sinh", (angle,))
            return quotient(wave, tidy(product(root(PI), positive_root(a))))
    return None


def _root_of_line(w: Work, p: Fraction, x: Add, n: Fraction) -> Expr | None:
    t = w.t
    try:
        k, a = Reader(w.s, (*w.conditions, *w.needs)).line(x)
    except UnsupportedError:
        return None
    if tidy(k) != ONE:
        return None
    a = tidy(a)
    if p == -1 and n == -HALF and w.is_positive(a):
        width = positive_root(a)
        return quotient(Apply("erf", (_width_of(width, t),)), width)
    a = tidy(minus(a))
    if p == -HALF and n == -1 and w.is_positive(a):
        width = positive_root(a)
        wave = product(exponential(a, t), Apply("erf", (_width_of(width, t),)))
        return quotient(wave, width)
    return None


def _width_of(width: Expr, t: Sym) -> Expr:
    """``\\sqrt{at}``, ``2\\sqrt{t}``"""
    if isinstance(width, Root):
        return root(tidy(product(width.radicand, t)))
    return tidy(product(width, root(t)))


__all__ = ["special"]
