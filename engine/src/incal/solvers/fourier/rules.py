r"""The rules for Fourier transforms as equations, for the steps to show.

Every rule is one formula for both directions and all definitions; ``g`` and ``G`` stand for
a function and its transform.
"""

from __future__ import annotations

from incal.ir.nodes import Add, Apply, Derivative, Eq, Expr, Int, Integral, Pow, Sym
from incal.ir.transforms import impulse
from incal.solvers.fourier.common import (
    INF,
    MINUS_INF,
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    I,
    Work,
    call,
    fold,
    minus,
    product,
    quotient,
    tidy,
    times_i,
    total,
    turned,
)
from incal.solvers.fourier.forms import settled


def place(w: Work, a: Expr) -> Expr:
    """``\\frac{\\sigma a}{b}``: how far ``e^{iax}`` moves the transform"""
    return w.with_sign(tidy(quotient(a, w.rate)))


def turn(w: Work, a: Expr) -> Expr:
    """``e^{-iaW}``: what a shift by ``a`` does to the transform"""
    u = fold(tidy(product(I, a, w.speed)))
    return Pow(E, minus(w.with_sign(u)))


def shift(w: Work, a: Expr) -> Eq:
    moved = w.inner(tidy(total(w.t, minus(a))))
    return Eq(w.goal(moved), product(turn(w, a), w.outer()))


def frequency_shift(w: Work, a: Expr) -> Eq:
    f = product(Pow(E, times_i(tidy(product(a, w.t)))), w.inner())
    return Eq(w.goal(f), w.outer(tidy(total(w.s, minus(place(w, a))))))


def both_sides(w: Work, fn: str, left: Expr, right: Expr) -> Expr:
    """``\\frac12(L + R)`` for a cosine and ``\\frac i2(R - L)`` for a sine: ``L`` is the
    transform moved to ``a``, ``R`` the one moved to ``-a``."""
    if fn == "cos":
        return product(quotient(ONE, TWO), total(left, right))
    both = total(right, minus(left)) if w.sign > 0 else total(left, minus(right))
    return product(quotient(I, TWO), both)


def modulation(w: Work, fn: str, a: Expr) -> Eq:
    f = product(w.inner(), Apply(fn, (tidy(product(a, w.t)),)))
    at = tidy(quotient(a, w.rate))
    left, right = (w.outer(tidy(total(w.s, s))) for s in (minus(at), at))
    return Eq(w.goal(f), both_sides(w, fn, left, right))


def power_front(w: Work, n: int) -> Expr:
    """``\\left(\\frac{i}{\\sigma b}\\right)^n``"""
    front = turned(quotient(ONE, Pow(w.rate, Int(n))) if w.rate != ONE else ONE, n)
    front = fold(tidy(front))
    return minus(front) if w.sign < 0 and n % 2 else front


def slope_of(e: Expr, y: Sym, n: int) -> Expr:
    return Derivative(e, y, n)


def times_power(w: Work, n: int) -> Eq:
    x_n = w.t if n == 1 else Pow(w.t, Int(n))
    front = power_front(w, n)
    slope = slope_of(w.outer(), w.s, n)
    value = slope if front == ONE else tidy(product(front, slope))
    return Eq(w.goal(product(x_n, w.inner())), value)


def turning_power(w: Work, n: int) -> Expr:
    """``(iW)^n``"""
    speed = w.speed if n == 1 else tidy(Pow(w.speed, Int(n)))
    e = turned(speed, n)
    return minus(e) if w.sign < 0 and n % 2 else e


def slope(w: Work, n: int) -> Eq:
    f = slope_of(w.inner(), w.t, n)
    front = w.turning if n == 1 else Pow(w.turning, Int(n))
    return Eq(w.goal(f), product(front, w.outer()))


def reverse(w: Work) -> Eq:
    return Eq(w.goal(w.inner(minus(w.t))), w.outer(minus(w.s)))


def scale(w: Work, k: Expr) -> Eq:
    size = Apply("abs", (k,))
    value = product(quotient(ONE, size), w.outer(quotient(w.s, k)))
    return Eq(w.goal(w.inner(product(k, w.t))), value)


def scale_shift(w: Work, k: Expr, b: Expr) -> Eq:
    """``g(kx + b)``"""
    u = fold(tidy(product(I, quotient(b, k), w.speed)))
    turn_ = Pow(E, w.with_sign(u))
    value = product(quotient(ONE, Apply("abs", (k,))), turn_, w.outer(quotient(w.s, k)))
    return Eq(w.goal(w.inner(total(product(k, w.t), b))), value)


def product_rule(w: Work, v: Sym) -> Eq:
    """``g(x)h(x)``: ``A'\\int G(v)H(y-v)\\,dv``"""
    first, second = w.pair
    names = [n for n in ("h", "p", "q", "r") if n not in w.used and n != first.lower()]
    other = names[0] if first.islower() else names[0].upper()
    image = names[0].upper() if first.islower() else names[0]
    del second
    area = Integral(product(w.outer(v), call(image, total(w.s, minus(v)))), v, MINUS_INF, INF)
    front = w.back_front()
    value = area if front == ONE else product(front, area)
    return Eq(w.goal(product(w.inner(), call(other, w.t))), value)


def convolution(w: Work, v: Sym, second: str) -> Eq:
    """``\\int g(v)h(x-v)\\,dv``"""
    from incal.ir.transforms import is_inverse  # noqa: PLC0415

    big = is_inverse(w.kind)
    inner, outer = (second.upper(), second) if big else (second, second.upper())
    area = Integral(product(w.inner(v), call(inner, total(w.t, minus(v)))), v, MINUS_INF, INF)
    value = product(w.outer(), call(outer, w.s))
    back = tidy(quotient(ONE, w.front))
    return Eq(w.goal(area), value if back == ONE else product(back, value))


def running_integral(w: Work, v: Sym) -> Eq:
    """``\\int_{-\\infty}^x g(v)\\,dv``"""
    area = Integral(w.inner(v), v, MINUS_INF, w.t)
    return Eq(w.goal(area), integral_value(w, w.outer(), w.outer(ZERO)))


def integral_value(w: Work, whole: Expr, at_zero: Expr) -> Expr:
    """``\\frac{G(y)}{iW} + \\frac{\\pi}{b}G(0)\\delta(y)``"""
    if isinstance(whole, Add):
        first = product(quotient(ONE, w.turning), whole)
    else:
        first = quotient(whole, w.turning)
    first = settled(first, w.s)
    if at_zero == ZERO:
        return first
    front = tidy(product(quotient(PI, w.rate), at_zero)) if w.rate != ONE else None
    more = product(PI, at_zero) if front is None else front
    return total(first, product(tidy(more), impulse(w.s)))


__all__ = [
    "both_sides",
    "convolution",
    "frequency_shift",
    "integral_value",
    "modulation",
    "place",
    "power_front",
    "product_rule",
    "reverse",
    "running_integral",
    "scale",
    "scale_shift",
    "shift",
    "slope",
    "slope_of",
    "times_power",
    "turn",
    "turning_power",
]
