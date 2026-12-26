r"""Rational functions: partial fractions, and ``\frac{1}{x^2+bx+c}`` without real zeros."""

from __future__ import annotations

from incal.core.steps import Param
from incal.ir.nodes import Apply, Expr, Int, Neg, Pow
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.laplace.fractions import Rational, read_fraction, simple_fractions
from incal.solvers.mellin.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    Found,
    Image,
    MellinError,
    Strip,
    Work,
    less,
    minus,
    neat,
    power,
    product,
    quotient,
    root_of,
    step,
    tidy,
    total,
)
from incal.solvers.odes.common import evaluated
from incal.verify.given import sign_given


def _of(w: Work) -> LaplaceWork:
    """The same problem with ``x`` in the place of ``s``"""
    return LaplaceWork(w.s, w.x, w.ctx, w.conditions, needs=w.needs)


def fraction_of(w: Work, f: Expr) -> Rational | None:
    return read_fraction(_of(w), f)


def apart(w: Work, f: Expr) -> Expr | None:
    """``\\frac{1}{x+1} - \\frac{1}{x+2}``"""
    r = fraction_of(w, f)
    if r is None or not r.factors:
        return None
    if len(r.top) >= len(r.below):
        return None
    for x in r.factors:
        if x.gamma is None and w.side(x.at) > 0:
            raise MellinError("mellin-none-pole", {"a": x.at})
    parts = simple_fractions(_of(w), r)
    if parts is None:
        return None
    out: list[Expr] = []
    for p in parts:
        if len(p.top) == 1:
            out.append(p.expression(w.x))
            continue
        for k, c in enumerate(p.top):
            if c == ZERO:
                continue
            below = power(p.factor.base(w.x), Int(p.j))
            if p.factor.gamma is not None and p.factor.at != ZERO:
                below = power(_written(w, p.factor.at, p.factor.gamma), Int(p.j))
            out.append(quotient(product(c, power(w.x, Int(k))), below))
    return total(*out)


def _written(w: Work, at: Expr, gamma: Expr) -> Expr:
    """``x^2 + 2x + 5``"""
    x = w.x
    b = neat(minus(product(TWO, at)))
    return tidy(total(Pow(x, TWO), product(b, x), neat(total(Pow(at, TWO), gamma))))


def quadratic(w: Work, f: Expr) -> Image | None:
    """``\\frac{1}{x^2 + 2rx\\cos\\theta + r^2} \\to
    \\frac{\\pi r^{s-2}\\sin((1-s)\\theta)}{\\sin\\theta\\sin\\pi s}``"""
    r = fraction_of(w, f)
    if r is None or len(r.factors) != 1 or len(r.top) != 1:
        return None
    (x,) = r.factors
    if x.gamma is None or x.times != 1 or x.at == ZERO:
        return None
    s = w.s
    size = root_of(neat(total(Pow(x.at, TWO), x.gamma)))
    cosine = neat(minus(quotient(x.at, size)))
    named = _angle_of(w, cosine)
    if named is None:
        theta = neat(evaluated(Apply("arccos", (cosine,))))
        sine = root_of(neat(quotient(x.gamma, Pow(size, TWO))))
    else:
        theta = less(PI, named) if isinstance(cosine, Neg) else named
        sine = Apply("sin", (named,))
    top = Apply("sin", (tidy(product(theta, less(ONE, s))),))
    front = tidy(quotient(quotient(r.top[0], r.lead), sine))
    scale = ONE if size == ONE else Pow(size, less(s, TWO))
    value = quotient(product(front, PI, scale, top), Apply("sin", (tidy(product(PI, s)),)))
    goal = w.goal(f)
    params: dict[str, Param] = {"r": size, "theta": theta}
    found = Found(goal, value, (step("table-quadratic", goal, value, params),))
    return Image(found, Strip((ZERO,), (TWO,)))


def _angle_of(w: Work, cosine: Expr) -> Expr | None:
    """``\\theta`` for ``\\cos\\theta`` and ``-\\cos\\theta`` where ``0 < \\theta < \\pi`` is
    known"""
    wave = cosine.arg if isinstance(cosine, Neg) else cosine
    if not (isinstance(wave, Apply) and wave.fn == "cos"):
        return None
    (theta,) = wave.args
    if sign_given(theta, w.conditions) <= 0 or sign_given(less(PI, theta), w.conditions) <= 0:
        return None
    return theta


__all__ = ["apart", "quadratic"]
