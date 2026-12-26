r"""Functions without a formula, derivatives, integrals and convolutions.

``\mathcal{F}\{f'(t)\} = i\omega F(\omega)``: here ``F`` stands for the transform of ``f``.
The rules for derivatives, integrals and convolutions are used for functions with a formula
as well.
"""

from __future__ import annotations

import re
from typing import Final

from incal.core.steps import Param, Step
from incal.ir.nodes import Apply, Derivative, Eq, Expr, Frac, Integral, Neg, Pow, Sym
from incal.ir.subst import substitute
from incal.solvers.fourier import rules
from incal.solvers.fourier.common import (
    INF,
    MINUS_INF,
    ONE,
    ZERO,
    E,
    Found,
    FourierError,
    Work,
    depends,
    fold,
    less,
    minus,
    one_step,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.fourier.forms import nice, settled
from incal.solvers.fourier.table import line
from incal.solvers.laplace.forward import has_unknown
from incal.solvers.odes.common import evaluated, factors_of, neat

_BESSEL: Final = re.compile(r"[JYIK]_?\{?\d+\}?")
"""``J_0(t)`` is a known function, not one without a formula"""


def transform_unknown(w: Work, f: Expr, depth: int) -> Found | None:
    if isinstance(f, Apply) and not f.is_known:
        return _named(w, f)
    if isinstance(f, Derivative):
        return _slope(w, f, depth)
    if isinstance(f, Integral):
        return _area(w, f, depth)
    if isinstance(f, Frac) or not has_unknown(f):
        return None
    return _product(w, f, depth)


# -- f(kx + b) ------------------------------------------------------------------------------
def _named(w: Work, f: Apply) -> Found:
    """``f(kx+b)``: ``\\frac{1}{|k|}e^{ibW/k}F\\left(\\frac yk\\right)``"""
    if len(f.args) != 1 or _BESSEL.fullmatch(f.fn):
        raise FourierError("fourier-unknown")
    found = line(w, f.args[0])
    if found is None or found[0] == ZERO:
        raise FourierError("fourier-unknown")
    k, b = found
    image = w.image_of(f.fn)
    if k == ONE and b == ZERO:
        return one_step(w, f, image, "name", {"f": f, "value": image, "x": w.t})
    params: dict[str, Param] = {
        "f": f,
        "value": image,
        "x": w.t,
        "name": Eq(w.goal(_plain(w, f)), image),
    }
    if k == ONE:
        a = tidy(minus(b))
        value = nice(product(rules.turn(w, a), image), w.s)
        return one_step(w, f, value, "name-shift", {**params, "rule": rules.shift(w, Sym("a"))})
    if k == Neg(ONE) and b == ZERO:
        return one_step(
            w, f, w.image_of(f.fn, Neg(w.s)), "name-reverse", {**params, "rule": rules.reverse(w)}
        )
    size = _size_of(w, k)
    there = w.image_of(f.fn, tidy(quotient(w.s, k)))
    front = [] if size == ONE else [tidy(quotient(ONE, size))]
    if b == ZERO:
        rule = rules.scale(w, Sym("a"))
        return one_step(w, f, product(*front, there), "name-scale", {**params, "rule": rule})
    a = tidy(minus(quotient(b, k)))
    value = nice(product(*front, rules.turn(w, a), there), w.s)
    rule = rules.scale_shift(w, Sym("a"), Sym("b"))
    return one_step(w, f, value, "name-scale-shift", {**params, "rule": rule})


def _plain(w: Work, f: Apply) -> Expr:
    return f.rebuild((w.t,))


def _size_of(w: Work, k: Expr) -> Expr:
    if w.is_positive(k):
        return k
    other = tidy(minus(k))
    if w.is_positive(other):
        return other
    return Apply("abs", (k,))


# -- derivatives --------------------------------------------------------------------------------
def _slope(w: Work, f: Derivative, depth: int) -> Found | None:
    """``g^{(n)}``: ``(iW)^nG(y)``"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    n = f.order
    if f.var != w.t or not isinstance(n, int) or n < 1:
        return None
    inner = transform(w, f.expr, depth + 1)
    value = _times_all(w, rules.turning_power(w, n), inner.value)
    params: dict[str, Param] = {
        "rule": rules.slope(w, n),
        "inner": Eq(inner.start, inner.value),
        "n": n,
    }
    return Found(w.goal(f), value, (step("slope", w.goal(f), value, params, inner.steps),))


def _times_all(w: Work, front: Expr, value: Expr) -> Expr:
    """``front`` times a transform; ``\\omega\\delta(\\omega) = 0`` is not worked out"""
    from incal.solvers.fourier.forward import at_impulses  # noqa: PLC0415 - cycle

    return at_impulses(w, front, value)


# -- integrals ------------------------------------------------------------------------------------
def _area(w: Work, f: Integral, depth: int) -> Found | None:
    if f.lower == MINUS_INF and f.upper == w.t and not depends(f.expr, w.t):
        return _running(w, f, depth)
    if f.lower == MINUS_INF and f.upper == INF:
        return _convolution(w, f, depth)
    return None


def _running(w: Work, f: Integral, depth: int) -> Found:
    """``\\int_{-\\infty}^x g(v)\\,dv``"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    inner = transform(w, substitute(f.expr, {f.var: w.t}), depth + 1)
    if w.spread:
        raise FourierError("fourier-unknown")
    there = _at_zero(w, inner.value)
    value = nice(rules.integral_value(w, inner.value, there), w.s)
    w.spread = there != ZERO
    params: dict[str, Param] = {
        "rule": rules.running_integral(w, f.var),
        "inner": Eq(inner.start, inner.value),
        "zero": there,
    }
    return Found(w.goal(f), value, (step("area", w.goal(f), value, params, inner.steps),))


def _at_zero(w: Work, value: Expr) -> Expr:
    if isinstance(value, Apply) and not value.is_known:
        return value.rebuild((ZERO,))
    there = fold(tidy(evaluated(substitute(value, {w.s: ZERO}))))
    if has_unknown(there) or any(_is_nothing(n) for _, n in there.walk()):
        raise FourierError("fourier-unknown")
    return there


def _is_nothing(e: Expr) -> bool:
    return isinstance(e, Frac) and neat(e.den) == ZERO


def _convolution(w: Work, f: Integral, depth: int) -> Found | None:
    """``\\int g(v)h(x-v)\\,dv``"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    pair = _convolved(w, f)
    if pair is None:
        return None
    first, second = (transform(w, e, depth + 1) for e in pair)
    if w.spread:
        raise FourierError("fourier-unknown")
    back = tidy(quotient(ONE, w.front))
    between = product(*([] if back == ONE else [back]), first.start, second.start)
    value = settled(product(back, first.value, second.value), w.s)
    names = [n for n in ("h", "p", "q", "r") if n not in w.used and n != w.pair[0].lower()]
    params: dict[str, Param] = {
        "rule": rules.convolution(w, f.var, names[0]),
        "f": pair[0],
        "g": pair[1],
        "x": w.t,
    }
    out = Found(w.goal(f), between, (step("convolution", w.goal(f), between, params),))
    worked = product(*([] if back == ONE else [back]), first.value, second.value)
    children = [_child(x) for x in (first, second)]
    out = Found(out.start, worked, (*out.steps, step("each", between, worked, {}, children)))
    return out.then(value, lambda a, b: step("simplify", a, b, {}))


def _child(x: Found) -> Step:
    from incal.solvers.fourier.forward import as_child  # noqa: PLC0415 - cycle

    return as_child(x)


def _convolved(w: Work, f: Integral) -> tuple[Expr, Expr] | None:
    """The functions ``g`` and ``h`` of ``\\int g(v)h(x-v)\\,dv``"""
    v = f.var
    there = less(w.t, v)
    first = [e for e in factors_of(f.expr) if not depends(e, w.t)]
    second = [e for e in factors_of(f.expr) if depends(e, w.t)]
    if not first or not second:
        return None
    h = [neat(substitute(e, {w.t: total(w.t, v)})) for e in second]
    if any(depends(e, v) for e in h):
        return None
    del there
    return substitute(product(*first), {v: w.t}), tidy(product(*h))


# -- products -------------------------------------------------------------------------------------
def _product(w: Work, f: Expr, depth: int) -> Found | None:
    """``g(x)h(x)`` with no simpler rule: a convolution of the transforms"""
    from incal.solvers.fourier.forward import transform  # noqa: PLC0415 - cycle

    x = w.t
    factors = list(factors_of(f))
    for e in factors:
        if e == x or (isinstance(e, Pow) and e.base == x):
            return None  # x^n g(x)
        if isinstance(e, Pow) and e.base == E and line(w, e.exp) is not None:
            return None  # e^{iax}g(x), e^{-ax}g(x)
        if isinstance(e, Apply) and e.fn in ("sin", "cos", "impulse"):
            return None
    if len(factors) != 2:
        return None
    first, second = (transform(w, e, depth + 1) for e in factors)
    if w.spread:
        raise FourierError("fourier-unknown")
    v = w.new_letter("v u z q")
    there = less(w.s, v)
    front = w.back_front()
    number, rest = split_constant(second.value, w.s)
    number = nice(fold(tidy(product(front, number))), w.s)
    area = Integral(
        product(substitute(first.value, {w.s: v}), nice(substitute(rest, {w.s: there}), v)),
        v,
        MINUS_INF,
        INF,
    )
    value = area if number == ONE else product(number, area)
    params: dict[str, Param] = {
        "rule": rules.product_rule(w, v),
        "first": Eq(first.start, first.value),
        "second": Eq(second.start, second.value),
    }
    children = [*first.steps, *second.steps]
    return Found(w.goal(f), value, (step("product", w.goal(f), value, params, children),))


__all__ = ["transform_unknown"]
