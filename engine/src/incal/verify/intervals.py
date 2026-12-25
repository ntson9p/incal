r"""Interval arithmetic on expressions in one unknown (ADR-0017 §7).

:func:`enclose` bounds every value of an expression for the unknown in an
interval, with mpmath's interval context (``iv``: every operation rounded
outward, :data:`PREC` bits). The bound is valid where the expression is
defined: ``\ln`` on ``[0, 1]`` gives ``[-∞, 0]``, ``\frac{1}{x}`` on
``[-1, 1]`` gives ``[-∞, ∞]``. An interval that is partly outside the domain
of a root or a logarithm has no bound (``None``).

:func:`derivative` writes the derivative of an expression with the
elementary rules, independently of the derivative solver, so the root
certificates do not rest on the solvers. It does not simplify.

:class:`Scanner` decides intervals for ``f(x) = 0``:

* *none*: no root, because the bound of ``f`` leaves out 0, or every point
  is outside the domain, or ``f`` is monotonic there with the same sign at
  both ends;
* *one*: exactly one root, because ``f`` is defined and differentiable on
  the whole interval, the bound of ``f'`` leaves out 0 (or ``f' \ge 0`` or
  ``f' \le 0`` when ``f`` has no absolute value: an analytic function that
  is not constant there, so its roots are isolated), and ``f`` has opposite
  signs at the ends;
* *pole* (after halving down to :data:`MIN_WIDTH`): a point where ``f`` is
  undefined may lie inside, and ``|f|`` is above :data:`POLE_SIZE` at both
  ends. That is judged by value, not proven;
* *hole*: anything else of width :data:`MIN_WIDTH` (a multiple root, a
  domain boundary).

Beyond a window, :meth:`Scanner.tail_free` proves that a tail
``[w, ∞)`` or ``(-∞, w]`` has no root: the bound of ``f`` leaves out 0, or a
derivative ``f^{(j)}`` (``j \le`` :data:`TAIL_ORDER`) keeps a sign on the
tail and each lower one starts at ``w`` with the sign that moves it away
from 0.
"""

from __future__ import annotations

import math
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from typing import Any, Final, Literal

import mpmath
from mpmath import iv

from incal.ir.build import mul, num
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    Apply,
    BigOperator,
    Const,
    ConstKind,
    Dec,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Limit,
    Mul,
    Ne,
    Neg,
    Pow,
    Rat,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import exact_value

Iv = Any
"""An mpmath interval (``iv.mpf``); mpmath has no type annotations."""

PREC: Final = 120
"""Bits of the interval endpoints (about 36 digits)."""
MOST_TERMS: Final = 2000
"""Terms of a sum inside an expression that are added up."""
MIN_WIDTH: Final = Fraction(1, 10**12)
"""Intervals are not halved below this width."""
POLE_SIZE: Final = 10**6
"""``|f|`` above this at both ends of a small interval where ``f`` may be
undefined: a pole."""
TAIL_ORDER: Final = 3
"""The highest derivative tried for a tail."""
MAX_WORK: Final = 20000
"""Enclosures one scanner may compute before it gives up."""

Kind = Literal["none", "one", "pole", "hole"]


class UnsupportedError(Exception):
    """The expression has a node interval arithmetic does not handle here
    (another symbol, an unknown function, a derivative, …)."""


class TooMuchWorkError(Exception):
    """The scanner reached :data:`MAX_WORK` enclosures."""


@contextmanager
def precision() -> Iterator[None]:
    """Run with :data:`PREC` bits in the interval context."""
    saved = iv.prec
    iv.prec = PREC
    try:
        yield
    finally:
        iv.prec = saved


def point(q: Fraction) -> Iv:
    """The rational ``q`` as a (tight) interval."""
    return iv.mpf(q.numerator) / q.denominator


def box(lo: Fraction | None, hi: Fraction | None) -> Iv:
    """The interval ``[lo, hi]`` (``None`` for an infinite end)."""
    a = iv.mpf("-inf") if lo is None else point(lo)
    b = iv.mpf("+inf") if hi is None else point(hi)
    return iv.mpf([a.a, b.b])


# -- enclosures -----------------------------------------------------------------------------
def enclose(e: Expr, x: Sym, at: Iv) -> Iv | None:
    """A bound of every value of ``e`` for ``x`` in ``at`` (where ``e`` is
    defined), or ``None`` where it cannot be had (part of ``at`` outside
    the domain, a division by an interval that is 0). Raises
    :class:`UnsupportedError` for a node it does not handle."""
    try:
        v = _iv(e, x, at)
    except (ZeroDivisionError, ValueError, ArithmeticError):
        return None
    if not isinstance(v, iv.mpf) or _nan(v):
        return None
    return v


def _nan(v: Iv) -> bool:
    return bool(mpmath.isnan(mpmath.mpf(v.a)) or mpmath.isnan(mpmath.mpf(v.b)))


def _real(v: Iv) -> Iv:
    if not isinstance(v, iv.mpf):
        raise ArithmeticError("not real")
    return v


def _iv(e: Expr, x: Sym, at: Iv) -> Iv:
    if isinstance(e, Int):
        return iv.mpf(e.value)
    if isinstance(e, Rat):
        return iv.mpf(e.p) / e.q
    if isinstance(e, Dec):
        return point(Fraction(e.text))
    if isinstance(e, Sym):
        if e != x:
            raise UnsupportedError(f"the symbol {e.name}")
        return at
    if isinstance(e, Const):
        if e.kind is ConstKind.PI:
            return iv.pi + 0  # an interval at this precision
        if e.kind is ConstKind.E:
            return iv.e + 0
        raise UnsupportedError(f"the constant {e.kind}")
    if isinstance(e, Neg):
        return -_iv(e.arg, x, at)
    if isinstance(e, Add):
        total = iv.mpf(0)
        for t in e.terms:
            total = total + _iv(t, x, at)
        return total
    if isinstance(e, Mul):
        acc = iv.mpf(1)
        for f in e.factors:
            acc = acc * _iv(f, x, at)
        return acc
    if isinstance(e, Frac):
        num, den = _iv(e.num, x, at), _iv(e.den, x, at)
        if den.a == 0 and den.b == 0:
            raise ZeroDivisionError
        return num / den
    if isinstance(e, Pow):
        return _power(e, x, at)
    if isinstance(e, Root):
        return _root(e, x, at)
    if isinstance(e, Apply):
        return _apply(e, x, at)
    if isinstance(e, BigOperator):
        return _operator(e, x, at)
    if isinstance(e, Limit):
        return _limit(e)
    raise UnsupportedError(type(e).__name__)


def _limit(e: Limit) -> Iv:
    """A limit at infinity, by the growth of its parts."""
    from incal.verify.bounded import enclosed  # noqa: PLC0415 - imports this module
    from incal.verify.constants import UndecidedError  # noqa: PLC0415
    from incal.verify.constants import UnsupportedError as NoFormError  # noqa: PLC0415
    from incal.verify.convergence import constant_value  # noqa: PLC0415

    try:
        value = constant_value(e)
    except (UndecidedError, NoFormError) as reason:
        raise UnsupportedError(str(reason)) from reason
    if value is None or value[0]:
        raise UnsupportedError("a limit without a finite value")
    return enclosed(value[1])


def _operator(e: BigOperator, x: Sym, at: Iv) -> Iv:
    """A sum or product between two numbers, term by term, and an infinite
    one of numbers by its enclosure (:mod:`incal.verify.enclosures`)."""
    if e.is_infinite:
        from incal.verify.enclosures import enclosure  # noqa: PLC0415 - imports this module

        front, inner = _constant_series(e)
        if front is not None:
            return _iv(front, x, at) * _operator(inner, x, at)
        ends = enclosure(e)
        if ends is None:
            raise UnsupportedError("an infinite sum without an enclosure")
        return iv.mpf(list(ends))
    lower, upper = exact_value(e.lower, {}), exact_value(e.upper, {})
    whole = lower is not None and upper is not None and lower.denominator == upper.denominator == 1
    if not whole or upper < lower - 1 or upper - lower > MOST_TERMS:  # type: ignore[operator]
        raise UnsupportedError("the bounds of a sum")
    assert lower is not None
    assert upper is not None
    acc = iv.mpf(0 if isinstance(e, Sum) else 1)
    for k in range(int(lower), int(upper) + 1):
        term = _iv(substitute(e.expr, {e.var: num(Fraction(k))}), x, at)
        acc = acc + term if isinstance(e, Sum) else acc * term
    return acc


def _constant_series(e: BigOperator) -> tuple[Expr | None, BigOperator]:
    """``\\sum_n \\frac{1}{n^2}\\sum_k \\frac{1}{k^2}`` as the value of the inner
    series, which does not depend on ``n``, and the rest. The whole
    converges when both do."""
    term = e.expr
    if not isinstance(e, Sum) or not isinstance(term, (Mul, Frac)):
        return None, e
    over = term.num if isinstance(term, Frac) else term
    factors = over.factors if isinstance(over, Mul) else (over,)
    out = [f for f in factors if isinstance(f, BigOperator) and f.is_infinite and f.free_of(e.var)]
    if not out:
        return None, e
    rest = mul(*(f for f in factors if f not in out))
    inner = Frac(rest, term.den) if isinstance(term, Frac) else rest
    return mul(*out), replace(e, expr=inner)


def _power(e: Pow, x: Sym, at: Iv) -> Iv:
    base = _iv(e.base, x, at)
    n = rational_value(e.exp)
    if n is None and not e.exp.free_symbols():
        n = exact_value(e.exp, {})
    if n is not None and n.denominator == 1:
        k = int(n)
        if k < 0 and base.a == 0 and base.b == 0:
            raise ZeroDivisionError
        return _real(base**k)
    if not bool(base.a >= 0):
        raise ArithmeticError("a real power of a number that may be negative")
    exponent = _iv(e.exp, x, at)
    if bool(base.a > 0):
        return _real(iv.exp(exponent * iv.log(base)))
    return _real(base**exponent)  # base ≥ 0 touching 0: a power with a fixed exponent


def _root(e: Root, x: Sym, at: Iv) -> Iv:
    index = exact_value(e.index, {})  # \\sqrt[n^2]{2} at a whole number n
    if index is None or index.denominator != 1 or index < 1:
        raise UnsupportedError("a root of this index")
    k = int(index)
    r = _iv(e.radicand, x, at)
    if k == 1:
        return r
    if k == 2:
        if not bool(r.a >= 0):
            raise ArithmeticError("the square root of a number that may be negative")
        return _real(iv.sqrt(r))
    inverse = iv.mpf(1) / k
    if k % 2 == 0:
        if not bool(r.a >= 0):
            raise ArithmeticError("an even root of a number that may be negative")
        return _real(r**inverse)
    # an odd root is increasing on ℝ: the roots of the ends
    lo, hi = _odd_root(iv.mpf(r.a), inverse), _odd_root(iv.mpf(r.b), inverse)
    return iv.mpf([lo.a, hi.b])


def _odd_root(t: Iv, inverse: Iv) -> Iv:
    if bool(t.a >= 0):
        return _real(t**inverse)
    return -_real((-t) ** inverse)


_ONE_ARG = {
    "exp": iv.exp,
    "ln": iv.log,
    "sin": iv.sin,
    "cos": iv.cos,
    "tan": iv.tan,
}


def _apply(e: Apply, x: Sym, at: Iv) -> Iv:
    if e.fn == "log":
        base, arg = (_iv(a, x, at) for a in e.args)
        return iv.log(arg) / iv.log(base)
    if e.fn in COMBINATORIAL:
        value = exact_value(e, {})
        if value is None:
            raise UnsupportedError(f"the function {e.fn}")
        return point(value)
    if len(e.args) != 1:
        raise UnsupportedError(f"the function {e.fn}")
    u = _iv(e.args[0], x, at)
    fn = _ONE_ARG.get(e.fn)
    if fn is not None:
        if e.fn == "ln" and not bool(u.a >= 0):
            raise ArithmeticError("the logarithm of a number that may be negative")
        return _real(fn(u))
    if e.fn == "cot":
        return iv.cos(u) / iv.sin(u)
    if e.fn == "sec":
        return 1 / iv.cos(u)
    if e.fn == "csc":
        return 1 / iv.sin(u)
    if e.fn == "sinh":
        return (iv.exp(u) - iv.exp(-u)) / 2
    if e.fn == "cosh":
        return (iv.exp(u) + iv.exp(-u)) / 2
    if e.fn == "tanh":
        return 1 - 2 / (iv.exp(2 * u) + 1)
    if e.fn == "coth":
        return 1 + 2 / (iv.exp(2 * u) - 1)
    if e.fn == "sech":
        return 2 / (iv.exp(u) + iv.exp(-u))
    if e.fn == "csch":
        return 2 / (iv.exp(u) - iv.exp(-u))
    if e.fn == "arctan":
        return iv.atan2(u, iv.mpf(1))
    if e.fn == "arccot":  # \arctan\frac{1}{u}, with a jump at 0
        if bool(u.a <= 0) and bool(u.b >= 0) and not bool(u.a == u.b):
            raise ArithmeticError("arccot of a number that may be 0")
        angle = iv.atan2(iv.mpf(1), u)
        return angle - iv.pi if bool(u.b < 0) else angle
    if e.fn == "arsinh":  # increasing: from the two ends
        low, high = _arsinh(iv.mpf(u.a)), _arsinh(iv.mpf(u.b))
        return iv.mpf([low.a, high.b])
    if e.fn == "artanh":
        if not (bool(u.a > -1) and bool(u.b < 1)):
            raise ArithmeticError("artanh of a number that may be outside (-1, 1)")
        return iv.log((1 + u) / (1 - u)) / 2
    if e.fn in ("arcsin", "arccos"):
        if not (bool(u.a >= -1) and bool(u.b <= 1)):
            raise ArithmeticError("arcsin of a number that may be outside [-1, 1]")
        s = iv.atan2(u, iv.sqrt(_one_minus_square(u)))
        return s if e.fn == "arcsin" else iv.pi / 2 - s
    if e.fn == "abs":
        return iv.fabs(u)
    if e.fn == "erfc":
        return 1 - _integral_function("erf", u)
    if e.fn in _INTEGRAL_FUNCTIONS:
        return _integral_function(e.fn, u)
    raise UnsupportedError(f"the function {e.fn}")


# -- functions that are defined as integrals ------------------------------------------
_INTEGRAL_FUNCTIONS: Final = ("erf", "erfi", "Si", "Shi")
_LARGEST: Final = {"erf": 5, "erfi": 12, "Si": 24, "Shi": 60}
"""Up to this argument the terms are added up; beyond it too many digits of
an alternating sum would cancel."""


def _integral_function(fn: str, u: Iv) -> Iv:
    """``erf``, ``erfi`` and ``Shi`` increase, so their values at the ends
    bound them; ``Si`` has a slope between -1 and 1."""
    if fn == "Si":
        middle = iv.mpf(iv.mpf(u.mid).a)
        off = iv.mpf([0, iv.fabs(u - middle).b])
        return _at_one_number(fn, middle) + iv.mpf([-off.b, off.b])
    low, high = _at_one_number(fn, iv.mpf(u.a)), _at_one_number(fn, iv.mpf(u.b))
    return iv.mpf([low.a, high.b])


def _at_one_number(fn: str, u: Iv) -> Iv:
    """``\\sum_n \\frac{(\\pm 1)^n u^{2n+1}}{n!\\,(2n+1)}`` for ``erf`` and
    ``erfi`` (times ``\\frac{2}{\\sqrt{\\pi}}``), with ``(2n+1)!`` for ``n!`` for
    ``Si`` and ``Shi``: the integral of the series of ``e^{\\pm t^2}`` and
    ``\\frac{\\sin t}{t}``."""
    size = iv.fabs(u)
    if not bool(size.b <= _LARGEST[fn]):
        if fn != "erf":
            raise UnsupportedError(f"a large argument of {fn}")
        near = 1 - iv.mpf([0, iv.exp(-(size**2)).b])  # 1 - erf u < e^{-u^2} for u > 0
        return near if bool(u.a > 0) else -near
    square = u * u
    term, total, n = u, u, 0
    while True:
        n += 1
        term = term * square / (n if fn in ("erf", "erfi") else 2 * n * (2 * n + 1))
        if fn in ("erf", "Si"):
            term = -term
        total = total + term / (2 * n + 1)
        ratio = iv.mpf(square.b) / (n + 1)
        if bool(ratio.b < 0.5) and bool(iv.fabs(term).b < iv.mpf(2) ** -iv.prec):
            break  # the rest is less than this term, as each one is less than half of the last
    rest = iv.fabs(term).b
    total = total + iv.mpf([-rest, rest])
    return 2 * total / iv.sqrt(iv.pi) if fn in ("erf", "erfi") else total


def _arsinh(u: Iv) -> Iv:
    """At one point, for a negative one as ``-\\operatorname{arsinh}(-u)``."""
    if bool(u.a >= 0):
        return iv.log(u + iv.sqrt(u**2 + 1))
    return -iv.log(-u + iv.sqrt(u**2 + 1))


def _one_minus_square(u: Iv) -> Iv:
    """``1 - u^2`` for ``u`` in ``[-1, 1]``, never below 0."""
    v = 1 - u**2
    return v if bool(v.a >= 0) else iv.mpf([0, v.b])


# -- derivatives ----------------------------------------------------------------------
def derivative(e: Expr, x: Sym) -> Expr:
    """``\\frac{d}{dx} e`` by the elementary rules (not simplified)."""
    if e.free_of(x):
        return Int(0)
    if e == x:
        return Int(1)
    if isinstance(e, Neg):
        return Neg(derivative(e.arg, x))
    if isinstance(e, Add):
        return _sum([derivative(t, x) for t in e.terms])
    if isinstance(e, Mul):
        parts: list[Expr] = []
        for i, f in enumerate(e.factors):
            if f.free_of(x):
                continue
            parts.append(Mul((*e.factors[:i], derivative(f, x), *e.factors[i + 1 :])))
        return _sum(parts)
    if isinstance(e, Frac):
        if e.den.free_of(x):
            return Frac(derivative(e.num, x), e.den)
        top = Add((Mul((derivative(e.num, x), e.den)), Neg(Mul((e.num, derivative(e.den, x))))))
        return Frac(top, Pow(e.den, Int(2)))
    if isinstance(e, Pow):
        return _power_derivative(e, x)
    if isinstance(e, Root):
        index = rational_value(e.index)
        if index is None or index.denominator != 1 or index < 2:
            raise UnsupportedError("a root of this index")
        return Frac(Mul((e, derivative(e.radicand, x))), Mul((Int(int(index)), e.radicand)))
    if isinstance(e, Apply):
        return _apply_derivative(e, x)
    if isinstance(e, Integral) and e.upper is not None and e.lower is not None:
        return _integral_derivative(e, e.lower, e.upper, x)
    raise UnsupportedError(type(e).__name__)


def _integral_derivative(e: Integral, lower: Expr, upper: Expr, x: Sym) -> Expr:
    """``\\frac{d}{dx} \\int_a^x f(t)\\,dt = f(x)``, for a continuous ``f``."""
    if e.var == x or not e.expr.free_of(x):
        raise UnsupportedError("an integral with the variable inside")
    parts: list[Expr] = []
    for end, sign in ((upper, 1), (lower, -1)):
        if not end.free_of(x):
            rate = derivative(end, x)
            value = substitute(e.expr, {e.var: end})
            whole = value if rate == Int(1) else Mul((value, rate))
            parts.append(whole if sign > 0 else Neg(whole))
    return _sum(parts)


def _sum(parts: list[Expr]) -> Expr:
    kept = [p for p in parts if p != Int(0)]
    if not kept:
        return Int(0)
    return kept[0] if len(kept) == 1 else Add(tuple(kept))


def _power_derivative(e: Pow, x: Sym) -> Expr:
    db = derivative(e.base, x)
    if e.exp.free_of(x):
        n = rational_value(e.exp)
        if n == 1:
            return db  # (u^1)' = u', defined where u is (u^0 is not, at u = 0)
        lower = Add((e.exp, Neg(Int(1)))) if n is None else num(n - 1)
        return Mul((e.exp, Pow(e.base, lower), db))
    de = derivative(e.exp, x)
    if e.base.free_of(x):
        return Mul((e, Apply("ln", (e.base,)), de))
    # u^v = e^{v ln u}: (v' ln u + v u'/u) u^v
    inner = Add((Mul((de, Apply("ln", (e.base,)))), Frac(Mul((e.exp, db)), e.base)))
    return Mul((e, inner))


def _apply_derivative(e: Apply, x: Sym) -> Expr:
    if e.fn == "log":
        base, u = e.args
        if not base.free_of(x):
            raise UnsupportedError("a logarithm with a variable base")
        return Frac(derivative(u, x), Mul((u, Apply("ln", (base,)))))
    if e.fn == "polylog":
        order, inner = e.args
        return _polylog_derivative(order, inner, x)
    if len(e.args) != 1:
        raise UnsupportedError(f"the function {e.fn}")
    (u,) = e.args
    du = derivative(u, x)

    def times(g: Expr) -> Expr:
        return Mul((g, du))

    match e.fn:
        case "exp":
            return times(e)
        case "ln":
            if isinstance(u, Apply) and u.fn == "abs":  # ln|v| has the slope v'/v
                return Frac(derivative(u.args[0], x), u.args[0])
            return Frac(du, u)
        case "sin":
            return times(Apply("cos", (u,)))
        case "cos":
            return Neg(times(Apply("sin", (u,))))
        case "tan":
            return Frac(du, Pow(Apply("cos", (u,)), Int(2)))
        case "cot":
            return Neg(Frac(du, Pow(Apply("sin", (u,)), Int(2))))
        case "sec":
            return times(Mul((e, Apply("tan", (u,)))))
        case "csc":
            return Neg(times(Mul((e, Apply("cot", (u,))))))
        case "sinh":
            return times(Apply("cosh", (u,)))
        case "cosh":
            return times(Apply("sinh", (u,)))
        case "tanh":
            return Frac(du, Pow(Apply("cosh", (u,)), Int(2)))
        case "arctan":
            return Frac(du, Add((Int(1), Pow(u, Int(2)))))
        case "arcsin":
            return Frac(du, Root(Add((Int(1), Neg(Pow(u, Int(2)))))))
        case "arccos":
            return Neg(Frac(du, Root(Add((Int(1), Neg(Pow(u, Int(2))))))))
        case "abs":
            return Frac(Mul((u, du)), e)
    special = _special_slope(e.fn, u)
    if special is None:
        raise UnsupportedError(f"the function {e.fn}")
    return times(special)


def _polylog_derivative(order: Expr, u: Expr, x: Sym) -> Expr:
    """``\\frac{d}{du}\\operatorname{Li}_s(u) = \\frac{\\operatorname{Li}_{s-1}(u)}{u}`` with
    ``\\operatorname{Li}_1(u) = -\\ln(1 - u)``"""
    if not isinstance(order, Int) or order.value < 2:
        raise UnsupportedError("a polylogarithm of another order")
    if order.value == 2:
        lower: Expr = Neg(Apply("ln", (Add((Int(1), Neg(u))),)))
    else:
        lower = Apply("polylog", (Int(order.value - 1), u))
    return Mul((Frac(lower, u), derivative(u, x)))


def _special_slope(fn: str, u: Expr) -> Expr | None:
    """The derivative of a function that is defined by an integral, or of an inverse
    hyperbolic function, at ``u``."""
    square = Pow(u, Int(2))
    match fn:
        case "erf" | "erfc" | "erfi":
            power = Pow(Const(ConstKind.E), square if fn == "erfi" else Neg(square))
            slope = Frac(Mul((Int(2), power)), Root(Const(ConstKind.PI), Int(2)))
            return Neg(slope) if fn == "erfc" else slope
        case "Ei":
            return Frac(Pow(Const(ConstKind.E), u), u)
        case "li":
            return Frac(Int(1), Apply("ln", (u,)))
        case "Si" | "Ci" | "Shi" | "Chi":
            inner = {"Si": "sin", "Ci": "cos", "Shi": "sinh", "Chi": "cosh"}[fn]
            return Frac(Apply(inner, (u,)), u)
        case "FresnelS" | "FresnelC":
            angle = Frac(Mul((Const(ConstKind.PI), square)), Int(2))
            return Apply("sin" if fn == "FresnelS" else "cos", (angle,))
        case "arsinh":
            return Frac(Int(1), Root(Add((square, Int(1))), Int(2)))
        case "artanh":
            return Frac(Int(1), Add((Int(1), Neg(square))))
    return None


def is_analytic(e: Expr) -> bool:
    """No absolute value: on an interval where every node is defined and
    differentiable, ``e`` is analytic."""
    return not any(isinstance(n, Apply) and n.fn == "abs" for _, n in e.walk())


# -- the scanner ----------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class Piece:
    """An interval ``[lo, hi]`` and what is known of the roots in it."""

    lo: Fraction
    hi: Fraction
    kind: Kind


Condition = tuple[str, Expr]
"""``("ne", d)``, ``("gt", d)`` or ``("ge", d)``: ``d ≠ 0``, ``d > 0``,
``d ≥ 0``."""


def conditions_of(conditions: tuple[Expr, ...]) -> tuple[Condition, ...] | None:
    """Domain conditions ``d ≠ 0``, ``d > 0``, ``d ≥ 0`` as pairs, or
    ``None`` when one has another form."""
    out: list[Condition] = []
    for c in conditions:
        if isinstance(c, (Ne, Gt, Ge)) and rational_value(c.rhs) == 0:
            kind = "ne" if isinstance(c, Ne) else "gt" if isinstance(c, Gt) else "ge"
            out.append((kind, c.lhs))
        else:
            return None
    return tuple(out)


class Scanner:
    """Root isolation for ``f(x) = 0`` where the ``conditions`` (from
    :func:`conditions_of`) say where ``f`` is defined."""

    def __init__(self, f: Expr, x: Sym, conditions: tuple[Condition, ...]) -> None:
        self.x = x
        self.conditions = conditions
        self.analytic = is_analytic(f)
        self._derivatives: list[Expr] = [f]
        self.work = 0

    @property
    def f(self) -> Expr:
        return self._derivatives[0]

    def derivative(self, order: int) -> Expr:
        """``f^{(order)}`` (raises :class:`UnsupportedError`)."""
        while len(self._derivatives) <= order:
            self._derivatives.append(derivative(self._derivatives[-1], self.x))
        return self._derivatives[order]

    def value(self, lo: Fraction | None, hi: Fraction | None, order: int = 0) -> Iv | None:
        """A bound of ``f^{(order)}`` on ``[lo, hi]``."""
        self.work += 1
        if self.work > MAX_WORK:
            raise TooMuchWorkError
        return enclose(self.derivative(order), self.x, box(lo, hi))

    def sign_at(self, p: Fraction, order: int = 0) -> int | None:
        """The sign of ``f^{(order)}(p)`` when the bound decides it."""
        v = self.value(p, p, order)
        if v is None:
            return None
        if bool(v.a > 0):
            return 1
        if bool(v.b < 0):
            return -1
        return None

    def domain(self, lo: Fraction | None, hi: Fraction | None) -> str:
        """``"inside"``: every condition holds strictly on ``[lo, hi]`` (so
        ``f`` is defined and differentiable there); ``"outside"``: one fails
        everywhere; ``"mixed"`` otherwise."""
        state = "inside"
        for kind, d in self.conditions:
            self.work += 1
            v = enclose(d, self.x, box(lo, hi))
            if v is None:
                state = "mixed"
                continue
            if kind == "ne":
                if v.a == 0 and v.b == 0:
                    return "outside"
                if 0 in v:
                    state = "mixed"
            elif bool(v.a > 0):
                continue
            elif bool(v.b < 0) or (kind == "gt" and bool(v.b <= 0)):
                return "outside"
            else:
                state = "mixed"
        return state

    def classify(self, lo: Fraction, hi: Fraction) -> Kind | None:
        """``"none"`` or ``"one"`` when the interval is decided, else
        ``None`` (halve it)."""
        state = self.domain(lo, hi)
        if state == "outside":
            return "none"
        f = self.value(lo, hi)
        if f is not None and 0 not in f:
            return "none"
        if state != "inside" or f is None:
            return None
        d = self.value(lo, hi, 1)
        if d is None:
            return None
        monotone = 0 not in d or (self.analytic and (bool(d.a >= 0) or bool(d.b <= 0)))
        if not monotone:
            return None
        a, b = self.sign_at(lo), self.sign_at(hi)
        if a is None or b is None:
            return None
        return "one" if a != b else "none"

    def scan(self, lo: Fraction, hi: Fraction, cuts: tuple[Fraction, ...] = ()) -> list[Piece]:
        """Pieces covering ``[lo, hi]``, left to right. The interval is first
        cut at ``cuts`` (where ``f``'s sign is decided; around one where it is
        not, a small interval is cut out instead), then halved."""
        stack = list(reversed(self._first_cuts(lo, hi, cuts)))
        pieces: list[Piece] = []
        while stack:
            a, b = stack.pop()
            kind = self.classify(a, b)
            if kind is not None:
                pieces.append(Piece(a, b, kind))
                continue
            if b - a <= MIN_WIDTH:
                pieces.append(Piece(a, b, "pole" if self._pole(a, b) else "hole"))
                continue
            m = self._split(a, b)
            stack.extend(((m, b), (a, m)))
        return pieces

    def _first_cuts(
        self, lo: Fraction, hi: Fraction, cuts: tuple[Fraction, ...]
    ) -> list[tuple[Fraction, Fraction]]:
        points = [lo]
        for c in cuts:
            if not lo < c < hi:
                continue
            if self.sign_at(c) is not None or self.domain(c, c) == "outside":
                points.append(c)
                continue
            for width in (Fraction(1, 1000), Fraction(1, 10**6)):
                left, right = c - width, c + width
                if (
                    left > points[-1]
                    and right < hi
                    and None
                    not in (
                        self.sign_at(left),
                        self.sign_at(right),
                    )
                ):
                    points.extend((left, right))
                    break
        points.append(hi)
        return list(pairwise(points))

    def _split(self, a: Fraction, b: Fraction) -> Fraction:
        """The midpoint, or a point near it where ``f``'s sign is decided."""
        for t in (Fraction(1, 2), Fraction(3, 7), Fraction(4, 7), Fraction(1, 3), Fraction(2, 3)):
            m = a + (b - a) * t
            if self.sign_at(m) is not None:
                return m
        return a + (b - a) / 2

    def _pole(self, a: Fraction, b: Fraction) -> bool:
        """A point where ``f`` is undefined may be in ``[a, b]``, and ``|f|``
        is large at both ends."""
        possible = False
        for kind, d in self.conditions:
            if kind != "ne":
                continue
            v = enclose(d, self.x, box(a, b))
            if v is None or 0 in v:
                possible = True
        if not possible:
            return False
        for end in (a, b):
            v = self.value(end, end)
            if v is None or not (bool(v.a > POLE_SIZE) or bool(v.b < -POLE_SIZE)):
                return False
        return True

    def tail_free(self, w: Fraction, side: int) -> bool:
        """No root on ``[w, ∞)`` (``side`` 1) or ``(-∞, w]`` (``side`` -1)."""
        lo, hi = (w, None) if side > 0 else (None, w)
        state = self.domain(lo, hi)
        if state == "outside":
            return True
        f = self.value(lo, hi)
        if f is not None and 0 not in f:
            return True
        if state != "inside":
            return False
        for j in range(1, TAIL_ORDER + 1):
            try:
                d = self.value(lo, hi, j)
            except UnsupportedError:
                return False
            if d is None or 0 in d:
                continue
            s = 1 if bool(d.a > 0) else -1
            if all(self.sign_at(w, i) == s * side ** (j - i) for i in range(j)):
                return True
        return False


# -- rounding -------------------------------------------------------------------------
def decimals_for(lo: Fraction, hi: Fraction, significant: int = 4) -> int:
    """Decimal places for a root in ``[lo, hi]``: at least 4, and enough for
    ``significant`` significant digits."""
    m = max(abs(lo), abs(hi))
    if m == 0:
        return 4
    exponent = math.floor(math.log10(m))
    return max(4, significant - 1 - exponent)


def rounded(q: Fraction, places: int) -> Fraction:
    """``q`` rounded to ``places`` decimal places (halves away from 0)."""
    scale = 10**places
    n = math.floor(abs(q) * scale + Fraction(1, 2))
    return Fraction(n if q >= 0 else -n, scale)


def decimal_text(q: Fraction, places: int) -> str:
    """The decimal digits of ``|q|`` (``q`` a multiple of ``10^{-places}``),
    trailing zeros kept: ``1.1670``."""
    n = abs(q) * 10**places
    assert n.denominator == 1
    digits = str(n.numerator).rjust(places + 1, "0")
    return f"{digits[:-places]}.{digits[-places:]}" if places else digits
