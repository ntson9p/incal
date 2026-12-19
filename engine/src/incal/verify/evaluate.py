"""Evaluating IR at sample points (docs/07 §1.3).

* :func:`exact_value`: exact rational arithmetic (``fractions.Fraction``) for
  rational functions. No rounding at all.
* :func:`mp_value`: high-precision complex evaluation with mpmath for
  everything else. ``Derivative`` nodes are evaluated by mpmath's numerical
  differentiation, so a derivative step is checked **independently** of the
  rules and of SymPy.

Both return ``None`` where the expression is undefined or not supported
(division by zero, an indefinite ``Integral``, …). A **definite** integral
is evaluated by mpmath's tanh-sinh quadrature and accepted only when the
error estimate is far below the comparison tolerance; otherwise (a pole
inside the interval, slow convergence, an oscillating tail) it has no
value and the check cannot use that point.

Unknown functions (a dependent ``y(x)``, a user's ``f``) have no value unless
:func:`mp_value` is given concrete ``functions`` for them: the verifier
checks steps such as ``\frac{d}{dx}y^2 = 2y\frac{dy}{dx}`` with seeded
random test functions in their place.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction
from itertools import pairwise
from typing import Any

import mpmath

from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Bounds,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)

MAX_EXACT_EXPONENT = 64

Mpc = Any  # mpmath numbers are untyped
Functions = Mapping[str, Callable[[Mpc], Mpc]]
_NO_FUNCTIONS: Functions = {}


def exact_value(expr: Expr, env: Mapping[Sym, Fraction]) -> Fraction | None:
    """Exact value at rational ``env``, or ``None`` if not a rational
    function of the symbols (or undefined there)."""
    if isinstance(expr, Int):
        return Fraction(expr.value)
    if isinstance(expr, Rat):
        return Fraction(expr.p, expr.q)
    if isinstance(expr, Dec):
        return Fraction(expr.text)
    if isinstance(expr, Sym):
        return env.get(expr)
    if isinstance(expr, Neg):
        v = exact_value(expr.arg, env)
        return None if v is None else -v
    if isinstance(expr, Add):
        total = Fraction(0)
        for t in expr.terms:
            v = exact_value(t, env)
            if v is None:
                return None
            total += v
        return total
    if isinstance(expr, Mul):
        prod = Fraction(1)
        for f in expr.factors:
            v = exact_value(f, env)
            if v is None:
                return None
            prod *= v
        return prod
    if isinstance(expr, Frac):
        n, d = exact_value(expr.num, env), exact_value(expr.den, env)
        if n is None or d is None or d == 0:
            return None
        return n / d
    if isinstance(expr, Pow):
        b, e = exact_value(expr.base, env), exact_value(expr.exp, env)
        if b is None or e is None or e.denominator != 1 or abs(e) > MAX_EXACT_EXPONENT:
            return None
        if b == 0 and e <= 0:  # 0^0 and 0^(-n) are undefined
            return None
        return b ** int(e)
    if isinstance(expr, At):
        point = exact_value(expr.point, env)
        return None if point is None else exact_value(expr.expr, {**env, expr.var: point})
    if isinstance(expr, Bounds):
        lo, hi = exact_value(expr.lower, env), exact_value(expr.upper, env)
        if lo is None or hi is None:
            return None
        top = exact_value(expr.expr, {**env, expr.var: hi})
        bottom = exact_value(expr.expr, {**env, expr.var: lo})
        return None if top is None or bottom is None else top - bottom
    return None


_FUNCTIONS: dict[str, Callable[[Mpc], Mpc]] = {
    "sin": mpmath.sin,
    "cos": mpmath.cos,
    "tan": mpmath.tan,
    "cot": mpmath.cot,
    "sec": mpmath.sec,
    "csc": mpmath.csc,
    "arcsin": mpmath.asin,
    "arccos": mpmath.acos,
    "arctan": mpmath.atan,
    "arccot": mpmath.acot,
    "arcsec": mpmath.asec,
    "arccsc": mpmath.acsc,
    "sinh": mpmath.sinh,
    "cosh": mpmath.cosh,
    "tanh": mpmath.tanh,
    "coth": mpmath.coth,
    "sech": mpmath.sech,
    "csch": mpmath.csch,
    "arsinh": mpmath.asinh,
    "arcosh": mpmath.acosh,
    "artanh": mpmath.atanh,
    "exp": mpmath.exp,
    "ln": mpmath.log,
    "abs": mpmath.fabs,
    "erf": mpmath.erf,
    "erfc": mpmath.erfc,
    "erfi": mpmath.erfi,
    "Si": mpmath.si,
    "Ci": mpmath.ci,
    "Shi": mpmath.shi,
    "Chi": mpmath.chi,
    "Ei": mpmath.ei,
    "li": mpmath.li,
    "Gamma": mpmath.gamma,
    "FresnelS": mpmath.fresnels,
    "FresnelC": mpmath.fresnelc,
}


KNOWN_FUNCTIONS = frozenset({*_FUNCTIONS, "log", "polylog"})
"""Functions with a value; any other name is an unknown function."""


def mp_value(
    expr: Expr, env: Mapping[Sym, Mpc], functions: Functions = _NO_FUNCTIONS
) -> Mpc | None:
    """Value at ``env`` with the current mpmath precision, as an mpmath
    number (possibly complex), or ``None`` where undefined/unsupported.
    ``functions`` gives values to unknown functions by name."""
    try:
        return _mp(expr, env, functions)
    except (ZeroDivisionError, ValueError, OverflowError):
        return None


def _mp(e: Expr, env: Mapping[Sym, Mpc], fns: Functions = _NO_FUNCTIONS) -> Mpc | None:
    if isinstance(e, Int):
        return mpmath.mpf(e.value)
    if isinstance(e, Rat):
        return mpmath.mpf(e.p) / e.q
    if isinstance(e, Dec):
        return mpmath.mpf(e.text)
    if isinstance(e, Sym):
        return env.get(e)
    if isinstance(e, Const):
        return {
            ConstKind.E: mpmath.e,
            ConstKind.PI: mpmath.pi,
            ConstKind.I: mpmath.mpc(0, 1),
        }.get(e.kind)
    if isinstance(e, Neg):
        v = _mp(e.arg, env, fns)
        return None if v is None else -v
    if isinstance(e, Add):
        vals = [_mp(t, env, fns) for t in e.terms]
        return None if any(v is None for v in vals) else mpmath.fsum(vals)
    if isinstance(e, Mul):
        acc = mpmath.mpf(1)
        for f in e.factors:
            v = _mp(f, env, fns)
            if v is None:
                return None
            acc *= v
        return acc
    if isinstance(e, Frac):
        n, d = _mp(e.num, env, fns), _mp(e.den, env, fns)
        if n is None or d is None or d == 0:
            return None
        return n / d
    if isinstance(e, Pow):
        b, x = _mp(e.base, env, fns), _mp(e.exp, env, fns)
        if b is None or x is None or (b == 0 and mpmath.re(x) <= 0):
            return None
        return mpmath.power(b, x)
    if isinstance(e, Root):
        r, k = _mp(e.radicand, env, fns), _mp(e.index, env, fns)
        if r is None or k is None or k == 0:
            return None
        # Real odd roots of negative reals are real (\sqrt[3]{-8} = -2).
        if mpmath.im(r) == 0 and mpmath.im(k) == 0:
            r, k = mpmath.re(r), mpmath.re(k)  # a complex type with zero imaginary part
            if r < 0 and k == int(k) and int(k) % 2:
                return -mpmath.power(-r, 1 / k)
        return mpmath.power(r, 1 / k)
    if isinstance(e, Apply):
        return _apply(e, env, fns)
    if isinstance(e, Derivative):
        return _derivative(e, env, fns)
    if isinstance(e, At):
        point = _mp(e.point, env, fns)
        return None if point is None else _mp(e.expr, {**env, e.var: point}, fns)
    if isinstance(e, Bounds):
        return _bounds(e, env, fns)
    if isinstance(e, Integral) and e.lower is not None and e.upper is not None:
        return _definite(e, env, fns)
    return None


QUAD_GUARD_DIGITS = 20
"""Quadrature runs with this many extra digits and is accepted when its
error estimate is below ``10^-(dps - QUAD_GUARD_DIGITS)`` relative to the
value (``dps`` the caller's precision): endpoint singularities such as
``1/\\sqrt{x}`` cost tanh-sinh about half of its digits."""


def _definite(e: Integral, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    assert e.lower is not None and e.upper is not None
    a, b = _bound(e.lower, env, fns), _bound(e.upper, env, fns)
    if a is None or b is None:
        return None

    def f(t: Mpc) -> Mpc:
        v = _mp(e.expr, {**env, e.var: t}, fns)
        if v is None:
            raise ValueError("the integrand is undefined inside the interval")
        return v

    dps = mpmath.mp.dps
    tolerance = mpmath.mpf(10) ** (QUAD_GUARD_DIGITS - dps)
    values: list[Mpc] = []
    try:
        with mpmath.workdps(dps + QUAD_GUARD_DIGITS):
            kinks = _kinks(e, env, fns, a, b)
    except (ValueError, ZeroDivisionError, OverflowError, TypeError):
        return None
    split = sorted([*kinks, _split_point(a, b)], reverse=a > b)
    for points in ([a, *kinks, b], [a, *split, b]):
        try:
            with mpmath.workdps(dps + QUAD_GUARD_DIGITS):
                value, error = mpmath.quad(f, points, error=True)
        except (ValueError, ZeroDivisionError, OverflowError, TypeError):
            return None
        if not mpmath.isfinite(value) or error > tolerance * max(mpmath.mpf(1), abs(value)):
            return None
        values.append(value)
    first, second = values
    if abs(first - second) > tolerance * max(mpmath.mpf(1), abs(first)):
        return None  # the two node sets disagree: the estimate is not to be trusted
    return +first  # rounded to the caller's precision


_GOLDEN = (mpmath.sqrt(5) - 1) / 2


def _split_point(a: Mpc, b: Mpc) -> Mpc:
    """An interior point for the second quadrature (an irrational fraction
    of the way, away from the points where integrands are special).

    Tanh-sinh quadrature of a slowly decaying oscillating integrand over an
    infinite interval (``∫_0^∞ cos x² dx``, ``∫_0^∞ sin x/√x dx``)
    or across a pole (``∫_0^π tan x dx``) can return a huge value with a
    small error estimate: its two levels share the same dominant nodes. A
    second node set, split at this point, does not reproduce such a value,
    so the integral is reported as not evaluable instead of wrong."""
    if mpmath.isinf(a) and mpmath.isinf(b):
        return _GOLDEN
    if mpmath.isinf(b):
        return a + 1 + _GOLDEN
    if mpmath.isinf(a):
        return b - 1 - _GOLDEN
    return a + (b - a) * _GOLDEN


_INFINITIES = (ConstKind.INF, ConstKind.NEG_INF)


KINK_SAMPLES = 256
"""Samples of each ``|u|`` argument and denominator when looking for its
sign changes and zeros."""
SCAN_DIGITS = 20
"""Precision of those samples (the roots are found with full precision)."""


def _kinks(e: Integral, env: Mapping[Sym, Mpc], fns: Functions, a: Mpc, b: Mpc) -> list[Mpc]:
    """Points inside a finite ``[a, b]`` where the argument of an absolute
    value changes sign or a denominator is zero, so that quadrature works on
    smooth pieces: it converges fast on each (``\\int_{-2}^{2}|x|\\,dx`` is
    split at 0), and never evaluates the integrand where it is undefined
    (``\\int_0^2 \\frac{x^2 - 1}{x - 1}\\,dx`` is split at 1, where the
    integrand has a removable singularity; at a pole the pieces do not
    converge and the integral has no value, as before)."""
    if not (mpmath.isfinite(a) and mpmath.isfinite(b)):
        return []
    lo, hi = (a, b) if a <= b else (b, a)
    found: list[Mpc] = []
    for _, n in e.expr.walk():
        u = _breaking(n, e.var)
        if u is None:
            continue

        def g(t: Mpc, u: Expr = u) -> Mpc:
            v = _mp(u, {**env, e.var: t}, fns)
            return mpmath.nan if v is None else mpmath.re(v)

        grid = [lo + (hi - lo) * mpmath.mpf(i) / KINK_SAMPLES for i in range(KINK_SAMPLES + 1)]
        with mpmath.workdps(SCAN_DIGITS):  # signs only: roots are refined below
            values = [g(t) for t in grid]
        for (t0, v0), (t1, v1) in pairwise(zip(grid, values, strict=True)):
            if v0 == 0 and lo < t0:
                found.append(t0)
            elif v0 * v1 < 0:
                found.append(_sign_change(g, t0, t1, v0))
    inner = sorted({t for t in found if lo < t < hi})
    return inner if a <= b else inner[::-1]


def _breaking(n: Expr, x: Sym) -> Expr | None:
    """The argument of an absolute value or a denominator (also the base of a
    negative power) when it depends on ``x``."""
    if isinstance(n, Apply) and n.fn == "abs" and x in n.args[0].free_symbols():
        return n.args[0]
    if isinstance(n, Frac) and x in n.den.free_symbols():
        return n.den
    if isinstance(n, Pow) and x in n.base.free_symbols() and x not in n.exp.free_symbols():
        k = exact_value(n.exp, {})
        if k is not None and k < 0:
            return n.base
    return None


def _sign_change(g: Callable[[Mpc], Mpc], t0: Mpc, t1: Mpc, v0: Mpc) -> Mpc:
    """Where ``g`` changes sign between ``t0`` and ``t1`` (``g(t0) = v0``):
    the secant-type solver, or bisection where it does not converge (at the
    infinite slope of ``\\sqrt[3]{x}``, at a pole of ``g``)."""
    try:
        return mpmath.findroot(g, (t0, t1), solver="anderson")
    except (ValueError, ZeroDivisionError):
        pass
    for _ in range(mpmath.mp.prec + 8):
        middle = (t0 + t1) / 2
        v = g(middle)
        if v == 0 or not mpmath.isfinite(v):
            return middle
        if (v < 0) == (v0 < 0):
            t0, v0 = middle, v
        else:
            t1 = middle
    return (t0 + t1) / 2


def _bounds(e: Bounds, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    """``F(b) - F(a)`` for finite bounds."""
    a, b = _mp(e.lower, env, fns), _mp(e.upper, env, fns)
    if a is None or b is None:
        return None
    top, bottom = _mp(e.expr, {**env, e.var: b}, fns), _mp(e.expr, {**env, e.var: a}, fns)
    return None if top is None or bottom is None else top - bottom


def _bound(e: Expr, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    """A bound of a definite integral: a number or ±∞ (``-∞`` may be
    written ``Neg(∞)``, as the parser reads ``-\\infty``)."""
    if isinstance(e, Neg) and isinstance(e.arg, Const) and e.arg.kind in _INFINITIES:
        return -mpmath.inf if e.arg.kind is ConstKind.INF else mpmath.inf
    if isinstance(e, Const) and e.kind in _INFINITIES:
        return mpmath.inf if e.kind is ConstKind.INF else -mpmath.inf
    v = _mp(e, env, fns)
    if v is None or mpmath.im(v) != 0:
        return None
    return mpmath.re(v)


def _apply(e: Apply, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    args = [_mp(a, env, fns) for a in e.args]
    if any(a is None for a in args):
        return None
    if e.fn == "log":
        base, x = args
        if base in (0, 1) or x == 0:
            return None
        return mpmath.log(x) / mpmath.log(base)
    if e.fn == "polylog":
        order, z = args
        value = mpmath.polylog(order, z)
        return value if mpmath.isfinite(value) else None
    fn = _FUNCTIONS.get(e.fn) or fns.get(e.fn)
    if fn is None or len(args) != 1:
        return None  # an unknown function without a test function: no value
    if e.fn in ("ln", "Ci", "Chi", "li", "Ei") and args[0] == 0:
        return None  # logarithmic singularities at 0 (li at 1 is caught by mpmath)
    value = fn(args[0])
    return value if mpmath.isfinite(value) else None


def _derivative(e: Derivative, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    at = env.get(e.var)
    if at is None:
        return None

    def f(t: Mpc) -> Mpc:
        v = _mp(e.expr, {**env, e.var: t}, fns)
        if v is None:
            raise ValueError("undefined near the sample point")
        return v

    return mpmath.diff(f, at, e.order)
