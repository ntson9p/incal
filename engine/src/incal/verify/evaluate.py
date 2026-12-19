"""Evaluating IR at sample points (docs/07 §1.3).

* :func:`exact_value`: exact rational arithmetic (``fractions.Fraction``) for
  rational functions. No rounding at all.
* :func:`mp_value`: high-precision complex evaluation with mpmath for
  everything else. ``Derivative`` nodes are evaluated by mpmath's numerical
  differentiation, so a derivative step is checked **independently** of the
  rules and of SymPy.

Both return ``None`` where the expression is undefined or not supported
(division by zero, ``Integral`` before Phase 2, …).

Unknown functions (a dependent ``y(x)``, a user's ``f``) have no value unless
:func:`mp_value` is given concrete ``functions`` for them: the verifier
checks steps such as ``\frac{d}{dx}y^2 = 2y\frac{dy}{dx}`` with seeded
random test functions in their place.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction
from typing import Any

import mpmath

from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Expr,
    Frac,
    Int,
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
}


KNOWN_FUNCTIONS = frozenset({*_FUNCTIONS, "log"})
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
    return None


def _apply(e: Apply, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    args = [_mp(a, env, fns) for a in e.args]
    if any(a is None for a in args):
        return None
    if e.fn == "log":
        base, x = args
        if base in (0, 1) or x == 0:
            return None
        return mpmath.log(x) / mpmath.log(base)
    fn = _FUNCTIONS.get(e.fn) or fns.get(e.fn)
    if fn is None or len(args) != 1:
        return None  # an unknown function without a test function: no value
    if e.fn == "ln" and args[0] == 0:
        return None
    return fn(args[0])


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
