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

A finite :class:`~incal.ir.nodes.Sum` or ``Product`` is computed term by
term (at most :data:`MAX_TERMS`); ``n!`` and ``\\binom{n}{k}`` have values
for whole numbers. An **infinite** sum or product has **no value here**: an
accelerated numerical value exists for divergent series too, and can be
wrong with several methods agreeing (ADR-0019, Context), so such a value is
never a check.

Unknown functions (a dependent ``y(x)``, a user's ``f``) have no value unless
:func:`mp_value` is given concrete ``functions`` for them: the verifier
checks steps such as ``\frac{d}{dx}y^2 = 2y\frac{dy}{dx}`` with seeded
random test functions in their place.

**Infinity and limits.** ``∞`` and ``-∞`` have the values ``±mpmath.inf``;
an expression without a value there (``∞ - ∞``, ``0 · ∞``) has none. A
``Limit`` is evaluated numerically (:func:`_limit`): its body is evaluated
along a sequence that approaches the limit point, ``t = p ± 10^{-2^k}`` or
``t = ±10^{2^k}`` for ``k = 1, …, 7``. Each value is computed twice, with
``c`` and ``2c`` extra digits per digit of ``10^{2^k}``, and kept only when
the two agree; ``c`` doubles (2, 4, 8, …) until they do, so cancellation
(``\\sqrt{t^2 + t} - t``, or ``\\cos t - 1 + t^2/2``, which is ``t^4/24``)
cannot hide the value (:func:`_stage`). The limit is
the last value when the sequence has settled, else its Richardson
extrapolation in ``2^{-k}`` (which is exact for ``\\frac{1}{\\ln t}``-type
convergence), accepted only when the estimated error is far below the
comparison tolerance; a sequence that grows without settling, with
increments that do not shrink, has the limit ``±∞``. Anything else
(oscillation, convergence slower than ``\\frac{1}{\\ln t}``) has no value,
and the check cannot use it.
"""

from __future__ import annotations

import functools
import operator
from collections.abc import Callable, Iterator, Mapping
from contextlib import contextmanager
from contextvars import ContextVar
from fractions import Fraction
from itertools import pairwise
from math import comb, factorial
from typing import Any, Final

import mpmath

from incal.ir.nodes import (
    COMBINATORIAL,
    SIGNALS,
    SWITCHES,
    Add,
    And,
    Apply,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Piecewise,
    Pow,
    Rat,
    Root,
    Sum,
    Sym,
)
from incal.ir.subst import substitute

MAX_EXACT_EXPONENT = 64
"""The largest exponent of a base with letters in it."""

MAX_EXACT_BITS = 2**20
"""The largest numerator or denominator (in bits) of an exact value that a
power, sum or product may build: ``((9^{64})^{64})^{64}`` and
``\\prod_{k=1}^{300} (k!)^{64}`` grow without bound otherwise."""

MAX_TERMS = 2000
"""The most terms of a finite sum or product that are computed."""
MAX_ALL_TERMS = 20_000
"""The most terms of nested sums and products, all levels together."""
MAX_FACTORIAL = 2000
"""The largest ``n`` for which ``n!`` (and the most factors for which
``\\binom{n}{k}``) is computed exactly."""

Mpc = Any  # mpmath numbers are untyped
Functions = Mapping[str, Callable[..., Mpc]]
_NO_FUNCTIONS: Functions = {}
_NO_LETTERS: Mapping[Sym, Mpc] = {}


def exact_value(expr: Expr, env: Mapping[Sym, Fraction]) -> Fraction | None:
    """Exact value at rational ``env``, or ``None`` if not a rational
    function of the symbols, with absolute values (or undefined there)."""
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
        if b is None or e is None or e.denominator != 1:
            return None
        if abs(e) > MAX_EXACT_EXPONENT and abs(b) != 1 and expr.base.free_symbols():
            return None  # 2^{100} is a number like any other
        if abs(b) != 1 and _bits(b) * abs(e) > MAX_EXACT_BITS:
            return None
        if b == 0 and e <= 0:  # 0^0 and 0^(-n) are undefined
            return None
        return b ** int(e)
    if isinstance(expr, Apply) and expr.fn == "abs" and len(expr.args) == 1:
        v = exact_value(expr.args[0], env)
        return None if v is None else abs(v)
    if isinstance(expr, Apply) and expr.fn == "step":
        v = exact_value(expr.args[0], env)
        return None if v is None else Fraction(int(v >= 0))
    if isinstance(expr, Apply) and expr.fn in SIGNALS:
        v = exact_value(expr.args[0], env)
        return None if v is None else _signal(expr.fn, v)
    if isinstance(expr, Piecewise):
        chosen = piece_at(expr, env)
        return None if chosen is None else exact_value(chosen, env)
    if isinstance(expr, Apply) and expr.fn in COMBINATORIAL:
        args = [exact_value(a, env) for a in expr.args]
        return _combinatorial(expr.fn, args)
    if isinstance(expr, BigOperator):
        ends = exact_value(expr.lower, env), exact_value(expr.upper, env)
        indices = _indices(*ends)
        if indices is None:
            return None
        acc = Fraction(0 if isinstance(expr, Sum) else 1)
        with _counted(len(indices)) as allowed:
            if not allowed:
                return None
            known = _terms_of(expr, env, 0)
            for i in indices:
                if i not in known:
                    known[i] = exact_value(expr.expr, {**env, expr.var: Fraction(i)})
                v = known[i]
                if v is None:
                    return None
                acc = acc + v if isinstance(expr, Sum) else acc * v
                if _bits(acc) > MAX_EXACT_BITS:
                    return None
        return acc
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


def _bits(v: Fraction) -> int:
    return max(v.numerator.bit_length(), v.denominator.bit_length())


_most_terms: ContextVar[int] = ContextVar("most terms", default=MAX_TERMS)


@contextmanager
def longer_sums(terms: int) -> Iterator[None]:
    """Allows up to ``terms`` terms in a sum or product inside the block."""
    token = _most_terms.set(terms)
    try:
        yield
    finally:
        _most_terms.reset(token)


_terms_left: ContextVar[list[int] | None] = ContextVar("terms left", default=None)


@contextmanager
def _counted(terms: int) -> Iterator[bool]:
    """Counts the terms of a sum or product and of the ones inside it:
    false when they are more than :data:`MAX_ALL_TERMS` together."""
    left = _terms_left.get()
    if left is not None:
        left[0] -= terms
        yield left[0] >= 0
        return
    token = _terms_left.set([MAX_ALL_TERMS - terms])
    try:
        yield True
    finally:
        _terms_left.reset(token)


_Terms = dict[tuple[Any, ...], dict[int, Any]]
_known_terms: ContextVar[_Terms | None] = ContextVar("known terms", default=None)


@contextmanager
def remembered_terms() -> Iterator[None]:
    """Inside the block, a term that was worked out for one sum or product
    is not worked out again for the next: ``\\prod_{k=m}^{300}`` has the same
    factors for every ``m``. The values are the same as without it."""
    if _known_terms.get() is not None:
        yield
        return
    token = _known_terms.set({})
    try:
        yield
    finally:
        _known_terms.reset(token)


def _terms_of(e: BigOperator, env: Mapping[Sym, Any], kind: int) -> dict[int, Any]:
    """The known terms of ``e`` by index, for these values of its other
    letters. ``kind`` is 0 for exact values, else the binary precision. Sums
    inside the term are always worked out: their terms are counted."""
    known = _known_terms.get()
    if known is None or any(isinstance(n, BigOperator) for _, n in e.expr.walk()):
        return {}
    others = tuple((s, env.get(s)) for s in e.expr.free_symbols() if s != e.var)
    return known.setdefault((kind, e.expr, e.var, others), {})


def _indices(lower: Fraction | None, upper: Fraction | None) -> range | None:
    """The whole numbers from ``lower`` to ``upper``, none when ``upper`` is
    ``lower - 1`` (the empty sum); ``None`` when the bounds are not whole,
    lie the wrong way round or are more than :data:`MAX_TERMS` apart
    (:func:`longer_sums`)."""
    if lower is None or upper is None or lower.denominator != 1 or upper.denominator != 1:
        return None
    first, last = int(lower), int(upper)
    if last < first - 1 or last - first >= _most_terms.get():
        return None
    return range(first, last + 1)


def _combinatorial(fn: str, args: list[Fraction | None]) -> Fraction | None:
    """``n!`` for a whole ``n \\ge 0``; ``\\binom{a}{k} = a(a-1)…(a-k+1)/k!``
    for a whole ``k \\ge 0`` and any ``a`` (0 for a whole ``a`` from 0 to
    ``k - 1``)."""
    if any(a is None for a in args):
        return None
    *tops, k = (a for a in args if a is not None)
    if k.denominator != 1 or not 0 <= k <= MAX_FACTORIAL:
        return None
    if fn == "factorial":
        return Fraction(factorial(int(k)))
    (a,) = tops
    if _bits(a) * k > MAX_EXACT_BITS:
        return None
    if a.denominator == 1:
        top, m = int(a), int(k)
        return Fraction(comb(top, m) if top >= 0 else (-1) ** m * comb(m - top - 1, m))
    row = _binomials(a)
    while len(row) <= k:
        i = len(row) - 1
        row.append(row[-1] * (a - i) / (i + 1))
    return row[int(k)]


@functools.lru_cache(maxsize=8)
def _binomials(a: Fraction) -> list[Fraction]:
    """``\\binom{a}{0}, \\binom{a}{1}, …``, as far as they were needed: the
    terms of a series ask for one after the other."""
    return [Fraction(1)]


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


def _uppergamma(a: Mpc, x: Mpc) -> Mpc:
    return mpmath.gammainc(a, x)  # the upper incomplete gamma function: ∫_x^∞


INTEGER_TOLERANCE = mpmath.mpf(10) ** -20
"""A parameter this close to an integer (relative) is that integer."""


def _integer_or_itself(p: Mpc) -> Mpc:
    """``p`` as the integer it is up to rounding, or ``p``. Sample points
    are small rationals, so a parameter such as ``1 + 1/n`` at ``n = -1/3``
    is an integer up to the rounding of the sample (at the caller's
    precision, while ``mpmath.diff`` works at a higher one: hence a fixed
    tolerance, or half the working precision if that is coarser)."""
    if mpmath.im(p) != 0:
        return p
    n = mpmath.nint(mpmath.re(p))
    tolerance = max(INTEGER_TOLERANCE, mpmath.mpf(2) ** (-(mpmath.mp.prec // 2)))
    return n if abs(p - n) <= tolerance * max(1, abs(n)) else p


def _hyp2f1(a: Mpc, b: Mpc, c: Mpc, z: Mpc) -> Mpc:
    """``₂F₁(a, b; c; z)``. Its parameters are taken as integers where they
    are integers up to rounding: a non-positive integer ``c`` is a pole (no
    value) unless ``a`` or ``b`` ends the series first, and next to the pole
    mpmath's value is only noise (``₂F₁(1, b; c; z)`` with
    ``b + 17 ≈ c + 16 ≈ 10^{-50}``)."""
    a, b, c = (_integer_or_itself(p) for p in (a, b, c))
    return mpmath.hyp2f1(a, b, c, z)


@functools.lru_cache(maxsize=64)
def _complete_pi(n: Mpc, m: Mpc, prec: int) -> Mpc:
    with mpmath.workprec(prec):
        return mpmath.ellippi(n, m)


def _elliptic_pi(*args: Mpc) -> Mpc:
    """mpmath's ``Π(n|m)`` and ``Π(n; φ|m)``, with the complete integral of
    the quasi-periodic part (``|Re φ| > π/2``) remembered: where it is not
    real mpmath integrates numerically (seconds), and a numeric derivative
    needs it at every step for the same ``n`` and ``m``."""
    if len(args) == 2:
        return _complete_pi(args[0], args[1], mpmath.mp.prec)
    n, phi, m = args
    with mpmath.extraprec(max(0, mpmath.mag(mpmath.re(phi)))):
        k = mpmath.nint(mpmath.re(phi) / mpmath.pi)
        if abs(mpmath.re(phi)) <= mpmath.pi / 2 or k == 0:
            return mpmath.ellippi(n, phi, m)
        shift = 2 * k * _complete_pi(n, m, mpmath.mp.prec)
        if mpmath.isinf(shift):
            return mpmath.inf
        return mpmath.ellippi(n, phi - mpmath.pi * k, m) + shift


NOISE_BITS = 24
"""A sine smaller than the rounding error of its argument times ``2^{24}`` is
0."""

_SPECIAL: dict[str, Callable[..., Mpc]] = {
    "EllipticF": mpmath.ellipf,  # (φ, m)
    "EllipticE": mpmath.ellipe,  # (m) or (φ, m)
    "EllipticPi": _elliptic_pi,  # (n, m) or (n, φ, m)
    "EllipticK": mpmath.ellipk,  # (m)
    "hyp2f1": _hyp2f1,  # (a, b, c, z)
    "uppergamma": _uppergamma,  # (a, x)
    "expint": mpmath.expint,  # (n, x): E_n(x)
    "digamma": mpmath.digamma,  # (x)
    "polygamma": mpmath.psi,  # (n, x): ψ^{(n)}(x)
    "zeta": mpmath.zeta,  # (s)
    "besselj": mpmath.besselj,  # (n, x): J_n(x)
}
"""The special functions of more than one argument (and ψ), with mpmath's
conventions, which are the IR's (:data:`incal.ir.nodes.KNOWN_FUNCTIONS`):
parameter ``m = k^2`` for the elliptic integrals, principal branches."""

KNOWN_FUNCTIONS = frozenset({*_FUNCTIONS, *_SPECIAL, *COMBINATORIAL, *SWITCHES, "log", "polylog"})
"""Functions with a value; any other name is an unknown function."""


MAX_ARGUMENT_BITS = 4096
"""Most functions are not evaluated at a number beyond ``2^{4096}`` in
absolute value (about ``10^{1233}``; limits are sampled up to ``10^{128}``):
``\\sin`` of it would need thousands of digits of π, and ``\\exp`` of it a
binary exponent of thousands of digits. The functions of
:data:`SCALE_FREE` are evaluated at any size."""

SCALE_FREE = frozenset({"ln", "log", "abs", "arctan", "arccot", "arsinh", "arcosh"})
"""Functions whose cost does not grow with the argument: ``\\ln`` of
``e^{10^{128}}`` (a limit sample of ``\\ln(1+e^x)/x``) is ``10^{128}``."""

MAX_RESULT_BITS = 2**1024
"""The largest binary exponent of a power that is evaluated
(``|b^x| < 2^{2^{1024}}``; ``e^t`` at the last limit sample ``t = 10^{128}``
has about ``2^{427}``). mpmath stores the exponent as an integer, which
stays cheap up to that size; a tower ``x^{x^{x^{x}}}`` goes past it."""


_RESULT_EXPONENT_BITS = MAX_RESULT_BITS.bit_length() - 1


def _huge(v: Mpc) -> bool:
    return bool(v != 0 and mpmath.isfinite(v) and mpmath.mag(v) > MAX_ARGUMENT_BITS)


def _power_too_large(b: Mpc, x: Mpc) -> bool:
    """``b^x`` would have a binary exponent beyond :data:`MAX_RESULT_BITS`.

    First a bound from the magnitudes alone (integers, so every ordinary
    power costs almost nothing): ``|x| ≤ 2^{mag(x)+1}`` and
    ``|\\ln b| ≤ |\\ln|b|| + π ≤ |mag(b)| + 6``. Only past it is
    ``|x \\ln b|`` worked out, to 64 bits. ``mag`` is an ``int`` exactly
    when its argument is finite and not 0."""
    mag_b, mag_x = mpmath.mag(b), mpmath.mag(x)
    if type(mag_b) is not int or type(mag_x) is not int:
        return False  # 0, an infinity or nan: mpmath's power handles them
    if mag_x + 1 + (abs(mag_b) + 6).bit_length() <= _RESULT_EXPONENT_BITS:
        return False
    with mpmath.workprec(64):
        size = abs(x * mpmath.log(b))
    return bool(size > MAX_RESULT_BITS)


def mp_value(
    expr: Expr, env: Mapping[Sym, Mpc], functions: Functions = _NO_FUNCTIONS
) -> Mpc | None:
    """Value at ``env`` with the current mpmath precision, as an mpmath
    number (possibly complex), or ``None`` where undefined/unsupported.
    ``functions`` gives values to unknown functions by name.

    Limits and integrals need a precision well above
    :data:`QUAD_GUARD_DIGITS`: they are accurate to
    ``10^-(dps - QUAD_GUARD_DIGITS)``, which says nothing at mpmath's
    default of 15 digits."""
    try:
        v = _mp(expr, env, functions)
    except (ZeroDivisionError, ValueError, OverflowError):
        return None
    return None if v is None or mpmath.isnan(v) else v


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
            ConstKind.EULER: mpmath.euler,
            ConstKind.I: mpmath.mpc(0, 1),
            ConstKind.INF: mpmath.inf,
            ConstKind.NEG_INF: -mpmath.inf,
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
        if _power_too_large(b, x):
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
    if isinstance(e, Piecewise):
        chosen = mp_piece(e, env, fns)
        return None if chosen is None else _mp(chosen, env, fns)
    if isinstance(e, Derivative):
        return _derivative(e, env, fns)
    if isinstance(e, At):
        point = _mp(e.point, env, fns)
        return None if point is None else _mp(e.expr, {**env, e.var: point}, fns)
    if isinstance(e, Bounds):
        return _bounds(e, env, fns)
    if isinstance(e, Integral) and e.lower is not None and e.upper is not None:
        return _definite(e, env, fns)
    if isinstance(e, Limit):
        return _limit(e, env, fns)
    if isinstance(e, BigOperator):
        return _finite(e, env, fns)
    return None


def _whole(v: Mpc | None) -> Fraction | None:
    """A numerical value that is exactly a whole number."""
    if v is None or mpmath.im(v) != 0 or not mpmath.isfinite(v):
        return None
    r = mpmath.re(v)
    return Fraction(int(r)) if abs(r) <= MAX_WHOLE and r == int(r) else None


MAX_WHOLE = 10**9
"""The largest index at which terms are evaluated."""


def _finite(e: BigOperator, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    """A finite sum or product, term by term; an infinite one has no value."""
    if e.is_infinite:
        return None
    lower, upper = _mp(e.lower, env, fns), _mp(e.upper, env, fns)
    indices = _indices(_whole(lower), _whole(upper))
    if indices is None:
        return None
    acc = mpmath.mpf(0 if isinstance(e, Sum) else 1)
    with _counted(len(indices)) as allowed:
        if not allowed:
            return None
        known = {} if fns else _terms_of(e, env, mpmath.mp.prec)
        for i in indices:
            if i not in known:
                known[i] = _mp(e.expr, {**env, e.var: mpmath.mpf(i)}, fns)
            v = known[i]
            if v is None:
                return None
            acc = acc + v if isinstance(e, Sum) else acc * v
    return acc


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
    if a == b and mpmath.isfinite(a):
        return mpmath.mpf(0)
    return definite(e, a, b, env, fns)


def definite(
    e: Integral,
    a: Mpc,
    b: Mpc,
    env: Mapping[Sym, Mpc] = _NO_LETTERS,
    fns: Functions = _NO_FUNCTIONS,
) -> Mpc | None:
    """``\\int_a^b`` of the integrand of ``e``, by quadrature."""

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


def _signal(fn: str, u: Any) -> Any:
    """``sgn``, ``rect`` and ``tri``; at a jump the value in the middle"""
    if fn == "sgn":
        return type(u)((u > 0) - (u < 0))
    size = abs(u)
    if fn == "rect":
        return type(u)((2 * size < 1) + (2 * size <= 1)) / 2
    return max(type(u)(0), 1 - size) if fn == "tri" else None


def _apply(e: Apply, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    args = [_mp(a, env, fns) for a in e.args]
    if any(a is None for a in args):
        return None
    if e.fn not in SCALE_FREE and any(_huge(a) for a in args):
        return None
    if e.fn == "step":
        (u,) = args
        return None if mpmath.im(u) else mpmath.mpf(int(mpmath.re(u) >= 0))
    if e.fn in SIGNALS:
        (u,) = args
        if e.fn == "sinc":
            return mpmath.sincpi(u)
        return None if mpmath.im(u) else _signal(e.fn, mpmath.re(u))
    if e.fn in COMBINATORIAL:
        return _mp_combinatorial(e.fn, args)
    if e.fn == "log":
        base, x = args
        if base in (0, 1) or x == 0:
            return None
        return mpmath.log(x) / mpmath.log(base)
    if e.fn == "polylog":
        order, z = args
        value = mpmath.polylog(order, z)
        return value if mpmath.isfinite(value) else None
    special = _SPECIAL.get(e.fn)
    if special is not None:
        try:
            value = special(*args)
        except mpmath.libmp.NoConvergence:
            return None  # a series that mpmath cannot sum to the working precision
        return value if mpmath.isfinite(value) else None
    fn = _FUNCTIONS.get(e.fn) or fns.get(e.fn)
    if fn is None or (len(args) != 1 and e.fn not in fns):
        return None  # an unknown function without a test function: no value
    if e.fn in ("ln", "Ci", "Chi", "Ei") and args[0] == 0:
        return None  # logarithmic singularities at 0 (li(0) = 0; li at 1 is caught by mpmath)
    value = fn(*args)
    if e.fn in _WAVES and mpmath.im(args[0]) == 0:
        return _without_noise(args[0], value)
    return value if mpmath.isfinite(value) else None


_ORDER: Final[dict[type[Expr], Callable[[Any, Any], bool]]] = {
    Lt: operator.lt,
    Le: operator.le,
    Gt: operator.gt,
    Ge: operator.ge,
    Eq: operator.eq,
    Ne: operator.ne,
}


def _condition(c: Expr, value: Callable[[Expr], Any | None]) -> bool | None:
    """Whether a condition such as ``0 \\le t < 2`` holds for numbers."""
    if isinstance(c, Claim):
        return True if c.kind == "otherwise" else None
    if isinstance(c, (And, Or)):
        found = [_condition(i, value) for i in c.items]
        if None in found:
            return None
        return all(found) if isinstance(c, And) else any(found)
    compare = _ORDER.get(type(c))
    if compare is None:
        return None
    a, b = (value(side) for side in c.children())
    if a is None or b is None:
        return None
    return compare(a, b)


def piece_at(e: Piecewise, env: Mapping[Sym, Fraction]) -> Expr | None:
    """The piece of a function that holds at rational numbers; ``None``: none
    does, or this is not decided."""
    return _piece(e, lambda side: exact_value(side, env))


def mp_piece(e: Piecewise, env: Mapping[Sym, Mpc], fns: Functions = _NO_FUNCTIONS) -> Expr | None:
    """The piece that holds at these numbers, or ``None``"""

    def real(side: Expr) -> Mpc | None:
        v = _mp(side, env, fns)
        return None if v is None or mpmath.im(v) else mpmath.re(v)

    return _piece(e, real)


def _piece(e: Piecewise, value: Callable[[Expr], Any | None]) -> Expr | None:
    for piece, condition in e.pieces:
        holds = _condition(condition, value)
        if holds is None:
            return None
        if holds:
            return piece
    return None


def _without_noise(t: Mpc, value: Mpc) -> Mpc | None:
    """The value of a trigonometric function at ``t``, which is only known to
    the working precision: ``\\sin\\pi`` is computed as ``10^{-51}`` and
    ``\\sec\\frac{3\\pi}{2}`` as ``10^{50}``. The first is 0, the second has no
    value."""
    if not mpmath.isfinite(value):
        return None
    room = mpmath.mag(t) - mpmath.mp.prec + NOISE_BITS
    size = mpmath.mag(value)
    if size <= room:
        return mpmath.mpf(0)
    return None if size >= -room else value


def _mp_combinatorial(fn: str, args: list[Mpc]) -> Mpc | None:
    """``n!`` and ``\\binom{a}{k}`` where the lower argument (``n``, ``k``)
    is a whole number ``\\ge 0`` (up to :data:`MAX_ARGUMENT_BITS` bits):
    ``n!`` of a large ``n`` is a float with a large exponent, which the
    limits ``n → ∞`` need."""
    k = args[-1]
    if mpmath.im(k) != 0 or not mpmath.isfinite(k) or k < 0 or not mpmath.isint(k):
        return None
    try:
        value = mpmath.factorial(k) if fn == "factorial" else mpmath.binomial(args[0], k)
    except (ValueError, OverflowError, ZeroDivisionError):
        return None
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


# -- limits --------------------------------------------------------------------------------
LIMIT_STAGES = 7
"""The body of a limit is evaluated at ``t = p ± 10^{-2^k}`` (or
``t = ±10^{2^k}``) for ``k = 1, …, LIMIT_STAGES``: up to ``10^{128}``."""
LIMIT_EXTRA_STAGES = 1
"""Stages added when the sequence has not settled yet (``2\\sqrt{t}\\ln t``
as ``t → 0^+`` is still about ``10^{-30}`` at ``t = 10^{-64}``)."""
LIMIT_TAIL = 4
"""The last stages that must all have a value."""
LIMIT_GUARD_DIGITS = 20
"""Extra digits for every stage, as for quadrature."""
CANCELLATION_DIGITS = 2
"""Extra digits per digit of ``10^{2^k}`` at first: enough for the
cancellation in sums such as ``\\sqrt{t^2 + t} - t`` or
``\\ln(t + 1) - \\ln t``, which lose about one digit per digit of
``t``."""
MAX_CANCELLATION_DIGITS = 32
"""The most extra digits per digit of ``10^{2^k}``. A stage is evaluated
with :data:`CANCELLATION_DIGITS` and with twice as many, and its value is
taken only when the two agree; otherwise the allowance doubles again (2, 4,
8, 16, 32). Near a finite point a cancellation of order ``m`` loses about ``m``
digits per digit of ``10^{2^k}``: ``\\cos t - 1 + t^2/2`` is ``t^4/24``, so
at ``t = 10^{-128}`` it needs more than 512 digits."""
GROWTH_RATIO = mpmath.mpf("0.9")
"""A sequence diverges to ``±∞`` when its increments keep (at least) this
fraction of their size from one stage to the next: ``\\ln\\ln t`` grows by
``\\ln 2`` per stage, a convergent ``c - 2^{-k}`` by half as much each time."""


def _limit(e: Limit, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    """The numerical value of a limit (see the module docstring); ``±∞``
    for a limit that is infinite, ``None`` when it cannot be told."""
    if any(isinstance(n, (Integral, Derivative, Limit)) for _, n in e.expr.walk()):
        return None  # quadrature at every stage would cost seconds
    if e.expr.free_of(e.var):
        return _mp(e.expr, env, fns)
    infinite = _infinity(e.point)
    if e.var.domain is Domain.INTEGER:
        return _sequence(e, env, fns) if infinite == 1 else None
    if infinite:
        return _off_grid(e, env, fns, infinite)
    if e.side is not None:
        return _off_grid(e, env, fns, 1 if e.side == "+" else -1)
    above, below = _off_grid(e, env, fns, 1), _off_grid(e, env, fns, -1)
    if above is None or below is None:
        return None
    if mpmath.isinf(above) or mpmath.isinf(below):
        return above if above == below else None
    scale = max(mpmath.mpf(1), abs(above))
    return above if abs(above - below) <= _limit_tolerance(mpmath.mp.dps) * scale else None


_WAVES = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})
OFF_GRID = (mpmath.mpf(2), mpmath.mpf(3), mpmath.mpf(5))
"""Factors ``\\sqrt{2}``, ``\\sqrt{3}``, ``\\sqrt{5}`` (their squares) for more
samples of a limit with sines or cosines: ``10^{2^k}`` is a whole number,
so ``\\sin(\\pi t)`` is 0 at every one of the usual samples."""
OFF_GRID_LOSS = 100
"""How much farther from the limit than the usual samples those may be."""


def _off_grid(e: Limit, env: Mapping[Sym, Mpc], fns: Functions, direction: int) -> Mpc | None:
    """:func:`_one_sided`, and for a body with sines or cosines of the
    variable the same value at samples that are not whole numbers (nor one
    divided by a whole number)."""
    found = _one_sided(e, env, fns, direction)
    if found is None or not any(
        isinstance(n, Apply) and n.fn in _WAVES and not n.free_of(e.var) for _, n in e.expr.walk()
    ):
        return found
    dps, far = mpmath.mp.dps, bool(_infinity(e.point))
    for k in range(LIMIT_STAGES - 2, LIMIT_STAGES + 1):
        usual = _stage(e, env, fns, direction=direction, digits=2**k, dps=dps)
        if usual is None:
            continue
        for square in OFF_GRID:
            with mpmath.workdps(dps + 2 ** (k + 1) + LIMIT_GUARD_DIGITS):
                factor = mpmath.sqrt(square if far else 1 / square)
            other = _stage(e, env, fns, direction=direction, digits=2**k, dps=dps, factor=factor)
            if other is None or not _agrees_with(found, usual, other, _limit_tolerance(dps)):
                return None
    return found


def _agrees_with(limit: Mpc, usual: Mpc, other: Mpc, tolerance: Mpc) -> bool:
    """``other`` is about as near to the ``limit`` as ``usual``, or, when
    the limit is infinite, about as large (it lies nearer to the point)."""
    if mpmath.isinf(limit):
        size = mpmath.re(other) * mpmath.sign(limit)
        return bool(mpmath.im(other) == 0 and 3 * size > abs(usual))
    allowed = OFF_GRID_LOSS * abs(usual - limit) + tolerance * max(1, abs(limit))
    return bool(abs(other - limit) <= allowed)


SEQUENCE_OFFSETS = (0, 1, 2, 3)
"""Added to the samples ``10^{2^k}`` of a limit over the whole numbers,
which are all even and the same modulo 3: ``(-1)^n`` has the value 1 at
every one of them."""


def _sequence(e: Limit, env: Mapping[Sym, Mpc], fns: Functions) -> Mpc | None:
    """The limit of a sequence, when it is the same along ``10^{2^k} + j``
    for every ``j`` of :data:`SEQUENCE_OFFSETS`."""
    found: Mpc | None = None
    for j in SEQUENCE_OFFSETS:
        body = substitute(e.expr, {e.var: Add((e.var, Int(j)))}) if j else e.expr
        value = _one_sided(Limit(body, e.var, e.point), env, fns, 1)
        if value is None:
            return None
        if found is None:
            found = value
        elif mpmath.isinf(found) or mpmath.isinf(value):
            if found != value:
                return None
        elif abs(found - value) > _limit_tolerance(mpmath.mp.dps) * max(1, abs(found)):
            return None
    return found


def _infinity(e: Expr) -> int:
    """``1`` for ``∞``, ``-1`` for ``-∞`` (also written ``-(∞)``), else 0."""
    if isinstance(e, Neg):
        return -_infinity(e.arg)
    if isinstance(e, Const) and e.kind in _INFINITIES:
        return 1 if e.kind is ConstKind.INF else -1
    return 0


def _limit_tolerance(dps: int) -> Mpc:
    """The accuracy a limit must have at the caller's precision ``dps``
    (as for quadrature)."""
    return mpmath.mpf(10) ** (QUAD_GUARD_DIGITS - dps)


def _one_sided(e: Limit, env: Mapping[Sym, Mpc], fns: Functions, direction: int) -> Mpc | None:
    """The limit along ``t = p + direction · 10^{-2^k}`` (finite ``p``) or
    ``t = direction · 10^{2^k}`` (``p = ±∞``)."""
    dps = mpmath.mp.dps
    infinite = bool(_infinity(e.point))
    if not infinite:
        p = _mp(e.point, env, fns)
        if p is None or mpmath.im(p) != 0:
            return None
    values: list[Mpc | None] = []
    for k in range(1, LIMIT_STAGES + LIMIT_EXTRA_STAGES + 1):
        values.append(_stage(e, env, fns, direction=direction, digits=2**k, dps=dps))
        if k < LIMIT_STAGES:
            continue
        tail = values[-LIMIT_TAIL:]
        if any(v is None for v in tail):
            return None
        defined: list[Mpc] = []
        for v in reversed(values):
            if v is None:
                break
            defined.insert(0, v)
        with mpmath.workdps(dps + LIMIT_GUARD_DIGITS):
            found = _settle(defined, _limit_tolerance(dps))
        if found is not None:
            return found
    return None


def _stage(
    e: Limit,
    env: Mapping[Sym, Mpc],
    fns: Functions,
    *,
    direction: int,
    digits: int,
    dps: int,
    factor: Mpc = 1,
) -> Mpc | None:
    """The body of the limit at the stage ``10^{digits}`` (times ``factor``), to the accuracy
    of :func:`_limit_tolerance`: the values with ``c`` and ``2c`` extra
    digits per digit (:data:`CANCELLATION_DIGITS` and up) must agree.

    An exact zero is what a term too small for the precision leaves behind
    (``1 + t^8`` rounds to ``1``, and ``(1 + t^8) - 1`` is ``0``), so a pair
    with a zero is not taken as agreement until the allowance is
    :data:`MAX_CANCELLATION_DIGITS`; nor is a pair without values (dividing
    by that zero), which gives ``None`` only there."""
    tolerance = _limit_tolerance(dps)
    allowance = CANCELLATION_DIGITS
    previous = _stage_at(
        e, env, fns, direction=direction * factor, digits=digits, dps=dps + allowance * digits
    )
    while allowance < MAX_CANCELLATION_DIGITS:
        allowance *= 2
        current = _stage_at(
            e, env, fns, direction=direction * factor, digits=digits, dps=dps + allowance * digits
        )
        if previous is not None and current is not None:
            zero = previous == 0 or current == 0
            with mpmath.workdps(dps + LIMIT_GUARD_DIGITS):
                close = abs(previous - current) <= tolerance * max(1, abs(current))
            if close and (not zero or allowance >= MAX_CANCELLATION_DIGITS):
                return current
        previous = current
    return None


def _stage_at(
    e: Limit, env: Mapping[Sym, Mpc], fns: Functions, *, direction: Mpc, digits: int, dps: int
) -> Mpc | None:
    """The body at ``t = p + direction · 10^{-digits}`` (or ``direction ·
    10^{digits}`` at ``±∞``) with ``dps`` plus :data:`LIMIT_GUARD_DIGITS`
    digits."""
    with mpmath.workdps(dps + LIMIT_GUARD_DIGITS):
        step = mpmath.mpf(10) ** digits
        if _infinity(e.point):
            t = direction * step
        else:
            p = _mp(e.point, env, fns)
            if p is None:
                return None
            t = mpmath.re(p) + direction / step
        try:
            v = _mp(e.expr, {**env, e.var: t}, fns)
        except (ZeroDivisionError, ValueError, OverflowError):
            v = None
        if v is not None and not mpmath.isfinite(v):
            v = None
        return v


def _settle(values: list[Mpc], tolerance: Mpc) -> Mpc | None:
    """The limit of a sequence (at least :data:`LIMIT_TAIL` values), to
    within ``tolerance`` (relative)."""
    if all(abs(mpmath.im(v)) <= tolerance * max(1, abs(v)) for v in values):
        reals = [mpmath.re(v) for v in values]
        grows = _divergence(reals[-LIMIT_TAIL:])
        if grows:
            return grows * mpmath.inf
        values = reals
    last, before = values[-1], values[-2]
    if abs(last - before) <= tolerance * max(1, abs(last)):
        return +last
    # Richardson extrapolation: values = L + c_1 2^{-k} + c_2 4^{-k} + …
    table = [list(values)]
    for j in range(1, len(values)):
        previous = table[-1]
        factor = mpmath.mpf(2) ** j
        table.append(
            [
                previous[i] + (previous[i] - previous[i - 1]) / (factor - 1)
                for i in range(1, len(previous))
            ]
        )
    best, error = None, mpmath.inf
    for j in range(1, len(table)):
        row = table[j]
        if len(row) < 2:
            break
        change = abs(row[-1] - row[-2])
        if change < error:
            best, error = row[-1], change
    if best is None or error > tolerance * max(1, abs(best)):
        return None
    return +best


def _divergence(values: list[Mpc]) -> int:
    """``±1`` when the real ``values`` move away from 0 with one sign and
    increments that do not shrink (see :data:`GROWTH_RATIO`), else 0."""
    sign = 1 if values[-1] > 0 else -1
    if any(v * sign <= 0 for v in values) or abs(values[-1]) < 1:
        return 0
    sizes = [abs(v) for v in values]
    steps = [b - a for a, b in pairwise(sizes)]
    if any(s <= 0 for s in steps):
        return 0
    if any(b < GROWTH_RATIO * a for a, b in pairwise(steps)):
        return 0
    return sign
