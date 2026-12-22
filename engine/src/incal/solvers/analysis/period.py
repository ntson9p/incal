r"""The period of a function (ADR-0018, P4.9b).

For sums, products, quotients and powers of trigonometric functions of
``kx + c``: each part repeats every ``\frac{2\pi}{|k|}`` (``\sin``,
``\cos``, ``\sec``, ``\csc``) or ``\frac{\pi}{|k|}`` (``\tan``, ``\cot``,
and ``\sin^2``, ``|\sin|``, … for the even powers and absolute values of
the others); the function repeats at the least common multiple of these
periods. When already a part of it repeats the function (``\sin x \cos x``
repeats every ``π``), the smaller period is found by trying ``T/p`` for
small primes ``p``. The claim certificate (:mod:`incal.verify.analysis`)
proves that ``T`` is a period and that none smaller is.

A rational function that is not constant is not periodic; other functions
are refused (``period-unknown``), constants too (``period-constant``).
"""

from __future__ import annotations

import math
from fractions import Fraction

import mpmath

from incal.algebra.simplify import simplified
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    Claim,
    Const,
    ConstKind,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Rat,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.solvers.analysis.common import AnalysisError, fact
from incal.solvers.derivative.variants import linear_in
from incal.verify.analysis import WITNESSES, Definition
from incal.verify.evaluate import exact_value, mp_value

FULL = frozenset({"sin", "cos", "sec", "csc"})
HALF = frozenset({"tan", "cot"})
SMALL_PRIMES = (2, 3, 5, 7)
DIGITS = 30
TOLERANCE = mpmath.mpf(10) ** -20
PI = Const(ConstKind.PI)


def _trig_parts(body: Expr, x: Sym) -> list[Apply]:
    """The trigonometric functions of ``x`` in the body, each once, in the
    order they are written."""
    found: dict[Expr, None] = {}
    for _, n in body.walk():
        if isinstance(n, Apply) and (n.fn in FULL or n.fn in HALF) and not n.free_of(x):
            found[n] = None
    return [n for n in found if isinstance(n, Apply)]


def _shown_part(body: Expr, part: Apply) -> tuple[Expr, bool]:
    """The part as it stands in the body, and whether it is halved: every
    occurrence of ``\\sin u`` is an even power or an absolute value."""
    holders: list[Expr] = []
    for _, n in body.walk():
        if isinstance(n, Pow) and n.base == part:
            q = exact_value(n.exp, {})
            if q is not None and q.denominator == 1 and q % 2 == 0:
                holders.append(n)
                continue
        if isinstance(n, Apply) and n.fn == "abs" and n.args == (part,):
            holders.append(n)
            continue
    occurrences = sum(1 for _, n in body.walk() if n == part)
    bare = occurrences > len(holders)
    if holders and not bare and part.fn in FULL and len(set(holders)) == 1:
        return holders[0], True
    return part, False


def _value(e: Expr) -> mpmath.mpf | None:
    with mpmath.workdps(DIGITS):
        v = mp_value(e, {})
        if v is None or abs(mpmath.im(v)) > TOLERANCE:
            return None
        return mpmath.re(v)


def _repeats(d: Definition, t: Expr) -> bool:
    """``f(a + t) = f(a)`` at the witness points (three at least defined)."""
    x, seen = d.x, 0
    with mpmath.workdps(DIGITS):
        tv = _value(t)
        if tv is None:
            return False
        for a in WITNESSES:
            xa = mpmath.mpf(a.numerator) / a.denominator
            u, v = mp_value(d.body, {x: xa}), mp_value(d.body, {x: xa + tv})
            if u is None or v is None or not (mpmath.isfinite(u) and mpmath.isfinite(v)):
                continue
            if abs(u - v) > TOLERANCE * (1 + abs(u)):
                return False
            seen += 1
    return seen >= 3


def _part_period(d: Definition, part: Apply) -> tuple[Expr, Expr, str, dict[str, Param]]:
    """``(shown part, period, message, params)`` of one part."""
    x = d.x
    linear = linear_in(part.args[0], x)
    if linear is None:
        raise AnalysisError("period-unknown", "a trigonometric function of a nonlinear argument")
    k = simplified(linear[0])
    kv = _value(k)
    if kv is None or kv == 0:
        raise AnalysisError("period-unknown", "a coefficient whose sign is not known")
    size = k if kv > 0 else simplified(neg(k))
    shown, halved = _shown_part(d.body, part)
    full = part.fn in FULL and not halved
    base: Expr = mul(Int(2), PI) if full else PI
    period = simplified(Frac(base, size)) if size != Int(1) else simplified(base)
    key = "fn-period-full" if full else ("fn-period-half" if part.fn in HALF else "fn-period-even")
    params: dict[str, Param] = {
        "part": shown,
        "k": size,
        "period": period,
        "formula_period": Frac(base, Apply("abs", (Sym("k"),))),
    }
    return shown, period, key, params


def _lcm(periods: list[Expr]) -> tuple[Expr, list[Fraction]] | None:
    """The least common multiple of periods that are rational multiples of
    the first one, and those multiples."""
    first = _value(periods[0])
    if first is None:
        return None
    ratios: list[Fraction] = []
    for p in periods:
        v = _value(p)
        if v is None:
            return None
        with mpmath.workdps(DIGITS):
            q = Fraction(mpmath.nstr(v / first, 25)).limit_denominator(1000)
            if abs(v / first - mpmath.mpf(q.numerator) / q.denominator) > TOLERANCE:
                return None
        ratios.append(q)
    top = 1
    bottom = 0
    for q in ratios:
        top = top * q.numerator // math.gcd(top, q.numerator)
        bottom = math.gcd(bottom, q.denominator)
    multiple = Fraction(top, bottom)
    if multiple == 1:
        return periods[0], ratios
    return simplified(mul(num(multiple), periods[0])), ratios


def solve_period(d: Definition, _ctx: Context) -> Derivation:
    """Steps to the period, or to "not periodic" for a rational function."""
    x = d.x
    parts = _trig_parts(d.body, x)
    f = Sym(d.name)
    if not parts:
        if d.body.free_of(x):
            raise AnalysisError("period-constant", "a constant function has every period")
        if not _rational(d.body, x):
            raise AnalysisError("period-unknown", "not a trigonometric function")
        top = fact("fn.period", "fn-period-rational", d.equation, Claim("period", ()), {"f": f})
        return Derivation(d.equation, top.after, (top,), 1.0)
    stand_in: dict[Expr, Expr] = {p: Sym(f"_period_part_{i}") for i, p in enumerate(parts)}
    if not substitute(d.body, stand_in).free_of(x):
        raise AnalysisError("period-unknown", "x also stands outside the trigonometric functions")
    found = [_part_period(d, p) for p in parts]
    periods = [t for _, t, _, _ in found]
    distinct = list(dict.fromkeys(periods))
    lcm = _lcm(distinct)
    if lcm is None:
        raise AnalysisError("period-unknown", "periods that are not rational multiples")
    candidate, _ = lcm
    period = candidate
    reduced = True
    while reduced:
        reduced = False
        for prime in SMALL_PRIMES:
            smaller = simplified(Frac(period, Int(prime)))
            if _repeats(d, smaller):
                period, reduced = smaller, True
                break
    steps: list[Step] = []
    single = len(found) == 1 and found[0][0] == d.body
    if not single:
        for shown, part_period, key, params in found:
            steps.append(
                fact(
                    "fn.period-part",
                    key,
                    shown,
                    Claim("period", (part_period,)),
                    params,
                    level=Level.MINOR,
                )
            )
    claim = Claim("period", (period,))
    if single:
        _, _, key, params = found[0]
    elif period != candidate:
        key = "fn-period-smaller"
        params = {"lcm": candidate, "period": period, "f": f}
    elif len(distinct) == 1:
        key, params = "fn-period-one", {"period": period, "f": f}
    else:
        key, params = "fn-period-lcm", {"periods": _listed(distinct), "period": period, "f": f}
    steps.append(fact("fn.period", key, d.equation, claim, params))
    return Derivation(d.equation, claim, tuple(steps), float(len(steps)))


def _listed(periods: list[Expr]) -> Expr:
    return Tuple(tuple(periods), Meta(hints=("bare",)))


def _rational(e: Expr, x: Sym) -> bool:
    for _, n in e.walk():
        if n.free_of(x) or isinstance(n, (Sym, Int, Rat, Add, Mul, Neg, Frac)):
            continue
        if isinstance(n, Pow):
            q = exact_value(n.exp, {})
            if q is not None and q.denominator == 1:
                continue
        return False
    return True


__all__ = ["solve_period"]
