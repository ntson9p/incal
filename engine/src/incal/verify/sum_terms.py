r"""Which terms of a sum, a product or a series have no real value.

``\sum_{k=0}^{n} \frac{k^2}{k}`` has none: its first term is ``\frac{0}{0}``.
Rules that work on the term (``\frac{k^2}{k} = k``) do not see that, because
two expressions count as equal where both have a value. So the terms are
looked at one by one: the first :data:`NEAR` from the lower bound on, the
whole roots of the denominators, and the terms at bounds with letters
(``\sum_{k=1}^{n} \frac{1}{n-k}``).

A term counts as undefined only when a part of it has no real value for a
known reason, at every value of the other letters that was tried. A number
that is merely too large to work out does not count, and neither does a root
or a logarithm with a letter ``x`` in it: ``\sqrt{x - 20}`` has values too.

An infinite series has no last term, so the whole numbers next to the zeros
of a polynomial under a root or in a logarithm are looked at too:
``\sum_{n=1}^{\infty} \ln(100 - n)`` has no term with ``n = 100``.
"""

from __future__ import annotations

import math
import random
from collections.abc import Iterator, Mapping
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.algebra import poly
from incal.algebra.terms import Options, read_sum
from incal.ir.build import num
from incal.ir.nodes import (
    Apply,
    BigOperator,
    Const,
    Domain,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.polynomial import read_polynomial

NEAR: Final = 60
"""Terms looked at from a lower bound without letters on."""
AROUND: Final = 12
"""With letters in the lower bound: the indices from ``-12`` to ``12``."""
DRAWS: Final = 6
"""Usual values of the other letters; two large ones come after them:
``(m - 20)!`` has values too."""
MODERATE: Final = 1000
"""A power or a factorial of numbers up to this size can be worked out."""
MAX_INNER: Final = 200
"""Terms of a sum inside the term."""
DIGITS: Final = 30
SMALL: Final = mpmath.mpf(10) ** -15

_WHOLE: Final = (Domain.INTEGER, Domain.NATURAL)

Env = Mapping[Sym, Fraction]


def undefined_term(op: BigOperator) -> Expr | None:
    """The index of the first term found that has no real value. In an
    infinite series ``0^0`` counts as 1, the usual convention there."""
    lower, upper = _whole(op.lower), _whole(op.upper)
    if lower is not None:
        for i in _indices(op, lower, upper):
            if _undefined(op, num(Fraction(i))):
                return num(Fraction(i))
    if op.is_infinite:
        return None
    for end in (op.lower, op.upper):
        if end.free_symbols() and _undefined(op, end):
            return end
    if lower is None and _goes_through_zero(op) and _undefined(op, Int(0)):
        return Int(0)  # \sum_{k=-n}^{n} \frac{1}{k}
    return None


def zero_power_term(op: BigOperator) -> Expr | None:
    """The index of a term with ``0^0`` in it: ``\\sum_{n=0}^{\\infty}
    (\\arctan n)^n`` has one for ``n = 0``."""
    lower = _whole(op.lower)
    powers = [e for _, e in op.expr.walk() if isinstance(e, Pow) and not e.exp.free_of(op.var)]
    if lower is None or not powers:
        return None
    for i in _indices(op, lower, _whole(op.upper)):
        if any(_is_zero_power(e, {op.var: Fraction(i)}) for e in powers):
            return num(Fraction(i))
    return None


def _is_zero_power(e: Expr, env: Env) -> bool:
    return isinstance(e, Pow) and _is_zero(e.base, env) and _is_zero(e.exp, env)


def _goes_through_zero(op: BigOperator) -> bool:
    """``-n`` or ``1 - n`` below and ``n`` above."""
    upper = read_sum(op.upper, Options(expand=True, combine=True))
    return _is_falling(op.lower) and all(t.coef > 0 for t in upper)


def _is_falling(lower: Expr) -> bool:
    letters = [t for t in read_sum(lower, Options(expand=True, combine=True)) if t.factors]
    return bool(letters) and all(t.coef < 0 for t in letters)


def defined_from(op: BigOperator) -> int | None:
    """For a lower bound with letters: the least whole number from which on
    every term has a real value, or ``None`` when no term was found that has
    none. ``\\sum_{k=m}^{n} \\frac{1}{k}`` needs ``m \\ge 1``."""
    if op.is_infinite or _whole(op.lower) is not None:
        return None
    far = [r for r in _poles(op) if r > AROUND]
    for i in (*sorted(far, reverse=True), *range(AROUND, -AROUND - 1, -1)):
        if _undefined(op, num(Fraction(i))):
            return i + 1
    return None


def _whole(e: Expr) -> int | None:
    v = rational_value(e)
    return int(v) if v is not None and v.denominator == 1 else None


def _indices(op: BigOperator, lower: int, upper: int | None) -> list[int]:
    last = lower + NEAR - 1
    near = range(lower, (last if upper is None else min(last, upper)) + 1)
    far = [r for r in _poles(op) if r > last and (upper is None or r <= upper)]
    return [*near, *sorted(far)]


def _poles(op: BigOperator) -> set[int]:
    """The whole roots of the denominators in the term."""
    out: set[int] = set()
    for _, n in op.expr.walk():
        below = n.den if isinstance(n, Frac) else None
        if isinstance(n, Pow) and (e := rational_value(n.exp)) is not None and e < 0:
            below = n.base
        out.update(int(r) for r in _zeros(below, op.var) if r.denominator == 1)
        if op.is_infinite:
            turning = _turning(n)
            for r in _zeros(turning, op.var):
                out.update(range(math.floor(r) - 1, math.ceil(r) + 2))
    return out


def _zeros(e: Expr | None, n: Sym) -> list[Fraction]:
    p = None if e is None or e.free_of(n) else read_polynomial(e, n)
    return list(poly.rational_roots(p) or ()) if p else []


def _turning(e: Expr) -> Expr | None:
    """What has to be positive, or not negative, for ``e`` to be real."""
    if isinstance(e, Root):
        return e.radicand
    if isinstance(e, Pow) and (q := rational_value(e.exp)) is not None and q.denominator > 1:
        return e.base
    return e.args[0] if isinstance(e, Apply) and e.fn in ("ln", "log", "factorial") else None


# -- one term -------------------------------------------------------------------------------
def _undefined(op: BigOperator, at: Expr) -> bool:
    """The term at the index ``at`` has no real value, whatever the other
    letters are."""
    parts = _risky(op.expr)
    if not parts:
        return False
    found = False
    with mpmath.workdps(DIGITS):
        for env in _places(op, at):
            i = exact_value(at, env)
            if i is None:
                return False
            here = {**env, op.var: i}
            if not any(
                _no_value(p, here) and not (op.is_infinite and _is_zero_power(p, here))
                for p in parts
            ):
                return False
            found = True
    return found


def _places(op: BigOperator, at: Expr) -> Iterator[dict[Sym, Fraction]]:
    """Values of the letters for which ``at`` lies between the bounds."""
    from incal.verify.check import _draw  # noqa: PLC0415 - cycle

    lows = set(op.lower.free_symbols())
    ups = set(op.upper.free_symbols()) - lows
    letters = {*op.expr.free_symbols(), *lows, *ups} - {op.var}
    ordered = sorted(letters, key=lambda s: (s.name, s.domain.value))
    rng = random.Random(f"{canonical_key(op.expr)} at {canonical_key(at)}")
    number = _whole(at)
    falls = _is_falling(op.lower)
    for attempt in range(DRAWS + 2):
        env = {s: _draw(rng, s) for s in ordered}
        if attempt >= DRAWS:
            large = 10 * (abs(number or 0) + 100)
            sign = 1 if attempt == DRAWS else -1
            others = [s for s in ordered if s not in lows | ups]
            env |= {s: (1 if s.domain in _WHOLE else sign) * (large + env[s]) for s in others}
        if number is None:
            if _between(op, at, env):
                yield env
            continue
        for down, up in _shifts(number, attempt, bool(lows), bool(ups)):
            near = {s: Fraction(abs(number) + down if falls else number - down) for s in lows}
            near |= {s: Fraction(max(number, 1) + up) for s in ups}
            if _between(op, at, env | near):
                yield env | near
                break


def _shifts(number: int, attempt: int, lows: bool, ups: bool) -> Iterator[tuple[int, int]]:
    """How far below the index the letters of the lower bound are, and how
    far above it those of the upper bound."""
    for up in range(attempt % 3, attempt % 3 + 4) if ups else (0,):
        for down in range(attempt % 3, attempt % 3 + abs(number) + 4) if lows else (0,):
            yield down, up


def _between(op: BigOperator, at: Expr, env: Env) -> bool:
    if op.is_infinite:
        first, k = exact_value(op.lower, env), exact_value(at, env)
        return first is not None and k is not None and first <= k
    lower, i, upper = (exact_value(e, env) for e in (op.lower, at, op.upper))
    return lower is not None and i is not None and upper is not None and lower <= i <= upper


# -- why a value is missing --------------------------------------------------------------------
def _value(e: Expr, env: Env, digits: int = DIGITS) -> Any | None:
    """The finite value of ``e``, which may be a complex number."""
    exact = exact_value(e, env)
    with mpmath.workdps(digits):
        if exact is not None:
            return mpmath.mpf(exact.numerator) / exact.denominator
        v = mp_value(e, {s: mpmath.mpf(x.numerator) / x.denominator for s, x in env.items()})
    return v if v is not None and mpmath.isfinite(v) else None


def _risky(e: Expr) -> list[Expr]:
    """The parts of ``e`` that may have no real value although their own
    parts have one: quotients, roots, logarithms, factorials, and sums with
    such terms. A polynomial and ``e^{-kx}`` have none."""
    if isinstance(e, (Integral, Limit)):
        return []
    if isinstance(e, BigOperator):
        return [e] if _risky(e.expr) else []
    out = [r for c in e.children() for r in _risky(c)]
    if _may_fail(e):
        out.append(e)
    return out


def _may_fail(e: Expr) -> bool:
    if isinstance(e, Frac):
        return bool(e.den.free_symbols())
    if isinstance(e, Pow):
        base, exponent = rational_value(e.base), rational_value(e.exp)
        whole = exponent is not None and exponent.denominator == 1 and exponent >= 0
        positive = isinstance(e.base, Const) or (base is not None and base > 0)
        return not whole and not positive
    return isinstance(e, Root) or (isinstance(e, Apply) and e.fn not in _EVERYWHERE)


_EVERYWHERE: Final = frozenset({"sin", "cos", "exp", "arctan", "sinh", "cosh", "tanh", "abs"})


def _no_value(e: Expr, env: Env) -> bool:
    """The part ``e`` of a term has no real value."""
    if isinstance(e, BigOperator):
        return _no_value_inside(e, env)
    below = _denominator(e)
    if below is not None and _is_zero(below, env):
        return True
    if isinstance(e, Frac):
        return False
    values = [_value(c, env) for c in e.children()]
    if any(v is None for v in values):
        return False  # too large, or another part is the reason
    if isinstance(e, Apply) and e.fn in ("factorial", "binomial"):
        last: Any = values[-1]
        return bool(mpmath.im(last) != 0 or last < 0 or last != mpmath.floor(last))
    if any(s.domain not in _WHOLE for s in e.free_symbols()):
        return False  # other values of x may do
    v = _value(e, env)
    if v is not None:
        return bool(mpmath.im(v) != 0)
    return bool(values) and all(u is not None and abs(u) <= MODERATE for u in values)


def _denominator(e: Expr) -> Expr | None:
    """What ``e`` divides by: the cosine for a tangent."""
    if isinstance(e, Frac):
        return e.den
    if isinstance(e, Pow) and (n := rational_value(e.exp)) is not None and n < 0:
        return e.base
    if isinstance(e, Apply) and e.fn in ("tan", "sec"):
        return Apply("cos", e.args)
    if isinstance(e, Apply) and e.fn in ("cot", "csc"):
        return Apply("sin", e.args)
    return None


def _is_zero(e: Expr, env: Env) -> bool:
    """``\\cos\\frac{\\pi}{2}`` is ``10^{-31}`` with 30 digits and much less
    with 60; a small number such as ``e^{-100}`` keeps its size."""
    v = _value(e, env)
    if v is None or abs(v) > SMALL:
        return False
    sharp = _value(e, env, 2 * DIGITS)
    return sharp is not None and (sharp == 0 or bool(abs(sharp) < SMALL * abs(v)))


def _no_value_inside(e: BigOperator, env: Env) -> bool:
    if e.is_infinite:
        return False
    lower, upper = exact_value(e.lower, env), exact_value(e.upper, env)
    if lower is None or upper is None or {lower.denominator, upper.denominator} != {1}:
        return False
    parts = _risky(e.expr)
    indices = range(int(lower), min(int(upper), int(lower) + MAX_INNER) + 1)
    return any(_no_value(p, {**env, e.var: Fraction(i)}) for i in indices for p in parts)


__all__ = ["defined_from", "undefined_term", "zero_power_term"]
