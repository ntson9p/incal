r"""Where a formula in a whole number ``n`` has a value (P5.7).

``a_n = \frac{1}{n - 100}`` satisfies ``a_{n+1} = \frac{a_n}{1 + a_n}``, but only up to ``n =
99``. So every denominator of a formula is looked at:

* a polynomial in ``n`` has no whole root from the first ``n`` on;
* in ``\sum c\, n^k\rho^n`` one term is larger than all others together from some
  ``n`` on, and the values before it are not 0.
"""

from __future__ import annotations

import math
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.algebra import mpoly, poly
from incal.algebra.closed_form import factors_of
from incal.algebra.hypergeometric import (
    Linear,
    NotProperError,
    as_linear,
    polynomial,
    read_term,
)
from incal.algebra.mpoly import MPoly
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Apply, BigOperator, Domain, Expr, Frac, Mul, Pow, Sym
from incal.ir.normal import rational_value
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.exponential_polynomials import read
from incal.verify.sums import STEPS, interpolated, never_zero_values

FAR: Final = 400
"""One term has to be the largest from here on at the latest."""
FIRST: Final = 6
DIGITS: Final = 50
SMALL: Final = mpmath.mpf(10) ** -30


@dataclass(frozen=True)
class Denominator:
    """A denominator with the letter that runs in it, from ``first`` on."""

    e: Expr
    n: Sym
    first: int


def denominators(e: Expr, n: Sym, first: int) -> Iterator[Denominator]:
    """The denominators of ``e`` that are not just numbers."""
    if isinstance(e, BigOperator):
        lowest = rational_value(e.lower)
        if lowest is not None and lowest.denominator == 1:
            yield from denominators(e.expr, e.var, int(lowest))
        for c in (e.lower, e.upper):
            yield from denominators(c, n, first)
        return
    if isinstance(e, Frac) and e.den.free_symbols():
        for d in e.den.factors if isinstance(e.den, Mul) else (e.den,):
            yield Denominator(d, n, first)
    if isinstance(e, Pow) and e.base.free_symbols():
        q = rational_value(e.exp)
        if q is not None and q < 0:
            yield Denominator(e.base, n, first)
    for c in e.children():
        yield from denominators(c, n, first)


def defined(e: Expr, n: Sym, first: int) -> Verification:
    """No denominator of ``e`` is 0 at a whole number from ``first`` on.
    Denominators with other letters are not looked at (their condition is
    stated with the answer)."""
    status, method = VStatus.PASSED, "a value at every index"
    for d in denominators(e, n, first):
        if any(s != d.n for s in d.e.free_symbols()):
            continue
        found = zero_from(d)
        if found is not None:
            return Verification(VStatus.FAILED, f"no value at {d.n.name} = {found}")
        if not never_zero_from(d):
            status, method = VStatus.NUMERIC, "a value at the first indices"
    return Verification(status, method)


def defined_for_whole_letters(e: Expr, n: Sym, first: int, least: Mapping[Sym, int]) -> bool:
    r"""No denominator of ``e`` with another whole letter is 0, for ``n`` from
    ``first`` on and every other letter from its least value on: ``n - m`` is 0
    for ``n = m``. Denominators with a real letter are not looked at."""
    lowest = {**least, n: first}
    for d in denominators(e, n, first):
        letters = [s for s in d.e.free_symbols() if s != d.n]
        if all(s == n for s in letters) or any(s not in lowest for s in letters):
            continue
        if not never_zero_for_all(d.e, {**lowest, d.n: d.first}):
            return False
    return True


def never_zero_for_all(e: Expr, least: Mapping[Sym, int]) -> bool:
    """Every factor of ``e`` is a polynomial that has one sign when each letter
    is at least its least value, or a linear form that is never 0
    (``2n - 2m + 1``)."""
    letters = (_INDEX, *least)
    try:
        t = read_term(e, letters)
    except NotProperError:
        return False
    if not t.top or not all(_not_negative(u, least) for u, _ in t.factorials):
        return False
    size = t.size
    factors = [dict(p) for p in factors_of(t.top, tuple(range(size)))[1]]
    factors += [polynomial(u) for u, _ in t.below] + [dict(b) for b, _ in t.powers]
    return all(_one_sign(p, least) or _never_divides(p, size) for p in factors)


_INDEX: Final = Sym("index#", Domain.INTEGER)


def _one_sign(p: MPoly, least: Mapping[Sym, int]) -> bool:
    for i, low in enumerate(least.values(), start=1):
        p = mpoly.shifted(p, i, low)
    signs = {c > 0 for c in p.values()}
    return len(signs) == 1 and any(not any(m) for m in p)


def _never_divides(p: MPoly, size: int) -> bool:
    u = as_linear(p, size)
    return u is not None and any(u[:-1]) and u[-1] % math.gcd(*u[:-1]) != 0


def never_negative_for_all(e: Expr, least: Mapping[Sym, int]) -> bool:
    """``n + m`` for whole letters that are at least ``least``."""
    try:
        t = read_term(e, (_INDEX, *least))
    except NotProperError:
        return False
    u = as_linear(t.top, t.size) if not (t.factorials or t.below or t.powers) else None
    return u is not None and _not_negative(u, least)


def _not_negative(u: Linear, least: Mapping[Sym, int]) -> bool:
    lows = (0, *least.values())
    return (
        all(x >= 0 for x in u[:-1])
        and sum(x * low for x, low in zip(u, lows, strict=False)) + u[-1] >= 0
    )


def zero_from(d: Denominator) -> int | None:
    """The first whole root of a denominator from ``first`` on that can be
    found."""
    values = [exact_value(d.e, {d.n: Fraction(d.first + i)}) for i in range(FIRST)]
    for i, v in enumerate(values):
        if v == 0:
            return d.first + i
        w = _number(d, d.first + i) if v is None else v
        if w is None or (not isinstance(w, Fraction) and abs(w) < SMALL):
            return d.first + i
    if any(v is None for v in values):
        return None
    more = [exact_value(d.e, {d.n: Fraction(d.first + i)}) for i in range(STEPS)]
    kept = [v for v in more if v is not None]
    if len(kept) != len(more):
        return None
    if 0 in kept:
        return d.first + kept.index(Fraction(0))
    p = interpolated(kept)
    roots = None if p is None else poly.rational_roots(p)
    whole = [int(r) for r in roots or () if r.denominator == 1 and r >= 0]
    return d.first + min(whole) if whole else None


def _number(d: Denominator, at: int) -> Any:
    with mpmath.workdps(DIGITS):
        v = mp_value(d.e, {d.n: mpmath.mpf(at)})
        return v if v is not None and mpmath.isfinite(v) else None


def never_zero_from(d: Denominator) -> bool:
    """A product is not 0 when none of its factors is."""
    if isinstance(d.e, Mul):
        return all(never_zero_from(replace(d, e=f)) for f in d.e.factors)
    if isinstance(d.e, Pow) and d.e.exp.free_of(d.n):
        return never_zero_from(replace(d, e=d.e.base))
    if isinstance(d.e, Apply) and d.e.fn == "factorial":
        return _never_negative(replace(d, e=d.e.args[0]))
    q = rational_value(d.e.base if isinstance(d.e, Pow) else d.e)
    if q is not None:
        return q != 0
    values = [exact_value(d.e, {d.n: Fraction(d.first + i)}) for i in range(STEPS)]
    if None not in values and never_zero_values(values):
        return True
    return _one_term_wins(d)


def _never_negative(d: Denominator) -> bool:
    """A polynomial in ``n - first`` without a negative coefficient: its
    factorial has a value from ``first`` on."""
    values = [exact_value(d.e, {d.n: Fraction(d.first + i)}) for i in range(STEPS)]
    kept = [v for v in values if v is not None]
    if len(kept) != len(values):
        return False
    p = interpolated(kept)
    return p is not None and all(c >= 0 for c in p)


def _one_term_wins(d: Denominator) -> bool:
    """``|c_1| n^{k_1}|\\rho_1|^n`` is more than all others together from some ``N``
    on: each quotient ``n^{k - k_1}|\\rho / \\rho_1|^n`` falls from there on."""
    try:
        parts = read(d.e, d.n).parts
    except (UndecidedError, UnsupportedError):
        return False
    terms: list[tuple[Any, int, Any]] = []
    with mpmath.workdps(DIGITS):
        for (rho, letters), c in parts.items():
            k = dict(letters).get(d.n, 0)
            size, front = (mpmath.hypot(v.re.value(), v.im.value()) for v in (rho, c))
            if front < SMALL:
                return False
            terms.append((size, k, front))
        top = max(t[0] for t in terms)
        terms = [(top if abs(r - top) < SMALL else r, k, c) for r, k, c in terms]
        terms.sort()
        *others, (top, k1, c1) = terms
        since = max(d.first, 1)
        for r, k, _ in others:
            if k > k1:
                since = max(since, int(mpmath.ceil((k - k1) / mpmath.log(top / r))) + 1)
        for at in range(since, FAR):
            rest = mpmath.fsum(
                c * mpmath.mpf(at) ** (k - k1) * (r / top) ** at for r, k, c in others
            )
            if rest < c1 * (1 - SMALL):
                break
        else:
            return False
        for i in range(d.first, at):
            v = _number(d, i)
            if v is None or abs(v) < SMALL:
                return False
    return True


__all__ = [
    "Denominator",
    "defined",
    "defined_for_whole_letters",
    "denominators",
    "never_negative_for_all",
    "never_zero_for_all",
    "never_zero_from",
    "zero_from",
]
