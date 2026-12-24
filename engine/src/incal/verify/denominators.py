r"""Where a formula in a whole number ``n`` has a value (P5.7).

``a_n = \frac{1}{n - 100}`` satisfies ``a_{n+1} = \frac{a_n}{1 + a_n}``, but only up to ``n =
99``. So every denominator of a formula is looked at:

* a polynomial in ``n`` has no whole root from the first ``n`` on;
* in ``\sum c\, n^k\rho^n`` one term is larger than all others together from some
  ``n`` on, and the values before it are not 0.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.algebra import poly
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Apply, BigOperator, Expr, Frac, Mul, Pow, Sym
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
        yield Denominator(e.den, n, first)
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
    if _by_form(d.e):
        return True
    values = [exact_value(d.e, {d.n: Fraction(d.first + i)}) for i in range(STEPS)]
    if None not in values and never_zero_values(values):
        return True
    return _one_term_wins(d)


def _by_form(e: Expr) -> bool:
    """A product of factorials and of powers of numbers, where it has a
    value."""
    if isinstance(e, Mul):
        return all(_by_form(f) for f in e.factors)
    if isinstance(e, Pow):
        return _by_form(e.base)
    if isinstance(e, Apply):
        return e.fn == "factorial"
    q = rational_value(e)
    return q is not None and q != 0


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


__all__ = ["Denominator", "defined", "denominators", "never_zero_from", "zero_from"]
