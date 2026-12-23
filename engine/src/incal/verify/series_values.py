r"""Equalities between numbers with infinite sums or products in them
(ADR-0019 §6): ``\sum_{n=1}^{\infty} \frac{1}{n(n+1)} = 1``.

:func:`check_values` looks for a proof first.

* **The definition**: ``\sum_{n=m}^{\infty} a_n = \lim_{N\to\infty}
  \sum_{n=m}^{N} a_n``, and the same for products.
* **Term by term**: both sides are numbers plus multiples of convergent
  series. Written from the same index on, their terms are equal for every
  ``n``, and so are the numbers in front with the terms before that index.
  This covers splitting a series, taking out a factor, moving the index and
  writing the first terms apart. The terms may be matched by their index or
  by their place.
* **An exact value**: for a polynomial ``p`` and ``|r| < 1`` it is
  ``\sum_{n \ge m} p(n) r^n = r^m \sum_k \frac{\Delta^k p(m)\,r^k}
  {(1-r)^{k+1}}``, a finite sum.

* **Products that are 0**: a factor is 0, or the logarithms of the factors
  are negative and their series diverges.

Two sides that differ in one part only are compared there: ``2 + 5\\sum
a_n`` and ``2 + 5\\int_0^1 f`` are equal when the series is the integral.

Otherwise both sides are enclosed (:mod:`incal.verify.enclosures`). Disjoint
intervals refute the equality. Two that agree to :data:`DIGITS` digits confirm
it numerically; anything else is unknown. Convergence is
always the verifier's own verdict, so a divergent series equals nothing.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from itertools import pairwise
from typing import Any, Final

import mpmath
from mpmath import iv

from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    BigOperator,
    Bounds,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Mul,
    Neg,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import Verdict, constant_value, verdict
from incal.verify.enclosures import ends, number
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.growth import answered, classes
from incal.verify.intervals import UnsupportedError as NoIntervalError
from incal.verify.intervals import precision
from incal.verify.polynomial import read_polynomial
from incal.verify.sum_terms import undefined_term
from incal.verify.tendency import sign_at

Compare = Callable[[Expr, Expr], Verification]
Converges = Callable[[Sum], "bool | None"]
"""Whether a series converges; ``None``: undecided."""

DIGITS: Final = 12
"""Digits that two intervals must agree on to confirm an equality."""
MAX_FIRST: Final = 60
"""First terms that are written apart in a proof term by term."""
DPS: Final = 50
QUADRATURE: Final = mpmath.mpf(10) ** -20
LOOKED_AT: Final = 4
"""Terms that are also compared one by one."""

PLACES: Final = (1, 2, 3, 5, 8, 13)
ENOUGH: Final = 4
"""Values of an outer index, and how many of them have to agree."""

_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_INF: Final = Const(ConstKind.INF)


def has_series(e: Expr) -> bool:
    """An infinite sum or product stands in ``e``."""
    return any(isinstance(n, BigOperator) and n.is_infinite for _, n in e.walk())


def check_values(a: Expr, b: Expr, compare: Compare) -> Verification | None:
    """``a = b`` for numbers with an infinite sum or product in them, or
    ``None`` when there is none. The letters left over can only be indices
    of a sum around them."""
    if isinstance(a, Limit) and isinstance(b, Limit):
        return _same_partial_sums(a, b, compare)
    if not (has_series(a) or has_series(b)):
        return None
    letters = _letters(a) | _letters(b)
    if letters:
        return _for_every(a, b, letters, compare)
    for op, value in ((a, b), (b, a)):
        if isinstance(op, Product) and rational_value(value) == 0:
            reason = zero_product(op)
            if reason is not None:
                return Verification(VStatus.PASSED, reason)
    whole = _as_series(a), _as_series(b)
    if whole[0] == whole[1]:
        return Verification(VStatus.PASSED, "the definition as a limit")
    try:
        found = _by_terms(a, b, compare) or _by_exact_values(a, b, compare)
    except (UndecidedError, UnsupportedError):
        found = None
    if found is None:
        found = _in_one_place(a, b, compare)
    return found if found is not None else _by_enclosure(*whole)


def _in_one_place(a: Expr, b: Expr, compare: Compare) -> Verification | None:
    """Two numbers that differ in one part only are equal when these parts
    are. A part stands outside every sum, limit and integral, so it is a
    number too."""
    x, y = a, b
    while type(x) is type(y) and not isinstance(x, (BigOperator, Limit, Integral, Bounds)):
        left, right = x.children(), y.children()
        if len(left) != len(right) or x.rebuild(right) != y:
            break
        places = [i for i, (u, v) in enumerate(zip(left, right, strict=True)) if u != v]
        if len(places) != 1:
            break
        x, y = left[places[0]], right[places[0]]
    if (x, y) == (a, b):
        return None
    found = compare(x, y)
    return replace(found, method=f"in one place, {found.method}") if found.status in _OK else None


def _for_every(a: Expr, b: Expr, letters: set[Sym], compare: Compare) -> Verification | None:
    """``a_n = b_n`` for the terms of a sum with a series in each term: term
    by term for all ``n``, or with enclosures at some ``n``."""
    if any(s.domain is not Domain.INTEGER for s in letters):
        return None
    try:
        found = _by_terms(a, b, compare) or _by_exact_values(a, b, compare)
    except (UndecidedError, UnsupportedError):
        found = None
    if found is not None:
        return found
    agreed = 0
    for k in PLACES:
        place: dict[Expr, Expr] = {s: Int(k + i) for i, s in enumerate(sorted(letters, key=_name))}
        here = _by_enclosure(substitute(a, place), substitute(b, place))
        if here.status is VStatus.FAILED:
            return here
        agreed += here.status in _OK
    if agreed < ENOUGH:
        return None
    return Verification(VStatus.NUMERIC, f"proven enclosures at {agreed} indices")


def _letters(e: Expr) -> set[Sym]:
    """The letters that no sum, product, limit or integral in ``e`` binds."""
    if isinstance(e, Sym):
        return {e}
    inner = {s for c in e.children() for s in _letters(c)}
    binds = isinstance(e, (BigOperator, Limit)) or (
        isinstance(e, (Integral, Bounds)) and e.lower is not None
    )
    return inner - {e.var} if binds else inner  # type: ignore[attr-defined]


# -- the definition ---------------------------------------------------------------------------
def _as_series(e: Expr) -> Expr:
    """``\\lim_{N\\to\\infty} \\sum_{n=m}^{N} a_n`` written as the series, in
    every place."""
    if isinstance(e, Limit) and isinstance(e.expr, BigOperator) and e.point == _INF:
        part = e.expr
        if part.upper == e.var and part.expr.free_of(e.var) and part.lower.free_of(e.var):
            return replace(part, upper=_INF)
    kids = e.children()
    new = tuple(_as_series(c) for c in kids)
    return e if new == kids else e.rebuild(new)


def _same_partial_sums(a: Limit, b: Limit, compare: Compare) -> Verification | None:
    """``\\lim_N \\sum_{n=1}^{N} \\frac{1}{n(n+1)} = \\lim_N \\frac{N}{N+1}``:
    the two are equal for every ``N``."""
    finite = any(isinstance(n, BigOperator) for _, n in a.expr.walk())
    if not finite or (a.var, a.point) != (b.var, b.point) or a.point != _INF:
        return None
    found = compare(a.expr, b.expr)
    if found.status not in _OK:
        return None
    return Verification(found.status, f"equal for every {a.var.name}: {found.method}")


# -- products -------------------------------------------------------------------------------------
def logarithms(op: Product) -> Sum:
    """``\\sum \\ln |a_n|`` for ``\\prod a_n``: the logarithms of the sizes of
    the partial products are its partial sums."""
    return Sum(Apply("ln", (Apply("abs", (op.expr,)),)), op.var, op.lower, op.upper)


def zero_product(op: Product) -> str | None:
    """Why the partial products tend to 0: a factor is 0, or the logarithms
    of their sizes are negative and their series diverges."""
    start = _start(op)
    try:
        if not op.is_infinite or start is None or undefined_term(op) is not None:
            return None
        if any(
            vanishes(substitute(op.expr, {op.var: num(Fraction(start + i))}))
            for i in range(MAX_FIRST)
        ):
            return "a factor that is 0"
        logs, n = logarithms(op).expr, op.var
        signs = [answered(n, lambda x, p=p: x.of(p).sign()) for p in classes(logs, n)]  # type: ignore[misc]
        if max(signs) <= 0 and verdict(logs, n) is Verdict.DIVERGENT:
            return "a divergent series of negative logarithms"
    except (UndecidedError, UnsupportedError):
        pass
    return None


def vanishes(e: Expr) -> bool:
    """A number is 0, for certain: ``\\cos\\frac{\\pi}{2}``."""
    v = exact_value(e, {})
    if v is not None:
        return v == 0
    try:
        found = constant_value(e)
    except (UndecidedError, UnsupportedError):
        return False
    return found is not None and found[0] == 0 and found[1].sign() == 0


def product_verdict(op: Product) -> Verdict:
    """Whether the partial products have a limit that is not 0: the series of
    the logarithms converges, and from some factor on none is negative."""
    logs, n = logarithms(op).expr, op.var
    found = verdict(logs, n)
    if found is Verdict.DIVERGENT:
        return found
    signs = [answered(n, lambda x, p=p: x.of(p).sign()) for p in classes(op.expr, n)]  # type: ignore[misc]
    return found if min(signs) > 0 else Verdict.DIVERGENT


# -- term by term -----------------------------------------------------------------------------
@dataclass
class _Side:
    """Numbers plus multiples of infinite sums."""

    numbers: list[Expr] = field(default_factory=list)
    series: list[tuple[Expr, Sum]] = field(default_factory=list)

    def scaled(self, c: Expr) -> _Side:
        return _Side([mul(c, x) for x in self.numbers], [(mul(c, x), s) for x, s in self.series])


def _read(e: Expr) -> _Side | None:
    if not has_series(e):
        return _Side([e])
    if isinstance(e, Sum):
        return _Side([], [(Int(1), e)])
    if isinstance(e, Neg):
        inner = _read(e.arg)
        return None if inner is None else inner.scaled(Int(-1))
    if isinstance(e, Add):
        out = _Side()
        for t in e.terms:
            inner = _read(t)
            if inner is None:
                return None
            out.numbers += inner.numbers
            out.series += inner.series
        return out
    if isinstance(e, Frac) and not has_series(e.den):
        inner = _read(e.num)
        return None if inner is None else inner.scaled(Frac(Int(1), e.den))
    if isinstance(e, Mul):
        moving = [f for f in e.factors if has_series(f)]
        if len(moving) == 1:
            inner = _read(moving[0])
            rest = [f for f in e.factors if f is not moving[0]]
            return None if inner is None else inner.scaled(mul(*rest))
    return None


def _converges(s: Sum) -> bool | None:
    """``None``: undecided."""
    try:
        return undefined_term(s) is None and verdict(s.expr, s.var) is not Verdict.DIVERGENT
    except (UndecidedError, UnsupportedError):
        return None


def _by_terms(
    a: Expr, b: Expr, compare: Compare, converges: Converges | None = None
) -> Verification | None:
    left, right = _read(a), _read(b)
    if left is None or right is None or not (left.series and right.series):
        return None
    outside = sorted(_letters(a) | _letters(b), key=_name)
    decide = converges or (lambda s: None if outside else _converges(s))
    known = [decide(s) for _, s in (*left.series, *right.series)]
    pair = len(left.series) == len(right.series) == 1
    if False in known or (None in known and not pair):
        return None  # series with the same terms both converge, or both diverge
    starts = [_start(s) for _, s in (*left.series, *right.series)]
    if None in starts:
        return None
    n = left.series[0][1].var
    by_index = max(s for s in starts if s is not None)
    for first in (by_index, None):
        sides = [_from(side, n, first) for side in (left, right)]
        if any(s is None for s in sides):
            continue
        (numbers, terms), (others, more) = (s for s in sides if s is not None)
        checks = [compare(numbers, others), compare(terms, more)]
        looked = first or 0
        outer: dict[Expr, Expr] = {s: Int(looked + LOOKED_AT + i) for i, s in enumerate(outside)}
        shown = [substitute(_as_series(t), outer) for t in (terms, more)]
        if all(c.status in _OK for c in checks) and all(
            _same_number(shown[0], shown[1], n, looked + i) for i in range(LOOKED_AT)
        ):
            worst = min((c.status for c in checks), key=_ORDER.index)
            kind = "series with the same terms" if None in known else "between convergent series"
            return Verification(worst, f"term by term, {kind}")
    return None


def _name(s: Sym) -> str:
    return s.name


def _start(s: BigOperator) -> int | None:
    v = rational_value(s.lower)
    return int(v) if v is not None and v.denominator == 1 else None


def _from(side: _Side, n: Sym, first: int | None) -> tuple[Expr, Expr] | None:
    """The numbers and the common term, with every series from ``first`` on
    (``None``: each from its own start, counted from 0)."""
    numbers = list(side.numbers)
    terms: list[Expr] = []
    for c, s in side.series:
        start = _start(s)
        assert start is not None
        if first is None:
            place = add(n, num(Fraction(start))) if start else n
            terms.append(mul(c, substitute(s.expr, {s.var: place})))
            continue
        if first - start > MAX_FIRST:
            return None
        numbers += [
            mul(c, substitute(s.expr, {s.var: num(Fraction(k))})) for k in range(start, first)
        ]
        terms.append(mul(c, substitute(s.expr, {s.var: n})))
    return add(*numbers) if numbers else Int(0), add(*terms)


def _same_number(a: Expr, b: Expr, n: Sym, k: int) -> bool:
    """``a = b`` at ``n = k``, as far as intervals can tell. (Expressions
    that are equal in general can differ where one is not defined.)"""
    try:
        with precision():
            u, v = number(a, n, k), number(b, n, k)
            return u is not None and v is not None and _overlap(u, v)
    except NoIntervalError:
        return False


def _overlap(u: Any, v: Any) -> bool:
    (a, b), (c, d) = ends(u), ends(v)
    return bool(a <= d and c <= b)


# -- exact values -----------------------------------------------------------------------------
def _by_exact_values(
    a: Expr, b: Expr, compare: Compare, converges: Converges | None = None
) -> Verification | None:
    """Every series of a polynomial times ``r^n`` replaced by its value."""
    known: dict[Expr, Expr] = {}
    for e in (a, b):
        for _, s in e.walk():
            if isinstance(s, Sum) and s.is_infinite and s not in known:
                value = exact_series(s, None if converges is None else converges(s) is True)
                if value is None:
                    return None
                known[s] = value
    if not known:
        return None
    found = compare(substitute(a, known), substitute(b, known))
    if found.status not in _OK:
        return found
    return Verification(found.status, f"the exact value of the series; {found.method}")


def check_functions(
    a: Expr, b: Expr, compare: Compare, converges: Converges
) -> Verification | None:
    """``a = b`` for expressions with series that have real letters in them,
    proven for all letters for which ``converges`` holds: term by term, or by
    the exact values of the series. ``None``: no proof."""
    try:
        found = _by_terms(a, b, compare, converges) or _by_exact_values(a, b, compare, converges)
    except (UndecidedError, UnsupportedError):
        return None
    return found if found is not None and found.status in _OK else None


def exact_series(s: Sum, known: bool | None = None) -> Expr | None:
    """The value of ``\\sum_{n \\ge m} p(n) r^n``, or of a sum of such
    series. ``known``: whether the series is known to converge; without it
    ``|r| < 1`` is checked, which needs a number ``r``."""
    start, n = _start(s), s.var
    if start is None:  # \\sum_{k=m}^{\\infty}, for the index m of a sum around it
        if undefined_term(replace(s, lower=Int(0))) is not None:
            return None
        moved = Sum(substitute(s.expr, {n: add(n, s.lower)}), n, Int(0), s.upper)
        return None if _start(moved) is None else exact_series(moved, known)
    if known is False or undefined_term(s) is not None:
        return None
    if known is None and not _letters(s) and _converges(s) is not True:
        return None
    parts: list[Expr] = []
    for t in (t for part in _distributed(s.expr) for t in read_sum(part, Options(expand=True))):
        only = _power_of_zero(t, start, n)
        if only is not None:
            parts.append(only)
            continue
        front: list[Expr] = [num(t.coef)]
        ratio: list[Expr] = []
        moving: list[Expr] = []
        for base, exp in t.factors:
            power = Pow(base, num(exp) if isinstance(exp, Fraction) else exp)
            if power.free_of(n):
                front.append(power)
                continue
            if not base.free_of(n):
                moving.append(power)
                continue
            slope = _slope(power.exp, n)
            if slope is None:
                return None
            ratio.append(Pow(base, num(slope)))
            front.append(Pow(base, substitute(power.exp, {n: Int(0)})))
        p = read_polynomial(mul(*moving), n) if moving else (Fraction(1),)
        if p is None or not ratio:
            return None
        value = _polynomial_times(p, mul(*ratio), start, n, known=bool(known))
        if value is None:
            return None
        parts.append(mul(*front, value))
    return add(*parts) if parts else Int(0)


def _power_of_zero(t: Term, start: int, n: Sym) -> Expr | None:
    """The sum of ``c_n 0^{an+b}`` from ``n = start`` on: the one term with
    the exponent 0, since ``0^0`` is 1 in a series. ``None`` when ``t`` has
    no such factor, or one with a negative exponent."""
    zeros = [f for f in t.factors if rational_value(f[0]) == 0 and isinstance(f[1], Expr)]
    if len(zeros) != 1:
        return None
    slope = _slope(zeros[0][1], n)  # type: ignore[arg-type]
    first = rational_value(substitute(zeros[0][1], {n: num(Fraction(start))}))  # type: ignore[arg-type]
    if slope is None or first is None or slope < 0 or first < 0:
        return None
    place = start - first / slope
    if first > 0 or place.denominator != 1:
        return Int(0)
    others = replace(t, factors=tuple(f for f in t.factors if f != zeros[0]))
    return substitute(write_sum([others]), {n: num(place)})


def _distributed(e: Expr) -> list[Expr]:
    """``\\frac{1 + 2^n}{3^n}`` as ``\\frac{1}{3^n}`` and ``\\frac{2^n}{3^n}``."""
    if isinstance(e, Add):
        return [p for t in e.terms for p in _distributed(t)]
    if isinstance(e, Neg):
        return [neg(p) for p in _distributed(e.arg)]
    if isinstance(e, Frac):
        return [Frac(p, e.den) for p in _distributed(e.num)]
    if isinstance(e, Mul):
        i = next((i for i, f in enumerate(e.factors) if isinstance(f, Add)), None)
        if i is not None:
            rest = e.factors[:i], e.factors[i + 1 :]
            return [mul(*rest[0], p, *rest[1]) for p in _distributed(e.factors[i])]
    return [e]


def _slope(e: Expr, n: Sym) -> Fraction | None:
    """The coefficient of ``n`` in ``cn + d``, where ``d`` may have the index
    of an outer sum in it."""
    step = rational_value(expand(add(substitute(e, {n: add(n, Int(1))}), neg(e))))
    return step or None


def _polynomial_times(
    p: tuple[Fraction, ...], r: Expr, start: int, n: Sym, *, known: bool
) -> Expr | None:
    if not known and sign_at(add(Int(1), neg(Apply("abs", (r,)))), n, 1) != 1:
        return None
    values = [
        sum((c * k**i for i, c in enumerate(p)), Fraction(0)) for k in range(start, start + len(p))
    ]
    out: list[Expr] = []
    below = add(Int(1), neg(r))
    for k in range(len(p)):
        if values[0]:
            out.append(Frac(mul(num(values[0]), Pow(r, Int(k))), Pow(below, Int(k + 1))))
        values = [w - v for v, w in pairwise(values)]
    return mul(Pow(r, num(Fraction(start))), add(*out)) if out else Int(0)


# -- enclosures -------------------------------------------------------------------------------
def _by_enclosure(a: Expr, b: Expr) -> Verification:
    try:
        with precision():
            (u, one), (v, two) = _interval(a), _interval(b)
            if not _overlap(u, v):
                return Verification(VStatus.FAILED, "enclosures that do not meet")
            digits = min(_digits(u), _digits(v))
    except NoIntervalError as reason:
        return Verification(VStatus.UNKNOWN, f"no enclosure: {reason}")
    if digits < DIGITS:
        return Verification(VStatus.UNKNOWN, "the enclosures are too wide")
    kind = "proven enclosures" if one and two else "a proven enclosure and a numerical value"
    return Verification(VStatus.NUMERIC, f"{kind} that agree to {digits} digits")


def _interval(e: Expr) -> tuple[Any, bool]:
    """An interval around ``e``, and whether it is proven. An integral
    without a series in it is worked out numerically with :data:`DPS` digits,
    and gets the relative error :data:`QUADRATURE`."""
    try:
        v = number(e)
        if v is not None:
            return v, True
    except NoIntervalError:
        if has_series(e) or not any(isinstance(n, Integral) for _, n in e.walk()):
            raise
    with mpmath.workdps(DPS):
        w = mp_value(e, {})
        if w is None or not mpmath.isfinite(w) or mpmath.im(w) != 0:
            raise NoIntervalError("a part without a value")
        x = mpmath.re(w)
        wide = QUADRATURE * max(1, abs(x))
        return iv.mpf([x - wide, x + wide]), False


def _digits(v: Any) -> int:
    """Digits after the point (for a value above 1: significant digits)."""
    low, high = ends(v)
    with mpmath.workdps(30):
        width = (high - low) / max(1, abs(low), abs(high))
        if not mpmath.isfinite(width):
            return 0
        return 30 if width <= mpmath.mpf(10) ** -30 else int(-mpmath.log10(width))


def value_of(e: Expr) -> tuple[Any, Any] | None:
    """The ends of an interval around a number with infinite sums or products
    in it, when it is narrow enough to be shown as a decimal."""
    try:
        with precision():
            v = number(e)
            return None if v is None or _digits(v) < DIGITS else ends(v)
    except NoIntervalError:
        return None


__all__ = [
    "check_functions",
    "check_values",
    "exact_series",
    "has_series",
    "logarithms",
    "product_verdict",
    "value_of",
    "vanishes",
    "zero_product",
]
