r"""Certificates for numerical roots (ADR-0017 §7).

An answer item ``x \approx d``, with ``d`` written to ``k`` decimal places,
stands for one solution within ``h = \tfrac{1}{2}10^{-k}`` of ``d``. A
statement ``E`` (an equation ``L = R``, or ``L = R \text{ and } x \in S``
for a union ``S`` of intervals) has the same solutions as a list of such
values and exact values ``x = c`` when

1. each interval ``[d - h, d + h]`` holds exactly one solution of ``E``;
2. each ``c`` solves ``E``, with exactly one solution in a small interval
   around it;
3. these intervals are apart, and
4. ``E`` has no other solution where the conditions of the step hold (a
   window ``-20 \le x \le 20`` when the search could not cover ℝ).

For a polynomial with rational coefficients (read by interpolation,
:mod:`.polynomial`) this is decided exactly with Sturm's theorem on its
squarefree part. Otherwise with interval arithmetic (:mod:`.intervals`):
1 and 2 by a sign change on an interval where the function is monotonic,
4 by covering the rest with intervals the scanner shows free of roots,
and the tails beyond the window by :meth:`.Scanner.tail_free`.

A step from ``E`` to ``E \text{ and } x \in S`` (the roots bracketed) is
checked the same way: ``E`` has no solution outside ``S``.

A statement with a ``≈`` value is at best ``numeric``: a rounded value is
not the root.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from typing import Final

import mpmath

from incal.algebra import poly
from incal.core.steps import Verification, VStatus
from incal.ir.build import sub
from incal.ir.nodes import (
    EMPTY_SET,
    And,
    Apply,
    Approx,
    Dec,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    Neg,
    Or,
    Pow,
    Sym,
    Union,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import mp_value
from incal.verify.intervals import (
    Condition,
    Scanner,
    TooMuchWorkError,
    UnsupportedError,
    conditions_of,
    precision,
)
from incal.verify.polynomial import read_polynomial

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

WINDOW: Final = Fraction(20)
"""The search covers ``[-20, 20]`` (cut to the domain), and beyond it the
tails when they can be shown free of roots."""
NEIGHBOURHOODS: Final = (Fraction(1, 10**3), Fraction(1, 10**6), Fraction(1, 10**9))
"""Half widths tried around an exact root for an interval with only it."""

Segment = tuple[Fraction | None, Fraction | None]
"""A closed interval ``[lo, hi]`` of the real line (``None``: infinite)."""


# -- reading statements -----------------------------------------------------------------------
def has_approx(s: Expr) -> bool:
    """``s`` has a value ``x \\approx d``."""
    return any(isinstance(n, Approx) for _, n in s.walk())


def decimal_value(e: Expr) -> tuple[Fraction, int] | None:
    """A decimal ``1.1673`` (or ``-1.1673``) as its value and its number of
    decimal places."""
    sign = 1
    if isinstance(e, Neg):
        sign, e = -1, e.arg
    if not isinstance(e, Dec):
        return None
    places = len(e.text.split(".")[1]) if "." in e.text else 0
    return sign * Fraction(e.text), places


def half_unit(places: int) -> Fraction:
    """Half a unit of the last of ``places`` decimal places."""
    return Fraction(1, 2 * 10**places)


@dataclass(frozen=True, slots=True)
class _Value:
    """An answer item: an exact value ``c`` or ``x \\approx d``."""

    item: Expr
    exact: Expr | None
    centre: Fraction
    half: Fraction


@dataclass(frozen=True, slots=True)
class _Source:
    """``f(x) = 0`` (``f = L - R`` of the equation), with the roots taken
    only in ``within`` when given (a union of open intervals)."""

    equation: Eq
    within: tuple[Interval, ...] | None


def _items(s: Expr, x: Sym) -> list[Expr]:
    if s == In(x, EMPTY_SET):
        return []
    return list(s.items) if isinstance(s, Or) else [s]


def _value(item: Expr, x: Sym) -> _Value | None:
    if isinstance(item, Approx) and item.lhs == x:
        found = decimal_value(item.rhs)
        if found is None:
            return None
        return _Value(item, None, found[0], half_unit(found[1]))
    if isinstance(item, Eq) and item.lhs == x and item.rhs.free_of(x):
        if item.rhs.free_symbols():
            return None
        q = rational_value(item.rhs)
        if q is not None:
            return _Value(item, item.rhs, q, Fraction(0))
        with mpmath.workdps(50):
            v = mp_value(item.rhs, {})
        if v is None or mpmath.im(v) != 0:
            return None
        return _Value(item, item.rhs, Fraction(mpmath.nstr(mpmath.re(v), 40)), Fraction(0))
    return None


def numeric_shape(s: Expr, x: Sym) -> bool:
    """A statement only the numerical certificate decides: no solution
    (``x \\in \\varnothing``) or an equation bracketed in intervals
    (``f = 0 \\text{ and } x \\in (1, 2)``); values ``x \\approx d``
    are recognized by :func:`has_approx`."""
    if s == In(x, EMPTY_SET):
        return True
    found = _source(s, x)
    return found is not None and found.within is not None


def _source(s: Expr, x: Sym) -> _Source | None:
    if isinstance(s, Eq) and not s.free_of(x) and not (s.lhs == x and s.rhs.free_of(x)):
        return _Source(s, None)
    if isinstance(s, And) and len(s.items) == 2:
        eq, member = s.items
        if not (isinstance(eq, Eq) and isinstance(member, In) and member.element == x):
            return None
        pieces = member.set.items if isinstance(member.set, Union) else (member.set,)
        if not all(isinstance(p, Interval) and _bounds(p) is not None for p in pieces):
            return None
        return _Source(eq, tuple(p for p in pieces if isinstance(p, Interval)))
    return None


def _bounds(p: Interval) -> tuple[Fraction, Fraction] | None:
    lo, hi = rational_value(p.lo), rational_value(p.hi)
    if lo is None or hi is None or not p.left_open or not p.right_open:
        return None
    return lo, hi


def window_of(conditions: tuple[Expr, ...], x: Sym) -> Segment:
    """The bounds on ``x`` among ``conditions`` (``-20 \\le x \\le 20``)."""
    lo: Fraction | None = None
    hi: Fraction | None = None
    flat: list[Expr] = []
    for c in conditions:
        flat.extend(c.items if isinstance(c, And) else (c,))
    for c in flat:
        if not isinstance(c, (Le, Lt, Ge, Gt)):
            continue
        left, right = rational_value(c.lhs), rational_value(c.rhs)
        below = isinstance(c, (Le, Lt))  # lhs below rhs
        if c.rhs == x and left is not None:
            lo, hi = (_max(lo, left), hi) if below else (lo, _min(hi, left))
        elif c.lhs == x and right is not None:
            lo, hi = (lo, _min(hi, right)) if below else (_max(lo, right), hi)
    return lo, hi


def _max(a: Fraction | None, b: Fraction) -> Fraction:
    return b if a is None else max(a, b)


def _min(a: Fraction | None, b: Fraction) -> Fraction:
    return b if a is None else min(a, b)


def numeric_conditions(f: Expr, x: Sym) -> tuple[Condition, ...] | None:
    """Where ``f`` is defined, as scanner conditions; a power with the
    unknown in both base and exponent needs its base positive."""
    from incal.verify.relations import domain_conditions  # noqa: PLC0415 - cycle

    found = domain_conditions(_as_exponentials(f, x), x)
    return None if found is None else conditions_of(found)


def _as_exponentials(e: Expr, x: Sym) -> Expr:
    """``u^v`` with ``x`` in both written ``e^{v \\ln u}`` (for its domain)."""
    if isinstance(e, Pow) and not e.base.free_of(x) and not e.exp.free_of(x):
        base, exp = _as_exponentials(e.base, x), _as_exponentials(e.exp, x)
        return Apply("exp", (Mul((exp, Apply("ln", (base,)))),))
    children = e.children()
    if not children:
        return e
    return e.rebuild(tuple(_as_exponentials(c, x) for c in children))


def domain_bounds(conditions: tuple[Condition, ...], x: Sym) -> Segment:
    """Bounds that linear conditions put on ``x`` (``x > 0``, ``x - 1 \\ge
    0``); the roots lie within them."""
    lo: Fraction | None = None
    hi: Fraction | None = None
    for kind, d in conditions:
        if kind == "ne":
            continue
        p = read_polynomial(d, x)
        if p is None or poly.degree(p) != 1:
            continue
        edge = -p[0] / p[1]
        if p[1] > 0:
            lo = _max(lo, edge)
        else:
            hi = _min(hi, edge)
    return lo, hi


# -- the certificate --------------------------------------------------------------------------
def numeric_certificate(
    a: Expr, b: Expr, x: Sym, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    """Do ``a`` and ``b`` have the same solutions, where one of them lists
    numerical roots of the other, or brackets them? Items common to both
    are set aside first. ``None`` when the statements are not of this
    kind."""
    found = _certificate(a, b, x, compare, window_of(conditions, x))
    if found is not None and found.status is VStatus.FAILED and not _bounds_only(conditions, x):
        # a root found may be one that a condition the search ignores excludes
        return Verification(VStatus.UNKNOWN, f"{found.method}, unless a condition excludes it")
    return found


def _certificate(
    a: Expr, b: Expr, x: Sym, compare: Compare, window: Segment
) -> Verification | None:
    items_a, items_b = _items(a, x), _items(b, x)
    rest_a = [i for i in items_a if i not in items_b]
    rest_b = [i for i in items_b if i not in items_a]
    for one, other in ((rest_a, rest_b), (rest_b, rest_a)):
        if len(one) != 1:
            continue
        source = _source(one[0], x)
        if source is None:
            continue
        values = [_value(i, x) for i in other]
        if all(v is not None for v in values):
            return _values(source, [v for v in values if v is not None], x, compare, window)
        if len(other) == 1:
            second = _source(other[0], x)
            if second is not None and second.equation == source.equation:
                return _restricted(source, second, x, window)
    return None


def _bounds_only(conditions: tuple[Expr, ...], x: Sym) -> bool:
    """Every condition on ``x`` is a bound that :func:`window_of` reads."""
    for c in conditions:
        for item in c.items if isinstance(c, And) else (c,):
            if item.free_of(x):
                continue
            if not isinstance(item, (Le, Lt, Ge, Gt)):
                return False
            if not (
                (item.lhs == x and rational_value(item.rhs) is not None)
                or (item.rhs == x and rational_value(item.lhs) is not None)
            ):
                return False
    return True


def _region(source: _Source, window: Segment, bounds: Segment) -> list[Segment]:
    """Where the roots are counted: ``within`` (or ℝ), the window and the
    domain's bounds, as closed segments (the ends of ``within`` are not
    roots: they are checked to be no roots where it matters)."""
    lo = _bound_max(window[0], bounds[0])
    hi = _bound_min(window[1], bounds[1])
    pieces: list[Segment] = []
    if source.within is None:
        pieces = [(lo, hi)]
    else:
        for p in source.within:
            ends = _bounds(p)
            assert ends is not None
            a, b = _bound_max(lo, ends[0]), _bound_min(hi, ends[1])
            pieces.append((a, b))
    return [(a, b) for a, b in pieces if a is None or b is None or a <= b]


def _bound_max(a: Fraction | None, b: Fraction | None) -> Fraction | None:
    if a is None:
        return b
    return a if b is None else max(a, b)


def _bound_min(a: Fraction | None, b: Fraction | None) -> Fraction | None:
    if a is None:
        return b
    return a if b is None else min(a, b)


def _inside(lo: Fraction, hi: Fraction, region: list[Segment]) -> bool:
    return any((a is None or a <= lo) and (b is None or hi <= b) for a, b in region)


def _difference(equation: Eq) -> Expr:
    return equation.lhs if equation.rhs == Int(0) else sub(equation.lhs, equation.rhs)


def _values(
    source: _Source, values: list[_Value], x: Sym, compare: Compare, window: Segment
) -> Verification:
    f = _difference(source.equation)
    p = read_polynomial(f, x)
    exact_rational = all(
        v.half or (v.exact is not None and rational_value(v.exact) is not None) for v in values
    )
    if p and poly.degree(p) >= 1 and exact_rational:
        return _polynomial_values(source, poly.squarefree(p), values, window)
    return _interval_values(source, f, values, x, compare=compare, window=window)


def _approximate(values: list[_Value]) -> VStatus:
    return VStatus.NUMERIC if any(v.half for v in values) else VStatus.PASSED


def _where(window: Segment) -> str:
    lo, hi = window
    if lo is None and hi is None:
        return ""
    return f" for {_text(lo, '-∞')} ≤ x ≤ {_text(hi, '∞')}"


def _text(q: Fraction | None, infinite: str) -> str:
    return infinite if q is None else _shown(q)


def _shown(q: Fraction) -> str:
    """``q`` as a decimal for a method's text (``1.1673``, ``5e-05``)."""
    return f"{float(q):.12g}"


# -- polynomials: Sturm's theorem ---------------------------------------------------------------
def _count(q: poly.Poly, lo: Fraction | None, hi: Fraction | None) -> int:
    """Distinct real roots of ``q`` in ``[lo, hi]``."""
    n = poly.count_real_roots(q, lo, hi)
    if lo is not None and poly.value(q, lo) == 0:
        n += 1
    return n


def _polynomial_values(
    source: _Source, q: poly.Poly, values: list[_Value], window: Segment
) -> Verification:
    region = _region(source, window, (None, None))
    spans: list[tuple[Fraction, Fraction]] = []
    for v in values:
        lo, hi = v.centre - v.half, v.centre + v.half
        if v.half:
            if poly.value(q, lo) == 0 or poly.value(q, hi) == 0:
                return Verification(
                    VStatus.UNKNOWN, f"a root at an end of {_shown(lo)}, {_shown(hi)}"
                )
            n = poly.count_real_roots(q, lo, hi)
            if n != 1:
                what = "no root" if n == 0 else f"{n} roots"
                return Verification(
                    VStatus.FAILED, f"Sturm: {what} within {_shown(v.half)} of {_shown(v.centre)}"
                )
        elif poly.value(q, v.centre) != 0:
            return Verification(VStatus.FAILED, f"{_shown(v.centre)} is not a root")
        if not _inside(lo, hi, region):
            return Verification(
                VStatus.FAILED, f"the root near {_shown(v.centre)} is outside the set"
            )
        spans.append((lo, hi))
    spans.sort()
    if any(s[1] >= t[0] for s, t in pairwise(spans)):
        return Verification(VStatus.UNKNOWN, "two values are too close to tell apart")
    total = sum(_count(q, lo, hi) for lo, hi in region)
    if total != len(values):
        return Verification(
            VStatus.FAILED,
            f"Sturm: {total} real roots{_where(window)}, the answer has {len(values)}",
        )
    if not values:
        return Verification(VStatus.PASSED, f"Sturm: no real root{_where(window)}")
    return Verification(
        _approximate(values),
        f"Sturm: one root within half a unit of the last digit of each value, "
        f"no other{_where(window)}",
    )


# -- other equations: interval arithmetic ---------------------------------------------------------
def _interval_values(
    source: _Source,
    f: Expr,
    values: list[_Value],
    x: Sym,
    *,
    compare: Compare,
    window: Segment,
) -> Verification:
    conditions = numeric_conditions(f, x)
    if conditions is None:
        return Verification(VStatus.UNKNOWN, "the domain is not modelled")
    try:
        with precision():
            scanner = Scanner(f, x, conditions)
            region = _region(source, window, domain_bounds(conditions, x))
            return _scan_values(scanner, region, values, compare, window)
    except UnsupportedError as err:
        return Verification(VStatus.UNKNOWN, f"interval arithmetic: {err}")
    except TooMuchWorkError:
        return Verification(VStatus.UNKNOWN, "interval arithmetic: too much work")


def _scan_values(
    scanner: Scanner,
    region: list[Segment],
    values: list[_Value],
    compare: Compare,
    window: Segment,
) -> Verification:
    spans: list[tuple[Fraction, Fraction]] = []
    statuses = [_approximate(values)]
    for v in values:
        found = _isolated(scanner, v, compare)
        if isinstance(found, Verification):
            return found
        lo, hi, status = found
        if not _inside(lo, hi, region):
            return Verification(
                VStatus.FAILED, f"the root near {_shown(v.centre)} is outside the set"
            )
        spans.append((lo, hi))
        statuses.append(status)
    spans.sort()
    if any(s[1] >= t[0] for s, t in pairwise(spans)):
        return Verification(VStatus.UNKNOWN, "two values are too close to tell apart")
    free = root_free(scanner, _minus_spans(region, spans))
    if free.status not in (VStatus.PASSED, VStatus.NUMERIC):
        return free
    statuses.append(free.status)
    status = VStatus.NUMERIC if VStatus.NUMERIC in statuses else VStatus.PASSED
    if not values:
        no_root = free.method.replace("no other root", "no root", 1)
        return Verification(status, f"interval arithmetic: {no_root}{_where(window)}")
    return Verification(
        status,
        "interval arithmetic: one root in an interval around each value (a sign change "
        f"where the function is monotonic), {free.method}{_where(window)}",
    )


def _isolated(
    scanner: Scanner, v: _Value, compare: Compare
) -> tuple[Fraction, Fraction, VStatus] | Verification:
    """The interval with exactly one root that stands for ``v``, and how
    surely an exact ``v`` is a root."""
    if v.half:
        lo, hi = v.centre - v.half, v.centre + v.half
        kind = scanner.classify(lo, hi)
        if kind == "one":
            return lo, hi, VStatus.NUMERIC
        if kind == "none":
            return Verification(
                VStatus.FAILED, f"no root within {_shown(v.half)} of {_shown(v.centre)}"
            )
        return Verification(VStatus.UNKNOWN, f"cannot isolate a root near {_shown(v.centre)}")
    assert v.exact is not None
    check = compare(substitute(scanner.f, {scanner.x: v.exact}), Int(0), ())
    if check.status not in (VStatus.PASSED, VStatus.NUMERIC):
        status = VStatus.FAILED if check.status is VStatus.FAILED else VStatus.UNKNOWN
        return Verification(
            status, f"x = {_shown(v.centre)} is not shown to be a root: {check.method}"
        )
    for width in NEIGHBOURHOODS:
        lo, hi = v.centre - width, v.centre + width
        if scanner.classify(lo, hi) == "one":
            return lo, hi, check.status
    return Verification(VStatus.UNKNOWN, f"cannot isolate the root {_shown(v.centre)}")


def _minus_spans(region: list[Segment], spans: list[tuple[Fraction, Fraction]]) -> list[Segment]:
    """``region`` without the open spans (their ends are not roots)."""
    out: list[Segment] = []
    for lo, hi in region:
        start = lo
        for a, b in spans:
            if (hi is not None and a >= hi) or (start is not None and b <= start):
                continue
            out.append((start, a))
            start = b
        out.append((start, hi))
    return [(a, b) for a, b in out if a is None or b is None or a <= b]


def root_free(scanner: Scanner, segments: list[Segment]) -> Verification:
    """No root of the scanner's function on the closed ``segments``."""
    poles = 0
    for lo, hi in segments:
        a = lo if lo is not None else min(-WINDOW, hi if hi is not None else -WINDOW)
        b = hi if hi is not None else max(WINDOW, a)
        if lo is None and not scanner.tail_free(a, -1):
            return Verification(VStatus.UNKNOWN, f"roots below {_shown(a)} are not ruled out")
        if hi is None and not scanner.tail_free(b, 1):
            return Verification(VStatus.UNKNOWN, f"roots above {_shown(b)} are not ruled out")
        if a >= b:
            continue
        cuts = tuple(Fraction(k) for k in range(int(a) + 1, int(b) + 1) if a < k < b)
        for piece in scanner.scan(a, b, cuts):
            if piece.kind == "one":
                return Verification(
                    VStatus.FAILED,
                    f"a root between {float(piece.lo):.6g} and {float(piece.hi):.6g} is missing",
                )
            if piece.kind == "hole":
                return Verification(
                    VStatus.UNKNOWN,
                    f"cannot decide near {float(piece.lo):.12g} (a multiple root, an end "
                    "of the domain)",
                )
            poles += piece.kind == "pole"
    if poles:
        return Verification(
            VStatus.NUMERIC,
            f"no other root ({poles} {'point' if poles == 1 else 'points'} where it is "
            "undefined, by value)",
        )
    return Verification(VStatus.PASSED, "no other root")


def _restricted(first: _Source, second: _Source, x: Sym, window: Segment) -> Verification | None:
    """``E`` and ``E \\text{ and } x \\in S``: ``E`` has no root outside ``S``."""
    if (first.within is None) == (second.within is None):
        return None
    whole, part = (first, second) if first.within is None else (second, first)
    f = _difference(whole.equation)
    p = read_polynomial(f, x)
    if p and poly.degree(p) >= 1:
        q = poly.squarefree(p)
        everywhere = sum(_count(q, a, b) for a, b in _region(whole, window, (None, None)))
        inside = sum(_count(q, a, b) for a, b in _region(part, window, (None, None)))
        assert part.within is not None
        ends = [e for i in part.within for e in (_bounds(i) or ())]
        if any(poly.value(q, e) == 0 for e in ends):
            return Verification(VStatus.FAILED, "a root at an end of an interval")
        if everywhere != inside:
            return Verification(
                VStatus.FAILED, f"Sturm: {everywhere - inside} root(s) outside the intervals"
            )
        return Verification(VStatus.PASSED, "Sturm: every real root is in the intervals")
    conditions = numeric_conditions(f, x)
    if conditions is None:
        return None
    try:
        with precision():
            scanner = Scanner(f, x, conditions)
            region = _region(whole, window, domain_bounds(conditions, x))
            assert part.within is not None
            spans = [b for b in (_bounds(i) for i in part.within) if b is not None]
            ends = [e for s in spans for e in s]
            if any(scanner.sign_at(e) is None for e in ends if _inside(e, e, region)):
                return Verification(VStatus.UNKNOWN, "a root may be at an end of an interval")
            free = root_free(scanner, _minus_spans(region, sorted(spans)))
    except (UnsupportedError, TooMuchWorkError):
        return None
    if free.status in (VStatus.PASSED, VStatus.NUMERIC):
        return Verification(
            free.status, f"interval arithmetic: {free.method} outside the intervals"
        )
    return free
