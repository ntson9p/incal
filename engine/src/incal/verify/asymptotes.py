r"""Asymptotes (ADR-0018 §4, P4.9c-3), certified from the domain and the
limits of the function, never from the steps that state the claims.

The verifier is given the domain ``x \in S`` as a fact (verified by the
domain certificate, filed under
:func:`~incal.verify.analysis.domain_statement`). It works out every limit
it needs itself, numerically (:func:`incal.verify.evaluate.mp_value`, at
:data:`DPS` digits, which gives ``±∞`` for an infinite limit); a fact that
verified steps established, filed under the limit
(:class:`~incal.ir.nodes.Limit`), is used only where that evaluation cannot
decide: an oscillating function has no numerical limit, and its fact
"does not exist" comes from a step verified by witnesses.

* **Where to look** (:func:`shape`). ``f`` is continuous on its domain
  (ADR-0018 §4), so at a point ``c`` of the domain its one-sided limits
  are ``f(c)``: a vertical asymptote can only be at a finite end ``c`` of
  an interval of the domain where ``f`` is not defined, approached from
  the side of that interval. When the domain leaves out families of points
  ``a + dk`` on all of ℝ, a shift ``P``, a multiple of each ``d``, with
  ``f(x + P) \equiv f(x)`` makes the limits at ``a + jd + Pk`` those at
  ``a + jd`` (``0 \le j < P/d``); such an ``f`` takes two different values,
  so it is not constant and has no limit at ``±∞``.
* **Vertical asymptotes:** the lines ``x = c`` (families ``x = a + jd +
  Pk``, or ``x = a + dk`` when each ``j`` gives one) where a one-sided
  limit from inside the domain is ``±∞``.
* **Horizontal asymptotes:** ``y = L`` for a finite limit ``L`` as
  ``x \to ∞`` (``-∞``), when the domain reaches it.
* **Slant asymptotes:** where ``f \to ±∞``, ``m = \lim \frac{f(x)}{x}``
  (:func:`slope_quotient`) finite and not 0, and ``b = \lim (f(x) - mx)``
  (:func:`minus_line`) finite, give ``y = mx + b``. The slope ``m`` is read
  exactly off the claimed line whose slope has the value of the limit (or
  off a fact), and checked against it.

The claims must list exactly these lines.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import (
    Add,
    And,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Rat,
    Sym,
)
from incal.ir.subst import substitute
from incal.verify.analysis import (
    WITNESSES,
    Definition,
    Facts,
    _differs,
    _value,
    domain_statement,
    function_domain,
    statement_check,
)
from incal.verify.chart import (
    Numbers,
    _infinite,
    domain_pieces,
    family_index,
    listed,
    value_of,
)
from incal.verify.evaluate import mp_value
from incal.verify.limits import is_no_limit
from incal.verify.relations import holds_at, same_solutions

DPS: Final = 50
"""Digits of the numerical limits."""

LIMIT_MARGIN: Final = mpmath.mpf(10) ** -20
"""Two limits are equal when they differ by less than this (relative to
1): a numerical limit is accurate to about ``10^{-30}`` at :data:`DPS`
digits."""

MAX_SHIFT: Final = 4
"""The shifts ``P`` tried for families: ``d, 2d, …`` up to this multiple
of the first family's spacing."""

INF: Final = Const(ConstKind.INF)
NEG_INF: Final = Neg(INF)

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


def end_point(side: int) -> Expr:
    """``∞`` for ``1``, ``-∞`` for ``-1``."""
    return INF if side > 0 else NEG_INF


# -- the expressions of a slant asymptote ---------------------------------------------------
def slope_quotient(body: Expr, x: Sym) -> Expr:
    """``\\frac{f(x)}{x}`` as one fraction: ``\\frac{p}{x q}`` for
    ``f = \\frac{p}{q}``, else ``\\frac{f}{x}``."""
    if isinstance(body, Frac):
        den = body.den.factors if isinstance(body.den, Mul) else (body.den,)
        return Frac(body.num, Mul((x, *den)))
    return Frac(body, x)


def line_term(m: Expr, x: Sym) -> Expr:
    """``mx``, written as a reader would: ``x``, ``-x``, ``2x``,
    ``-\\frac{1}{2}x``."""
    if m == Int(1):
        return x
    if isinstance(m, Neg):
        return Neg(line_term(m.arg, x))
    if (isinstance(m, Int) and m.value < 0) or (isinstance(m, Rat) and m.p < 0):
        return Neg(line_term(num(-_rational(m)), x))
    return mul(m, x)


def _rational(m: Int | Rat) -> Fraction:
    return Fraction(m.value) if isinstance(m, Int) else Fraction(m.p, m.q)


def minus_line(body: Expr, m: Expr, x: Sym) -> Expr:
    """``f(x) - mx`` (``f(x) + 2x`` for ``m = -2``)."""
    term = line_term(m, x)
    terms = body.terms if isinstance(body, Add) else (body,)
    tail = term.arg if isinstance(term, Neg) else Neg(term)
    return Add((*terms, tail))


def cancel_line(body: Expr, m: Expr, x: Sym) -> Expr | None:
    """``f(x) - mx`` with the term ``mx`` of ``f`` taken out (``-\\ln x``
    for ``x - \\ln x`` and ``m = 1``); ``None`` when ``f`` has no such term."""
    term = line_term(m, x)
    if not isinstance(body, Add) or body.terms.count(term) != 1:
        return None
    rest = tuple(t for t in body.terms if t != term)
    return rest[0] if len(rest) == 1 else Add(rest)


def line(m: Expr, b: Expr, x: Sym) -> Expr:
    """``mx + b`` (``mx`` for ``b = 0``, ``mx - 3`` for ``b = -3``)."""
    term = line_term(m, x)
    if b == Int(0):
        return term
    if isinstance(b, Neg):
        return Add((term, b))
    if (isinstance(b, Int) and b.value < 0) or (isinstance(b, Rat) and b.p < 0):
        return Add((term, Neg(num(-_rational(b)))))
    return Add((term, b))


# -- limits ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Found:
    """A limit: a finite value, ``±∞``, or ``None`` when it does not exist."""

    value: mpmath.mpf | None
    status: VStatus

    @property
    def finite(self) -> bool:
        return self.value is not None and bool(mpmath.isfinite(self.value))

    @property
    def infinite(self) -> bool:
        return self.value is not None and bool(mpmath.isinf(self.value))


def limit_of(e: Expr, x: Sym, point: Expr, side: str | None, facts: Facts) -> Found | None:
    """The limit of ``e`` as ``x`` tends to ``point`` (from ``side``): the
    verifier's own numerical value, else a verified fact filed under the
    limit; ``None`` when neither decides."""
    goal = Limit(e, x, point, side)
    with mpmath.workdps(DPS):
        v = mp_value(goal, {})
        if v is not None and abs(mpmath.im(v)) <= LIMIT_MARGIN * max(1, abs(v)):
            return Found(mpmath.re(v), VStatus.NUMERIC)
    fact = facts.get(goal)
    if fact is None or not _ok(fact.verification):
        return None
    s = fact.statement
    status = fact.verification.status
    if is_no_limit(s):
        return Found(None, status)
    infinite = _infinite(s)
    if infinite:
        return Found(infinite * mpmath.inf, status)
    value = value_of(s)
    return None if value is None else Found(value, status)


def same_number(a: mpmath.mpf, b: mpmath.mpf) -> bool:
    """Two finite limits are equal (:data:`LIMIT_MARGIN`)."""
    with mpmath.workdps(DPS):
        return bool(abs(a - b) <= LIMIT_MARGIN * max(1, abs(a), abs(b)))


# -- where to look ----------------------------------------------------------------------------
@dataclass(frozen=True)
class Candidate:
    """A finite end ``point`` of the domain where ``f`` is not defined,
    with the ``sides`` the domain lies on (``"-"``, ``"+"``); for a family
    ``a + dk``, its ``points`` ``a + jd`` in one shift ``P``."""

    point: Expr
    sides: tuple[str, ...]
    points: tuple[Expr, ...] = ()


@dataclass(frozen=True)
class Shape:
    """Where a function's asymptotes can be: the candidates, the ends
    ``±∞`` (``1``, ``-1``) the domain reaches, and for families of points
    left out on ℝ the shift ``P`` with ``f(x + P) \\equiv f(x)``."""

    candidates: tuple[Candidate, ...]
    ends: tuple[int, ...]
    shift: Expr | None
    status: VStatus


def shape(domain: Expr, d: Definition, compare: Compare) -> Shape | Verification:
    """Where ``f`` can have asymptotes, from its domain ``x \\in S``
    (:class:`Shape`), or why that cannot be told."""
    x = d.x
    n = Numbers(compare)
    pieces = domain_pieces(domain, x, n)
    if pieces is None:
        return _families(domain, d, compare)
    ends: list[tuple[Expr, str]] = []
    for p in pieces:
        if p.lo is not None and not p.lo_in:
            ends.append((p.lo, "+"))
        if p.hi is not None and not p.hi_in:
            ends.append((p.hi, "-"))
    candidates: list[Candidate] = []
    for point, side in ends:
        same = next((c for c in candidates if n.sign(c.point, point) == 0), None)
        if same is not None:
            candidates[candidates.index(same)] = Candidate(same.point, (*same.sides, side))
            continue
        undefined = _undefined_at(d, point, n)
        if undefined is None:
            return _unknown(f"cannot tell whether f is defined at x = {point}")
        if undefined:
            candidates.append(Candidate(point, (side,)))
    candidates.sort(key=lambda c: _sort_value(c.point))
    reached = [-1] if any(p.lo is None for p in pieces) else []
    reached += [1] if any(p.hi is None for p in pieces) else []
    status = VStatus.NUMERIC if n.numeric else VStatus.PASSED
    return Shape(tuple(candidates), tuple(sorted(reached, reverse=True)), None, status)


def _sort_value(e: Expr) -> mpmath.mpf:
    v = value_of(e)
    return mpmath.mpf(0) if v is None else v


def _undefined_at(d: Definition, c: Expr, n: Numbers) -> bool | None:
    """``f`` is not defined at ``c``: one of its conditions fails there
    (``\\cos x \\ne 0`` at ``\\frac{\\pi}{2}``, a zero that only ``compare``
    shows)."""
    own = function_domain(d.body, d.x)
    if own is None:
        return None
    truths = [_holds(cond, d.x, c, n) for cond in own]
    if False in truths:
        return True
    return None if None in truths else False


def _holds(cond: Expr, x: Sym, c: Expr, n: Numbers) -> bool | None:
    truth = holds_at(cond, x, c)
    if truth is not None or not isinstance(cond, (Eq, Ne, Ge, Gt, Le, Lt)):
        return truth
    sign = n.sign(substitute(cond.lhs, {x: c}), substitute(cond.rhs, {x: c}))
    if sign is None:
        return None
    if isinstance(cond, Eq):
        return sign == 0
    if isinstance(cond, Ne):
        return sign != 0
    if isinstance(cond, Ge):
        return sign >= 0
    if isinstance(cond, Gt):
        return sign > 0
    if isinstance(cond, Le):
        return sign <= 0
    return sign < 0


def _families(domain: Expr, d: Definition, compare: Compare) -> Shape | Verification:
    """A domain ``x \\ne a + dk and …`` on all of ℝ: the families, a shift
    ``P`` that maps ``f`` to itself, and witnesses that ``f`` is not
    constant."""
    x = d.x
    if d.interval is not None:
        return _unknown("families of points left out of an unbounded interval")
    items = domain.items if isinstance(domain, And) else (domain,)
    families: list[tuple[Expr, Sym]] = []
    for item in items:
        k = family_index(item.rhs) if isinstance(item, Ne) and item.lhs == x else None
        if k is None:
            return _unknown("a domain that is not a list of families of points left out")
        assert isinstance(item, Ne)
        families.append((item.rhs, k))
    found = _shift(d, families, compare)
    if isinstance(found, Verification):
        return found
    shift, counts, status = found
    if not _not_constant(d):
        return _unknown("no witness that f is not constant")
    candidates = []
    for (v, k), count in zip(families, counts, strict=True):
        points = tuple(substitute(v, {k: num(j)}) for j in range(count))
        candidates.append(Candidate(v, ("-", "+"), points))
    return Shape(tuple(candidates), (1, -1), shift, status)


def _shift(
    d: Definition, families: list[tuple[Expr, Sym]], compare: Compare
) -> tuple[Expr, list[int], VStatus] | Verification:
    """The least ``P = j \\cdot d_1`` (``j \\le`` :data:`MAX_SHIFT`) with
    ``f(x + P) \\equiv f(x)`` that is a whole multiple of every family's
    spacing, and those multiples."""
    x = d.x
    own = function_domain(d.body, x) or ()
    first, k = families[0]
    spacings = [_spacing(v, kk) for v, kk in families]
    if any(s is None for s in spacings):
        return _unknown("a family whose spacing is not a number")
    for j in range(1, MAX_SHIFT + 1):
        shift = sub(substitute(first, {k: num(j)}), substitute(first, {k: Int(0)}))
        sv = value_of(shift)
        if sv is None:
            return _unknown("a shift that is not a number")
        counts: list[int] = []
        for s in spacings:
            assert s is not None
            with mpmath.workdps(DPS):
                q = sv / s
                whole = int(mpmath.nint(q))
                if whole < 1 or abs(q - whole) > LIMIT_MARGIN * max(1, abs(q)):
                    break
            counts.append(whole)
        if len(counts) != len(spacings):
            continue
        same = compare(substitute(d.body, {x: add(x, shift)}), d.body, own)
        if _ok(same):
            return shift, counts, same.status
    return _unknown("no shift that maps f to itself")


def _spacing(v: Expr, k: Sym) -> mpmath.mpf | None:
    with mpmath.workdps(DPS):
        s = value_of(sub(substitute(v, {k: Int(1)}), substitute(v, {k: Int(0)})))
        return None if s is None else abs(s)


def _not_constant(d: Definition) -> bool:
    """Two witness points where ``f`` has different values."""
    values = [v for a in WITNESSES if (v := _value(d.body, d.x, a)) is not None]
    return any(_differs(u, values[0]) for u in values[1:])


def periodic_shift(d: Definition, compare: Compare, facts: Facts) -> Expr | None:
    """The shift ``P`` when the domain leaves out families of points on ℝ
    and ``f(x + P) \\equiv f(x)`` (with ``f`` not constant)."""
    found = _setting(d, compare, facts)
    return found.shift if isinstance(found, Shape) else None


# -- the lines -------------------------------------------------------------------------------
def _domain(d: Definition, facts: Facts) -> tuple[Expr, VStatus] | Verification:
    """The domain ``x \\in S`` that verified steps found, and its status."""
    key = domain_statement(d)
    fact = None if key is None else facts.get(key)
    if fact is None or not _ok(fact.verification):
        return _unknown("no verified domain")
    return fact.statement, fact.verification.status


def _setting(d: Definition, compare: Compare, facts: Facts) -> Shape | Verification:
    domain = _domain(d, facts)
    if isinstance(domain, Verification):
        return domain
    statement, status = domain
    found = shape(statement, d, compare)
    if isinstance(found, Verification):
        return found
    return Shape(found.candidates, found.ends, found.shift, _worst(found.status, status))


def vertical_lines(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Expr], VStatus] | Verification:
    """The values ``c`` (families too) of the vertical asymptotes."""
    s = _setting(d, compare, facts)
    if isinstance(s, Verification):
        return s
    x = d.x
    status = s.status
    out: list[Expr] = []
    for c in s.candidates:
        points = c.points or (c.point,)
        hits: list[Expr] = []
        for p in points:
            infinite = False
            for side in c.sides:
                found = limit_of(d.body, x, p, side, facts)
                if found is None:
                    return _unknown(f"the limit at x = {p} from the side {side} is not decided")
                status = _worst(status, found.status)
                infinite = infinite or found.infinite
            if infinite:
                hits.append(p)
        if not c.points:
            out.extend(hits)
        elif len(hits) == len(points):
            out.append(c.point)
        else:
            assert s.shift is not None
            k = family_index(c.point)
            assert k is not None
            out.extend(add(h, mul(s.shift, k)) for h in hits)
    return out, status


def horizontal_values(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[tuple[int, mpmath.mpf | None]], VStatus] | Verification:
    """For each end ``±∞`` the domain reaches: the finite limit there, or
    ``None`` (infinite, or none)."""
    s = _setting(d, compare, facts)
    if isinstance(s, Verification):
        return s
    if s.shift is not None:
        return [(side, None) for side in s.ends], s.status  # periodic, not constant
    status = s.status
    out: list[tuple[int, mpmath.mpf | None]] = []
    for side in s.ends:
        found = limit_of(d.body, d.x, end_point(side), None, facts)
        if found is None:
            return _unknown("a limit at infinity is not decided")
        status = _worst(status, found.status)
        out.append((side, found.value if found.finite else None))
    return out, status


def _ends_to_infinity(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[int], VStatus] | Verification:
    s = _setting(d, compare, facts)
    if isinstance(s, Verification):
        return s
    if s.shift is not None:
        return [], s.status
    status = s.status
    out: list[int] = []
    for side in s.ends:
        found = limit_of(d.body, d.x, end_point(side), None, facts)
        if found is None:
            return _unknown("a limit at infinity is not decided")
        status = _worst(status, found.status)
        if found.infinite:
            out.append(side)
    return out, status


# -- the claims ------------------------------------------------------------------------------
def _vertical(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    x = d.x
    found = vertical_lines(d, compare, facts)
    if isinstance(found, Verification):
        return found
    expected, status = found
    claimed: list[Expr] = []
    for item in c.items:
        if not (isinstance(item, Eq) and item.lhs == x and item.rhs.free_of(x)):
            return _failed("a vertical asymptote is a line x = c")
        claimed.append(item.rhs)
    same = same_solutions(listed(expected, x), listed(claimed, x), x, compare)
    if same.status is VStatus.UNKNOWN:
        same = statement_check(listed(expected, x), listed(claimed, x), x, compare)
    if not _ok(same):
        return Verification(same.status, f"vertical asymptotes: {same.method}")
    return Verification(
        _worst(status, same.status),
        f"vertical asymptotes: where the domain ends, f is undefined and a one-sided "
        f"limit is infinite ({len(expected)} of them): {same.method}",
    )


def _horizontal(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    found = horizontal_values(d, compare, facts)
    if isinstance(found, Verification):
        return found
    sides, status = found
    expected: list[mpmath.mpf] = []
    for _, value in sides:
        if value is not None and not any(same_number(value, e) for e in expected):
            expected.append(value)
    claimed: list[mpmath.mpf] = []
    for item in c.items:
        v = _level(item, d.x)
        if v is None:
            return _failed("a horizontal asymptote is a line y = L, with L a number")
        claimed.append(v)
    for v in claimed:
        if not any(same_number(v, e) for e in expected):
            return _failed(f"y = {mpmath.nstr(v, 15)} is not a limit at infinity")
    for e in expected:
        if not any(same_number(v, e) for v in claimed):
            return _failed(f"the limit {mpmath.nstr(e, 15)} at infinity is not listed")
    if len(claimed) != len(expected):
        return _failed("a horizontal asymptote is listed twice")
    return Verification(
        _worst(status, VStatus.NUMERIC),
        f"horizontal asymptotes: the finite limits at infinity ({len(expected)})",
    )


def _level(item: Expr, x: Sym) -> mpmath.mpf | None:
    if not (isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.lhs != x):
        return None
    return value_of(item.rhs) if item.rhs.free_of(x) else None


def _slant(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    x = d.x
    found = _ends_to_infinity(d, compare, facts)
    if isinstance(found, Verification):
        return found
    sides, status = found
    claimed: list[tuple[Expr, Expr, mpmath.mpf, mpmath.mpf]] = []
    for item in c.items:
        parts = _slant_parts(item, x, compare)
        if parts is None:
            return _failed("a slant asymptote is a line y = mx + b")
        claimed.append(parts)
    matched: set[int] = set()
    for side in sides:
        point = end_point(side)
        slope = limit_of(slope_quotient(d.body, x), x, point, None, facts)
        if slope is None:
            return _unknown("the limit of f(x)/x is not decided")
        status = _worst(status, slope.status)
        if not slope.finite or slope.value is None or same_number(slope.value, mpmath.mpf(0)):
            continue  # m infinite, 0 or none: no slant asymptote on this side
        exact = [i for i, cl in enumerate(claimed) if same_number(cl[2], slope.value)]
        m = claimed[exact[0]][0] if exact else _fact_slope(d, point, facts)
        if m is None:
            return _failed("a slant asymptote is missing")
        intercept = limit_of(minus_line(d.body, m, x), x, point, None, facts)
        if intercept is None:
            return _unknown("the limit of f(x) - mx is not decided")
        status = _worst(status, intercept.status)
        if not intercept.finite or intercept.value is None:
            continue  # b infinite or none
        hit = [i for i in exact if same_number(claimed[i][3], intercept.value)]
        if not hit:
            return _failed(f"the slant asymptote as x tends to {point} is missing or wrong")
        matched.update(hit)
    if len(matched) != len(claimed):
        return _failed("a listed slant asymptote is not one")
    return Verification(
        _worst(status, VStatus.NUMERIC),
        f"slant asymptotes: m = lim f(x)/x and b = lim (f(x) - mx) ({len(claimed)})",
    )


def _slant_parts(
    item: Expr, x: Sym, compare: Compare
) -> tuple[Expr, Expr, mpmath.mpf, mpmath.mpf] | None:
    """The slope and intercept of ``y = g(x)`` with ``g`` linear (checked:
    ``g \\equiv mx + b``), exact and as values."""
    if not (isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.lhs != x):
        return None
    g = item.rhs
    b = substitute(g, {x: Int(0)})
    m = sub(substitute(g, {x: Int(1)}), b)
    if not _ok(compare(g, add(mul(m, x), b), ())):
        return None
    mv, bv = value_of(m), value_of(b)
    if mv is None or bv is None:
        return None
    return m, b, mv, bv


def _fact_slope(d: Definition, point: Expr, facts: Facts) -> Expr | None:
    fact = facts.get(Limit(slope_quotient(d.body, d.x), d.x, point, None))
    if fact is None or not _ok(fact.verification) or _infinite(fact.statement):
        return None
    return None if is_no_limit(fact.statement) else fact.statement


ASYMPTOTE_CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "vertical_asymptotes": _vertical,
    "horizontal_asymptotes": _horizontal,
    "slant_asymptotes": _slant,
}
"""The certificates of the asymptote claims."""


# -- the facts of the steps -------------------------------------------------------------------
def candidates_check(answer: Expr, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """The points where a vertical asymptote can be (``x = c or …``,
    families too) are exactly those of :func:`shape`."""
    s = _setting(d, compare, facts)
    if isinstance(s, Verification):
        return s
    expected = listed([c.point for c in s.candidates], d.x)
    same = same_solutions(expected, answer, d.x, compare)
    if same.status is VStatus.UNKNOWN:
        same = statement_check(expected, answer, d.x, compare)
    if not _ok(same):
        return Verification(same.status, f"where the domain ends: {same.method}")
    return Verification(
        _worst(s.status, same.status),
        f"the finite ends of the domain where f is not defined: {same.method}",
    )


def no_limit_check(limit: Expr, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``f`` has no limit at ``±∞``: it is periodic (:func:`shape` finds the
    shift) and not constant."""
    if not (isinstance(limit, Limit) and limit.expr == d.body and _infinite(limit.point)):
        return _unknown("not the limit of f at infinity")
    s = _setting(d, compare, facts)
    if isinstance(s, Verification):
        return s
    if s.shift is None:
        return _unknown("f is not shown to be periodic")
    return Verification(
        s.status, "f(x + P) = f(x) and f is not constant: it has no limit at infinity"
    )


__all__ = [
    "ASYMPTOTE_CLAIMS",
    "DPS",
    "LIMIT_MARGIN",
    "Candidate",
    "Found",
    "Shape",
    "cancel_line",
    "candidates_check",
    "end_point",
    "limit_of",
    "line",
    "line_term",
    "minus_line",
    "no_limit_check",
    "periodic_shift",
    "same_number",
    "shape",
    "slope_quotient",
    "vertical_lines",
]
