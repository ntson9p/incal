r"""The range of a function of one variable (ADR-0018 §4, P4.9c-4),
certified from the verifier's own sign chart of ``f'``, its own values and
its own limits, never from the steps that state it.

* ``f`` is continuous on its domain and, on each cell of the sign chart
  (:func:`incal.verify.chart.sign_chart`), ``f'`` keeps one sign and is
  not 0: ``f`` is strictly monotonic there. So the image of a cell
  ``(a, b)`` is the open interval between the one-sided limits of ``f`` at
  ``a^+`` and ``b^-``. Where an end of a cell is a point of the domain (a
  cut point inside an interval of the domain, or a closed end of one), that
  limit is ``f(c)``, and ``f(c)`` is a value taken. The range is the union
  of the cells' images and these values.
* A value is a number with, where it is known, an exact expression
  (``f(c)``, an end of the claimed set). Two values with expressions are
  compared by :class:`~incal.verify.chart.Numbers` (exact for rational
  numbers and quadratic surds); a limit at an open end has only its
  number (:func:`incal.verify.asymptotes.limit_of`, at 50 digits, or a
  verified fact), compared to :data:`~incal.verify.asymptotes.LIMIT_MARGIN`
  (``numeric``).
* The claimed set and the verifier's are both written as sorted, merged
  intervals (:func:`merged`) and must be the same: the same ends, each
  closed or open alike.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from functools import cmp_to_key
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    FiniteSet,
    In,
    Int,
    Interval,
    Le,
    Sym,
    Tuple,
    Union,
)
from incal.verify.analysis import DPS, Definition, Facts, _real_number, domain_statement
from incal.verify.asymptotes import _holds, limit_of, same_number
from incal.verify.chart import (
    Cell,
    Numbers,
    Piece,
    _infinite,
    cut_points,
    domain_pieces,
    sign_chart,
    value_of,
)
from incal.verify.evaluate import mp_value

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

INF: Final = Const(ConstKind.INF)
NEG_INF: Final = Const(ConstKind.NEG_INF)

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


# -- values ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Value:
    """A real number or ``±∞`` (``num``), with its exact expression where
    it is known."""

    num: mpmath.mpf
    expr: Expr | None = None


@dataclass
class Order:
    """Compares values; ``numeric`` records a comparison made on numbers
    alone."""

    n: Numbers
    numeric: bool = False

    def cmp(self, a: Value, b: Value) -> int:
        """The sign of ``a - b``: by :class:`Numbers` where both have an
        expression and it decides, else by their numbers."""
        ia, ib = _sign_inf(a.num), _sign_inf(b.num)
        if ia or ib:
            return (ia > ib) - (ia < ib)
        if a.expr is not None and b.expr is not None:
            s = self.n.sign(a.expr, b.expr)
            if s is not None:
                return s
        with mpmath.workdps(DPS):
            if same_number(a.num, b.num):
                self.numeric = True
                return 0
            return 1 if a.num > b.num else -1


def _sign_inf(v: mpmath.mpf) -> int:
    if mpmath.isinf(v):
        return 1 if v > 0 else -1
    return 0


def value_at(body: Expr, x: Sym, c: Expr) -> mpmath.mpf | None:
    """The real value of ``body`` at ``x = c`` (every part real there)."""
    with mpmath.workdps(DPS):
        t = value_of(c)
        if t is None:
            return None
        env = {x: t}
        v = mp_value(body, env)
        if not _real_number(v):
            return None
        for _, part in body.walk():
            if not part.free_of(x) and not _real_number(mp_value(part, env)):
                return None
        return mpmath.re(v)


def end_value(e: Expr) -> Value | None:
    """A claimed end: ``±∞``, or a number with its expression."""
    infinite = _infinite(e)
    if infinite:
        return Value(infinite * mpmath.inf)
    with mpmath.workdps(DPS):
        v = value_of(e)
    return None if v is None else Value(v, e)


# -- sets of values ----------------------------------------------------------------------------
@dataclass(frozen=True)
class Segment:
    """An interval of values (a point when ``lo`` and ``hi`` are equal and
    both belong to it)."""

    lo: Value
    hi: Value
    lo_in: bool
    hi_in: bool


def merged(segments: list[Segment], order: Order) -> list[Segment]:
    """The union of ``segments`` as sorted intervals that neither overlap
    nor touch (``(0, 1)`` and ``[1, 2)`` give ``(0, 2)``)."""

    def by_start(a: Segment, b: Segment) -> int:
        s = order.cmp(a.lo, b.lo)
        return s if s else (b.lo_in - a.lo_in)

    out: list[Segment] = []
    for seg in sorted(segments, key=cmp_to_key(by_start)):
        if not out:
            out.append(seg)
            continue
        cur = out[-1]
        gap = order.cmp(seg.lo, cur.hi)
        if gap > 0 or (gap == 0 and not (cur.hi_in or seg.lo_in)):
            out.append(seg)
            continue
        lo_in = cur.lo_in or (seg.lo_in and order.cmp(seg.lo, cur.lo) == 0)
        further = order.cmp(seg.hi, cur.hi)
        if further > 0:
            out[-1] = Segment(cur.lo, seg.hi, lo_in, seg.hi_in)
        else:
            out[-1] = Segment(cur.lo, cur.hi, lo_in, cur.hi_in or (further == 0 and seg.hi_in))
    return out


def set_segments(s: Expr) -> list[Segment] | None:
    """The intervals and points of a claimed set (``None``: another form)."""
    if s == REALS:
        return [Segment(Value(-mpmath.inf), Value(mpmath.inf), False, False)]
    if isinstance(s, Interval):
        lo, hi = end_value(s.lo), end_value(s.hi)
        if lo is None or hi is None:
            return None
        return [Segment(lo, hi, not s.left_open, not s.right_open)]
    if isinstance(s, FiniteSet):
        out: list[Segment] = []
        for item in s.items:
            v = end_value(item)
            if v is None or v.expr is None:
                return None
            out.append(Segment(v, v, True, True))
        return out
    if isinstance(s, Union):
        found: list[Segment] = []
        for item in s.items:
            part = set_segments(item)
            if part is None:
                return None
            found.extend(part)
        return found
    return None


def _same_sets(a: list[Segment], b: list[Segment], order: Order) -> bool:
    if len(a) != len(b):
        return False
    for u, v in zip(a, b, strict=True):
        if order.cmp(u.lo, v.lo) or order.cmp(u.hi, v.hi):
            return False
        if u.lo_in != v.lo_in or u.hi_in != v.hi_in:
            return False
    return True


# -- the images of the cells --------------------------------------------------------------------
@dataclass(frozen=True)
class Image:
    """A cell of the sign chart and the open interval of values ``f``
    takes on it (``lo < hi``)."""

    cell: Cell
    lo: Value
    hi: Value


@dataclass(frozen=True)
class Images:
    """The images of the cells, the values taken at points of the domain,
    and how sure the verifier is of them."""

    images: tuple[Image, ...]
    points: tuple[tuple[Expr, Value], ...]
    status: VStatus
    method: str


def images(d: Definition, compare: Compare, facts: Facts) -> Images | Verification:
    """The images of the cells of the verifier's sign chart of ``f'`` and
    the values at the points of the domain that cut it or end it."""
    chart = sign_chart(d, compare, facts)
    if isinstance(chart, Verification):
        return chart
    cuts = cut_points(d, compare, facts)
    if isinstance(cuts, Verification):
        return cuts
    x = d.x
    statuses = [chart.status, cuts.status]
    out: list[Image] = []
    points: list[tuple[Expr, Value]] = []

    def at(c: Expr) -> Value | None:
        for p, v in points:
            if p == c:
                return v
        found = value_at(d.body, x, c)
        if found is None:
            return None
        v = Value(found, d.at(c))
        points.append((c, v))
        return v

    for piece, cells, inner in zip(cuts.pieces, chart.pieces, cuts.points, strict=True):
        attained = [
            *([piece.lo] if piece.lo is not None and piece.lo_in else []),
            *inner,
            *([piece.hi] if piece.hi is not None and piece.hi_in else []),
        ]
        for c in attained:
            if at(c) is None:
                return _unknown(f"f is not defined at x = {c}, a point of its domain")
        for cell in cells:
            ends: list[Value] = []
            for end, side, point in ((cell.lo, "+", -1), (cell.hi, "-", 1)):
                if end is not None and end in attained:
                    v = at(end)
                    assert v is not None
                    ends.append(v)
                    continue
                target: Expr = (INF if point > 0 else NEG_INF) if end is None else end
                found = limit_of(d.body, x, target, None if end is None else side, facts)
                if found is None or found.value is None:
                    return _unknown(f"the limit of f at {target} ({side}) is not decided")
                statuses.append(found.status)
                ends.append(Value(found.value))
            lo, hi = (ends[0], ends[1]) if cell.sign > 0 else (ends[1], ends[0])
            out.append(Image(cell, lo, hi))
    count = len(out)
    return Images(
        tuple(out),
        tuple(points),
        _worst(*statuses),
        f"the images of the {count} cells of the {chart.method}",
    )


def range_segments(found: Images, order: Order) -> list[Segment] | Verification:
    """The range: the images and the values taken, merged."""
    segments = [Segment(i.lo, i.hi, False, False) for i in found.images]
    for image in found.images:
        if order.cmp(image.lo, image.hi) >= 0:
            return _unknown("a cell whose limits do not increase along f")
    segments.extend(Segment(v, v, True, True) for _, v in found.points)
    return merged(segments, order)


# -- the certificates -----------------------------------------------------------------------------
def _element_ok(e: Expr, d: Definition) -> bool:
    return isinstance(e, Apply) and e.fn == d.name and e.args == (d.x,)


def constant_range(d: Definition, compare: Compare, facts: Facts) -> list[Segment] | Verification:
    """The range ``{c}`` of a function ``f(x) = c`` (a body without ``x``)
    on a domain, a verified fact, that is not empty."""
    x = d.x
    where = domain_statement(d)
    fact = None if where is None else facts.get(where)
    if fact is None or fact.verification.status not in (VStatus.PASSED, VStatus.NUMERIC):
        return _unknown("the domain is not a verified fact")
    n = Numbers(compare)
    pieces = domain_pieces(fact.statement, x, n)
    if pieces is None:
        return _unknown("the domain is not a union of intervals")
    if not any(_nonempty(p, n) for p in pieces):
        return _failed("the domain is empty")
    v = value_of(d.body)
    if v is None:
        return _failed("the constant is not a real number")
    value = Value(v, d.body)
    return [Segment(value, value, True, True)]


def _nonempty(p: Piece, n: Numbers) -> bool:
    if p.lo is None or p.hi is None:
        return True
    order = n.sign(p.lo, p.hi)
    return order is not None and (order < 0 or (order == 0 and p.lo_in and p.hi_in))


# -- a period -----------------------------------------------------------------------------------
def period_fact_key(d: Definition, period: Expr) -> Eq:
    """The key of the fact that ``period`` is a period of ``f``:
    ``f(x + P) = f(x)``."""
    return Eq(Apply(d.name, (add(d.x, period),)), d.call)


def one_period(d: Definition, facts: Facts) -> tuple[Definition, Expr] | None:
    """``f`` on ``[0, P]`` and ``P``, for a function of one variable on ℝ
    with a verified period fact; ``None`` otherwise."""
    if d.interval is not None or len(d.variables) != 1:
        return None
    x = d.x
    for key, found in facts.items():
        if not (
            isinstance(key, Eq)
            and key.rhs == d.call
            and isinstance(key.lhs, Apply)
            and key.lhs.fn == d.name
            and len(key.lhs.args) == 1
            and key.lhs.args[0] == add(x, found.statement)
            and found.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
        ):
            continue
        period = found.statement
        v = value_of(period)
        if v is None or v <= 0:
            continue
        interval = And((Le(Int(0), x), Le(x, period)))
        return Definition(d.name, d.variables, d.body, interval), period
    return None


def range_check(answer: Expr, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``f(x) \\in S``: ``S`` is the union of the images of the cells and
    the values taken at points of the domain."""
    if not (isinstance(answer, In) and _element_ok(answer.element, d)):
        return _failed("a range is written f(x) ∈ S")
    claimed = set_segments(answer.set)
    if claimed is None:
        return _failed("a range is a union of intervals")
    periodic = one_period(d, facts)
    if periodic is not None:
        # f takes on ℝ exactly the values it takes on one period
        d = periodic[0]
    if d.body.free_of(d.x):
        constant = constant_range(d, compare, facts)
        if isinstance(constant, Verification):
            return constant
        order = Order(Numbers(compare))
        if not _same_sets(merged(claimed, order), constant, order):
            return _failed("a constant function takes exactly its one value")
        status = VStatus.NUMERIC if order.numeric or order.n.numeric else VStatus.PASSED
        return Verification(status, "range: a constant function on a domain that is not empty")
    found = images(d, compare, facts)
    if isinstance(found, Verification):
        return found
    order = Order(Numbers(compare))
    expected = range_segments(found, order)
    if isinstance(expected, Verification):
        return expected
    if not _same_sets(merged(claimed, order), expected, order):
        return _failed("the range is not the union of the images and the values taken")
    status = _worst(
        found.status, VStatus.NUMERIC if order.numeric or order.n.numeric else VStatus.PASSED
    )
    return Verification(status, f"range: {found.method}")


def images_check(stated: Expr, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``f((a, b)) = (L, R)`` for each cell, in order: the images of the
    verifier's cells."""
    items = stated.items if isinstance(stated, Tuple) else (stated,)
    found = images(d, compare, facts)
    if isinstance(found, Verification):
        return found
    if len(items) != len(found.images):
        return _failed(f"{len(found.images)} cells, not {len(items)}")
    order = Order(Numbers(compare))
    for item, image in zip(items, found.images, strict=True):
        if not (
            isinstance(item, Eq)
            and isinstance(item.lhs, Apply)
            and item.lhs.fn == d.name
            and len(item.lhs.args) == 1
            and isinstance(item.lhs.args[0], Interval)
            and isinstance(item.rhs, Interval)
        ):
            return _failed("an image is written f((a, b)) = (L, R)")
        cell, claimed = item.lhs.args[0], item.rhs
        cell_ends = (end_value(cell.lo), end_value(cell.hi))
        mine = (_cell_value(image.cell.lo, -1), _cell_value(image.cell.hi, 1))
        ends = (end_value(claimed.lo), end_value(claimed.hi))
        if None in cell_ends or None in mine or None in ends:
            return _unknown("an end that is not a number")
        if any(order.cmp(a, b) for a, b in zip(cell_ends, mine, strict=True)):  # type: ignore[arg-type]
            return _failed(f"not the cell {cell}")
        if not (claimed.left_open and claimed.right_open):
            return _failed("the image of a cell is an open interval")
        if order.cmp(ends[0], image.lo) or order.cmp(ends[1], image.hi):  # type: ignore[arg-type]
            return _failed(f"the image of {cell} is not {claimed}")
    status = _worst(
        found.status, VStatus.NUMERIC if order.numeric or order.n.numeric else VStatus.PASSED
    )
    return Verification(status, found.method)


def _cell_value(end: Expr | None, side: int) -> Value | None:
    if end is None:
        return Value(side * mpmath.inf)
    return end_value(end)


def _in_interval(d: Definition, c: Expr, n: Numbers) -> bool | None:
    """Whether ``c`` is in the interval ``f`` is given on (exactly, by
    :class:`~incal.verify.chart.Numbers`)."""
    if d.interval is None:
        return True
    items = d.interval.items if isinstance(d.interval, And) else (d.interval,)
    truths = [_holds(item, d.x, c, n) for item in items]
    if any(t is False for t in truths):
        return False
    return None if any(t is None for t in truths) else True


def values_check(stated: Expr, d: Definition, compare: Compare) -> Verification:
    """``f(c) = v`` for each point: ``c`` is in the interval ``f`` is
    given on, ``f`` is defined at ``c`` and ``v`` is its value."""
    items = stated.items if isinstance(stated, Tuple) else (stated,)
    statuses: list[VStatus] = []
    n = Numbers(compare)
    for item in items:
        if not (
            isinstance(item, Eq)
            and isinstance(item.lhs, Apply)
            and item.lhs.fn == d.name
            and len(item.lhs.args) == 1
        ):
            return _failed("a value is written f(c) = v")
        c = item.lhs.args[0]
        inside = _in_interval(d, c, n)
        if inside is False:
            return _failed(f"x = {c} is not in the interval")
        if inside is None:
            return _unknown(f"whether x = {c} is in the interval")
        if value_at(d.body, d.x, c) is None:
            return _failed(f"f is not defined at x = {c}")
        same = compare(d.at(c), item.rhs, ())
        if same.status not in (VStatus.PASSED, VStatus.NUMERIC):
            return Verification(same.status, f"the value at {c}: {same.method}")
        statuses.append(same.status)
    return Verification(_worst(VStatus.PASSED, *statuses), "the values of f")


__all__ = [
    "Image",
    "Images",
    "Order",
    "Segment",
    "Value",
    "end_value",
    "images",
    "images_check",
    "merged",
    "one_period",
    "period_fact_key",
    "range_check",
    "range_segments",
    "set_segments",
    "value_at",
    "values_check",
]
