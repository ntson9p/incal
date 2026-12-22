r"""Certificates of the applications of integrals (ADR-0018 §4 and §6): an
area, a volume of revolution and an arc length.

The verifier reads the region from the problem (the curves, the bounds and
the axis the router gives), never from the steps.

* **The ends** are the bounds, put in order, or else the first and the last
  real solutions of ``f = g``: the intersections fact (the equation
  pipeline's verified solutions, filed under the equation ``f = g``). With
  one line ``t = c`` (``y=\sqrt{x},\ y=0,\ x=4``) they are ``c`` and the
  solution nearest to it, when all the solutions other than ``c`` lie on
  one side of it (on both sides the region is not determined).
* **The cells** cut ``[a, b]`` at every solution inside it of the equations
  the method needs: ``f = g`` (which curve is the upper one), and for
  washers ``f = c`` and ``g = c`` (which side of the axis ``c`` each curve
  is on). The curves are defined on all of ``[a, b]`` (their domain
  conditions, by interval arithmetic over the closed interval), so each of
  these differences is continuous and keeps its sign on a cell: the sign at
  one rational test point decides it (exactly, else at 50 digits).
* **The set-up** ``A = \sum k \int_p^q h\,dt``: the pieces follow each
  other from ``a`` to ``b``, each one covers whole cells, and on each cell
  ``k h`` is the integrand the region gives there, compared as functions of
  ``t`` on the cell: ``|f - g|`` (area); ``\pi |(f - c)^2 - (g - c)^2|``
  with the region on one side of the axis on every cell (washers); ``2\pi
  |t - c| |f - g|`` with ``c`` not inside ``(a, b)`` (shells);
  ``\sqrt{1 + f'(t)^2}`` with the verifier's own derivative (arc length).
  mpmath's quadrature of these integrands over the cells must agree with
  the set-up's value, as a check of the comparisons.
* **The answer** ``A = v``: the steps lead from the set-up to ``v``, each
  verified, and ``v`` agrees with the quadrature. Quadrature and interval
  arithmetic make the status ``numeric``.
* **A decimal answer** ``A \approx d`` (an integral without a closed form):
  the step that works the integrals out numerically is checked by the
  verifier's own quadrature of each one, with mpmath's error estimate
  (below ``10^{-10}``): the value must lie within half a unit of the last
  place of ``d``, by more than the error; so must the quadrature of the
  region.

A one-curve region lies between the curve and the axis ``0`` (ADR-0018 §2):
its second curve is ``0``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from typing import TYPE_CHECKING, Final

import mpmath

from incal.core.steps import Step, Verification, VStatus
from incal.ir.build import mul, num, sub
from incal.ir.nodes import (
    Add,
    And,
    Approx,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Path,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.analysis import Fact, Facts, function_domain
from incal.verify.chart import (
    Numbers,
    family_index,
    members,
    ordered_points,
    statement_values,
    value_of,
)
from incal.verify.evaluate import mp_value
from incal.verify.intervals import (
    UnsupportedError,
    box,
    derivative,
    enclose,
    precision,
)
from incal.verify.signs import number_sign

if TYPE_CHECKING:
    from collections.abc import Callable

    from incal.core.steps import Derivation
    from incal.verify.analysis import Compare

AREA: Final = Sym("A")
VOLUME: Final = Sym("V")
LENGTH: Final = Sym("L")
NAMES: Final = {"area": AREA, "volume": VOLUME, "arc_length": LENGTH}
"""The letter of each task's answer (``A = …``)."""

PI: Final = Const(ConstKind.PI)
DPS: Final = 30
TOLERANCE: Final = mpmath.mpf(10) ** -15
"""Relative agreement asked of quadrature and the set-up's value."""
MAX_BOXES: Final = 4000
"""Boxes the domain check may look at."""
MIN_WIDTH: Final = Fraction(1, 2**20)


@dataclass(frozen=True)
class Region:
    """A region (``area``, ``volume``) or a curve (``arc_length``) as the
    problem gives it: ``variable`` ``t`` (``x`` for curves ``y = f(x)``,
    ``y`` for ``x = g(y)``), one or two ``curves`` (their right sides), the
    ``bounds`` as written (``None``: from the first to the last
    intersection), the ``axis`` of a volume, and a single ``line``
    ``t = c`` that closes the region on one side (the other end is the
    nearest intersection)."""

    task: str
    variable: Sym
    curves: tuple[Expr, ...]
    bounds: tuple[Expr, Expr] | None = None
    axis: Eq | None = None
    line: Expr | None = None

    @property
    def name(self) -> Sym:
        """``A``, ``V`` or ``L``."""
        return NAMES[self.task]

    @property
    def pair(self) -> tuple[Expr, Expr]:
        """The two curves; one curve goes with the axis ``0``."""
        second = self.curves[1] if len(self.curves) > 1 else Int(0)
        return self.curves[0], second

    @property
    def method(self) -> str:
        """``area``, ``washers`` (the axis parallel to ``t``: disks or
        washers), ``shells`` or ``length``."""
        if self.task == "area":
            return "area"
        if self.task == "arc_length":
            return "length"
        assert self.axis is not None
        return "shells" if self.axis.lhs == self.variable else "washers"

    @property
    def level(self) -> Expr:
        """The axis is the line ``x = c`` or ``y = c``: ``c``."""
        assert self.axis is not None
        return self.axis.rhs

    @property
    def meeting(self) -> Eq:
        """``f = g``: where the curves meet."""
        f, g = self.pair
        return Eq(f, g)

    def equations(self) -> tuple[Eq, ...]:
        """The equations whose solutions cut ``[a, b]`` into cells (those
        that are not constant)."""
        if self.method == "length":
            return ()
        out = [self.meeting]
        if self.method == "washers":
            f, g = self.pair
            out.extend((Eq(f, self.level), Eq(g, self.level)))
        t = self.variable
        kept = [e for e in out if not (e.lhs.free_of(t) and e.rhs.free_of(t))]
        return tuple(dict.fromkeys(kept))


@dataclass(frozen=True)
class Cell:
    """An interval between two consecutive cut points, with a rational test
    point strictly inside."""

    lo: Expr
    hi: Expr
    test: Fraction


@dataclass(frozen=True)
class Reading:
    """The verifier's own reading of the region: its ends, its cells and the
    integrand on each cell (``None`` with ``reason`` when it cannot read it;
    ``failed`` when the region contradicts what the method needs)."""

    ends: tuple[Expr, Expr] | None = None
    cells: tuple[Cell, ...] = ()
    integrands: tuple[Expr, ...] = ()
    reason: str = ""
    failed: bool = False


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


# -- the ends and the cells ------------------------------------------------------------
BOTH_SIDES: Final = "the curves meet on both sides of the line"
"""The reason :func:`ends_of` gives when one line leaves two regions to
choose from."""
NOT_FINITE: Final = "the curves do not meet at finitely many listed points"


def ends_of(region: Region, facts: Facts, n: Numbers) -> tuple[Expr, Expr] | str:
    """``(a, b)`` with ``a < b``: the bounds, or the first and last
    intersections, or a line and the intersection nearest to it (a reason
    when they cannot be had)."""
    if region.bounds is not None:
        lo, hi = region.bounds
        s = n.sign(lo, hi)
        if s is None or s == 0:
            return "the bounds cannot be put in order"
        return (lo, hi) if s < 0 else (hi, lo)
    fact = facts.get(region.meeting)
    if fact is None or not _ok(fact.verification):
        return "the intersections of the curves are not known"
    values = statement_values(fact.statement, region.variable)
    if values is None or any(family_index(v) is not None for v in values):
        return NOT_FINITE
    ordered = ordered_points(list(values), n)
    if ordered is None:
        return "the intersections cannot be put in order"
    if region.line is not None:
        return _line_ends(region.line, ordered, n)
    if len(ordered) < 2:
        return "the curves do not meet at two points"
    return ordered[0], ordered[-1]


def _line_ends(c: Expr, ordered: list[Expr], n: Numbers) -> tuple[Expr, Expr] | str:
    """The line ``t = c`` and the nearest intersection, when all of them lie
    on one side of it (one at ``c`` itself does not count)."""
    below: list[Expr] = []
    above: list[Expr] = []
    for v in ordered:
        s = n.sign(v, c)
        if s is None:
            return "an intersection that cannot be compared with the line"
        if s < 0:
            below.append(v)
        elif s > 0:
            above.append(v)
    if below and above:
        return BOTH_SIDES
    if below:
        return below[-1], c
    if above:
        return c, above[0]
    return "the curves do not meet away from the line"


def cut_points(region: Region, facts: Facts, n: Numbers, a: Expr, b: Expr) -> list[Expr] | str:
    """The solutions strictly inside ``(a, b)`` of the equations of
    :meth:`Region.equations`, in order, each once."""
    t = region.variable
    found: list[Expr] = []
    for eq in region.equations():
        fact = facts.get(eq)
        if fact is None or not _ok(fact.verification):
            if sign_on(sub(eq.lhs, eq.rhs), t, a, b) is not None:
                continue  # one sign on [a, b]: no solution there
            return f"the solutions of {eq} are not known"
        values = statement_values(fact.statement, t)
        if values is None:
            return f"the solutions of {eq} are not a list of points"
        for v in values:
            inside = members(n, v, a, b)
            if inside is None:
                return "solutions that cannot be listed inside the interval"
            found.extend(inside)
    ordered = ordered_points(found, n)
    if ordered is None:
        return "cut points that cannot be put in order"
    return ordered


def cells_of(n: Numbers, points: list[Expr]) -> tuple[Cell, ...] | None:
    """The cells between consecutive ``points`` (the ends and the cuts)."""
    out: list[Cell] = []
    for lo, hi in pairwise(points):
        t = n.between(lo, hi)
        if t is None:
            return None
        out.append(Cell(lo, hi, t))
    return tuple(out)


def sign_at(e: Expr, t: Sym, at: Fraction, n: Numbers) -> int | None:
    """The sign of ``e`` at ``t = at`` (exact, else at 50 digits)."""
    found = number_sign(substitute(e, {t: num(at)}))
    if found is None:
        v = value_of(substitute(e, {t: num(at)}))
        if v is not None and v == 0:
            return 0
        return None
    n.numeric = n.numeric or found[1]
    return found[0]


# -- the curves are defined on [a, b] --------------------------------------------------
def _conditions(exprs: tuple[Expr, ...], t: Sym) -> list[tuple[str, Expr]] | None:
    """The domain conditions of ``exprs`` as ``(kind, d)``: ``d ≠ 0``,
    ``d > 0`` or ``d ≥ 0``."""
    out: list[tuple[str, Expr]] = []
    for e in exprs:
        found = function_domain(e, t)
        if found is None:
            return None
        for c in found:
            items = c.items if isinstance(c, And) else (c,)
            for item in items:
                read = _condition(item)
                if read is None:
                    return None
                out.append(read)
    return out


def _condition(c: Expr) -> tuple[str, Expr] | None:
    if isinstance(c, Ne):
        return "ne", sub(c.lhs, c.rhs)
    if isinstance(c, Gt):
        return "gt", sub(c.lhs, c.rhs)
    if isinstance(c, Ge):
        return "ge", sub(c.lhs, c.rhs)
    if isinstance(c, Lt):
        return "gt", sub(c.rhs, c.lhs)
    if isinstance(c, Le):
        return "ge", sub(c.rhs, c.lhs)
    return None


def _outer(e: Expr, side: int) -> Fraction | None:
    """A rational at or beyond the number ``e`` (below for ``side`` -1):
    ``e`` itself when it is rational."""
    q = rational_value(e)
    if q is not None:
        return q
    v = value_of(e)
    if v is None:
        return None
    with mpmath.workdps(40):
        shifted = v + side * mpmath.mpf(10) ** -25
        return Fraction(mpmath.nstr(shifted, 35))


def defined_on(exprs: tuple[Expr, ...], t: Sym, a: Expr, b: Expr) -> bool | None:
    """Every one of ``exprs`` is defined on all of ``[a, b]`` (``None``:
    undecided). Interval arithmetic on the domain conditions, halving the
    interval where a bound does not decide."""
    conditions = _conditions(exprs, t)
    if conditions is None:
        return None
    return _holds(conditions, t, a, b)


def defined_inside(exprs: tuple[Expr, ...], t: Sym, a: Expr, b: Expr) -> bool | None:
    """Every one of ``exprs`` is defined on the open interval ``(a, b)``
    (``None``: not shown): its conditions ``d \\ge 0`` on all of ``[a, b]``,
    and each ``d \\ne 0`` or ``d > 0`` on ``[a, b]`` or else on all of it
    but the ends, where ``d`` may be 0 (:func:`_away_from_ends`). The slope
    of an arc length may be infinite at an end (``\\sqrt{x}`` at 0)."""
    conditions = _conditions(exprs, t)
    if conditions is None:
        return None
    closed = [c for c in conditions if c[0] == "ge"]
    if _holds(closed, t, a, b) is not True:
        return None
    for kind, d in conditions:
        if kind == "ge" or _holds([(kind, d)], t, a, b) is True:
            continue
        cores = _cores(kind, d, t)
        if cores is None or not all(_away_from_ends(k, c, t, a, b) for k, c in cores):
            return None
    return True


def _cores(kind: str, d: Expr, t: Sym) -> list[tuple[str, Expr]] | None:
    """Simpler conditions that together imply ``d \ne 0`` (``d > 0``) where
    ``d`` is defined: a product is not 0 when no factor is, ``\\sqrt[n]{u}``
    and ``u^k`` (``k > 0``) when ``u`` is not; ``\\sqrt[n]{u} > 0`` and
    ``u^k > 0`` when ``u > 0``; a positive constant factor is dropped
    (``None``: a constant factor of unknown sign, or one that is 0)."""
    if isinstance(d, Add):
        kept = [u for u in d.terms if rational_value(u) != 0]
        if len(kept) == 1:
            return _cores(kind, kept[0], t)  # ``u - 0``
    if d.free_of(t):
        found = number_sign(d)
        if found is None or found[0] == 0 or (kind == "gt" and found[0] < 0):
            return None
        return []
    if isinstance(d, Neg) and kind == "ne":
        return _cores(kind, d.arg, t)
    if isinstance(d, Frac) and kind == "ne":
        return _cores(kind, d.num, t)  # the denominator has its own condition
    if isinstance(d, Root):
        return _cores(kind, d.radicand, t)
    if isinstance(d, Pow):
        k = rational_value(d.exp)
        if k is not None and k > 0:
            return _cores(kind, d.base, t)
        return [(kind, d)]
    if isinstance(d, Mul):
        varying = [f for f in d.factors if not f.free_of(t)]
        constants = [f for f in d.factors if f.free_of(t)]
        out: list[tuple[str, Expr]] = []
        for c in constants:
            if _cores(kind, c, t) is None:
                return None
        if kind == "gt" and len(varying) > 1:
            return [(kind, d)]
        for f in varying:
            core = _cores(kind, f, t)
            if core is None:
                return None
            out.extend(core)
        return out
    return [(kind, d)]


END_SPLITS: Final = (3, 6, 10)
"""The end pieces tried by :func:`_away_from_ends`: ``1/2^k`` of the
interval."""


def _away_from_ends(kind: str, d: Expr, t: Sym, a: Expr, b: Expr) -> bool:
    """``d \\ne 0`` (``d > 0`` for ``kind`` ``gt``) on the open interval
    ``(a, b)`` with rational ends: by interval arithmetic on the middle
    part, and on a short piece at each end either the same, or ``d = 0``
    exactly at the end with ``d'`` of one sign on the whole piece (``d'``
    rising from the left end, falling to the right end, for ``gt``), so
    ``d`` is not 0 on it but at the end (the mean value theorem)."""
    lo, hi = rational_value(a), rational_value(b)
    if lo is None or hi is None or lo >= hi:
        return False
    try:
        slope = derivative(d, t)
    except UnsupportedError:
        return False
    for k in END_SPLITS:
        h = (hi - lo) / 2**k
        if _holds([(kind, d)], t, num(lo + h), num(hi - h)) is not True:
            continue
        if _end_piece(kind, d, slope, t, lo, lo + h, 1) and _end_piece(
            kind, d, slope, t, hi - h, hi, -1
        ):
            return True
    return False


def _end_piece(  # noqa: PLR0917 - the condition, its derivative and the piece
    kind: str, d: Expr, slope: Expr, t: Sym, p: Fraction, q: Fraction, side: int
) -> bool:
    """The condition on ``[p, q]`` but at its end (``p`` for ``side`` 1,
    ``q`` for -1)."""
    if _holds([(kind, d)], t, num(p), num(q)) is True:
        return True
    end = p if side > 0 else q
    found = number_sign(substitute(d, {t: num(end)}))
    if found is None or found[0] != 0:
        return False
    with precision():
        try:
            values, slopes = enclose(d, t, box(p, q)), enclose(slope, t, box(p, q))
        except UnsupportedError:
            return False
        if values is None or slopes is None or not (_finite(values) and _finite(slopes)):
            return False
        if kind == "gt":
            return bool(slopes.a > 0) if side > 0 else bool(slopes.b < 0)
        return bool(slopes.a > 0) or bool(slopes.b < 0)


def _finite(v: object) -> bool:
    lo, hi = mpmath.mpf(v.a), mpmath.mpf(v.b)  # type: ignore[attr-defined]
    return bool(mpmath.isfinite(lo) and mpmath.isfinite(hi))


def sign_on(e: Expr, t: Sym, a: Expr, b: Expr) -> int | None:
    """``1`` when ``e > 0`` on all of ``[a, b]``, ``-1`` when ``e < 0``
    there (``None``: undecided), by interval arithmetic."""
    for sign, d in ((1, e), (-1, Neg(e))):
        if _holds([("gt", d)], t, a, b) is True:
            return sign
    return None


def _holds(conditions: list[tuple[str, Expr]], t: Sym, a: Expr, b: Expr) -> bool | None:
    """Every condition holds on all of ``[a, b]`` (``False``: one fails on
    part of it; ``None``: undecided), halving the interval where a bound
    does not decide."""
    if not conditions:
        return True
    lo, hi = _outer(a, -1), _outer(b, 1)
    if lo is None or hi is None:
        return None
    stack = [(lo, hi)]
    boxes = 0
    with precision():
        while stack:
            p, q = stack.pop()
            boxes += 1
            if boxes > MAX_BOXES:
                return None
            state = _state(conditions, t, p, q)
            if state is False:
                return False
            if state is None:
                if q - p <= MIN_WIDTH:
                    return None
                m = p + (q - p) / 2
                stack.extend(((m, q), (p, m)))
    return True


def _state(conditions: list[tuple[str, Expr]], t: Sym, p: Fraction, q: Fraction) -> bool | None:
    """``True``: every condition holds on ``[p, q]``; ``False``: one fails
    on all of it; ``None``: undecided."""
    state: bool | None = True
    for kind, d in conditions:
        try:
            v = enclose(d, t, box(p, q))
        except UnsupportedError:
            return None
        if v is None:
            state = None
            continue
        if kind == "ne":
            if v.a == 0 and v.b == 0:
                return False
            if 0 in v:
                state = None
        elif kind == "gt":
            if bool(v.a > 0):
                continue
            if bool(v.b <= 0):
                return False
            state = None
        else:  # ge
            if bool(v.a >= 0):
                continue
            if bool(v.b < 0):
                return False
            state = None
    return state


# -- the integrand on each cell --------------------------------------------------------
def read_region(region: Region, facts: Facts, compare: Compare) -> Reading:
    """The ends, the cells and the integrand the region gives on each cell
    (:class:`Reading`)."""
    n = Numbers(compare)
    t = region.variable
    found = ends_of(region, facts, n)
    if isinstance(found, str):
        return Reading(reason=found)
    a, b = found
    f, g = region.pair
    needed = (f,) if region.method == "length" else (f, g)
    if region.method == "length":
        try:
            slope = derivative(f, t)
        except UnsupportedError:
            return Reading(found, reason="a curve the verifier cannot differentiate")
        # the curve on [a, b]; its slope may be infinite at an end
        if defined_inside((slope,), t, a, b) is not True:
            return Reading(found, reason="the slope is not shown to be defined inside the interval")
    defined = defined_on(needed, t, a, b)
    if defined is not True:
        return Reading(found, reason="the curves are not shown to be defined on the interval")
    cuts = cut_points(region, facts, n, a, b)
    if isinstance(cuts, str):
        return Reading(found, reason=cuts)
    cells = cells_of(n, [a, *cuts, b])
    if cells is None:
        return Reading(found, reason="a test point between two cut points")
    integrands: list[Expr] = []
    for cell in cells:
        e = _integrand(region, cell, n, a, b)
        if isinstance(e, str):
            failed = e.startswith("the axis")
            return Reading(found, cells, reason=e, failed=failed)
        integrands.append(e)
    return Reading(found, cells, tuple(integrands))


def _integrand(region: Region, cell: Cell, n: Numbers, a: Expr, b: Expr) -> Expr | str:
    """The integrand on ``cell`` (a reason when it is not decided)."""
    t = region.variable
    f, g = region.pair
    method = region.method
    if method == "length":
        return Root(Add((Int(1), Pow(derivative(f, t), Int(2)))), Int(2))
    s = sign_at(sub(f, g), t, cell.test, n)
    if s is None or s == 0:
        return "the sign of the difference of the curves on a cell"
    height = sub(f, g) if s > 0 else sub(g, f)
    if method == "area":
        return height
    c = region.level
    if method == "shells":
        left, right = n.sign(c, a), n.sign(c, b)
        if left is None or right is None:
            return "the side of the axis"
        if left > 0 and right < 0:
            return "the axis crosses the region"
        radius = sub(t, c) if left <= 0 else sub(c, t)
        return mul(Int(2), PI, radius, height)
    # washers: both curves on one side of the axis on the cell
    sf, sg = sign_at(sub(f, c), t, cell.test, n), sign_at(sub(g, c), t, cell.test, n)
    if sf is None or sg is None:
        return "the side of the axis"
    if sf * sg < 0:
        return "the axis crosses the region"
    # above the axis the upper curve is the farther one, below it the lower
    side = sf or sg
    f_outer = (s > 0) == (side > 0)
    outer, inner = (sub(f, c), sub(g, c)) if f_outer else (sub(g, c), sub(f, c))
    return mul(PI, sub(Pow(outer, Int(2)), Pow(inner, Int(2))))


# -- the set-up ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Piece:
    """``k \\int_p^q h\\,dt``: a term of the set-up."""

    factor: Expr
    integral: Integral

    @property
    def lo(self) -> Expr:
        assert self.integral.lower is not None
        return self.integral.lower

    @property
    def hi(self) -> Expr:
        assert self.integral.upper is not None
        return self.integral.upper

    @property
    def integrand(self) -> Expr:
        """``k h``."""
        return self.integral.expr if self.factor == Int(1) else mul(self.factor, self.integral.expr)


def pieces_of(e: Expr, t: Sym) -> list[Piece] | None:
    """The terms ``k \\int_p^q h\\,dt`` of ``e`` (``k`` free of ``t``), or
    ``None`` for another form."""
    items = e.terms if isinstance(e, Add) else (e,)
    out: list[Piece] = []
    for item in items:
        if isinstance(item, Integral):
            k: Expr = Int(1)
            integral = item
        elif isinstance(item, Mul):
            found = [x for x in item.factors if isinstance(x, Integral)]
            others = [x for x in item.factors if not isinstance(x, Integral)]
            if len(found) != 1 or not all(x.free_of(t) for x in others):
                return None
            integral = found[0]
            k = others[0] if len(others) == 1 else Mul(tuple(others))
        else:
            return None
        if integral.var != t or integral.lower is None or integral.upper is None:
            return None
        out.append(Piece(k, integral))
    return out


def setup_check(step: Step, region: Region, compare: Compare, facts: Facts) -> Verification:
    """The set-up ``A = \\sum k \\int_p^q h\\,dt`` (:mod:`this module`)."""
    if step.before != region.name:
        return _unknown("the set-up does not start from the quantity asked for")
    reading = read_region(region, facts, compare)
    if reading.ends is None or not reading.integrands:
        return _failed(reading.reason) if reading.failed else _unknown(reading.reason)
    t = region.variable
    pieces = pieces_of(step.after, t)
    if not pieces:
        return _unknown("the set-up is not a sum of definite integrals")
    n = Numbers(compare)
    cells = list(zip(reading.cells, reading.integrands, strict=True))
    statuses: list[VStatus] = [VStatus.NUMERIC]
    i = 0
    for piece in pieces:
        if i >= len(cells) or n.sign(piece.lo, cells[i][0].lo) != 0:
            return _failed("the pieces do not follow each other from the first end")
        covered = False
        while i < len(cells):
            cell, expected = cells[i]
            where = (Ge(t, cell.lo), Le(t, cell.hi))
            same = compare(piece.integrand, expected, where)
            if not _ok(same):
                if same.status is VStatus.FAILED:
                    return _failed(f"the integrand on {_text(cell)} is not the region's")
                return _unknown(f"the integrand on {_text(cell)}: {same.method}")
            statuses.append(same.status)
            i += 1
            covered = True
            end = n.sign(piece.hi, cell.hi)
            if end is None:
                return _unknown("an end of a piece")
            if end == 0:
                break
            if end < 0:
                return _failed("a piece ends inside a cell")
        if not covered or n.sign(piece.hi, cells[i - 1][0].hi) != 0:
            return _failed("a piece does not end at a cut point")
    if i != len(cells):
        return _failed("the pieces do not reach the last end")
    agree = _agrees(step.after, reading, t)
    if agree is not None:
        return agree
    return Verification(
        min(statuses, key=_ORDER.index),
        f"{len(pieces)} piece(s) over {len(cells)} cell(s) of the region; quadrature agrees",
    )


_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_HOLE: Final = Sym("integral#")


def integrand_check(step: Step, compare: Compare) -> Verification:
    """A rewriting inside the integrals of a set-up: the same integrals
    (variable and bounds) in the same places, each new integrand equal to
    the old one on the interval of integration."""
    before = _integrals(step.before)
    after = _integrals(step.after)
    if [p for p, _ in before] != [p for p, _ in after] or not before:
        return _failed("the integrals are not the same")
    if _holed(step.before, before) != _holed(step.after, after):
        return _failed("the expression around the integrals changed")
    statuses: list[VStatus] = [VStatus.PASSED]
    for (_, old), (_, new) in zip(before, after, strict=True):
        if (old.var, old.lower, old.upper) != (new.var, new.lower, new.upper):
            return _failed("the variable or the bounds of an integral changed")
        if old.expr == new.expr:
            continue
        assert old.lower is not None
        assert old.upper is not None
        t = old.var
        where = (Ge(t, old.lower), Le(t, old.upper))
        same = compare(old.expr, new.expr, where)
        if not _ok(same):
            if same.status is VStatus.FAILED:
                return _failed("an integrand changed its values on the interval")
            return _unknown(f"an integrand on the interval: {same.method}")
        statuses.append(same.status)
    return Verification(min(statuses, key=_ORDER.index), "the integrands agree on the interval")


def _integrals(e: Expr) -> list[tuple[Path, Integral]]:
    """The definite integrals of ``e`` that are not inside another one."""
    out: list[tuple[Path, Integral]] = []
    for p, node in e.walk():
        inside = any(p[: len(q)] == q for q, _ in out)
        if isinstance(node, Integral) and node.lower is not None and not inside:
            out.append((p, node))
    return out


def _holed(e: Expr, integrals: list[tuple[Path, Integral]]) -> Expr:
    for p, _ in reversed(integrals):
        e = e.replace_at(p, _HOLE)
    return e


def slope_check(step: Step, region: Region, compare: Compare, facts: Facts) -> Verification:
    """``dy/dx`` of the curve: equal, on the interval, to the verifier's
    own derivative."""
    f = region.curves[0]
    t = region.variable
    if step.before != Derivative(f, t):
        return _unknown("the slope is not of the curve")
    own = own_slope(region)
    if own is None:
        return _unknown("a curve the verifier cannot differentiate")
    found = ends_of(region, facts, Numbers(compare))
    if isinstance(found, str):
        return _unknown(found)
    a, b = found
    same = compare(step.after, own, (Ge(t, a), Le(t, b)))
    if not _ok(same):
        return same if same.status is VStatus.FAILED else _unknown(same.method)
    return Verification(same.status, "the verifier's own derivative")


def _text(cell: Cell) -> str:
    from incal.present.text import to_text  # noqa: PLC0415 - only for messages

    return f"[{to_text(cell.lo)}, {to_text(cell.hi)}]"


def quadrature(reading: Reading, t: Sym) -> mpmath.mpf | None:
    """mpmath's quadrature of the region's integrands over its cells."""
    total = mpmath.mpf(0)
    with mpmath.workdps(DPS):
        for cell, e in zip(reading.cells, reading.integrands, strict=True):
            lo, hi = value_of(cell.lo), value_of(cell.hi)
            if lo is None or hi is None:
                return None

            def h(s: mpmath.mpf, e: Expr = e) -> mpmath.mpf:
                v = mp_value(e, {t: s})
                if v is None:
                    raise ValueError("undefined")
                return mpmath.re(v)

            try:
                total += mpmath.quad(h, [lo, (lo + hi) / 2, hi])
            except (ValueError, ZeroDivisionError):
                return None
    return total


QUAD_ERROR: Final = mpmath.mpf(10) ** -10
"""The error estimate asked of the quadrature of an integral that is given
as a decimal (relative to its size, when that is above 1): far below the
last of its 4 or more decimal places."""


def decimal_of(e: Expr) -> tuple[Fraction, int] | None:
    """``(q, places)`` for a decimal ``3.8202`` (``-0.5000``), else ``None``."""
    sign = 1
    if isinstance(e, Neg):
        sign, e = -1, e.arg
    if not isinstance(e, Dec):
        return None
    places = len(e.text.partition(".")[2])
    return sign * Fraction(e.text), places


def integral_value(e: Expr) -> tuple[mpmath.mpf, mpmath.mpf] | None:
    """The value of ``e`` with each of its definite integrals worked out by
    quadrature, and a bound of its error (twice the change of the value when
    each integral moves by its error estimate); ``None`` when an integral
    cannot be worked out to :data:`QUAD_ERROR`."""
    found = _integrals(e)
    env: dict[Sym, object] = {}
    errors: dict[Sym, mpmath.mpf] = {}
    current = e
    with mpmath.workdps(DPS):
        for i, (path, integral) in enumerate(reversed(found)):
            q = _quad(integral)
            if q is None:
                return None
            hole = Sym(f"integral#{i}")
            env[hole], errors[hole] = q
            current = current.replace_at(path, hole)
        v = _real_value(current, env)
        if v is None:
            return None
        error = mpmath.mpf(0)
        for hole, err in errors.items():
            moved = _real_value(current, {**env, hole: env[hole] + err})
            if moved is None:
                return None
            error += 2 * abs(moved - v)
        return v, error


def _real_value(e: Expr, env: dict[Sym, object]) -> mpmath.mpf | None:
    v = mp_value(e, env)
    if v is None or not mpmath.isfinite(v):
        return None
    if abs(mpmath.im(v)) > TOLERANCE * max(1, abs(v)):
        return None
    return mpmath.re(v)


def _quad(integral: Integral) -> tuple[mpmath.mpf, mpmath.mpf] | None:
    assert integral.lower is not None
    assert integral.upper is not None
    lo, hi = value_of(integral.lower), value_of(integral.upper)
    if lo is None or hi is None:
        return None
    t = integral.var

    def h(s: mpmath.mpf) -> mpmath.mpf:
        v = mp_value(integral.expr, {t: s})
        if v is None:
            raise ValueError("undefined")
        return mpmath.re(v)

    try:
        v, err = mpmath.quad(h, [lo, (lo + hi) / 2, hi], error=True)
    except (ValueError, ZeroDivisionError):
        return None
    if not mpmath.isfinite(v) or err > QUAD_ERROR * max(1, abs(v)):
        return None
    return v, err


def rounds_to(v: mpmath.mpf, error: mpmath.mpf, q: Fraction, places: int) -> bool:
    """Every number within ``error`` of ``v`` lies within half a unit of
    the last decimal place of ``q``."""
    with mpmath.workdps(DPS):
        half = mpmath.mpf(1) / (2 * 10**places)
        return bool(abs(v - mpmath.mpf(q.numerator) / q.denominator) + error < half)


def numeric_check(step: Step) -> Verification:
    """``… \\approx d``: the left side, its integrals by quadrature, rounds to
    the decimal ``d``."""
    decimal = decimal_of(step.after)
    if decimal is None:
        return _unknown("the value is not a decimal")
    if not _integrals(step.before):
        return _unknown("no integral to work out")
    found = integral_value(step.before)
    if found is None:
        return _unknown("the quadrature could not be done to the accuracy asked")
    own, error = found
    if not rounds_to(own, error, *decimal):
        return _failed(f"quadrature gives {mpmath.nstr(own, 12)}")
    return Verification(VStatus.NUMERIC, "quadrature rounds to this decimal")


def _region_quadrature(reading: Reading, t: Sym) -> tuple[mpmath.mpf, mpmath.mpf] | None:
    """mpmath's quadrature of the region's integrands over its cells, with
    the sum of the error estimates (each below :data:`QUAD_ERROR`)."""
    total, error = mpmath.mpf(0), mpmath.mpf(0)
    with mpmath.workdps(DPS):
        for cell, e in zip(reading.cells, reading.integrands, strict=True):
            q = _quad(Integral(e, t, cell.lo, cell.hi))
            if q is None:
                return None
            total += q[0]
            error += q[1]
    return total, error


def _agrees(e: Expr, reading: Reading, t: Sym) -> Verification | None:
    """``None`` when the value of ``e`` agrees with the quadrature; else why
    not (``failed`` when they differ). They agree to :data:`TOLERANCE`, or
    to twice the quadratures' error estimates when these are larger (an
    integrand that is infinite at an end, each estimate below
    :data:`QUAD_ERROR`)."""
    region = _region_quadrature(reading, t)
    own, error = region if region is not None else (quadrature(reading, t), mpmath.mpf(0))
    with mpmath.workdps(DPS):
        found = integral_value(e) if _integrals(e) else None
        if found is not None:
            claimed, claimed_error = found
            error += claimed_error
        else:
            claimed = mp_value(e, {})
        if own is None or claimed is None or not mpmath.isfinite(claimed):
            return _unknown("quadrature could not be done")
        if abs(mpmath.im(claimed)) > TOLERANCE * max(1, abs(claimed)):
            return _failed("the value is not real")
        allowed = max(TOLERANCE * max(1, abs(own)), 2 * error)
        if abs(mpmath.re(claimed) - own) > allowed:
            shown = mpmath.nstr(mpmath.re(claimed), 12)
            return _failed(f"quadrature gives {mpmath.nstr(own, 12)}, not {shown}")
    return None


# -- the facts --------------------------------------------------------------------------------
def meeting_check(step: Step, facts: Facts) -> Verification:
    """A step from an equation to its solutions: the fact filed under the
    equation (the equation pipeline's verified solutions)."""
    fact: Fact | None = facts.get(step.before)
    if fact is None:
        return _unknown("no solutions filed for this equation")
    if fact.statement != step.after:
        return _failed("not the solutions found for the equation")
    return fact.verification


def no_meeting_check(step: Step, region: Region, compare: Compare, facts: Facts) -> Verification:
    """An equation of the region without a solution on ``[a, b]``: the
    claimed ``d > 0`` (``d < 0``), with ``d`` the difference of its sides on
    the interval, by the verifier's own interval arithmetic."""
    eq, after = step.before, step.after
    if not (isinstance(eq, Eq) and eq in region.equations()):
        return _unknown("not an equation of the region")
    if not (isinstance(after, (Gt, Lt)) and rational_value(after.rhs) == 0):
        return _unknown("not a sign of the difference")
    n = Numbers(compare)
    found = ends_of(region, facts, n)
    if isinstance(found, str):
        return _unknown(found)
    a, b = found
    t = region.variable
    own = sub(eq.lhs, eq.rhs)
    same = compare(after.lhs, own, (Ge(t, a), Le(t, b)))
    if not _ok(same):
        if same.status is VStatus.FAILED:
            return _failed("not the difference of the sides of the equation")
        return _unknown(same.method)
    s = sign_on(own, t, a, b)
    if s is None:
        return _unknown("interval arithmetic does not show one sign on the interval")
    if s != (1 if isinstance(after, Gt) else -1):
        return _failed("the difference has the other sign on the interval")
    return Verification(VStatus.NUMERIC, "interval arithmetic on the interval")


def ends_check(step: Step, region: Region, compare: Compare, facts: Facts) -> Verification:
    """The ends of a region closed by one line: from the intersections (the
    fact filed under ``f = g``) to ``a \\le t \\le b``, the verifier's own
    ends."""
    n = Numbers(compare)
    found = ends_of(region, facts, n)
    if isinstance(found, str):
        return _unknown(found)
    fact = facts.get(region.meeting)
    if fact is None or step.before != fact.statement:
        return _unknown("the step does not start from the intersections")
    t = region.variable
    after = step.after
    if not (
        isinstance(after, And)
        and len(after.items) == 2
        and isinstance(after.items[0], Le)
        and isinstance(after.items[1], Le)
        and after.items[0].rhs == t
        and after.items[1].lhs == t
    ):
        return _unknown("the ends are not written a \\le t \\le b")
    lo, hi = after.items[0].lhs, after.items[1].rhs
    if n.sign(lo, found[0]) != 0 or n.sign(hi, found[1]) != 0:
        return _failed("not the ends of the region")
    return Verification(
        VStatus.NUMERIC if n.numeric else VStatus.PASSED,
        "the line and the nearest intersection",
    )


def inside_check(step: Step, region: Region, compare: Compare, facts: Facts) -> Verification:
    """The solutions of an equation that lie strictly between the ends of
    the region: every listed value is one of them, and every one of them is
    listed."""
    n = Numbers(compare)
    found = ends_of(region, facts, n)
    if isinstance(found, str):
        return _unknown(found)
    a, b = found
    t = region.variable
    before, after = statement_values(step.before, t), statement_values(step.after, t)
    if before is None or after is None:
        return _unknown("not a list of solutions")
    inside: list[Expr] = []
    for v in before:
        listed = members(n, v, a, b)
        if listed is None:
            return _unknown("solutions that cannot be listed inside the interval")
        inside.extend(listed)
    own = ordered_points(inside, n)
    claimed = ordered_points(list(after), n)
    if own is None or claimed is None:
        return _unknown("solutions that cannot be put in order")
    if len(own) != len(claimed) or any(
        n.sign(p, q) != 0 for p, q in zip(own, claimed, strict=True)
    ):
        return _failed("not the solutions inside the interval")
    return Verification(
        VStatus.NUMERIC if n.numeric else VStatus.PASSED, "the solutions inside the interval"
    )


# -- the answer ---------------------------------------------------------------------------------
def answer_check(
    answer: Expr, steps: tuple[Step, ...], region: Region, compare: Compare, facts: Facts
) -> Verification:
    """``A = v``: verified steps lead from the set-up to ``v``, and ``v``
    agrees with the quadrature of the region (``A \\approx d``: the
    quadrature rounds to ``d``)."""
    if not (isinstance(answer, (Eq, Approx)) and answer.lhs == region.name):
        return _unknown(f"the answer is not written {region.name.name} = …")
    value = answer.rhs
    decimal = decimal_of(value) if isinstance(answer, Approx) else None
    if isinstance(answer, Approx) and decimal is None:
        return _unknown("an approximate answer that is not a decimal")
    first = next((i for i, s in enumerate(steps) if s.rule_id in SETUP_RULES), None)
    chain = steps[first:] if first is not None else ()
    if not chain or chain[-1].after != value:
        return _unknown("no chain of steps from the set-up to the value")
    if any(p.after != q.before for p, q in pairwise(chain)):
        return _unknown("the steps from the set-up do not form a chain")
    statuses = [s.verification.status if s.verification else VStatus.UNKNOWN for s in chain]
    if not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return _unknown("a step from the set-up is not verified")
    reading = read_region(region, facts, compare)
    if not reading.integrands:
        return _failed(reading.reason) if reading.failed else _unknown(reading.reason)
    if decimal is not None:
        found = _region_quadrature(reading, region.variable)
        if found is None:
            return _unknown("quadrature could not be done to the accuracy asked")
        own, error = found
        if not rounds_to(own, error, *decimal):
            return _failed(f"quadrature gives {mpmath.nstr(own, 12)}")
        return Verification(
            VStatus.NUMERIC, f"{len(chain)} verified steps from the set-up; quadrature rounds to it"
        )
    agree = _agrees(value, reading, region.variable)
    if agree is not None:
        return agree
    return Verification(
        VStatus.NUMERIC, f"{len(chain)} verified steps from the set-up; quadrature agrees"
    )


SETUP_RULES: Final = frozenset({"app.area", "app.washers", "app.shells", "app.length"})
REWRITE_RULES: Final = frozenset(
    {"app.radicand", "app.square", "app.root-square", "app.root-fraction"}
)
"""Rewritings of the integrands of a set-up (arc length)."""


def application_facts(
    region: Region, compare: Compare, facts: Facts
) -> dict[str, Callable[[Step], Verification]]:
    """The certificates of the ``app.*`` rules, by rule id."""

    def setup(step: Step) -> Verification:
        return setup_check(step, region, compare, facts)

    return {
        "app.intersections": lambda step: meeting_check(step, facts),
        "app.axis-meeting": lambda step: meeting_check(step, facts),
        "app.inside": lambda step: inside_check(step, region, compare, facts),
        "app.ends": lambda step: ends_check(step, region, compare, facts),
        "app.no-meeting": lambda step: no_meeting_check(step, region, compare, facts),
        "app.slope": lambda step: slope_check(step, region, compare, facts),
        "app.numeric": numeric_check,
        **dict.fromkeys(SETUP_RULES, setup),
        **dict.fromkeys(REWRITE_RULES, lambda step: integrand_check(step, compare)),
    }


def verify_application(
    derivation: Derivation,
    region: Region,
    compare: Compare,
    facts: Facts,
) -> Derivation:
    """Verify every step: the ``app.*`` facts and set-ups by their
    certificates; other steps (the values at test points, the integrals'
    evaluation) as values; a step verified before keeps its verification."""
    from dataclasses import replace  # noqa: PLC0415

    certificates = application_facts(region, compare, facts)

    def check(step: Step) -> Step:
        if step.verification is not None:
            return step
        children = tuple(check(c) for c in step.children)
        own = certificates.get(step.rule_id)
        if own is not None:
            v = own(step)
        else:
            by_steps = _by_children(step, children) if children else None
            v = by_steps or compare(step.before, step.after, step.conditions_added)
        return replace(step, children=children, verification=v)

    return replace(derivation, steps=tuple(check(s) for s in derivation.steps))


def _by_children(step: Step, children: tuple[Step, ...]) -> Verification | None:
    """The children lead from the step's left side to its right side, each
    verified."""
    if children[0].before != step.before or children[-1].after != step.after:
        return None
    if any(p.after != q.before for p, q in pairwise(children)):
        return None
    statuses = [c.verification.status if c.verification else VStatus.UNKNOWN for c in children]
    if not all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses):
        return None
    return Verification(min(statuses, key=_ORDER.index), "its verified steps")


def own_slope(region: Region) -> Expr | None:
    """``f'(t)`` by the verifier's own rules (arc length)."""
    try:
        return derivative(region.curves[0], region.variable)
    except UnsupportedError:
        return None


__all__ = [
    "AREA",
    "BOTH_SIDES",
    "LENGTH",
    "NAMES",
    "NOT_FINITE",
    "REWRITE_RULES",
    "SETUP_RULES",
    "VOLUME",
    "Cell",
    "Piece",
    "Reading",
    "Region",
    "answer_check",
    "cells_of",
    "cut_points",
    "decimal_of",
    "defined_inside",
    "defined_on",
    "ends_check",
    "ends_of",
    "inside_check",
    "integral_value",
    "integrand_check",
    "meeting_check",
    "no_meeting_check",
    "numeric_check",
    "own_slope",
    "pieces_of",
    "quadrature",
    "read_region",
    "rounds_to",
    "setup_check",
    "sign_at",
    "sign_on",
    "slope_check",
    "verify_application",
]
