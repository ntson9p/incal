r"""The sign chart of ``f'`` (ADR-0018 §4, P4.9c): critical points,
monotonicity and local extrema, certified from facts that verified steps
establish, never from the steps that state the claims; the sign chart of
``f''``: concavity and inflection points.

The verifier differentiates the body itself (``V``, with
:func:`incal.verify.intervals.derivative`, which does not use the solvers)
and is given, as facts (:class:`incal.verify.analysis.Fact`):

* the domain ``x \in S`` (filed under
  :func:`~incal.verify.analysis.domain_statement`), verified by the domain
  certificate;
* the derivative as the solver writes it, ``E'`` (filed under ``f'(x)``,
  :func:`derivative_key`); the verifier checks ``V \equiv E'`` where both
  are defined;
* the real solutions of ``E' = 0`` and of each **cut equation**
  (:func:`cut_equations`): ``u = 0`` for every condition ``u \ne 0`` that
  ``V`` or ``E'`` needs and the body does not (``u > 0`` where the body
  needs ``u \ge 0``); any other new condition must hold on the whole
  domain. Each was verified by the equation pipeline.

The **cut points** are these solutions inside the domain (interior points
of its intervals; a family of solutions is listed in a bounded interval).
Between two neighbouring cut points (or an end of the domain) lies a
**cell**: there ``V`` and ``E'`` are defined, so equal, and ``E' \ne 0``;
``V`` is continuous, so by the intermediate value theorem it keeps one
sign, which the verifier reads at a rational test point of its own (exactly
for rational functions with absolute values, else at 50 digits).

The claims then follow:

* ``f`` is strictly increasing (decreasing) on each cell where ``f' > 0``
  (``< 0``) by the mean value theorem, and on neighbouring such cells
  joined across their cut point, where ``f`` is continuous; the claimed
  open intervals must be exactly these runs, so each is maximal;
* a local maximum (minimum) is at a cut point where the sign changes from
  ``+`` to ``-`` (``-`` to ``+``), the first-derivative test; inside a
  cell, and at a cut point without a change, ``f`` is strictly monotonic
  and has none;
* the critical points are the cut points where ``f'`` is 0 or undefined.
  At a cut point ``c`` where ``E'`` is defined, ``f'(c) = E'(c)`` (by the
  mean value theorem: ``f`` is continuous at ``c`` and ``f' = E'`` on
  both sides), which is 0 exactly when ``c`` solves ``E' = 0``. Where
  ``E'`` is undefined, ``f'(c)`` exists exactly when the one-sided limits
  of ``E'`` are finite and equal, and is then their value (a numerical
  limit). Critical points are interior points of the domain (ADR-0018 §8).

The chart of ``f''`` is built the same way from the facts ``f''(x)``,
``f''(x) = 0`` and its cut equations, which include those of ``f'``. Its
claims:

* ``f`` is concave up (down) on each cell where ``f'' > 0`` (``< 0``):
  ``f'`` increases (decreases) there. Two such cells that meet at ``c``
  join when ``f'(c^-) \le f'(c^+)`` (``\ge``), which holds where ``f'(c)``
  exists, and fails at a cusp or a corner that bends the other way
  (:func:`slope_joins`); the claimed open intervals must be exactly these
  runs;
* an inflection point is a cut point where the sign of ``f''`` changes:
  ``f`` is continuous there and its concavity changes.

Assumptions (ADR-0018 §4): the elementary rules give ``f'`` wherever ``V``
is defined, and ``f`` is continuous on its domain.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from math import ceil, floor
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, num, sub
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Domain,
    Eq,
    Expr,
    FiniteSet,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Limit,
    Lt,
    Ne,
    Neg,
    Or,
    Sym,
    Tuple,
    Union,
)
from incal.ir.subst import substitute
from incal.verify.analysis import (  # it imports this module lazily, for its claims
    Definition,
    Facts,
    domain_statement,
    function_domain,
    interval_items,
    statement_check,
    sub_,
)
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.relations import same_solutions
from incal.verify.signs import number_sign

DPS: Final = 50
"""Digits of the numerical values (test points, limits)."""

MARGIN: Final = mpmath.mpf(10) ** -30
"""A value this close to 0 (relative to 1) does not decide a sign."""

MAX_MEMBERS: Final = 1000
"""A family with more members in a bounded interval is not listed."""

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]

End = Expr | None
"""An end of an interval: a number, or ``None`` for ``-∞`` (left) and
``∞`` (right)."""

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


def _items(s: Expr) -> tuple[Expr, ...]:
    return s.items if isinstance(s, And) else (s,)


# -- the facts ------------------------------------------------------------------------
def derivative_key(d: Definition, order: int = 1) -> Derivative:
    """``f'(x)`` (``f''(x)`` for ``order`` 2): the key of the derivative
    fact."""
    return Derivative(d.call, d.x, order)


def own_derivative(d: Definition, order: int = 1) -> Expr | None:
    """The verifier's own derivative of the body (``None``: a part its
    rules do not cover)."""
    e = d.body
    try:
        for _ in range(order):
            e = derivative(e, d.x)
    except UnsupportedError:
        return None
    return e


def cut_equations(
    d: Definition, written: Expr, *, order: int = 1, only_written: bool = False
) -> tuple[tuple[Eq, ...], tuple[Expr, ...]] | None:
    """The cut equations of ``f'`` (``f''`` for ``order`` 2) written as
    ``written`` (see the module), and the new conditions that the domain
    must imply; ``None`` when a domain is not modelled. For ``f''`` they
    include those of ``f'``: ``f''`` is not defined where ``f'`` is not.
    With ``only_written``, those of ``written`` alone (the ones a reader
    sees)."""
    x = d.x
    own = [own_derivative(d, k) for k in range(1, order + 1)]
    body = function_domain(d.body, x)
    if any(o is None for o in own) or body is None:
        return None
    known = {*body, *interval_items(d.interval)}
    equations: dict[Eq, None] = {}
    implied: dict[Expr, None] = {}
    sources = (written,) if only_written else (*(o for o in own if o is not None), written)
    for e in sources:
        conditions = function_domain(e, x)
        if conditions is None:
            return None
        for c in conditions:
            if c in known:
                continue
            below_zero = (isinstance(c, Gt) and Ge(c.lhs, c.rhs) in known) or (
                isinstance(c, Lt) and Le(c.lhs, c.rhs) in known
            )
            if isinstance(c, Ne) or below_zero:
                equations[Eq(sub_(c), Int(0))] = None
            else:
                implied[c] = None
    return tuple(equations), tuple(implied)


# -- numbers ---------------------------------------------------------------------------
def _infinite(e: Expr) -> int:
    if isinstance(e, Neg):
        return -_infinite(e.arg)
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    return 0


def value_of(e: Expr) -> mpmath.mpf | None:
    """The real value of the number ``e`` at :data:`DPS` digits."""
    with mpmath.workdps(DPS):
        v = mp_value(e, {})
        if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > MARGIN * max(1, abs(v)):
            return None
        return mpmath.re(v)


def _fraction(v: mpmath.mpf) -> Fraction:
    with mpmath.workdps(DPS):
        return Fraction(mpmath.nstr(v, 45))


def simplest_between(lo: Fraction | None, hi: Fraction | None) -> Fraction:
    """The simplest rational number strictly between ``lo`` and ``hi``
    (``None``: unbounded): the integer nearest 0 when there is one, else
    the fraction with the smallest denominator."""
    if lo is None and hi is None:
        return Fraction(0)
    if lo is None:
        assert hi is not None
        return Fraction(min(0, ceil(hi) - 1))
    if hi is None:
        return Fraction(max(0, floor(lo) + 1))
    first, last = floor(lo) + 1, ceil(hi) - 1  # the integers strictly inside
    if first <= last:
        return Fraction(0 if first <= 0 <= last else (first if first > 0 else last))
    whole = floor(lo)
    # lo and hi lie in [whole, whole + 1]: go on with 1 / (t - whole)
    inner_lo = 1 / (hi - whole)
    inner_hi = None if lo == whole else 1 / (lo - whole)
    return whole + 1 / simplest_between(inner_lo, inner_hi)


class Numbers:
    """Comparisons of numbers: exact for rational numbers and quadratic
    surds, else at 50 digits (``numeric`` records that); two numbers too
    close to tell apart are equal when ``compare`` says so."""

    def __init__(self, compare: Compare) -> None:
        self.compare = compare
        self.numeric = False

    def sign(self, a: Expr, b: Expr) -> int | None:
        """The sign of ``a - b`` (``±∞`` allowed)."""
        ia, ib = _infinite(a), _infinite(b)
        if ia or ib:
            return None if ia == ib else (1 if ia > ib else -1)
        found = number_sign(sub(a, b))
        if found is not None:
            self.numeric = self.numeric or found[1]
            return found[0]
        same = self.compare(a, b, ())
        if same.status is VStatus.PASSED:
            return 0
        if same.status is VStatus.NUMERIC:
            self.numeric = True
            return 0
        return None

    def below(self, a: End, b: End) -> bool | None:
        """``a < b`` for a left end ``a`` and a right end ``b``."""
        if a is None or b is None:
            return True
        s = self.sign(a, b)
        return None if s is None else s < 0

    def inside(self, c: Expr, lo: End, hi: End) -> bool | None:
        """``lo < c < hi``."""
        left, right = self.below(lo, c), self.below(c, hi)
        if left is None or right is None:
            return None
        return left and right

    def between(self, lo: End, hi: End) -> Fraction | None:
        """A rational test point strictly between the ends (checked)."""
        lv = None if lo is None else value_of(lo)
        hv = None if hi is None else value_of(hi)
        if (lo is not None and lv is None) or (hi is not None and hv is None):
            return None
        t = simplest_between(
            None if lv is None else _fraction(lv), None if hv is None else _fraction(hv)
        )
        return t if self.inside(num(t), lo, hi) else None

    def same_end(self, a: End, b: End) -> bool | None:
        """Two ends of the same side are equal."""
        if a is None or b is None:
            return a is None and b is None
        s = self.sign(a, b)
        return None if s is None else s == 0


# -- the domain as intervals ---------------------------------------------------------------
@dataclass(frozen=True)
class Piece:
    """An interval of the domain: its ends and whether they belong to it."""

    lo: End
    hi: End
    lo_in: bool = False
    hi_in: bool = False


def _end(e: Expr) -> End:
    return None if _infinite(e) else e


def _set_pieces(s: Expr) -> list[Piece] | None:
    if s == REALS:
        return [Piece(None, None)]
    if s == EMPTY_SET or isinstance(s, FiniteSet):
        return []  # isolated points have no interior
    if isinstance(s, Interval):
        return [Piece(_end(s.lo), _end(s.hi), not s.left_open, not s.right_open)]
    if isinstance(s, Union):
        out: list[Piece] = []
        for item in s.items:
            found = _set_pieces(item)
            if found is None:
                return None
            out.extend(found)
        return out
    return None


def family_index(e: Expr) -> Sym | None:
    """The integer ``k`` of a family ``a + bk`` (``None``: one value)."""
    ks = [s for s in e.free_symbols() if s.domain is Domain.INTEGER]
    return ks[0] if len(ks) == 1 else None


def statement_values(statement: Expr, x: Sym) -> list[Expr] | None:
    """The values ``a`` (families too) of ``x = a or …``; none for
    ``x \\in ∅``; ``None`` for another form."""
    items = statement.items if isinstance(statement, Or) else (statement,)
    out: list[Expr] = []
    for item in items:
        if isinstance(item, In) and item.element == x and isinstance(item.set, FiniteSet):
            out.extend(item.set.items)
        elif isinstance(item, Eq) and item.lhs == x and item.rhs.free_of(x):
            out.append(item.rhs)
        else:
            return None
    return out


def members(n: Numbers, v: Expr, lo: End, hi: End) -> list[Expr] | None:
    """The values of ``v`` (a family ``a + bk``, or one value) strictly
    between ``lo`` and ``hi``, in the order of ``k``; ``None`` when they
    cannot be listed (a family in an unbounded interval)."""
    k = family_index(v)
    if k is None:
        inside = n.inside(v, lo, hi)
        return None if inside is None else ([v] if inside else [])
    if lo is None or hi is None:
        return None
    first, second = value_of(substitute(v, {k: Int(0)})), value_of(substitute(v, {k: Int(1)}))
    lv, hv = value_of(lo), value_of(hi)
    if first is None or second is None or lv is None or hv is None:
        return None
    with mpmath.workdps(DPS):
        step = second - first
        if abs(step) <= MARGIN:
            return None
        ends = sorted(((lv - first) / step, (hv - first) / step))
        start, stop = int(mpmath.floor(ends[0])) - 1, int(mpmath.ceil(ends[1])) + 1
    if stop - start > MAX_MEMBERS:
        return None
    out: list[Expr] = []
    for j in range(start, stop + 1):
        c = substitute(v, {k: num(j)})
        inside = n.inside(c, lo, hi)
        if inside is None:
            return None
        if inside:
            out.append(c)
    return out


def family_members(
    v: Expr, interval: Interval, compare: Compare | None = None
) -> list[Expr] | None:
    """The members of the family ``v`` (``a + bk``) inside the bounded
    ``interval``, as ``a + b·j`` for the integers ``j``; ``None`` when they
    cannot be listed, or a member is an end that belongs to the interval
    (it would change the interval itself). Without ``compare``, ends are
    told apart from members by their values alone (a solver's use: the
    verifier checks with ``compare``)."""
    n = Numbers(compare or _by_value)
    lo, hi = interval.lo, interval.hi
    if _infinite(lo) or _infinite(hi):
        return None
    inside = members(n, v, lo, hi)
    if inside is None:
        return None
    for end, belongs in ((lo, not interval.left_open), (hi, not interval.right_open)):
        if belongs and _hits(n, v, end):
            return None
    return inside


def _by_value(a: Expr, b: Expr, _where: tuple[Expr, ...]) -> Verification:
    va, vb = value_of(a), value_of(b)
    if va is None or vb is None or abs(va - vb) > MARGIN:
        return Verification(VStatus.UNKNOWN, "not told apart")
    return Verification(VStatus.NUMERIC, "the same value")


def _hits(n: Numbers, v: Expr, end: Expr) -> bool:
    """Is ``end`` a member of the family ``v``? (Undecided: taken as yes.)"""
    k = family_index(v)
    assert k is not None
    first, second, at = (
        value_of(substitute(v, {k: Int(0)})),
        value_of(substitute(v, {k: Int(1)})),
        value_of(end),
    )
    if first is None or second is None or at is None:
        return True
    with mpmath.workdps(DPS):
        j = int(mpmath.nint((at - first) / (second - first)))
    s = n.sign(substitute(v, {k: num(j)}), end)
    return s is None or s == 0


def members_check(a: Expr, b: Expr, x: Sym, compare: Compare) -> Verification | None:
    """``x \\in I and x \ne a + bk and …`` and ``x \\in I and x \ne m_1 and
    …`` for a bounded interval ``I``: the ``m_i`` are exactly the members of
    the families inside ``I`` (each shown equal to one), no member is an end
    that belongs to ``I``, and the other items are the same. ``None``: not
    this form."""
    ia, ib = _items(a), _items(b)
    sets = [i for i in ia if isinstance(i, In) and i.element == x and isinstance(i.set, Interval)]
    if len(sets) != 1 or sets[0] not in ib:
        return None
    interval = sets[0].set
    assert isinstance(interval, Interval)
    gone = [i for i in ia if i not in ib]
    added = [i for i in ib if i not in ia]
    if not gone or not all(
        isinstance(i, Ne) and i.lhs == x and family_index(i.rhs) is not None for i in gone
    ):
        return None
    if not all(isinstance(i, Ne) and i.lhs == x and i.rhs.free_of(x) for i in added):
        return None
    if any(isinstance(i, Ne) and family_index(i.rhs) is not None for i in added):
        return None
    n = Numbers(compare)
    expected: list[Expr] = []
    for i in gone:
        assert isinstance(i, Ne)
        listed = family_members(i.rhs, interval, compare)
        if listed is None:
            return Verification(VStatus.UNKNOWN, "the members of a family not listed")
        expected.extend(listed)
    claimed = [i.rhs for i in added if isinstance(i, Ne)]
    for c in claimed:
        if not any(n.sign(c, e) == 0 for e in expected):
            return Verification(VStatus.FAILED, "a point left out that is not a member")
    for e in expected:
        if not any(n.sign(c, e) == 0 for c in claimed):
            return Verification(VStatus.FAILED, "a member of the family is not left out")
    status = VStatus.NUMERIC if n.numeric else VStatus.PASSED
    return Verification(
        status, f"the {len(expected)} members of the families inside the interval, each left out"
    )


def domain_pieces(statement: Expr, x: Sym, n: Numbers) -> list[Piece] | None:
    """The intervals of a domain answer ``x \\in S`` (with ``x \\ne a``
    items, families too, which split them), or ``None`` for another form."""
    items = _items(statement)
    sets = [i for i in items if isinstance(i, In) and i.element == x]
    left_out = [i for i in items if i not in sets]
    if len(sets) > 1:
        return None
    pieces = _set_pieces(sets[0].set) if sets else [Piece(None, None)]
    if pieces is None:
        return None
    for c in left_out:
        if not (isinstance(c, Ne) and c.lhs == x and c.rhs.free_of(x)):
            return None
        pieces = _split(pieces, c.rhs, n)
        if pieces is None:
            return None
    return pieces


def _split(pieces: list[Piece], v: Expr, n: Numbers) -> list[Piece] | None:
    """The pieces without the points ``v`` (a value or a family)."""
    out: list[Piece] = []
    for p in pieces:
        points = members(n, v, p.lo, p.hi)
        if points is None:
            return None
        ends_in: list[bool] = []
        for end, included in ((p.lo, p.lo_in), (p.hi, p.hi_in)):
            if end is None or not included:
                ends_in.append(included)
                continue
            near = members(n, v, sub(end, Int(1)), add(end, Int(1)))
            if near is None:
                return None
            hits = [n.sign(h, end) for h in near]
            if None in hits:
                return None
            ends_in.append(0 not in hits)
        ordered = ordered_points(points, n)
        if ordered is None:
            return None
        ends: list[End] = [p.lo, *ordered, p.hi]
        last = len(ends) - 2
        for i, (a, b) in enumerate(pairwise(ends)):
            out.append(Piece(a, b, ends_in[0] and i == 0, ends_in[1] and i == last))
    return out


def ordered_points(points: list[Expr], n: Numbers) -> list[Expr] | None:
    """The points in increasing order, each once (``None``: undecided)."""
    keyed: list[tuple[mpmath.mpf, Expr]] = []
    for p in points:
        v = value_of(p)
        if v is None:
            return None
        keyed.append((v, p))
    keyed.sort(key=lambda kv: kv[0])
    out: list[Expr] = []
    for _, p in keyed:
        if out:
            s = n.sign(out[-1], p)
            if s is None or s > 0:
                return None
            if s == 0:
                continue
        out.append(p)
    return out


# -- the cut points and the chart ------------------------------------------------------------
@dataclass(frozen=True)
class Cuts:
    """The domain's intervals and the cut points inside each, in order."""

    pieces: tuple[Piece, ...]
    points: tuple[tuple[Expr, ...], ...]
    zeros: tuple[Expr, ...]
    own: Expr
    written: Expr
    status: VStatus
    method: str


def cut_points(
    d: Definition, compare: Compare, facts: Facts, order: int = 1
) -> Cuts | Verification:
    """The cut points of ``f'`` (``f''`` for ``order`` 2) in the domain (see
    the module), from the facts; else a verification (``unknown``) saying
    what is missing."""
    x = d.x
    own = own_derivative(d, order)
    if own is None:
        return _unknown("a part the verifier cannot differentiate")
    written_fact = facts.get(derivative_key(d, order))
    if written_fact is None or not _ok(written_fact.verification):
        return _unknown("no verified derivative")
    written = written_fact.statement
    statuses = [written_fact.verification.status]
    body, mine, theirs = (
        function_domain(d.body, x),
        function_domain(own, x),
        function_domain(written, x),
    )
    if body is None or mine is None or theirs is None:
        return _unknown("a derivative whose domain is not modelled")
    same = compare(own, written, (*body, *mine, *theirs, *interval_items(d.interval)))
    if not _ok(same):
        return _unknown(f"the derivative is not the verifier's own: {same.method}")
    statuses.append(same.status)
    where = domain_statement(d)
    domain_fact = None if where is None else facts.get(where)
    if where is None or domain_fact is None or not _ok(domain_fact.verification):
        return _unknown("no verified domain")
    statuses.append(domain_fact.verification.status)
    n = Numbers(compare)
    pieces = domain_pieces(domain_fact.statement, x, n)
    if pieces is None:
        return _unknown("a domain that is not a list of intervals in a bounded range")
    cuts = cut_equations(d, written, order=order)
    if cuts is None:
        return _unknown("a derivative whose domain is not modelled")
    equations, implied = cuts
    for c in implied:
        holds = statement_check(where, And((*_items(where), c)), x, compare)
        if not _ok(holds):
            return _unknown(f"a condition of the derivative is not shown on the domain: {c}")
        statuses.append(holds.status)
    zeros_fact = facts.get(Eq(written, Int(0)))
    if zeros_fact is None or not _ok(zeros_fact.verification):
        return _unknown(f"the equation {_name(order)}(x) = 0 is not solved")
    statuses.append(zeros_fact.verification.status)
    zero_values = statement_values(zeros_fact.statement, x)
    if zero_values is None:
        return _unknown(f"the solutions of {_name(order)}(x) = 0 are not listed")
    candidates: list[Expr] = []
    for eq in equations:
        found = facts.get(eq)
        if found is None or not _ok(found.verification):
            return _unknown(f"a cut equation is not solved: {eq}")
        statuses.append(found.verification.status)
        values = statement_values(found.statement, x)
        if values is None:
            return _unknown("the solutions of a cut equation are not listed")
        candidates.extend(values)
    points: list[tuple[Expr, ...]] = []
    zeros: list[Expr] = []
    for p in pieces:
        inside: list[Expr] = []
        for i, v in enumerate((*zero_values, *candidates)):
            found_members = members(n, v, p.lo, p.hi)
            if found_members is None:
                return _unknown("a family of points in an unbounded interval")
            inside.extend(found_members)
            if i < len(zero_values):
                zeros.extend(found_members)
        ordered = ordered_points(inside, n)
        if ordered is None:
            return _unknown("cut points that cannot be ordered")
        points.append(tuple(ordered))
    statuses.append(VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Cuts(
        tuple(pieces),
        tuple(points),
        tuple(zeros),
        own,
        written,
        _worst(*statuses),
        f"the domain, {_name(order)} and the solutions of its cut equations",
    )


def _name(order: int) -> str:
    return "f" + "'" * order


@dataclass(frozen=True)
class Cell:
    """An open interval between cut points, the sign of ``f'`` there and
    the point it was read at."""

    lo: End
    hi: End
    sign: int
    test: Fraction


@dataclass(frozen=True)
class Chart:
    """The cells of each interval of the domain, in order, and for each
    cut point between two cells whether cells of the same sign stay apart
    there (:func:`slope_joins`; never for ``f'``)."""

    pieces: tuple[tuple[Cell, ...], ...]
    status: VStatus
    method: str
    apart: tuple[tuple[bool, ...], ...] = ()

    def _apart(self, piece: int, cut: int) -> bool:
        return bool(self.apart) and self.apart[piece][cut]

    def runs(self, sign: int) -> list[tuple[End, End]]:
        """The maximal open intervals where the derivative has the sign
        ``sign`` except at cut points (neighbouring cells joined, unless
        they stay apart)."""
        out: list[tuple[End, End]] = []
        for p, cells in enumerate(self.pieces):
            i = 0
            while i < len(cells):
                if cells[i].sign != sign:
                    i += 1
                    continue
                j = i
                while j + 1 < len(cells) and cells[j + 1].sign == sign and not self._apart(p, j):
                    j += 1
                out.append((cells[i].lo, cells[j].hi))
                i = j + 1
        return out

    def changes(self) -> list[Expr]:
        """The cut points where the sign changes."""
        return [
            a.hi
            for cells in self.pieces
            for a, b in pairwise(cells)
            if a.sign != b.sign and a.hi is not None
        ]

    def turns(self, kind: str) -> list[Expr]:
        """The cut points where the sign changes from ``+`` to ``-``
        (``kind`` ``local_max``) or from ``-`` to ``+`` (``local_min``)."""
        before, after = (1, -1) if kind == "local_max" else (-1, 1)
        out: list[Expr] = []
        for cells in self.pieces:
            for a, b in pairwise(cells):
                if a.sign == before and b.sign == after and a.hi is not None:
                    out.append(a.hi)
        return out


def sign_chart(
    d: Definition, compare: Compare, facts: Facts, order: int = 1
) -> Chart | Verification:
    """The sign chart of ``f'`` (``f''`` for ``order`` 2, with the cut
    points where cells of one sign stay apart; see the module)."""
    cuts = cut_points(d, compare, facts, order)
    if isinstance(cuts, Verification):
        return cuts
    n = Numbers(compare)
    pieces: list[tuple[Cell, ...]] = []
    for piece, points in zip(cuts.pieces, cuts.points, strict=True):
        cells: list[Cell] = []
        for a, b in pairwise([piece.lo, *points, piece.hi]):
            t = n.between(a, b)
            if t is None:
                return _unknown("no test point between two cut points")
            sign = _sign_at(cuts.own, d.x, t, n)
            if sign is None:
                return _unknown(f"the sign of {_name(order)} at the test point {t} is not decided")
            cells.append(Cell(a, b, sign, t))
        pieces.append(tuple(cells))
    apart: list[tuple[bool, ...]] = []
    if order == 2:
        first = own_derivative(d)
        assert first is not None  # the second derivative was taken
        for cells_ in pieces:
            flags: list[bool] = []
            for left, right in pairwise(cells_):
                joins = True
                if left.sign == right.sign and left.hi is not None:
                    found = slope_joins(first, d.x, left.hi, left.sign, n)
                    if found is None:
                        return _unknown(f"cannot tell whether f' jumps at {left.hi}")
                    joins = found
                flags.append(not joins)
            apart.append(tuple(flags))
    status = _worst(cuts.status, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    count = sum(len(c) for c in pieces)
    return Chart(
        tuple(pieces),
        status,
        f"sign chart of {_name(order)} with {count} cells; {cuts.method}",
        tuple(apart),
    )


def slope_joins(first: Expr, x: Sym, c: Expr, sign: int, n: Numbers | None = None) -> bool | None:
    r"""May two cells where ``f''`` has the sign ``sign`` be joined across
    the cut point ``c``, with ``f'`` written as ``first``? ``f`` is
    continuous at ``c``; ``f'`` increases (``sign`` 1) or decreases on each
    cell, with one-sided limits ``L`` at ``c^-`` and ``R`` at ``c^+``. ``f``
    is convex across ``c`` exactly when ``L \le R`` (concave when
    ``L \ge R``): so where ``f'(c)`` exists (``first`` defined at ``c``, or
    ``L = R`` finite) the cells join (``x^4``, ``x^{4/3}``), at a corner
    they join when the slope jumps the right way (``x^2 + |x|``), at a cusp
    they do not (``\sqrt[3]{x^2}``). ``None``: undecided."""
    if value_of(substitute(first, {x: c})) is not None:
        return True
    left, right = _limit(first, x, c, "-"), _limit(first, x, c, "+")
    if left is None or right is None:
        return None
    if n is not None:
        n.numeric = True
    with mpmath.workdps(DPS):
        if (
            mpmath.isfinite(left)
            and mpmath.isfinite(right)
            and abs(left - right) <= MARGIN * max(1, abs(left))
        ):
            return True  # f'(c) exists
        if mpmath.isnan(left) or mpmath.isnan(right):
            return None
        return bool(left <= right) if sign > 0 else bool(left >= right)


def _sign_at(e: Expr, x: Sym, t: Fraction, n: Numbers) -> int | None:
    """The sign of ``e`` at ``x = t``: exact for rational functions (with
    absolute values), else at 50 digits; 0 and undefined values decide
    nothing (they mean a cut point is missing)."""
    q = exact_value(e, {x: t})
    if q is not None:
        return None if q == 0 else (1 if q > 0 else -1)
    v = value_of(substitute(e, {x: num(t)}))
    if v is None or abs(v) <= MARGIN:
        return None
    n.numeric = True
    return 1 if v > 0 else -1


# -- critical points --------------------------------------------------------------------------
def critical_points(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Expr], VStatus] | Verification:
    """The critical points in increasing order (see the module), and the
    status of the facts and limits they rest on."""
    cuts = cut_points(d, compare, facts)
    if isinstance(cuts, Verification):
        return cuts
    x = d.x
    n = Numbers(compare)
    out: list[Expr] = []
    numeric = False
    for points in cuts.points:
        for c in points:
            same = [n.sign(c, z) for z in cuts.zeros]
            if 0 in same:
                out.append(c)
                continue
            if None in same:
                return _unknown(f"cannot tell whether {c} is a zero of f'")
            here = value_of(substitute(cuts.written, {x: c}))
            if here is not None:
                if abs(here) <= MARGIN:
                    return _unknown(f"f' is close to 0 at {c} and not among its zeros")
                continue  # f'(c) is E'(c), not 0
            sides = [_limit(cuts.written, x, c, side) for side in ("-", "+")]
            numeric = True
            left, right = sides
            if left is None or right is None:
                return _unknown(f"the one-sided limits of f' at {c} cannot be told")
            with mpmath.workdps(DPS):
                finite = bool(mpmath.isfinite(left) and mpmath.isfinite(right))
                equal = finite and abs(left - right) <= MARGIN * max(1, abs(left))
                zero = equal and abs(left) <= MARGIN
            if not equal or zero:
                out.append(c)  # f'(c) does not exist, or is 0
    status = _worst(cuts.status, VStatus.NUMERIC if (n.numeric or numeric) else VStatus.PASSED)
    return out, status


def _limit(e: Expr, x: Sym, c: Expr, side: str) -> mpmath.mpf | None:
    with mpmath.workdps(DPS):
        v = mp_value(Limit(e, x, c, side), {})
        if v is None or abs(mpmath.im(v)) > MARGIN:
            return None
        return mpmath.re(v)


def listed(values: list[Expr], x: Sym) -> Expr:
    """``x = a or …`` (``x \\in ∅`` for no value)."""
    if not values:
        return In(x, EMPTY_SET)
    return Eq(x, values[0]) if len(values) == 1 else Or(tuple(Eq(x, v) for v in values))


def critical_check(answer: Expr, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """The answer of ``critical_points`` has the same solutions as the
    critical points. Without a bounded interval, a family of zeros of
    ``f'`` is checked as a statement when ``f`` and ``f'`` are defined
    everywhere (:func:`_families`)."""
    x = d.x
    found = critical_points(d, compare, facts)
    if isinstance(found, Verification):
        families = _families(d, compare, facts)
        if families is None:
            return found
        expected, status = families
    else:
        values, status = found
        expected = listed(values, x)
    same = same_solutions(expected, answer, x, compare)
    if same.status is VStatus.UNKNOWN:
        same = statement_check(expected, answer, x, compare)
    final = _worst(status, same.status) if _ok(same) else same.status
    return Verification(
        final, f"critical points: where f' is 0 or undefined in the domain: {same.method}"
    )


def _families(d: Definition, compare: Compare, facts: Facts) -> tuple[Expr, VStatus] | None:
    """The zeros of ``f'`` when ``f`` is defined on all of ℝ, no cut
    equation has a real solution and the derivative is verified."""
    x = d.x
    own = own_derivative(d)
    written_fact = facts.get(derivative_key(d))
    if own is None or written_fact is None or not _ok(written_fact.verification):
        return None
    if d.interval is not None or function_domain(d.body, x) != ():
        return None
    written = written_fact.statement
    cuts = cut_equations(d, written)
    if cuts is None or cuts[1]:
        return None
    for eq in cuts[0]:
        found = facts.get(eq)
        if found is None or not _ok(found.verification) or found.statement != In(x, EMPTY_SET):
            return None
    same = compare(own, written, ())
    zeros = facts.get(Eq(written, Int(0)))
    if not _ok(same) or zeros is None or not _ok(zeros.verification):
        return None
    status = _worst(written_fact.verification.status, same.status, zeros.verification.status)
    return zeros.statement, status


# -- claims ---------------------------------------------------------------------------------
def _interval_ends(item: Expr) -> tuple[End, End] | None:
    if not isinstance(item, Interval) or not (item.left_open and item.right_open):
        return None
    return _end(item.lo), _end(item.hi)


def _match(
    n: Numbers, claimed: list[tuple[End, End]], expected: list[tuple[End, End]]
) -> bool | None:
    """The same intervals (as sets of pairs of ends)."""
    if len(claimed) != len(expected):
        return False
    unmatched = list(expected)
    for a, b in claimed:
        match = None
        for e in unmatched:
            left, right = n.same_end(a, e[0]), n.same_end(b, e[1])
            if left is None or right is None:
                return None
            if left and right:
                match = e
                break
        if match is None:
            return False
        unmatched.remove(match)
    return True


_POSITIVE: Final = ("increasing", "concave_up")


def monotone_check(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``increasing`` (``decreasing``): the claimed open intervals are
    exactly the runs of cells where ``f' > 0`` (``< 0``); ``concave_up``
    (``concave_down``): where ``f'' > 0`` (``< 0``), joined only where
    :func:`slope_joins` allows."""
    order = 2 if c.kind.startswith("concave") else 1
    chart = sign_chart(d, compare, facts, order)
    if isinstance(chart, Verification):
        return chart
    claimed: list[tuple[End, End]] = []
    for item in c.items:
        ends = _interval_ends(item)
        if ends is None:
            return _failed(f"{c.kind}: stated on open intervals")
        claimed.append(ends)
    n = Numbers(compare)
    same = _match(n, claimed, chart.runs(1 if c.kind in _POSITIVE else -1))
    if same is None:
        return _unknown("the ends of an interval cannot be compared")
    if not same:
        return _failed(f"{c.kind}: not the intervals where {_name(order)} has that sign")
    status = _worst(chart.status, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(status, f"{c.kind}: the runs of the {chart.method}")


def extremum_check(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``local_max`` (``local_min``): the claimed points are exactly the cut
    points where ``f'`` changes from ``+`` to ``-`` (``-`` to ``+``), and the
    values are ``f`` there."""
    chart = sign_chart(d, compare, facts)
    if isinstance(chart, Verification):
        return chart
    expected = chart.turns(c.kind)
    n = Numbers(compare)
    statuses = [chart.status]
    points: list[Expr] = []
    for item in c.items:
        if not (
            isinstance(item, Eq)
            and isinstance(item.lhs, Apply)
            and item.lhs.fn == d.name
            and len(item.lhs.args) == 1
        ):
            return _failed("a local extremum is written f(c) = v")
        point = item.lhs.args[0]
        value = compare(d.at(point), item.rhs, ())
        if not _ok(value):
            return Verification(value.status, f"the value at {point}: {value.method}")
        statuses.append(value.status)
        points.append(point)
    if len(points) != len(expected):
        return _failed(f"{c.kind}: {len(expected)} points, not {len(points)}")
    for p in points:
        found = [n.sign(p, e) for e in expected]
        if 0 not in found:
            if None in found:
                return _unknown("the points cannot be compared")
            return _failed(f"{c.kind}: f' does not change sign that way at {p}")
    statuses.append(VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(_worst(*statuses), f"{c.kind}: first-derivative test on the {chart.method}")


def inflection_check(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``inflection_points``: the claimed points ``(c, v)`` are exactly the
    cut points where ``f''`` changes sign (``f`` is continuous there, an
    interior point of its domain), and ``v = f(c)``."""
    chart = sign_chart(d, compare, facts, 2)
    if isinstance(chart, Verification):
        return chart
    expected = chart.changes()
    n = Numbers(compare)
    statuses = [chart.status]
    points: list[Expr] = []
    for item in c.items:
        if not (isinstance(item, Tuple) and len(item.items) == 2):
            return _failed("an inflection point is a point (c, f(c))")
        point, claimed = item.items
        value = compare(d.at(point), claimed, ())
        if not _ok(value):
            return Verification(value.status, f"the value at {point}: {value.method}")
        statuses.append(value.status)
        points.append(point)
    if len(points) != len(expected):
        return _failed(f"inflection points: {len(expected)} points, not {len(points)}")
    for p in points:
        found = [n.sign(p, e) for e in expected]
        if 0 not in found:
            if None in found:
                return _unknown("the points cannot be compared")
            return _failed(f"inflection points: f'' does not change sign at {p}")
    statuses.append(VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(
        _worst(*statuses), f"inflection points: where f'' changes sign on the {chart.method}"
    )


def chart_points(
    d: Definition, compare: Compare, facts: Facts, order: int = 1
) -> tuple[list[Expr], VStatus] | Verification:
    """All the cut points of the chart of ``f'`` (``f''``), in order."""
    cuts = cut_points(d, compare, facts, order)
    if isinstance(cuts, Verification):
        return cuts
    n = Numbers(compare)
    ordered = ordered_points([c for piece in cuts.points for c in piece], n)
    if ordered is None:
        return _unknown("cut points that cannot be ordered")
    return ordered, _worst(cuts.status, VStatus.NUMERIC if n.numeric else VStatus.PASSED)


def candidates_check(
    answer: Expr, d: Definition, compare: Compare, facts: Facts, order: int = 2
) -> Verification:
    """The points a solver lists before the sign chart of ``f''`` (where it
    is 0 or not defined, inside the domain) are its cut points."""
    found = chart_points(d, compare, facts, order)
    if isinstance(found, Verification):
        return found
    values, status = found
    same = same_solutions(listed(values, d.x), answer, d.x, compare)
    final = _worst(status, same.status) if _ok(same) else same.status
    return Verification(
        final, f"the points where {_name(order)} is 0 or not defined: {same.method}"
    )


def cells_check(
    cells: Expr, d: Definition, compare: Compare, facts: Facts, order: int = 1
) -> Verification:
    """The intervals a solver's sign chart shows (open intervals, a tuple
    of them or one alone) are the verifier's cells."""
    chart = sign_chart(d, compare, facts, order)
    if isinstance(chart, Verification):
        return chart
    claimed: list[tuple[End, End]] = []
    for item in cells.items if isinstance(cells, Tuple) else (cells,):
        ends = _interval_ends(item)
        if ends is None:
            return _failed("the cells are open intervals")
        claimed.append(ends)
    n = Numbers(compare)
    same = _match(n, claimed, [(c.lo, c.hi) for piece in chart.pieces for c in piece])
    if same is None:
        return _unknown("the ends of a cell cannot be compared")
    if not same:
        return _failed("the intervals are not the cells of the sign chart")
    status = _worst(chart.status, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(status, f"the cells of the {chart.method}")


CHART_CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "increasing": monotone_check,
    "decreasing": monotone_check,
    "local_max": extremum_check,
    "local_min": extremum_check,
    "concave_up": monotone_check,
    "concave_down": monotone_check,
    "inflection_points": inflection_check,
}
"""The claim certificates that rest on the sign chart."""


__all__ = [
    "CHART_CLAIMS",
    "Cell",
    "Chart",
    "Cuts",
    "Numbers",
    "Piece",
    "candidates_check",
    "cells_check",
    "chart_points",
    "critical_check",
    "critical_points",
    "cut_equations",
    "cut_points",
    "derivative_key",
    "domain_pieces",
    "family_index",
    "family_members",
    "inflection_check",
    "listed",
    "members",
    "members_check",
    "ordered_points",
    "own_derivative",
    "sign_chart",
    "simplest_between",
    "slope_joins",
    "statement_values",
    "value_of",
]
