r"""Checking steps on systems of equations: same real solutions in several
unknowns (ADR-0017 §6, P4.7).

A system is an ``and`` of equations; its solutions are the points
``(x, y, …)`` of real numbers where every equation holds (and is defined).
A step on a system states that both sides have the same solutions. As for
one unknown (:mod:`.relations`), random points cannot show that, so a step
is checked by a **certificate**; :func:`same_system_solutions` tries them in
turn and does not know which rule made the step.

Statements are first brought to cases (a disjunctive normal form): ``and``
over ``or`` is distributed, nested items are flattened, ``u \in
\mathbb{R}`` and equations between equal numbers (``0 = 0``) always hold
and are dropped, and a case with ``(x, y) \in \varnothing`` or an equation
between different numbers (``0 = 5``) is dropped. Then:

* **One unknown.** When both statements involve at most one of the
  unknowns, the certificates of :mod:`.relations` decide in it.
* **Item by item.** Two ``and`` with as many items: the items that are the
  same pair up, the others pair up in order, and each pair is the same in
  one unknown (:mod:`.relations`) or, for an equation in several, *scaled*:
  ``lhs − rhs`` after is a nonzero number times ``lhs − rhs`` before (an
  identity), and both are defined on the same set. This covers solving
  one equation for an unknown and solving an equation in one unknown
  (``x(5 - x) = 6`` becomes ``x = 2 or x = 3``) inside a system.
* **Linear systems.** Cases whose equations are all linear with rational
  coefficients (read exactly) are compared by their augmented matrices:
  two consistent systems have the same solutions exactly when the rows of
  each are combinations of the rows of the other (equal ranks of each and
  of both together), and a system is inconsistent exactly when a
  combination of its rows reads ``0 = c`` with ``c ≠ 0``. Exact (own
  Gaussian elimination over the rationals); a wrong step fails with a
  point that solves only one side. This checks every step of a linear
  system and its answer.
* **Substitution.** An equation ``u = E`` (``E`` free of ``u``) is on both
  sides, and every other equation after is the one before or, item by item
  as above, the one before with ``u`` replaced by ``E``; an equation before
  may also be missing after when, with ``u`` replaced, it is one between
  equal rational numbers. Where ``u = E`` holds, both say the same.
* **Zero product.** An equation becomes ``d_1 = 0 \text{ or } … \text{ or }
  d_k = 0`` (written any way): polynomials whose product, each to the same
  power, is a nonzero number times ``lhs − rhs`` (``(x - y)(x - 2y) = 0``
  to ``x = y \text{ or } x = 2y``). An item may also be divided by ``c
  w^k`` when the item reads an equation between different numbers where
  ``w = 0`` (``xy = 4`` to ``y = \frac{4}{x}``).
* **Combination.** Equations without denominators, roots or logarithms:
  the ones that are the same on both sides are kept, and each other one
  after is ``a`` times the one before plus numbers times kept ones, with
  ``a ≠ 0`` (``R_2 \to R_2 - 2R_1``; the numbers are found at random
  rational points, then the identity is checked). The step can be undone,
  so no solution is gained or lost.
* **Cases.** Statements with the same cases are the same (distributing
  ``and`` over ``or``, reordering). Otherwise the cases are compared one
  to one, as they are or after dropping cases that have no solution: an
  equation in one unknown without a real solution, contradicting linear
  equations, or an equation that is one between different rational
  numbers once a value ``u = E`` of the case is put in.

A step with no certificate is ``unknown``.
"""

from __future__ import annotations

import random
from collections.abc import Sequence
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Apply,
    Const,
    Dec,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Mul,
    NamedSet,
    Ne,
    Neg,
    Or,
    Pow,
    Rat,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.present.text import to_text
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.parametric import Facts
from incal.verify.relations import Compare, difference, same_solutions
from incal.verify.signs import number_sign

MAX_CASES = 64
"""Statements with more cases than this are not compared."""

DPS = 50
EXPANDED = Options(factor=False, expand=True, combine=True)
MAX_DETERMINANT = 4
"""Square systems with letters in the coefficients up to this size."""
ZERO_TOL = mpmath.mpf(10) ** -30

_ORDER = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)
_OK = (VStatus.PASSED, VStatus.NUMERIC)

_ENTIRE = frozenset(
    {"sin", "cos", "exp", "sinh", "cosh", "tanh", "arctan", "arccot", "arsinh", "abs"}
)
"""Functions defined for every real argument."""

Case = tuple[Expr, ...]
"""The items of one case: all of them hold."""

Row = tuple[Fraction, ...]
"""An equation ``a_1 x_1 + … + a_n x_n = c`` as ``(a_1, …, a_n, c)``."""


def same_system_solutions(
    a: Expr,
    b: Expr,
    unknowns: tuple[Sym, ...],
    compare: Compare,
    conditions: tuple[Expr, ...] = (),
) -> Verification:
    """Do the statements ``a`` and ``b`` have the same real solutions in
    ``unknowns`` (a point each), where the ``conditions`` hold?"""
    return _Checker(unknowns, compare, conditions).same(a, b)


def _weakest(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


# -- solved forms -------------------------------------------------------------------------
def system_points(s: Expr, unknowns: Sequence[Sym]) -> list[tuple[Expr | None, ...]] | None:
    """The points of a solved form (:func:`incal.ir.build.system_answer`):
    one tuple of values per case, in the order of ``unknowns``, with
    ``None`` for a free unknown; ``[]`` for ``(x, y) \\in \\varnothing``.
    ``None`` when ``s`` is not a solved form: each unknown must be stated
    once, as ``u = v`` or ``u \\in \\mathbb{R}``, and the values may only use
    the free unknowns of their case."""
    if isinstance(s, In) and s.set == EMPTY_SET:
        element = s.element
        names = element.items if isinstance(element, Tuple) else (element,)
        return [] if tuple(names) == tuple(unknowns) else None
    cases = s.items if isinstance(s, Or) else (s,)
    points: list[tuple[Expr | None, ...]] = []
    for case in cases:
        point = _point(case, unknowns)
        if point is None:
            return None
        points.append(point)
    return points


def _point(case: Expr, unknowns: Sequence[Sym]) -> tuple[Expr | None, ...] | None:
    items = case.items if isinstance(case, And) else (case,)
    found: dict[Sym, Expr | None] = {}
    for item in items:
        if isinstance(item, Eq) and isinstance(item.lhs, Sym) and item.lhs in unknowns:
            if item.lhs in found:
                return None
            found[item.lhs] = item.rhs
        elif isinstance(item, In) and item.set == REALS and isinstance(item.element, Sym):
            if item.element not in unknowns or item.element in found:
                return None
            found[item.element] = None
        else:
            return None
    if set(found) != set(unknowns):
        return None
    free = {u for u, v in found.items() if v is None}
    for v in found.values():
        if v is not None and any(not v.free_of(u) for u in unknowns if u not in free):
            return None
    return tuple(found[u] for u in unknowns)


# -- cases ---------------------------------------------------------------------------------
def _truth(s: Expr, unknowns: Sequence[Sym]) -> bool | None:
    """``True`` for an item that always holds (``u \\in \\mathbb{R}``, ``0 =
    0``), ``False`` for one that never does (``(x, y) \\in \\varnothing``,
    ``0 = 5``), else ``None``."""
    if isinstance(s, In):
        if s.set == REALS and isinstance(s.element, Sym):
            return True
        if s.set == EMPTY_SET:
            return False
        return None
    if isinstance(s, Eq) and all(s.free_of(u) for u in unknowns):
        lv, rv = rational_value(s.lhs), rational_value(s.rhs)
        if lv is not None and rv is not None:
            return lv == rv
    return None


def cases_of(s: Expr, unknowns: Sequence[Sym]) -> list[Case] | None:
    """The cases of ``s`` (disjunctive normal form, items in written order,
    each case and item once), or ``None`` beyond :data:`MAX_CASES`."""
    if isinstance(s, Or):
        out: list[Case] = []
        for item in s.items:
            found = cases_of(item, unknowns)
            if found is None:
                return None
            out.extend(found)
        return _distinct(out)
    if isinstance(s, And):
        result: list[Case] = [()]
        for item in s.items:
            found = cases_of(item, unknowns)
            if found is None:
                return None
            result = [(*c, *d) for c in result for d in found]
            if len(result) > MAX_CASES:
                return None
        return _distinct([tuple(dict.fromkeys(c)) for c in result])
    if isinstance(s, In) and isinstance(s.set, FiniteSet) and isinstance(s.element, Sym):
        return [(Eq(s.element, v),) for v in s.set.items]
    truth = _truth(s, unknowns)
    if truth is True:
        return [()]
    if truth is False:
        return []
    return [(s,)]


def _distinct(cases: list[Case]) -> list[Case] | None:
    if len(cases) > MAX_CASES:
        return None
    seen: dict[frozenset[str], Case] = {}
    for c in cases:
        seen.setdefault(_case_key(c), c)
    return list(seen.values())


def _case_key(c: Case) -> frozenset[str]:
    return frozenset(canonical_key(i) for i in c)


def _used(e: Expr, unknowns: Sequence[Sym]) -> tuple[Sym, ...]:
    return tuple(u for u in unknowns if not e.free_of(u))


# -- domains -------------------------------------------------------------------------------
def domain_key(e: Expr, unknowns: Sequence[Sym]) -> frozenset[str] | None:
    """Where ``e`` is defined, as a set of conditions (keys of ``d ≠ 0`` for
    a denominator, ``r ≥ 0`` for an even root, ``u > 0`` for a logarithm);
    ``None`` when ``e`` uses something whose domain is not modelled here."""
    found: set[str] = set()
    for _, n in e.walk():
        if all(n.free_of(u) for u in unknowns):
            continue
        if isinstance(n, (Sym, Int, Rat, Dec, Const, Add, Mul, Neg, Eq, Ne, Lt, Le, Gt, Ge)):
            continue
        if isinstance(n, (And, Or)):
            continue
        if isinstance(n, In) and isinstance(n.set, (FiniteSet, NamedSet)):
            continue
        if isinstance(n, Frac):
            if any(not n.den.free_of(u) for u in unknowns):
                found.update(nonzero_keys(n.den, unknowns))
            continue
        if isinstance(n, Pow):
            q = rational_value(n.exp)
            if q is None or q.denominator != 1:
                return None
            if q < 0:
                found.update(nonzero_keys(n.base, unknowns))
            continue
        if isinstance(n, Root):
            index = rational_value(n.index)
            if index is None or index.denominator != 1 or index < 2:
                return None
            if index % 2 == 0:
                found.add("ge:" + canonical_key(n.radicand))
            continue
        if isinstance(n, Apply) and len(n.args) == 1:
            if n.fn in _ENTIRE:
                continue
            if n.fn == "ln":
                found.add("gt:" + canonical_key(n.args[0]))
                continue
        return None
    return frozenset(found)


def nonzero_keys(d: Expr, unknowns: Sequence[Sym]) -> set[str]:
    """The keys of ``d ≠ 0``: one per unknown when ``d`` is a nonzero number
    times powers of unknowns (``2x^2 y`` is not 0 exactly where ``x ≠ 0``
    and ``y ≠ 0``), else the one key of ``d`` itself."""
    factors: list[Expr] = list(d.factors) if isinstance(d, Mul) else [d]
    names: set[str] = set()
    for factor in factors:
        f = factor.arg if isinstance(factor, Neg) else factor
        if isinstance(f, Pow):
            k = rational_value(f.exp)
            if k is None or k.denominator != 1 or k < 1:
                return {"ne:" + canonical_key(d)}
            f = f.base
        if isinstance(f, Sym) and f in unknowns:
            names.add("ne:" + canonical_key(f))
        elif not rational_value(f):
            return {"ne:" + canonical_key(d)}
    return names or {"ne:" + canonical_key(d)}


# -- linear systems ------------------------------------------------------------------------
def linear_degree(e: Expr, unknowns: Sequence[Sym]) -> int | None:
    """An upper bound on the total degree of ``e`` in ``unknowns`` when it is
    written as a polynomial in them (numbers and expressions free of them
    as coefficients), else ``None``."""
    if all(e.free_of(u) for u in unknowns):
        return 0 if not e.free_symbols() else None
    if isinstance(e, Sym):
        return 1 if e in unknowns else None
    if isinstance(e, Neg):
        return linear_degree(e.arg, unknowns)
    if isinstance(e, (Add, Mul)):
        found = [linear_degree(c, unknowns) for c in e.children()]
        if any(d is None for d in found):
            return None
        known = [d for d in found if d is not None]
        return max(known) if isinstance(e, Add) else sum(known)
    if isinstance(e, Frac):
        if any(not e.den.free_of(u) for u in unknowns):
            return None
        return linear_degree(e.num, unknowns)
    if isinstance(e, Pow):
        n = rational_value(e.exp)
        if n is None or n.denominator != 1 or n < 0:
            return None
        base = linear_degree(e.base, unknowns)
        return None if base is None else base * int(n)
    return None


def linear_row(eq: Eq, unknowns: Sequence[Sym]) -> Row | None:
    """``eq`` as a row ``(a_1, …, a_n, c)`` of ``a·x = c`` when it is linear
    with rational coefficients (read exactly at the origin and the unit
    points, then checked at two rational points), else ``None``."""
    d = difference(eq)
    degree = linear_degree(d, unknowns)
    if degree is None or degree > 1:
        return None
    origin = {u: Fraction(0) for u in unknowns}
    c0 = exact_value(d, origin)
    if c0 is None:
        return None
    coefficients: list[Fraction] = []
    for u in unknowns:
        v = exact_value(d, {**origin, u: Fraction(1)})
        if v is None:
            return None
        coefficients.append(v - c0)
    rng = random.Random(canonical_key(d))
    for _ in range(2):
        point = {u: Fraction(rng.randint(-50, 50), rng.randint(1, 9)) for u in unknowns}
        v = exact_value(d, point)
        if v is None or v != c0 + sum(
            a * point[u] for a, u in zip(coefficients, unknowns, strict=True)
        ):
            return None
    return (*coefficients, -c0)


def _rows(case: Case, unknowns: Sequence[Sym]) -> list[Row] | None:
    rows: list[Row] = []
    for item in case:
        if not isinstance(item, Eq):
            return None
        row = linear_row(item, unknowns)
        if row is None:
            return None
        rows.append(row)
    return rows


def _echelon(rows: Sequence[Row], width: int) -> tuple[list[list[Fraction]], list[int]]:
    """Reduced row echelon form of the first ``width`` columns' pivots (all
    columns carried along) and the pivot columns."""
    m = [list(r) for r in rows]
    pivots: list[int] = []
    r = 0
    for c in range(width):
        p = next((i for i in range(r, len(m)) if m[i][c] != 0), None)
        if p is None:
            continue
        m[r], m[p] = m[p], m[r]
        lead = m[r][c]
        m[r] = [v / lead for v in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f * b for a, b in zip(m[i], m[r], strict=True)]
        pivots.append(c)
        r += 1
        if r == len(m):
            break
    return m, pivots


def _rank(rows: Sequence[Row], width: int) -> int:
    return len(_echelon(rows, width)[1])


def _consistent(rows: Sequence[Row], n: int) -> bool:
    """No combination of the rows reads ``0 = c`` with ``c ≠ 0``."""
    return _rank(rows, n) == _rank(rows, n + 1)


def _a_solution(rows: Sequence[Row], n: int) -> list[Fraction]:
    """One solution of consistent rows (the free unknowns 0)."""
    m, pivots = _echelon(rows, n)
    point = [Fraction(0)] * n
    for i, c in enumerate(pivots):
        point[c] = m[i][n]
    return point


def _null_vectors(rows: Sequence[Row], n: int) -> list[list[Fraction]]:
    """A basis of the solutions of the homogeneous rows."""
    m, pivots = _echelon(rows, n)
    out: list[list[Fraction]] = []
    for free in (c for c in range(n) if c not in pivots):
        v = [Fraction(0)] * n
        v[free] = Fraction(1)
        for i, c in enumerate(pivots):
            v[c] = -m[i][free]
        out.append(v)
    return out


def _holds(row: Row, point: Sequence[Fraction]) -> bool:
    return sum(a * v for a, v in zip(row[:-1], point, strict=True)) == row[-1]


def _witness(rows: Sequence[Row], other: Sequence[Row], n: int) -> list[Fraction] | None:
    """A solution of ``rows`` (consistent) that is not a solution of
    ``other``, or ``None`` when every solution of ``rows`` solves it."""
    base = _a_solution(rows, n)
    candidates = [base] + [
        [b + v for b, v in zip(base, vec, strict=True)] for vec in _null_vectors(rows, n)
    ]
    for p in candidates:
        if not all(_holds(r, p) for r in other):
            return p
    return None


def _determinant(m: Sequence[Sequence[Expr]]) -> Expr:
    """The determinant, by expansion along the first row, expanded."""
    if len(m) == 1:
        return m[0][0]
    terms: list[Expr] = []
    for j, a in enumerate(m[0]):
        if rational_value(a) == 0:
            continue
        minor = [list(r[:j]) + list(r[j + 1 :]) for r in m[1:]]
        term = mul(a, _determinant(minor))
        terms.append(neg(term) if j % 2 else term)
    return expand(add(*terms)) if len(terms) > 1 else (expand(terms[0]) if terms else Int(0))


# -- the checker ---------------------------------------------------------------------------
class _Checker:
    def __init__(
        self, unknowns: tuple[Sym, ...], compare: Compare, conditions: tuple[Expr, ...]
    ) -> None:
        self.unknowns = unknowns
        self.compare = compare
        self.conditions = conditions

    def same(self, a: Expr, b: Expr) -> Verification:
        if a == b:
            return Verification(VStatus.PASSED, "identical")
        used = tuple(u for u in self.unknowns if not (a.free_of(u) and b.free_of(u)))
        if len(used) <= 1:
            x = used[0] if used else self.unknowns[0]
            found = same_solutions(a, b, x, self.compare, self.conditions)
            if found.status is not VStatus.UNKNOWN:
                return found
        structure = self._items(a, b)
        if structure is not None:
            return structure
        ca, cb = cases_of(a, self.unknowns), cases_of(b, self.unknowns)
        if ca is None or cb is None:
            return Verification(VStatus.UNKNOWN, "too many cases to compare")
        if {_case_key(c) for c in ca} == {_case_key(c) for c in cb}:
            return Verification(VStatus.PASSED, "the same cases")
        found = self._cases(ca, cb)
        if found.status is VStatus.UNKNOWN:
            # a combination of the equations as written, before cases drop an
            # equation such as 0 = -3 that never holds
            raw = self._combined(_listed(a), _listed(b))
            if raw is not None:
                return raw
        return found

    # cases ---------------------------------------------------------------------------
    def _cases(self, ca: list[Case], cb: list[Case]) -> Verification:
        if len(ca) == 1 and len(cb) == 1:
            found = self._case(ca[0], cb[0])
            return found or Verification(VStatus.UNKNOWN, "no certificate for this step")
        if len(ca) == len(cb):
            # one to one as they are, before any case is found empty (a case
            # may be seen to be empty on one side only)
            paired = self._paired(ca, cb)
            if paired is not None:
                return paired
        statuses: list[VStatus] = []
        kept: list[list[Case]] = []
        for side in (ca, cb):
            left: list[Case] = []
            for c in side:
                empty = self._empty(c)
                if empty is not None and empty.status in _OK:
                    statuses.append(empty.status)
                else:
                    left.append(c)
            kept.append(left)
        la, lb = kept
        if not la and not lb:
            status = _weakest(*statuses) if statuses else VStatus.PASSED
            return Verification(status, "neither has a solution")
        if not la or not lb:
            only = la or lb
            solvable = [c for c in only if self._has_solution(c)]
            if solvable:
                which = "first" if la else "second"
                return Verification(VStatus.FAILED, f"only the {which} statement has solutions")
            return Verification(VStatus.UNKNOWN, "cannot tell whether a case has solutions")
        if len(la) != len(lb):
            return Verification(VStatus.UNKNOWN, "the cases do not pair up")
        unmatched = list(lb)
        for c in la:
            match = None
            for d in unmatched:
                found = self._case(c, d)
                if found is not None and found.status in _OK:
                    match = (d, found)
                    break
            if match is None:
                return Verification(VStatus.UNKNOWN, "a case has no counterpart")
            unmatched.remove(match[0])
            statuses.append(match[1].status)
        return Verification(_weakest(*statuses), "case by case, each the same")

    def _paired(self, ca: list[Case], cb: list[Case]) -> Verification | None:
        """Each case of ``ca`` the same as one of ``cb``, one to one."""
        unmatched = list(cb)
        statuses: list[VStatus] = []
        for c in ca:
            for d in unmatched:
                found = self._case(c, d)
                if found is not None and found.status in _OK:
                    unmatched.remove(d)
                    statuses.append(found.status)
                    break
            else:
                return None
        return Verification(_weakest(*statuses), "case by case, each the same")

    def _case(self, a: Case, b: Case) -> Verification | None:
        """Two cases (``and`` of items): the same solutions?"""
        if _case_key(a) == _case_key(b):
            return Verification(VStatus.PASSED, "the same equations")
        methods = (
            self._linear,
            self._linear_parametric,
            self._unique_point,
            self._matched,
            self._substituted,
            self._combined,
        )
        for method in methods:
            found = method(a, b)
            if found is not None:
                return found
        reverse = self._substituted(b, a)
        if reverse is not None:
            return reverse
        used = tuple(u for u in self.unknowns if any(not i.free_of(u) for i in (*a, *b)))
        if len(used) == 1 and a and b:
            found = same_solutions(_and(a), _and(b), used[0], self.compare, self.conditions)
            if found.status in _OK:
                return found
        return None

    def _empty(self, c: Case) -> Verification | None:
        """``c`` has no solution: contradicting linear equations, an item
        that with ``u = E`` of ``c`` put in is an equation between different
        rational numbers, or an item in one unknown with no real
        solution."""
        rows = _rows(c, self.unknowns)
        if rows is not None and not _consistent(rows, len(self.unknowns)):
            return Verification(VStatus.PASSED, "the linear equations contradict each other")
        for s in c:
            if isinstance(s, Eq) and s.lhs in self.unknowns and s.rhs.free_of(s.lhs):
                for item in c:
                    if (
                        item is not s
                        and _truth(substitute(item, {s.lhs: s.rhs}), self.unknowns) is False
                    ):
                        return Verification(
                            VStatus.PASSED, f"with {to_text(s)}, {to_text(item)} is false"
                        )
        for item in c:
            used = _used(item, self.unknowns)
            if len(used) != 1:
                continue
            x = used[0]
            found = same_solutions(item, In(x, EMPTY_SET), x, self.compare, self.conditions)
            if found.status in _OK:
                return Verification(found.status, f"no real solution: {found.method}")
        return None

    def _has_solution(self, c: Case) -> bool:
        """``c`` has a solution: consistent linear equations, or a point whose
        values are numbers."""
        rows = _rows(c, self.unknowns)
        if rows is not None:
            return _consistent(rows, len(self.unknowns))
        point = _point(_and(c), self.unknowns) if c else None
        return point is not None and all(v is not None and not v.free_symbols() for v in point)

    # linear --------------------------------------------------------------------------
    def _linear(self, a: Case, b: Case) -> Verification | None:
        n = len(self.unknowns)
        ra, rb = _rows(a, self.unknowns), _rows(b, self.unknowns)
        if ra is None or rb is None:
            return None
        ka, kb = _consistent(ra, n), _consistent(rb, n)
        if not ka and not kb:
            return Verification(VStatus.PASSED, "linear; neither has a solution")
        if ka != kb:
            which = "first" if ka else "second"
            point = _a_solution(ra if ka else rb, n)
            return Verification(
                VStatus.FAILED,
                f"linear; only the {which} has solutions, such as {self._show(point)}",
            )
        rank = _rank(ra, n + 1)
        if rank == _rank(rb, n + 1) == _rank([*ra, *rb], n + 1):
            return Verification(
                VStatus.PASSED, f"linear; the same equations up to combinations (rank {rank})"
            )
        witness = _witness(ra, rb, n)
        first = witness is not None
        witness = witness or _witness(rb, ra, n)
        which = "first" if first else "second"
        shown = f" at {self._show(witness)}" if witness is not None else ""
        return Verification(VStatus.FAILED, f"linear; only the {which} holds{shown}")

    def _linear_parametric(self, a: Case, b: Case) -> Verification | None:
        """Linear equations with rational coefficients whose right-hand
        sides hold parameters (``x + y = a``, ADR-0017 §8): when the rows of
        each side are independent, as many on both, and each row of ``b``
        is a combination of the rows of ``a`` whose right-hand sides
        combine the same way (an identity in the parameters), the two have
        the same solutions for every value of the parameters (the
        combination can be undone)."""
        ra, rb = self._parametric_rows(a), self._parametric_rows(b)
        if ra is None or rb is None or len(ra) != len(rb):
            return None
        n = len(self.unknowns)
        coefs_a = [(*r[0], Fraction(0)) for r in ra]
        coefs_b = [(*r[0], Fraction(0)) for r in rb]
        if _rank(coefs_a, n) != len(ra) or _rank(coefs_b, n) != len(rb):
            return None
        statuses: list[VStatus] = []
        for coefs, const in rb:
            # coefs = Σ m_j · (row j of a), solved over the rationals
            columns = [(*(r[0][c] for r in ra), coefs[c]) for c in range(n)]
            if not _consistent(columns, len(ra)):
                return None
            m = _a_solution(columns, len(ra))
            combined = add(*(mul(num(k), r[1]) for k, r in zip(m, ra, strict=True) if k))
            check = self.compare(const, combined if any(m) else Int(0), self.conditions)
            if check.status not in _OK:
                return None
            statuses.append(check.status)
        return Verification(
            _weakest(*statuses),
            "linear with parameters on the right: the same equations up to combinations",
        )

    def _unique_point(self, a: Case, b: Case) -> Verification | None:
        """One side is a point ``u_i = v_i`` (free of the unknowns), the
        other ``n`` linear equations in the ``n`` unknowns whose
        coefficients hold parameters (``ax + y = 1``, ADR-0017 §8): the
        point solves every equation (an identity in the parameters) and the
        determinant of the coefficients is not 0 where the conditions hold,
        so the point is the only solution."""
        for system, point in ((a, b), (b, a)):
            values = self._point_values(point)
            if values is None:
                continue
            found = self._only_solution(system, values)
            if found is not None:
                return found
        return None

    def _point_values(self, case: Case) -> dict[Expr, Expr] | None:
        values: dict[Expr, Expr] = {}
        for item in case:
            if not (isinstance(item, Eq) and item.lhs in self.unknowns):
                return None
            if any(not item.rhs.free_of(u) for u in self.unknowns) or item.lhs in values:
                return None
            values[item.lhs] = item.rhs
        return values if len(values) == len(self.unknowns) else None

    def _only_solution(self, system: Case, values: dict[Expr, Expr]) -> Verification | None:
        n = len(self.unknowns)
        if len(system) != n or n > MAX_DETERMINANT:
            return None
        facts = Facts(self.conditions, self.compare)
        matrix: list[list[Expr]] = []
        for item in system:
            if not isinstance(item, Eq) or not facts.defined(difference(item)):
                return None
            row = self._symbolic_row(difference(item))
            if row is None:
                return None
            matrix.append(row)
        if not all(facts.defined(v) for v in values.values()):
            return None
        det = _determinant(matrix)
        if not facts.nonzero(det):
            return None
        statuses: list[VStatus] = []
        for item in system:
            assert isinstance(item, Eq)
            check = self.compare(
                substitute(item.lhs, values), substitute(item.rhs, values), self.conditions
            )
            if check.status not in _OK:
                return None
            statuses.append(check.status)
        return Verification(
            _weakest(*statuses),
            f"the point solves every equation, and the determinant {to_text(det)} is not 0",
        )

    def _symbolic_row(self, d: Expr) -> list[Expr] | None:
        """The coefficients of the unknowns in ``d`` (linear, each free of
        the unknowns)."""
        coefs: list[list[Expr]] = [[] for _ in self.unknowns]
        for t in read_sum(expand(d), EXPANDED):
            inside = [f for f in t.factors if any(not f[0].free_of(u) for u in self.unknowns)]
            if not inside:
                continue
            if len(inside) != 1 or inside[0][1] != 1 or inside[0][0] not in self.unknowns:
                return None
            rest = tuple(f for f in t.factors if f is not inside[0])
            coefs[self.unknowns.index(inside[0][0])].append(write_sum([Term(t.coef, rest)]))
        return [add(*c) if len(c) > 1 else (c[0] if c else Int(0)) for c in coefs]

    def _parametric_rows(self, case: Case) -> list[tuple[Row, Expr]] | None:
        """Each item as ``(a_1, …, a_n)`` and ``c`` for ``a·x = c``: rational
        coefficients, ``c`` free of the unknowns with parameters in it and
        defined where the conditions hold; ``None`` without parameters."""
        if not case or not any(
            v not in self.unknowns for item in case for v in item.free_symbols()
        ):
            return None
        facts = Facts(self.conditions, self.compare)
        rows: list[tuple[Row, Expr]] = []
        for item in case:
            if not isinstance(item, Eq):
                return None
            d = difference(item)
            if not facts.defined(d):
                return None
            coefs = [Fraction(0)] * len(self.unknowns)
            rest: list[Expr] = []
            for t in read_sum(expand(d), EXPANDED):
                if all(b.free_of(u) for b, _ in t.factors for u in self.unknowns):
                    rest.append(write_sum([t]))
                    continue
                if len(t.factors) != 1 or t.factors[0][1] != 1:
                    return None
                base = t.factors[0][0]
                if base not in self.unknowns:
                    return None
                coefs[self.unknowns.index(base)] += t.coef
            const = neg(add(*rest)) if len(rest) > 1 else (neg(rest[0]) if rest else Int(0))
            rows.append((tuple(coefs), const))
        return rows

    def _show(self, point: Sequence[Fraction]) -> str:
        names = ", ".join(u.name for u in self.unknowns)
        values = ", ".join(to_text(num(v)) for v in point)
        return f"({names}) = ({values})" if len(point) > 1 else f"{names} = {values}"

    # item by item ----------------------------------------------------------------------
    def _items(self, a: Expr, b: Expr) -> Verification | None:
        """Two ``and`` with as many items, pairwise the same."""
        if not (isinstance(a, And) and isinstance(b, And)):
            return None
        return self._matched(a.items, b.items)

    def _matched(self, a: Sequence[Expr], b: Sequence[Expr]) -> Verification | None:
        pairs = _pairs(a, b)
        if pairs is None:
            return None
        statuses: list[VStatus] = []
        methods: list[str] = []
        for p, q in pairs:
            found = self._item(p, q)
            if found is None or found.status not in _OK:
                return None
            statuses.append(found.status)
            methods.append(found.method)
        if not methods:
            return None
        return Verification(_weakest(*statuses), "equation by equation: " + "; ".join(methods))

    def _item(self, p: Expr, q: Expr) -> Verification | None:
        """One item replaced by another with the same solutions."""
        if p == q:
            return Verification(VStatus.PASSED, "identical")
        used = tuple(u for u in self.unknowns if not (p.free_of(u) and q.free_of(u)))
        if len(used) <= 1:
            x = used[0] if used else self.unknowns[0]
            found = same_solutions(p, q, x, self.compare, self.conditions)
            return found if found.status in _OK else None
        if isinstance(p, Eq) and isinstance(q, Eq):
            multiple = self._scaled(p, q) or self._divided(p, q) or self._divided(q, p)
            return multiple or self._zero_product(p, q)
        if isinstance(p, Eq) and isinstance(q, Or):
            return self._zero_product(p, q)
        return None

    def _zero_product(self, p: Eq, q: Expr) -> Verification | None:
        """``q`` is ``d_1 = 0 \\text{ or } … \\text{ or } d_k = 0`` (written
        any way, as ``x = y``) for polynomials whose product, each to the same
        power ``m``, is a nonzero number times ``lhs − rhs`` of ``p``
        (``x^2 - 3xy + 2y^2 = 0`` to ``x = y \\text{ or } x = 2y``;
        ``(x - y)^2 = 0`` to ``x = y``): a product of polynomials is 0
        exactly where one of them is."""
        parts = q.items if isinstance(q, Or) else (q,)
        if not all(isinstance(e, Eq) for e in parts):
            return None
        if any(domain_key(e, self.unknowns) != frozenset() for e in (p, *parts)):
            return None
        f = difference(p)
        factors = [difference(e) for e in parts if isinstance(e, Eq)]
        df = linear_degree(f, self.unknowns)
        dq = [linear_degree(g, self.unknowns) for g in factors]
        if df is None or any(d is None or d < 1 for d in dq):
            return None
        degrees = [d for d in dq if d is not None]
        for powers in _powers(df, degrees):
            found = self._product_of(f, factors, powers)
            if found is not None:
                return found
        return None

    def _product_of(
        self, f: Expr, factors: list[Expr], powers: Sequence[int]
    ) -> Verification | None:
        """``f`` is a nonzero number times the product of the ``factors`` to
        the ``powers`` (an identity, checked by ``compare``)."""
        raised = [power_of(h, m) for h, m in zip(factors, powers, strict=True)]
        g = mul(*raised) if len(raised) > 1 else raised[0]
        point = self._nonzero_point((f, g))
        if point is None:
            return None
        fp, gp = substitute(f, point), substitute(g, point)
        if any(number_sign(v) is None for v in (fp, gp)):
            return None
        check = self.compare(mul(g, fp), mul(f, gp), self.conditions)
        if check.status not in _OK:
            return None
        return Verification(check.status, f"a product that is 0 where a factor is: {check.method}")

    def _scaled(self, p: Eq, q: Eq) -> Verification | None:
        """``lhs − rhs`` of ``q`` is a nonzero number times that of ``p``, and
        both are defined on the same set (for every value of the
        parameters: their denominators count too)."""
        letters = self._letters((p, q))
        dp, dq = domain_key(p, letters), domain_key(q, letters)
        if dp is None or dp != dq:
            return None
        f, g = difference(p), difference(q)
        point = self._nonzero_point((f, g))
        if point is None:
            return None
        fp, gp = substitute(f, point), substitute(g, point)
        for v in (fp, gp):
            if number_sign(v) is None:
                return None
        check = self.compare(mul(g, fp), mul(f, gp), self.conditions)
        if check.status not in _OK:
            return None
        return Verification(check.status, f"a nonzero multiple: {check.method}")

    def _divided(self, p: Eq, q: Eq) -> Verification | None:
        """``q`` is ``p`` divided by ``c w^k``, a nonzero number times a power
        of an unknown (``xy = 4`` to ``y = \\frac{4}{x}``): ``w^k`` times
        ``lhs − rhs`` of ``q`` is a nonzero number times that of ``p``; ``q``
        is defined where ``p`` is and ``w ≠ 0``; and where ``w = 0``, ``p``
        reads an equation between different numbers (``0 = 4``), so no
        solution has ``w = 0``."""
        dp, dq = domain_key(p, self.unknowns), domain_key(q, self.unknowns)
        if dp is None or dq is None or not dp <= dq:
            return None
        for _, n in q.walk():
            if not isinstance(n, Frac):
                continue
            w = _power_of_unknown(n.den, self.unknowns)
            if w is None or not dq - dp <= nonzero_keys(n.den, self.unknowns):
                continue
            f, g = difference(p), mul(n.den, difference(q))
            at_zero = _constant(substitute(f, {w: Int(0)}), self.unknowns)
            if not at_zero:
                continue
            point = self._nonzero_point((f, g))
            if point is None:
                continue
            fp, gp = substitute(f, point), substitute(g, point)
            if any(number_sign(v) is None for v in (fp, gp)):
                continue
            check = self.compare(mul(g, fp), mul(f, gp), self.conditions)
            if check.status in _OK:
                return Verification(
                    check.status,
                    f"divided by {to_text(n.den)}, which is not 0: where {w} = 0 the equation "
                    f"reads {at_zero} = 0; {check.method}",
                )
        return None

    def _letters(self, exprs: Sequence[Expr]) -> tuple[Sym, ...]:
        """The unknowns, then the parameters of ``exprs`` (the other real
        letters, by name; ADR-0017 §8)."""
        others = {v for e in exprs for v in e.free_symbols() if v not in self.unknowns}
        return (*self.unknowns, *sorted(others, key=lambda v: v.name))

    def _nonzero_point(self, exprs: Sequence[Expr]) -> dict[Expr, Expr] | None:
        """A rational point (in the unknowns and the parameters) where every
        one of ``exprs`` is defined, real and nonzero."""
        rng = random.Random("|".join(canonical_key(e) for e in exprs))
        letters = self._letters(exprs)
        with mpmath.workdps(DPS):
            for scale in (1,) * 40 + (10, 100) * 20:
                point = {
                    u: Fraction(rng.randint(-40, 40) * scale, rng.randint(3, 17)) for u in letters
                }
                env = {u: mpmath.mpf(v.numerator) / v.denominator for u, v in point.items()}
                values = [mp_value(e, env) for e in exprs]
                if all(
                    v is not None and abs(mpmath.im(v)) < ZERO_TOL and abs(v) > ZERO_TOL
                    for v in values
                ):
                    return {u: num(v) for u, v in point.items()}
        return None

    # substitution --------------------------------------------------------------------
    def _substituted(self, a: Case, b: Case) -> Verification | None:
        """An equation ``u = E`` of ``a`` is also in ``b``; every other item of
        ``b`` is the one of ``a`` or, item by item, it with ``u`` replaced
        by ``E``. An item of ``a`` that is not in ``b`` may be one that
        always holds once ``u`` is replaced (``(2 - 1)^2 + 1^2 = 2``: an
        equation between equal rational numbers); where ``u = E`` holds, so
        does it."""
        keys_b = {canonical_key(i) for i in b}
        for s in a:
            if not (isinstance(s, Eq) and s.lhs in self.unknowns and s.rhs.free_of(s.lhs)):
                continue
            if canonical_key(s) not in keys_b:
                continue
            u = s.lhs
            rest_a = [
                p
                for p in _without(a, s)
                if canonical_key(p) in keys_b
                or _truth(substitute(p, {u: s.rhs}), self.unknowns) is not True
            ]
            dropped = len(rest_a) < len(a) - 1
            rest_b = _without(b, s)
            pairs = _pairs(rest_a, rest_b)
            if pairs is None or not (pairs or dropped):
                continue
            statuses: list[VStatus] = []
            for p, q in pairs:
                if p == q:
                    continue
                found = self._item(substitute(p, {u: s.rhs}), q)
                if found is None:
                    break
                statuses.append(found.status)
            else:
                if statuses or dropped:
                    shown = to_text(s)
                    held = "; an equation then holds" if dropped else ""
                    return Verification(
                        _weakest(VStatus.PASSED, *statuses), f"substitution of {shown}{held}"
                    )
        return None

    # combination ---------------------------------------------------------------------
    def _combined(self, a: Case, b: Case) -> Verification | None:
        """Each changed equation of ``b`` is ``α`` times its counterpart in
        ``a`` plus numbers times the equations kept, ``α ≠ 0``, on the same
        domain: the unknowns that ``a`` and ``b`` exclude (``x ≠ 0`` for
        ``\\frac{1}{x}``) are the same, so the step is reversible where
        both are defined, and neither has a solution elsewhere."""
        if not all(isinstance(i, Eq) for i in (*a, *b)):
            return None
        keys = [domain_key(i, self.unknowns) for i in (*a, *b)]
        if any(k is None or any(not c.startswith("ne:") for c in k) for k in keys):
            return None
        da = frozenset().union(*(k for k in keys[: len(a)] if k is not None))
        db = frozenset().union(*(k for k in keys[len(a) :] if k is not None))
        if da != db:
            return None
        keys_a = {canonical_key(i) for i in a}
        kept = [i for i in b if canonical_key(i) in keys_a]
        changed_a = [i for i in a if canonical_key(i) not in {canonical_key(k) for k in kept}]
        changed_b = [i for i in b if canonical_key(i) not in keys_a]
        if not changed_a or len(changed_a) != len(changed_b):
            return None
        statuses: list[VStatus] = []
        for p, q in zip(changed_a, changed_b, strict=True):
            assert isinstance(p, Eq) and isinstance(q, Eq)
            basis = [difference(p), *(difference(k) for k in kept if isinstance(k, Eq))]
            target = difference(q)
            coefficients = self._coefficients(basis, target)
            if coefficients is None or coefficients[0] == 0:
                return None
            combination = add(*(mul(num(c), e) for c, e in zip(coefficients, basis, strict=True)))
            check = self.compare(target, combination, self.conditions)
            if check.status not in _OK:
                return None
            statuses.append(check.status)
        return Verification(_weakest(*statuses), "a combination of the equations, reversible")

    def _coefficients(self, basis: Sequence[Expr], target: Expr) -> list[Fraction] | None:
        """Numbers ``c`` with ``target = Σ c_i basis_i`` at random rational
        points (exactly), if they are unique."""
        rng = random.Random("|".join(canonical_key(e) for e in (*basis, target)))
        rows: list[Row] = []
        for _ in range(4 * (len(basis) + 3)):  # a point at a pole is skipped
            if len(rows) == len(basis) + 3:
                break
            point = {u: Fraction(rng.randint(-30, 30), rng.randint(1, 7)) for u in self.unknowns}
            values = [exact_value(e, point) for e in (*basis, target)]
            if any(v is None for v in values):
                continue
            rows.append(tuple(v for v in values if v is not None))
        if len(rows) < len(basis) + 3:
            return None
        width = len(basis)
        if _rank(rows, width) != width or not _consistent(rows, width):
            return None
        m, pivots = _echelon(rows, width)
        out = [Fraction(0)] * width
        for i, c in enumerate(pivots):
            out[c] = m[i][width]
        return out


MAX_POWERS: Final = 24
"""How many ways to raise the factors of a zero product are tried."""


def _powers(degree: int, degrees: Sequence[int]) -> list[tuple[int, ...]]:
    """The powers ``m_i \\ge 1`` with ``\\sum m_i d_i`` equal to ``degree`` (an
    upper bound of the degree of the product), the same power for every
    factor first (``(x - y)^2 = 0``), then the others, at most
    :data:`MAX_POWERS` (``x^2(y - \\lambda) = 0`` to ``x = 0 \\text{ or }
    y = \\lambda``). A product of polynomials, each to a power ``\\ge 1``, is 0
    exactly where one of them is."""
    out: list[tuple[int, ...]] = []
    total = sum(degrees)
    if total and degree % total == 0:
        out.append((degree // total,) * len(degrees))

    def extend(prefix: tuple[int, ...], left: int) -> None:
        if len(out) >= MAX_POWERS:
            return
        k = len(prefix)
        if k == len(degrees):
            if left == 0 and prefix not in out:
                out.append(prefix)
            return
        rest = sum(degrees[k + 1 :])
        m = 1
        while m * degrees[k] + rest <= left:
            extend((*prefix, m), left - m * degrees[k])
            m += 1

    if len(degrees) > 1:
        extend((), degree)
    return out[:MAX_POWERS]


def power_of(e: Expr, m: int) -> Expr:
    return e if m == 1 else Pow(e, Int(m))


def _power_of_unknown(e: Expr, unknowns: Sequence[Sym]) -> Sym | None:
    """``w`` when ``e`` is written ``c w^k``: an unknown, a positive whole
    power of it, or either times a nonzero rational number."""
    if isinstance(e, Neg):
        return _power_of_unknown(e.arg, unknowns)
    if isinstance(e, Mul) and len(e.factors) == 2 and rational_value(e.factors[0]):
        e = e.factors[1]
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is None or k.denominator != 1 or k < 1:
            return None
        e = e.base
    return e if isinstance(e, Sym) and e in unknowns else None


MAX_GRID = 729
"""The most points :func:`_constant` evaluates."""


def _constant(e: Expr, unknowns: Sequence[Sym]) -> Fraction | None:
    """The number ``e`` is, when it is written as a polynomial in the
    unknowns that is constant: exact, by its values on a grid of whole
    points as wide as its degree in each direction (``0 \\cdot y - 4`` is
    ``-4``)."""
    used = [u for u in unknowns if not e.free_of(u)]
    degree = linear_degree(e, unknowns)
    if degree is None or (degree + 1) ** len(used) > MAX_GRID:
        return None
    values: set[Fraction] = set()
    points: list[dict[Sym, Fraction]] = [{}]
    for u in used:
        points = [{**pt, u: Fraction(k)} for pt in points for k in range(degree + 1)]
    for pt in points:
        v = exact_value(e, pt)
        if v is None:
            return None
        values.add(v)
    return values.pop() if len(values) == 1 else None


def _listed(s: Expr) -> Case:
    return tuple(s.items) if isinstance(s, And) else (s,)


def _and(items: Case) -> Expr:
    return items[0] if len(items) == 1 else And(items)


def _without(items: Sequence[Expr], s: Expr) -> list[Expr]:
    out = list(items)
    out.remove(s)
    return out


def _pairs(a: Sequence[Expr], b: Sequence[Expr]) -> list[tuple[Expr, Expr]] | None:
    """Items of ``a`` and ``b`` paired up: equal ones together, the others in
    order; ``None`` when the counts differ."""
    if len(a) != len(b):
        return None
    left, right = list(a), list(b)
    pairs: list[tuple[Expr, Expr]] = []
    for item in list(left):
        if item in right:
            pairs.append((item, item))
            left.remove(item)
            right.remove(item)
    pairs.extend(zip(left, right, strict=True))
    return pairs


__all__ = [
    "MAX_CASES",
    "cases_of",
    "domain_key",
    "linear_degree",
    "linear_row",
    "same_system_solutions",
    "system_points",
]
