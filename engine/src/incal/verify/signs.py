r"""Statements on the signs of rational functions of one unknown, decided
exactly (ADR-0017 §3, work package P4.6).

A statement here is built with ``and``/``or`` from

* relations ``L \mathrel{R} M`` (``=``, ``≠``, ``<``, ``≤``, ``>``, ``≥``)
  whose sides are rational functions of ``x`` with rational coefficients,
  absolute values of such functions allowed inside (``|2x - 1| < 5``);
* relations that are linear in ``x``, with a rational slope and any real
  number as the constant term (``x > \ln 5``, ``2x \le \sqrt{3}``);
* memberships ``x \in S`` for intervals, finite sets and their unions with
  numbers as ends, ``\mathbb{R}`` and ``\varnothing``.

A relation holds only where both of its sides are defined. Its truth can
change only at its **critical points**: the real roots of the numerators,
the denominators and the insides of absolute values (for every choice of
the sign of each absolute value), and the numbers it names. The roots are
isolated exactly with Sturm's theorem (:mod:`incal.algebra.poly`), so the
truth is found exactly at every critical point and at one rational point
between each two neighbours. Two statements have the same real solutions
exactly when they agree at all of these places: :func:`decide` is a
decision, not a test, and where the statements disagree the place is a
witness that the step is wrong.

Numbers that are rational, or ``p + q\sqrt{d}`` with ``p``, ``q``, ``d``
rational, are placed exactly (``p + q\sqrt{d}`` as a root of
``(x - p)^2 - q^2 d``). Other numbers (``\ln 5``, ``\pi``) are placed by
their values at 50 digits, and are shown equal to each other only by the
comparison the caller passes; the verdict is then ``numeric`` whenever such
a number had to be ordered against another point.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise, product

import mpmath

from incal.algebra import poly
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Dec,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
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
    SetKind,
    Sym,
    Union,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import mp_value

Equal = Callable[[Expr, Expr], VStatus]
"""``equal(a, b)``: are the numbers ``a`` and ``b`` equal? ``passed`` or
``numeric`` for yes, ``failed`` for no, ``unknown`` when it cannot tell."""

MAX_DEGREE = 60
"""Rational functions of higher degree are not read."""
MAX_TOTAL_DEGREE = 240
"""Statements whose critical points are the roots of a polynomial of higher
degree are not decided."""
MAX_ABSOLUTE = 4
"""At most this many absolute values in one relation (``2^n`` sign choices)."""
DPS = 50
SEPARATION = mpmath.mpf(10) ** -40
"""Two numbers closer than this at 50 digits are ordered only when shown
equal."""

RELATIONS: dict[type[Expr], str] = {Eq: "eq", Ne: "ne", Lt: "lt", Le: "le", Gt: "gt", Ge: "ge"}
FLIPPED = {"eq": "eq", "ne": "ne", "lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}


def holds(rel: str, sign: int) -> bool:
    """Is ``d rel 0`` true for a number ``d`` of this sign?"""
    if rel == "eq":
        return sign == 0
    if rel == "ne":
        return sign != 0
    if rel == "lt":
        return sign < 0
    if rel == "le":
        return sign <= 0
    if rel == "gt":
        return sign > 0
    return sign >= 0


def _sign(v: Fraction) -> int:
    return (v > 0) - (v < 0)


# -- reading rational functions ------------------------------------------------------------
class _TooLargeError(Exception):
    """A degree past :data:`MAX_DEGREE`."""


Reading = tuple[poly.Poly, poly.Poly, poly.Poly]
"""``(N, D, Z)``: the value is ``N/D`` wherever it is defined, and it is
undefined exactly at the real roots of ``Z`` (``Z = ()``: nowhere defined)."""

ONE: poly.Poly = (Fraction(1),)
X: poly.Poly = (Fraction(0), Fraction(1))


def _checked(p: poly.Poly) -> poly.Poly:
    if poly.degree(p) > MAX_DEGREE:
        raise _TooLargeError
    return p


def read(e: Expr, x: Sym, signs: dict[Expr, int]) -> Reading | None:
    """``e`` as a rational function of ``x`` with rational coefficients,
    each absolute value ``|u|`` read as ``signs[|u|] · u``; ``None`` when it
    is not one."""
    try:
        return _read(e, x, signs)
    except _TooLargeError:
        return None


def _read(e: Expr, x: Sym, signs: dict[Expr, int]) -> Reading | None:
    if e == x:
        return X, ONE, ONE
    if e.free_of(x):
        q = rational_value(e)
        return None if q is None else (poly.trim([q]), ONE, ONE)
    if isinstance(e, Neg):
        inner = _read(e.arg, x, signs)
        return None if inner is None else (poly.scale(inner[0], Fraction(-1)), *inner[1:])
    if isinstance(e, Add):
        total: Reading = ((), ONE, ONE)
        for t in e.terms:
            r = _read(t, x, signs)
            if r is None:
                return None
            n = _checked(poly.add(poly.mul(total[0], r[1]), poly.mul(r[0], total[1])))
            total = n, _checked(poly.mul(total[1], r[1])), _checked(poly.mul(total[2], r[2]))
        return total
    if isinstance(e, Mul):
        prod: Reading = (ONE, ONE, ONE)
        for f in e.factors:
            r = _read(f, x, signs)
            if r is None:
                return None
            prod = (
                _checked(poly.mul(prod[0], r[0])),
                _checked(poly.mul(prod[1], r[1])),
                _checked(poly.mul(prod[2], r[2])),
            )
        return prod
    if isinstance(e, Frac):
        top, bottom = _read(e.num, x, signs), _read(e.den, x, signs)
        if top is None or bottom is None:
            return None
        return (
            _checked(poly.mul(top[0], bottom[1])),
            _checked(poly.mul(top[1], bottom[0])) or ONE,
            _checked(poly.mul(poly.mul(top[2], bottom[2]), bottom[0])),
        )
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        base = _read(e.base, x, signs)
        if k is None or k.denominator != 1 or base is None or abs(k) > MAX_DEGREE:
            return None
        n, d, z = base
        if k > 0:
            return _checked(poly.power(n, int(k))), _checked(poly.power(d, int(k))), z
        # x^0 and x^{-k} are undefined where the base is 0
        z = _checked(poly.mul(z, n))
        if k == 0:
            return ONE, ONE, z
        return _checked(poly.power(d, int(-k))), _checked(poly.power(n, int(-k))) or ONE, z
    if _is_absolute(e):
        assert isinstance(e, Apply)
        sign = signs.get(e)
        inner = _read(e.args[0], x, signs)
        if sign is None or inner is None:
            return None
        return poly.scale(inner[0], Fraction(sign)), inner[1], inner[2]
    return None


def _is_absolute(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1


def exact_at(e: Expr, x: Sym, t: Fraction) -> Fraction | None:
    """The exact value of a rational function of ``x`` (absolute values
    allowed) at ``x = t``, or ``None`` where it is undefined."""
    if e == x:
        return t
    if isinstance(e, (Int, Rat, Dec)) or e.free_of(x):
        return rational_value(e)
    if isinstance(e, Neg):
        v = exact_at(e.arg, x, t)
        return None if v is None else -v
    if isinstance(e, Add):
        total = Fraction(0)
        for term in e.terms:
            v = exact_at(term, x, t)
            if v is None:
                return None
            total += v
        return total
    if isinstance(e, Mul):
        prod = Fraction(1)
        for f in e.factors:
            v = exact_at(f, x, t)
            if v is None:
                return None
            prod *= v
        return prod
    if isinstance(e, Frac):
        n, d = exact_at(e.num, x, t), exact_at(e.den, x, t)
        return None if n is None or d is None or d == 0 else n / d
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        b = exact_at(e.base, x, t)
        if k is None or b is None or k.denominator != 1 or abs(k) > MAX_DEGREE:
            return None
        if b == 0 and k <= 0:
            return None
        return b ** int(k)
    if _is_absolute(e):
        assert isinstance(e, Apply)
        v = exact_at(e.args[0], x, t)
        return None if v is None else abs(v)
    return None


def _rational_shape(e: Expr, x: Sym) -> bool:
    """Built from ``x``, rational numbers, ``+ − ·``, fractions, integer
    powers and absolute values."""
    if e == x:
        return True
    if e.free_of(x):
        return rational_value(e) is not None
    if isinstance(e, (Neg, Add, Mul, Frac)):
        return all(_rational_shape(c, x) for c in e.children())
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        return k is not None and k.denominator == 1 and _rational_shape(e.base, x)
    if _is_absolute(e):
        assert isinstance(e, Apply)
        return _rational_shape(e.args[0], x)
    return False


def _absolute_values(e: Expr) -> tuple[Expr, ...]:
    """The distinct absolute values in ``e``, inner ones first."""
    found: dict[Expr, None] = {}

    def walk(n: Expr) -> None:
        for c in n.children():
            walk(c)
        if _is_absolute(n):
            found[n] = None

    walk(e)
    return tuple(found)


# -- numbers ---------------------------------------------------------------------------------
Surd = tuple[Fraction, Fraction, Fraction]
"""``(p, q, d)`` for ``p + q\\sqrt{d}``, ``d > 0`` not a square, ``q ≠ 0``."""


def surd(e: Expr) -> Surd | Fraction | None:
    """``e`` as a rational number or as ``p + q\\sqrt{d}``; ``None`` for
    anything else."""
    found = _surd(e)
    if found is None:
        return None
    p, q, d = found
    if q == 0 or d == 0:
        return p
    return p, q, d


def _surd(e: Expr) -> Surd | None:
    q = rational_value(e)
    if q is not None:
        return q, Fraction(0), Fraction(0)
    if isinstance(e, Neg):
        inner = _surd(e.arg)
        return None if inner is None else (-inner[0], -inner[1], inner[2])
    if isinstance(e, Add):
        p, c, d = Fraction(0), Fraction(0), Fraction(0)
        for t in e.terms:
            part = _surd(t)
            if part is None:
                return None
            if part[1]:
                if d and part[2] != d:
                    return None
                d = part[2]
                c += part[1]
            p += part[0]
        return p, c, d
    if isinstance(e, Mul):
        p, c, d = Fraction(1), Fraction(0), Fraction(0)
        for f in e.factors:
            part = _surd(f)
            if part is None:
                return None
            if part[1] and c:
                return None  # a product of two square roots: not read
            if part[1]:
                p, c, d = p * part[0], p * part[1], part[2]
            else:
                p, c = p * part[0], c * part[0]
        return p, c, d
    if isinstance(e, Frac):
        top, k = _surd(e.num), rational_value(e.den)
        if top is None or not k:
            return None
        return top[0] / k, top[1] / k, top[2]
    radicand = _square_root_of(e)
    if radicand is not None and radicand > 0:
        root = _rational_sqrt(radicand)
        if root is not None:
            return root, Fraction(0), Fraction(0)
        return Fraction(0), Fraction(1), radicand
    return None


def _square_root_of(e: Expr) -> Fraction | None:
    if isinstance(e, Root) and rational_value(e.index) == 2:
        return rational_value(e.radicand)
    if isinstance(e, Pow) and rational_value(e.exp) == Fraction(1, 2):
        return rational_value(e.base)
    return None


def _rational_sqrt(q: Fraction) -> Fraction | None:
    import math  # noqa: PLC0415 - only for squares

    n, d = q.numerator, q.denominator
    rn, rd = math.isqrt(n), math.isqrt(d)
    return Fraction(rn, rd) if rn * rn == n and rd * rd == d else None


def surd_sign(s: Surd, t: Fraction) -> int:
    """The sign of ``p + q\\sqrt{d} - t``, exactly."""
    p, q, d = s
    a = p - t
    if a >= 0 and q >= 0:
        return 1 if (a or q) else 0
    if a <= 0 and q <= 0:
        return -1
    square = a * a - q * q * d
    if a > 0:  # a > 0 > q
        return _sign(square)
    return -_sign(square)  # a < 0 < q


def surd_polynomial(s: Surd) -> poly.Poly:
    """``(x - p)^2 - q^2 d``: its roots are ``p ± q\\sqrt{d}``."""
    p, q, d = s
    return poly.trim([p * p - q * q * d, -2 * p, Fraction(1)])


# -- formulas --------------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class _Relation:
    """``lhs rel rhs``, both sides rational functions of ``x``."""

    rel: str
    lhs: Expr
    rhs: Expr
    absolute: tuple[Expr, ...]


@dataclass(frozen=True, slots=True)
class _Point:
    """``x rel c`` for the ``number``-th number of the decision."""

    rel: str
    number: int


@dataclass(frozen=True, slots=True)
class _Constant:
    value: bool


@dataclass(frozen=True, slots=True)
class _Junction:
    all_of: bool  # and (True) or or (False)
    items: tuple[Formula, ...]


Formula = _Relation | _Point | _Constant | _Junction


class _Compiler:
    def __init__(self, x: Sym) -> None:
        self.x = x
        self.numbers: list[Expr] = []
        self._keys: dict[str, int] = {}
        self.signs_numeric = False

    def number(self, c: Expr) -> int:
        key = canonical_key(c)
        if key not in self._keys:
            self._keys[key] = len(self.numbers)
            self.numbers.append(c)
        return self._keys[key]

    def statement(self, s: Expr) -> Formula | None:
        if isinstance(s, (And, Or)):
            items = [self.statement(i) for i in s.items]
            if any(i is None for i in items):
                return None
            return _Junction(isinstance(s, And), tuple(i for i in items if i is not None))
        if isinstance(s, In):
            return self.set(s.set) if s.element == self.x else None
        rel = RELATIONS.get(type(s))
        if rel is None:
            return None
        assert isinstance(s, (Eq, Ne, Lt, Le, Gt, Ge))
        return self.relation(rel, s.lhs, s.rhs)

    def relation(self, rel: str, lhs: Expr, rhs: Expr) -> Formula | None:
        x = self.x
        if any(sym != x for side in (lhs, rhs) for sym in side.free_symbols()):
            return None
        if _rational_shape(lhs, x) and _rational_shape(rhs, x):
            absolute = _absolute_values(Add((lhs, rhs)))
            if len(absolute) > MAX_ABSOLUTE:
                return None
            return _Relation(rel, lhs, rhs, absolute)
        left, right = _linear(lhs, x), _linear(rhs, x)
        if left is None or right is None:
            return None
        slope = left[0] - right[0]
        constant = _minus(right[1], left[1])  # slope · x rel constant
        if slope == 0:
            sign = number_sign(Neg(constant) if constant is not None else Int(0))
            if sign is None:
                return None
            self.signs_numeric = self.signs_numeric or sign[1]
            return _Constant(holds(rel, sign[0]))
        value = Int(0) if constant is None else _divided(constant, slope)
        return _Point(rel if slope > 0 else FLIPPED[rel], self.number(value))

    def set(self, s: Expr) -> Formula | None:
        if isinstance(s, NamedSet):
            return _Constant(True) if s.kind is SetKind.REALS else None
        if isinstance(s, FiniteSet):
            if any(v.free_symbols() or _infinite(v) for v in s.items):
                return None
            return _Junction(False, tuple(_Point("eq", self.number(v)) for v in s.items))
        if isinstance(s, Interval):
            bounds: list[Formula] = []
            for end, low, is_open in ((s.lo, True, s.left_open), (s.hi, False, s.right_open)):
                if end.free_symbols():
                    return None
                infinite = _infinite(end)
                if infinite is not None:
                    if infinite != (-1 if low else 1):
                        return None  # an interval from +∞ (or to −∞): not read
                    continue
                rel = ("gt" if is_open else "ge") if low else ("lt" if is_open else "le")
                bounds.append(_Point(rel, self.number(end)))
            return _Junction(True, tuple(bounds))
        if isinstance(s, Union):
            parts = [self.set(i) for i in s.items]
            if any(p is None for p in parts):
                return None
            return _Junction(False, tuple(p for p in parts if p is not None))
        return None


def _infinite(e: Expr) -> int | None:
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return 1
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -1
    if isinstance(e, Neg) and isinstance(e.arg, Const) and e.arg.kind is ConstKind.INF:
        return -1
    return None


def _linear(e: Expr, x: Sym) -> tuple[Fraction, Expr | None] | None:
    """``(a, b)`` for ``e = a x + b`` with ``a`` rational and ``b`` a number
    (``None`` for 0)."""
    if e == x:
        return Fraction(1), None
    if e.free_of(x):
        if e.free_symbols() or _infinite(e) is not None:
            return None
        return Fraction(0), e
    if isinstance(e, Neg):
        inner = _linear(e.arg, x)
        if inner is None:
            return None
        return -inner[0], None if inner[1] is None else Neg(inner[1])
    if isinstance(e, Add):
        slope, constants = Fraction(0), []
        for t in e.terms:
            part = _linear(t, x)
            if part is None:
                return None
            slope += part[0]
            if part[1] is not None:
                constants.append(part[1])
        if not constants:
            return slope, None
        return slope, constants[0] if len(constants) == 1 else Add(tuple(constants))
    if isinstance(e, Mul):
        moving = [f for f in e.factors if not f.free_of(x)]
        if len(moving) != 1:
            return None
        k: Fraction | None = Fraction(1)
        for f in e.factors:
            if f.free_of(x):
                v = rational_value(f)
                k = None if v is None or k is None else k * v
        inner = _linear(moving[0], x)
        if k is None or inner is None:
            return None
        return k * inner[0], None if inner[1] is None else Mul((_number(k), inner[1]))
    if isinstance(e, Frac):
        k = rational_value(e.den)
        inner = _linear(e.num, x)
        if not k or inner is None:
            return None
        return inner[0] / k, None if inner[1] is None else Frac(inner[1], _number(k))
    return None


def _number(q: Fraction) -> Expr:
    if q.denominator == 1:
        return Int(q.numerator) if q >= 0 else Neg(Int(-q.numerator))
    r = Rat(abs(q.numerator), q.denominator)
    return r if q > 0 else Neg(r)


def _minus(a: Expr | None, b: Expr | None) -> Expr | None:
    if b is None:
        return a
    if a is None:
        return Neg(b)
    return Add((a, Neg(b)))


def _divided(e: Expr, k: Fraction) -> Expr:
    return e if k == 1 else Frac(e, _number(k))


def number_sign(d: Expr) -> tuple[int, bool] | None:
    """The sign of the number ``d`` and whether it was read at 50 digits."""
    q = rational_value(d)
    if q is not None:
        return _sign(q), False
    s = surd(d)
    if isinstance(s, tuple):
        return surd_sign(s, Fraction(0)), False
    value = _real_value(d)
    if value is None or abs(value) < SEPARATION:
        return None
    return (1 if value > 0 else -1), True


def _real_value(d: Expr) -> mpmath.mpf | None:
    with mpmath.workdps(DPS):
        v = mp_value(d, {})
        if v is None or not mpmath.isfinite(v):
            return None
        if abs(mpmath.im(v)) > SEPARATION:
            return None
        return mpmath.mpf(mpmath.re(v))


# -- roots -------------------------------------------------------------------------------------
class _Root:
    """The one root of the squarefree ``S`` in ``(lo, hi]``; ``exact`` once
    it is known to be rational."""

    def __init__(self, s: poly.Poly, seq: tuple[poly.Poly, ...], lo: Fraction, hi: Fraction):
        self.s, self.seq, self.lo, self.hi = s, seq, lo, hi
        self.exact: Fraction | None = hi if poly.value(s, hi) == 0 else None

    def bisect(self) -> None:
        mid = (self.lo + self.hi) / 2
        if _count(self.seq, self.lo, mid) == 1:
            self.hi = mid
        else:
            self.lo = mid
        if self.exact is None and poly.value(self.s, self.hi) == 0:
            self.exact = self.hi

    def sign_of(self, p: poly.Poly) -> int:
        """The sign of ``p`` at the root, exactly."""
        if self.exact is not None:
            return _sign(poly.value(p, self.exact))
        if not p:
            return 0
        if poly.degree(p) == 0:
            return _sign(p[0])
        g = poly.gcd(p, self.s)
        if poly.degree(g) >= 1 and poly.count_real_roots(g, self.lo, self.hi) == 1:
            return 0
        seq = poly.sturm_sequence(p)
        while _count(seq, self.lo, self.hi) > 0:
            self.bisect()
            if self.exact is not None:
                return _sign(poly.value(p, self.exact))
        return _sign(poly.value(p, self.hi))

    def is_root_of(self, z: poly.Poly) -> bool:
        """Is the root a root of ``z`` (``()``: of every number)?"""
        return not z or self.sign_of(z) == 0

    def value(self) -> mpmath.mpf:
        with mpmath.workdps(DPS):
            if self.exact is not None:
                return mpmath.mpf(self.exact.numerator) / self.exact.denominator
            while self.hi - self.lo > Fraction(1, 10**45):
                self.bisect()
                if self.exact is not None:
                    return mpmath.mpf(self.exact.numerator) / self.exact.denominator
            return mpmath.mpf(self.hi.numerator) / self.hi.denominator

    def show(self) -> str:
        if self.exact is not None:
            return f"x = {self.exact}"
        with mpmath.workdps(12):
            return f"x ≈ {mpmath.nstr(self.value(), 10)} (a root of a polynomial)"


def _count(seq: tuple[poly.Poly, ...], lo: Fraction, hi: Fraction) -> int:
    """Distinct real roots in ``(lo, hi]`` of the polynomial whose Sturm
    sequence is ``seq``."""

    def variations(t: Fraction) -> int:
        signs = [s for s in (_sign(poly.value(q, t)) for q in seq) if s]
        return sum(1 for a, b in pairwise(signs) if a != b)

    return variations(lo) - variations(hi)


def isolate(s: poly.Poly) -> list[_Root]:
    """The real roots of the squarefree ``s``, each in its own interval,
    in increasing order."""
    if poly.degree(s) < 1:
        return []
    lead = s[-1]
    bound = 1 + max(abs(c / lead) for c in s[:-1])
    seq = poly.sturm_sequence(s)
    out: list[_Root] = []
    stack = [(-bound, bound, _count(seq, -bound, bound))]
    while stack:
        lo, hi, n = stack.pop()
        if n == 0:
            continue
        if n == 1:
            out.append(_Root(s, seq, lo, hi))
            continue
        mid = (lo + hi) / 2
        left = _count(seq, lo, mid)
        stack.append((mid, hi, n - left))
        stack.append((lo, mid, left))
    rational = poly.rational_roots(s) or ()
    for r in out:
        for q in rational:
            if r.lo < q <= r.hi:
                r.exact = q
    return out


# -- the decision --------------------------------------------------------------------------------
def between_roots(p: poly.Poly) -> list[Fraction]:
    """One number in each open interval that the real roots of ``p`` leave:
    below them, between every two neighbours, above them."""
    roots = isolate(poly.squarefree(p)) if poly.degree(p) > 0 else []
    if not roots:
        return [Fraction(0)]
    out = [roots[0].lo - 1]
    for left, right in pairwise(roots):
        while left.hi >= right.lo:
            left.bisect()
            right.bisect()
        out.append((left.hi + right.lo) / 2)
    return [*out, roots[-1].hi + 1]


@dataclass(slots=True)
class _Place:
    """A critical point: a root of the polynomial, or a number placed by
    its value."""

    root: _Root | None
    number: Expr | None
    value: mpmath.mpf

    def show(self) -> str:
        if self.root is not None:
            return self.root.show()
        with mpmath.workdps(12):
            return f"x ≈ {mpmath.nstr(self.value, 10)}"


class _UndecidedError(Exception):
    """A truth value that cannot be found."""


class _Decision:
    def __init__(self, x: Sym, equal: Equal) -> None:
        self.x = x
        self.equal = equal
        self.numeric = False

    def run(self, a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> Verification | None:
        compiler = _Compiler(self.x)
        fa, fb = compiler.statement(a), compiler.statement(b)
        if fa is None or fb is None:
            return None
        kept: list[Formula] = []
        partial = False
        for c in conditions:
            f = compiler.statement(c)
            if f is None:
                partial = True  # ignored: a difference found may lie outside it
            else:
                kept.append(f)
        self.numeric = compiler.signs_numeric
        formulas = (fa, fb, *kept)
        try:
            places, numbers = self._places(formulas, compiler.numbers)
            return self._compare(fa, fb, kept, places, numbers, partial)
        except _UndecidedError:
            return None

    # critical points ---------------------------------------------------------------------
    def _places(
        self, formulas: tuple[Formula, ...], numbers: list[Expr]
    ) -> tuple[list[_Place], list[int]]:
        polys: list[poly.Poly] = []
        for f in formulas:
            for rel in _relations(f):
                polys.extend(self._critical(rel))
        kinds: list[Fraction | Surd | mpmath.mpf] = []
        for c in numbers:
            s = surd(c)
            if isinstance(s, Fraction):
                polys.append((-s, Fraction(1)))
                kinds.append(s)
            elif s is not None:
                polys.append(surd_polynomial(s))
                kinds.append(s)
            else:
                v = _real_value(c)
                if v is None:
                    raise _UndecidedError
                kinds.append(v)
        total = _squarefree_product(polys)
        roots = isolate(total) if total else []
        places = [_Place(r, None, mpmath.mpf(0)) for r in roots]
        where: list[int] = []
        numeric: list[tuple[int, mpmath.mpf]] = []
        for j, kind in enumerate(kinds):
            if isinstance(kind, Fraction):
                # ``kind`` is a root of ``total``: the root of the interval
                # holding it (the rational root search may skip it when the
                # numbers are large)
                found = next((i for i, r in enumerate(roots) if r.lo < kind <= r.hi), None)
                if found is None:
                    raise _UndecidedError
                roots[found].exact = kind
                where.append(found)
            elif isinstance(kind, tuple):
                found = next(
                    (
                        i
                        for i, r in enumerate(roots)
                        if surd_sign(kind, r.lo) > 0 and surd_sign(kind, r.hi) <= 0
                    ),
                    None,
                )
                if found is None:
                    raise _UndecidedError
                where.append(found)
            else:
                where.append(-1)
                numeric.append((j, kind))
        named: dict[int, list[Expr]] = {}  # the numbers each root is known to be
        for j, i in enumerate(where):
            if i >= 0:
                named.setdefault(i, []).append(numbers[j])
        for j, v in numeric:
            where[j] = self._place_numeric(numbers[j], v, places, named)
        return places, where

    def _critical(self, rel: _Relation) -> Iterator[poly.Poly]:
        for signs in _patterns(rel.absolute):
            for n in rel.absolute:
                assert isinstance(n, Apply)
                inner = read(n.args[0], self.x, signs)
                if inner is None:
                    raise _UndecidedError
                yield from inner  # where it changes sign, and where it is undefined
            left, right = read(rel.lhs, self.x, signs), read(rel.rhs, self.x, signs)
            if left is None or right is None:
                raise _UndecidedError
            yield from (left[1], left[2], right[1], right[2])
            yield poly.sub(poly.mul(left[0], right[1]), poly.mul(right[0], left[1]))

    def _place_numeric(
        self, c: Expr, v: mpmath.mpf, places: list[_Place], named: dict[int, list[Expr]]
    ) -> int:
        """Where the number ``c`` (value ``v``) stands among the places: the
        index of a root or of a number it is shown to equal, or a new place.
        A number that close to a root must be shown equal to a number the
        root is known to be (rational, or ``p + q\\sqrt{d}`` named in the
        statements)."""
        for i, p in enumerate(places):
            if p.root is not None:
                if abs(p.root.value() - v) >= SEPARATION:
                    continue
                known = list(named.get(i, []))
                if p.root.exact is not None:
                    known.append(_number(p.root.exact))
                if any(self.equal(c, k) in (VStatus.PASSED, VStatus.NUMERIC) for k in known):
                    return i
                raise _UndecidedError  # perhaps that root: not shown here
            if p.number is not None and abs(p.value - v) < SEPARATION:
                verdict = self.equal(c, p.number)
                if verdict in (VStatus.PASSED, VStatus.NUMERIC):
                    return i
                raise _UndecidedError
        places.append(_Place(None, c, v))
        return len(places) - 1

    # comparison ---------------------------------------------------------------------------
    def _compare(  # noqa: PLR0917 - the two statements, conditions and places
        self,
        fa: Formula,
        fb: Formula,
        conditions: list[Formula],
        places: list[_Place],
        where: list[int],
        partial: bool,
    ) -> Verification | None:
        order = list(range(len(places)))  # the roots come in increasing order
        if any(p.root is None for p in places):
            order.sort(key=lambda i: self._key(places[i]))
        rank = {i: n for n, i in enumerate(order)}
        position = [rank[w] for w in where]  # each number's rank
        ranked = [places[i] for i in order]
        if any(p.root is None for p in ranked) and (
            len(ranked) > 1 or _has_relation(fa, fb, *conditions)
        ):
            self.numeric = True  # a number placed by its value was ordered or evaluated
        for at in self._spots(ranked):
            truth = _Evaluator(self.x, at, position, self.equal)
            if not all(truth.of(c) for c in conditions):
                continue
            ta, tb = truth.of(fa), truth.of(fb)
            if ta != tb:
                if partial:
                    return None
                holding = "the first" if ta else "the second"
                return Verification(
                    VStatus.FAILED,
                    f"signs: at {at.show()} only {holding} statement holds",
                )
        status = VStatus.NUMERIC if self.numeric else VStatus.PASSED
        return Verification(
            status,
            f"signs: the same truth at the {len(ranked)} critical points and on the "
            f"{len(ranked) + 1} intervals between them",
        )

    @staticmethod
    def _key(p: _Place) -> mpmath.mpf:
        if p.root is None:
            return p.value
        return p.root.value()

    def _spots(self, ranked: list[_Place]) -> Iterator[_Spot]:
        """Each critical point, and a rational point in each interval."""
        if not ranked:
            yield _Spot(None, Fraction(0), 0)
            return
        yield _Spot(None, _below(ranked[0]), 0)
        for n, p in enumerate(ranked):
            yield _Spot(p, None, 2 * n + 1)
            if n + 1 < len(ranked):
                yield _Spot(None, _between(p, ranked[n + 1]), 2 * n + 2)
        yield _Spot(None, _above(ranked[-1]), 2 * len(ranked))


def _fraction(v: mpmath.mpf) -> Fraction:
    """The binary value of ``v``, exactly (``man_exp`` has no sign: the sign
    is read apart)."""
    with mpmath.workdps(DPS + 10):
        sign, man, exp, _ = mpmath.mpf(v)._mpf_
        value = Fraction(int(man)) * (Fraction(2) ** int(exp))
        return -value if sign else value


def _below(p: _Place) -> Fraction:
    if p.root is not None:
        return p.root.exact - 1 if p.root.exact is not None else simplest(p.root.lo - 1, p.root.lo)
    return Fraction(int(mpmath.floor(p.value)) - 1)


def _above(p: _Place) -> Fraction:
    if p.root is not None:
        return p.root.exact + 1 if p.root.exact is not None else simplest(p.root.hi, p.root.hi + 1)
    return Fraction(int(mpmath.ceil(p.value)) + 1)


def simplest(lo: Fraction, hi: Fraction) -> Fraction:
    """The rational number with the smallest denominator (then the
    smallest size) strictly between ``lo < hi``: a test point that reads
    well."""
    if lo < 0 < hi:
        return Fraction(0)
    if hi <= 0:
        return -_simplest_above(-hi, -lo)
    return _simplest_above(lo, hi)


def _simplest_above(lo: Fraction, hi: Fraction | None) -> Fraction:
    """As :func:`simplest` for ``0 <= lo < hi`` (``None``: no upper end)."""
    n = lo.numerator // lo.denominator
    if hi is None or n + 1 < hi:
        return Fraction(n + 1)
    low, high = lo - n, hi - n  # 0 <= low < high <= 1
    return n + 1 / _simplest_above(1 / high, None if low == 0 else 1 / low)


_BISECTIONS = range(400)
"""Bisections of a root's interval before a test point is given up (two
places this close are not told apart: the decision is left undecided)."""


def _narrow(root: _Root, done: Callable[[_Root], bool]) -> None:
    for _ in _BISECTIONS:
        if done(root):
            return
        root.bisect()
    raise _UndecidedError


def _between(left: _Place, right: _Place) -> Fraction:
    """A rational number strictly between two neighbouring places."""
    if left.root is not None and right.root is not None:
        a, b = left.root, right.root
        for _ in _BISECTIONS:
            if a.hi < b.lo:
                return simplest(a.hi, b.lo)
            a.bisect()
            b.bisect()
        raise _UndecidedError
    lo = _fraction(left.value) if left.root is None else left.root.hi
    hi = _fraction(right.value) if right.root is None else right.root.lo
    if left.root is not None:
        _narrow(left.root, lambda r: r.hi < hi)
        lo = left.root.hi
    if right.root is not None:
        _narrow(right.root, lambda r: lo < r.lo)
        hi = right.root.lo
    if not lo < hi:
        raise _UndecidedError
    return simplest(lo, hi)


@dataclass(frozen=True, slots=True)
class _Spot:
    """Where a truth value is found: a critical point (``place``), or the
    rational ``point`` in an interval; ``rank`` counts places and intervals
    from the left (intervals even, places odd)."""

    place: _Place | None
    point: Fraction | None
    rank: int

    def show(self) -> str:
        if self.place is not None:
            return self.place.show()
        return f"x = {self.point}"


class _Evaluator:
    def __init__(self, x: Sym, at: _Spot, position: list[int], equal: Equal) -> None:
        self.x, self.at, self.position, self.equal = x, at, position, equal

    def of(self, f: Formula) -> bool:
        if isinstance(f, _Constant):
            return f.value
        if isinstance(f, _Junction):
            values = (self.of(i) for i in f.items)
            return all(values) if f.all_of else any(values)
        if isinstance(f, _Point):
            here, there = self.at.rank, 2 * self.position[f.number] + 1
            return holds(f.rel, (here > there) - (here < there))
        return self._relation(f)

    def _relation(self, f: _Relation) -> bool:
        at = self.at
        point = at.point
        if at.place is not None and at.place.root is not None and at.place.root.exact is not None:
            point = at.place.root.exact
        if point is not None:
            left, right = exact_at(f.lhs, self.x, point), exact_at(f.rhs, self.x, point)
            if left is None or right is None:
                return False
            return holds(f.rel, _sign(left - right))
        assert at.place is not None
        if at.place.root is None:
            assert at.place.number is not None
            return self._at_number(f, at.place.number)
        return self._at_root(f, at.place.root)

    def _at_number(self, f: _Relation, c: Expr) -> bool:
        """At a number placed by its value: no root of the relation's
        polynomials is that close to it, so neither side is undefined there
        and their difference is not 0; its sign is read at 50 digits."""
        left, right = substitute(f.lhs, {self.x: c}), substitute(f.rhs, {self.x: c})
        found = number_sign(Add((left, Neg(right))))
        if found is None:
            raise _UndecidedError
        return holds(f.rel, found[0])

    def _at_root(self, f: _Relation, root: _Root) -> bool:
        signs: dict[Expr, int] = {}
        for n in f.absolute:
            assert isinstance(n, Apply)
            r = read(n.args[0], self.x, signs)
            if r is None:
                raise _UndecidedError
            if root.is_root_of(r[2]):
                return False
            signs[n] = 1 if root.sign_of(r[0]) * root.sign_of(r[1]) >= 0 else -1
        left, right = read(f.lhs, self.x, signs), read(f.rhs, self.x, signs)
        if left is None or right is None:
            raise _UndecidedError
        if root.is_root_of(left[2]) or root.is_root_of(right[2]):
            return False
        top = poly.sub(poly.mul(left[0], right[1]), poly.mul(right[0], left[1]))
        bottom = poly.mul(left[1], right[1])
        return holds(f.rel, root.sign_of(top) * root.sign_of(bottom))


def _relations(f: Formula) -> Iterator[_Relation]:
    if isinstance(f, _Relation):
        yield f
    elif isinstance(f, _Junction):
        for i in f.items:
            yield from _relations(i)


def _has_relation(*fs: Formula) -> bool:
    return any(True for f in fs for _ in _relations(f))


def _patterns(absolute: tuple[Expr, ...]) -> Iterator[dict[Expr, int]]:
    for choice in product((1, -1), repeat=len(absolute)):
        yield dict(zip(absolute, choice, strict=True))


def _squarefree_product(polys: list[poly.Poly]) -> poly.Poly:
    """The squarefree polynomial whose roots are the real and complex
    roots of all the nonconstant ``polys``; ``()`` when there are none."""
    total: poly.Poly = (Fraction(1),)
    for p in polys:
        if not p or poly.degree(p) < 1:
            continue
        q = poly.squarefree(p)
        total = poly.divide(poly.mul(total, q), poly.gcd(total, q))[0]
        if poly.degree(total) > MAX_TOTAL_DEGREE:
            raise _UndecidedError
    return total if poly.degree(total) >= 1 else ()


def decide(
    a: Expr,
    b: Expr,
    x: Sym,
    equal: Equal,
    conditions: tuple[Expr, ...] = (),
) -> Verification | None:
    """Do ``a`` and ``b`` have the same real solutions in ``x`` where the
    ``conditions`` hold? ``None`` when a statement is not of the kind read
    here (or a number cannot be placed); otherwise ``passed`` (``numeric``
    when a number was placed by its value) or ``failed`` with a witness.
    Conditions that are not of this kind are left out; a difference found
    then is not reported (it may lie where they do not hold)."""
    return _Decision(x, equal).run(a, b, conditions)


def readable(s: Expr, x: Sym) -> bool:
    """Is ``s`` a statement of the kind :func:`decide` reads?"""
    return _Compiler(x).statement(s) is not None


__all__ = [
    "FLIPPED",
    "RELATIONS",
    "decide",
    "exact_at",
    "holds",
    "isolate",
    "number_sign",
    "read",
    "readable",
    "simplest",
    "surd",
    "surd_sign",
]
