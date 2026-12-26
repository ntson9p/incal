r"""Functions of several variables (ADR-0018 §4 and §5, P4.9d-2), checked
from the verifier's own partial derivatives and the facts of verified
steps.

**Where.** A function of several variables is studied on all of ℝⁿ:
``f`` and its first and second partial derivatives (the verifier's own,
:func:`incal.verify.intervals.derivative`) must be defined at every
point, each condition a part needs holding for all real values by its
form (:func:`holds_everywhere`: ``x^2 + y^2 + 1 \ne 0``, ``e^u > 0``).
Then ``f`` is differentiable everywhere, and its critical points are the
solutions of ``∇f = 0``.

**Critical points.** The fact filed under :func:`gradient_key` (``f_x = 0
and f_y = 0``, the verifier's own partials, by the certificate that the
written ones equal them) states the solutions, verified by a chain of
system steps (:mod:`incal.verify.systems`). The points must be finitely
many and fully given.

**The second-derivative test** (Sylvester's criterion). At a critical
point the verifier's own Hessian ``H`` is evaluated and its leading
principal minors ``D_1, …, D_n`` signed (exactly where :class:`Numbers`
can, else to 50 digits): ``f`` has a local minimum when every ``D_k >
0``, a local maximum when ``(-1)^k D_k > 0`` for every ``k``, and a saddle
point when ``D_n \ne 0`` and neither holds (a nonsingular Hessian that is
not definite is indefinite). When ``D_n = 0`` the test does not decide,
and a claim about the point is ``unknown``.

**Global claims**, only when proven:

* *A quadratic with a definite Hessian.* When the verifier's own second
  partials are numbers, ``f`` is a quadratic polynomial; a positive
  (negative) definite ``H`` makes it strictly convex (concave), so its one
  critical point is where it takes its smallest (largest) value.
* *A polynomial that grows in every direction.* When ``f`` is a polynomial
  whose terms of the highest degree ``2k`` are ``c_1 x_1^{2k} + … + c_n
  x_n^{2k}`` with every ``c_i > 0`` (``< 0``), they are at least ``c |p|^{2k}``
  and outgrow the other terms, so ``f(p) \to +\infty`` (``-\infty``) as
  ``|p| \to \infty``: a continuous ``f`` then takes a smallest (largest)
  value, at a critical point, so at the critical points where it is
  smallest (largest). The verifier's reading of the polynomial is checked
  equal to ``f``.
* *No maximum (minimum)*: ``f`` tends to ``+\infty`` (``-\infty``) along a line
  through the origin, ``t \mapsto f(t u)`` for one of the directions of
  :data:`DIRECTIONS`, by the verifier's own numerical limit.

Values ``f(a, b) = v`` are checked by putting the point in.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import Final

import mpmath

from incal.algebra.terms import expand as expand_terms
from incal.algebra.terms import read_sum, write_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import mul, num, sub
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.present.text import to_text
from incal.verify.analysis import Definition, Facts, function_domain
from incal.verify.asymptotes import limit_of
from incal.verify.chart import Numbers
from incal.verify.intervals import UnsupportedError, derivative
from incal.verify.systems import _determinant, system_points

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
Point = tuple[Expr, ...]

_ORDER: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)

LINE_PARAMETER: Final = Sym("t")
"""The parameter of a line ``t \\mapsto f(t u)``."""


def line_parameter(d: Definition) -> Sym:
    """:data:`LINE_PARAMETER`, or another letter when ``t`` is a variable of
    ``f`` (``f(s, t)``: ``r``)."""
    names = {v.name for v in d.variables}
    return next(Sym(c) for c in ("t", "r", "w", "q") if c not in names)


def _worst(*statuses: VStatus) -> VStatus:
    return min(statuses, key=_ORDER.index)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


def _unknown(reason: str) -> Verification:
    return Verification(VStatus.UNKNOWN, reason)


def _failed(reason: str) -> Verification:
    return Verification(VStatus.FAILED, reason)


# -- conditions that always hold ---------------------------------------------------------
_POS, _NONNEG, _ZERO, _NONPOS, _NEG = "+", "0+", "0", "0-", "-"
_NEGATED: Final = {_POS: _NEG, _NONNEG: _NONPOS, _ZERO: _ZERO, _NONPOS: _NONNEG, _NEG: _POS}


def sign_class(e: Expr) -> str | None:
    """The sign ``e`` has for every real value of its letters, read off its
    form: ``+`` (positive), ``0+`` (not negative), ``0``, ``0-``, ``-``, or
    ``None`` when its form does not show one (``x^2 + 1``: ``+``;
    ``x - 1``: ``None``)."""
    v = rational_value(e)
    if v is not None:
        return _POS if v > 0 else _NEG if v < 0 else _ZERO
    if isinstance(e, Const):
        return _POS if e.kind in (ConstKind.PI, ConstKind.E, ConstKind.EULER) else None
    if isinstance(e, Neg):
        inner = sign_class(e.arg)
        return None if inner is None else _NEGATED[inner]
    if isinstance(e, Pow):
        return _power_class(e)
    if isinstance(e, Root):
        inner = sign_class(e.radicand)
        index = rational_value(e.index)
        if index is None or index.denominator != 1:
            return None
        if index.numerator % 2 == 0:
            return _POS if inner == _POS else _NONNEG
        return inner
    if isinstance(e, Apply) and len(e.args) == 1:
        inner = sign_class(e.args[0])
        if e.fn in ("exp", "cosh"):
            return _POS
        if e.fn == "abs":
            return _POS if inner in (_POS, _NEG) else _NONNEG
        return None
    if isinstance(e, Add):
        return _sum_class([sign_class(t) for t in e.terms])
    if isinstance(e, Mul):
        return _product_class([sign_class(f) for f in e.factors])
    if isinstance(e, Frac):
        den = sign_class(e.den)
        if den not in (_POS, _NEG):
            return None
        return _product_class([sign_class(e.num), den])
    return None


def _power_class(e: Pow) -> str | None:
    base = sign_class(e.base)
    k = rational_value(e.exp)
    if k is not None and k.denominator == 1:
        if k.numerator % 2 == 0:
            return _POS if base in (_POS, _NEG) else _NONNEG
        return base if k > 0 else (base if base in (_POS, _NEG) else None)
    return _POS if base == _POS else None


def _sum_class(parts: list[str | None]) -> str | None:
    if any(p is None for p in parts):
        return None
    if all(p in (_POS, _NONNEG, _ZERO) for p in parts):
        if _POS in parts:
            return _POS
        return _NONNEG if _NONNEG in parts else _ZERO
    if all(p in (_NEG, _NONPOS, _ZERO) for p in parts):
        if _NEG in parts:
            return _NEG
        return _NONPOS if _NONPOS in parts else _ZERO
    return None


def _product_class(parts: list[str | None]) -> str | None:
    if any(p is None for p in parts):
        return None
    if _ZERO in parts:
        return _ZERO
    negative = sum(p in (_NEG, _NONPOS) for p in parts) % 2 == 1
    strict = all(p in (_POS, _NEG) for p in parts)
    if negative:
        return _NEG if strict else _NONPOS
    return _POS if strict else _NONNEG


def holds_everywhere(c: Expr) -> bool:
    """A condition true for every real value of its letters, by the sign
    its form shows (``x^2 + y^2 + 1 \\ne 0``, ``e^{x} > 0``)."""
    if isinstance(c, (Ne, Gt, Ge)):
        s = sign_class(sub(c.lhs, c.rhs))
    elif isinstance(c, (Lt, Le)):
        s = sign_class(sub(c.rhs, c.lhs))
    else:
        return False
    if isinstance(c, Ne):
        return s in (_POS, _NEG)
    if isinstance(c, (Gt, Lt)):
        return s == _POS
    return s in (_POS, _NONNEG)


def never_zero(e: Expr) -> bool:
    """``e \\ne 0`` for every real value of its letters, by its form."""
    return sign_class(e) in (_POS, _NEG)


def nonzero_factors(e: Expr) -> tuple[Expr, tuple[Expr, ...]]:
    """``e = c_1 \\cdots c_k \\cdot r`` with each ``c_i`` never 0 (a number,
    ``e^u``, ``x^2 + 1``, ``1/(x^2 + 1)``): ``r`` and the ``c_i``, so that
    ``e = 0`` exactly where ``r = 0``. No factor is taken out unless one is
    not a number (``2y = 0`` stays for the system solver)."""
    negated = isinstance(e, Neg)
    inner = e.arg if isinstance(e, Neg) else e
    dropped: list[Expr] = [Int(-1)] if negated else []
    if isinstance(inner, Frac) and never_zero(inner.den):
        dropped.append(Frac(Int(1), inner.den))
        inner = inner.num
    factors = inner.factors if isinstance(inner, Mul) else (inner,)
    keep = [f for f in factors if not never_zero(f)]
    dropped.extend(f for f in factors if never_zero(f))
    if not keep or all(rational_value(c) is not None for c in dropped):
        return e, ()
    return (keep[0] if len(keep) == 1 else Mul(tuple(keep))), tuple(dropped)


def _equations(s: Expr) -> tuple[Expr, ...]:
    return s.items if isinstance(s, And) else (s,)


def nonzero_reduction_check(before: Expr, after: Expr, compare: Compare) -> Verification:
    """Each equation ``e = 0`` of the system ``before`` written ``r = 0`` in
    ``after``, ``e`` being ``r`` times factors that are never 0
    (:func:`nonzero_factors`): the two systems have the same solutions."""
    old, new = _equations(before), _equations(after)
    if len(old) != len(new):
        return _failed("not one equation for each")
    statuses: list[VStatus] = []
    for a, b in zip(old, new, strict=True):
        if not (isinstance(a, Eq) and isinstance(b, Eq) and a.rhs == Int(0) == b.rhs):
            return _failed("not equations e = 0")
        if a == b:
            continue
        rest, dropped = nonzero_factors(a.lhs)
        if not dropped or not all(never_zero(c) for c in dropped):
            return _failed(f"no factor of {to_text(a.lhs)} that is never 0")
        whole = compare(a.lhs, mul(*dropped, rest), ())
        same = compare(rest, b.lhs, ())
        if not (_ok(whole) and _ok(same)):
            return _failed(f"{to_text(b.lhs)} is not {to_text(a.lhs)} without its factors")
        statuses.extend((whole.status, same.status))
    return Verification(_worst(*statuses) if statuses else VStatus.PASSED, "factors never 0")


# -- partial derivatives ---------------------------------------------------------------------
def partial_key(d: Definition, path: Sequence[Sym]) -> Expr:
    """``f_x(x, y)`` (``path`` ``(x,)``), ``f_{xx}`` (``(x, x)``), ``f_{xy}``
    (``(x, y)``: ``x`` first): the key of a partial derivative fact."""
    e: Expr = d.call
    if len(path) == 2 and path[0] == path[1]:
        return Derivative(e, path[0], 2)
    for v in path:
        e = Derivative(e, v)
    return e


def own_partial(d: Definition, path: Sequence[Sym]) -> Expr | None:
    """The verifier's own partial derivative of the body along ``path``."""
    e = d.body
    try:
        for v in path:
            e = derivative(e, v)
    except UnsupportedError:
        return None
    return e


def key_path(e: Expr, d: Definition) -> tuple[Sym, ...] | None:
    """The variables of a partial derivative key (:func:`partial_key`), or
    ``None`` when ``e`` is not one."""
    path: list[Sym] = []
    while isinstance(e, Derivative):
        if e.var not in d.variables or e.order > 2:
            return None
        path[:0] = [e.var] * e.order
        e = e.expr
    if e != d.call or not path or len(d.variables) < 2:
        return None
    return tuple(path)


def gradient_key(d: Definition) -> Expr:
    """``f_x(x, y) = 0 and f_y(x, y) = 0``: the key of the critical-points
    fact."""
    return And(tuple(Eq(partial_key(d, (v,)), Int(0)) for v in d.variables))


def defined_everywhere(d: Definition) -> bool:
    """``f`` and its own first and second partials defined on all of ℝⁿ."""
    parts: list[Expr] = [d.body]
    for v in d.variables:
        first = own_partial(d, (v,))
        if first is None:
            return False
        parts.append(first)
        for w in d.variables:
            second = own_partial(d, (v, w))
            if second is None:
                return False
            parts.append(second)
    for e in parts:
        for v in d.variables:
            conditions = function_domain(e, v)
            if conditions is None or not all(holds_everywhere(c) for c in conditions):
                return False
    return True


# -- critical points -----------------------------------------------------------------------
def gradient_points(
    d: Definition, compare: Compare, facts: Facts
) -> tuple[list[Point], VStatus] | Verification:
    """The critical points (finitely many, each fully given) and the status
    of the fact they rest on."""
    if not defined_everywhere(d):
        return _unknown("f or a partial derivative is not defined everywhere")
    fact = facts.get(gradient_key(d))
    if fact is None or not _ok(fact.verification):
        return _unknown("no verified solutions of grad f = 0")
    points = system_points(fact.statement, d.variables)
    if points is None or any(v is None for p in points for v in p):
        return _unknown("the solutions of grad f = 0 are not finitely many points")
    return [tuple(v for v in p if v is not None) for p in points], fact.verification.status


def _same_point(p: Point, q: Point, n: Numbers) -> bool:
    return len(p) == len(q) and all(n.sign(a, b) == 0 for a, b in zip(p, q, strict=True))


def _same_points(a: list[Point], b: list[Point], n: Numbers) -> bool:
    if len(a) != len(b):
        return False
    used: list[int] = []
    for p in a:
        match = [i for i, q in enumerate(b) if i not in used and _same_point(p, q, n)]
        if not match:
            return False
        used.append(match[0])
    return True


def critical_check_several(
    answer: Expr, d: Definition, compare: Compare, facts: Facts
) -> Verification:
    """The answer of ``critical_points`` lists exactly the solutions of
    ``∇f = 0``."""
    found = gradient_points(d, compare, facts)
    if isinstance(found, Verification):
        return found
    expected, status = found
    claimed = system_points(answer, d.variables)
    if claimed is None or any(v is None for p in claimed for v in p):
        return _failed("the critical points are written as points")
    n = Numbers(compare)
    points = [tuple(v for v in p if v is not None) for p in claimed]
    if not _same_points(points, expected, n):
        return _failed(f"grad f = 0 has {len(expected)} solution(s), not those listed")
    final = _worst(status, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(final, f"the {len(expected)} solution(s) of grad f = 0")


# -- the second-derivative test -------------------------------------------------------------
def hessian(d: Definition) -> list[list[Expr]] | None:
    """The verifier's own Hessian of ``f``."""
    rows: list[list[Expr]] = []
    for v in d.variables:
        row: list[Expr] = []
        for w in d.variables:
            e = own_partial(d, (v, w))
            if e is None:
                return None
            row.append(e)
        rows.append(row)
    return rows


def leading_minors(m: Sequence[Sequence[Expr]]) -> list[Expr]:
    """``D_1, …, D_n``: the determinants of the top-left ``k × k`` blocks."""
    return [_determinant([list(r[:k]) for r in m[:k]]) for k in range(1, len(m) + 1)]


def classify(h: Sequence[Sequence[Expr]], n: Numbers) -> str | None:
    """``min``, ``max`` or ``saddle`` by the signs of the leading principal
    minors of a Hessian of numbers; ``None`` when it is singular or a sign
    is not decided."""
    signs: list[int] = []
    for minor in leading_minors(h):
        s = n.sign(minor, Int(0))
        if s is None:
            return None
        signs.append(s)
    if signs[-1] == 0:
        return None
    if all(s > 0 for s in signs):
        return "min"
    if all(s == (-1) ** (k + 1) for k, s in enumerate(signs)):
        return "max"
    return "saddle"


def kind_at(d: Definition, point: Point, n: Numbers) -> str | None:
    """The test's verdict at a point."""
    h = hessian(d)
    if h is None:
        return None
    mapping: dict[Expr, Expr] = dict(zip(d.variables, point, strict=True))
    return classify([[substitute(e, mapping) for e in row] for row in h], n)


_KINDS: Final = {"local_max": "max", "local_min": "min", "saddle": "saddle"}


def _value_ok(
    item: Expr, d: Definition, compare: Compare, word: str
) -> tuple[Point, VStatus] | Verification:
    """``f(a, b) = v``: the point and the status of ``f(a, b) = v``."""
    if not (
        isinstance(item, Eq)
        and isinstance(item.lhs, Apply)
        and item.lhs.fn == d.name
        and len(item.lhs.args) == len(d.variables)
    ):
        return _failed(f"a {word} is written f(a, b) = v")
    v = compare(d.at(*item.lhs.args), item.rhs, ())
    if not _ok(v):
        return _failed(f"f at the point is not {to_text(item.rhs)}")
    return tuple(item.lhs.args), v.status


def local_check_several(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``\\text{local maximum: } f(a, b) = v, …``, ``local_min`` or
    ``\\text{saddle point: } (a, b), …``: exactly the critical points the
    second-derivative test gives that verdict, with the values of ``f``."""
    found = gradient_points(d, compare, facts)
    if isinstance(found, Verification):
        return found
    points, status = found
    n = Numbers(compare)
    expected: list[Point] = []
    for p in points:
        verdict = kind_at(d, p, n)
        if verdict is None:
            return _unknown(f"the second-derivative test does not decide at {_text(p)}")
        if verdict == _KINDS[c.kind]:
            expected.append(p)
    claimed: list[Point] = []
    statuses = [status]
    for item in c.items:
        if c.kind == "saddle":
            if not (isinstance(item, Tuple) and len(item.items) == len(d.variables)):
                return _failed("a saddle point is written (a, b)")
            claimed.append(tuple(item.items))
            continue
        got = _value_ok(item, d, compare, c.kind)
        if isinstance(got, Verification):
            return got
        claimed.append(got[0])
        statuses.append(got[1])
    if not _same_points(claimed, expected, n):
        return _failed(f"the test gives {len(expected)} such point(s), not those listed")
    final = _worst(*statuses, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    word = {"local_max": "local maxima", "local_min": "local minima", "saddle": "saddle points"}
    return Verification(
        final,
        f"the {word[c.kind]} by the second-derivative test at the {len(points)} critical point(s)",
    )


def _text(p: Point) -> str:
    return "(" + ", ".join(to_text(v) for v in p) + ")"


# -- global claims --------------------------------------------------------------------------
def _constant_hessian(d: Definition) -> list[list[Expr]] | None:
    h = hessian(d)
    if h is None or any(e.free_symbols() for row in h for e in row):
        return None
    return h


def leading_part(d: Definition, compare: Compare) -> tuple[Expr, int] | None:
    """The terms of the highest degree ``2k`` of a polynomial ``f`` when they
    are ``c_1 x_1^{2k} + … + c_n x_n^{2k}`` with every ``c_i`` of one sign,
    and that sign; ``None`` otherwise. The reading of ``f`` as a polynomial
    is checked equal to ``f``."""
    terms = read_sum(expand_terms(d.body))
    if not terms:
        return None
    degrees: list[int] = []
    for t in terms:
        k = 0
        for base, exp in t.factors:
            if not (isinstance(base, Sym) and base in d.variables):
                return None
            if not (isinstance(exp, Fraction) and exp.denominator == 1 and exp > 0):
                return None
            k += exp.numerator
        degrees.append(k)
    top = max(degrees)
    if top < 2 or top % 2:
        return None
    leading = [t for t, k in zip(terms, degrees, strict=True) if k == top]
    if len(leading) != len(d.variables):
        return None
    covered: list[str] = []
    signs: set[bool] = set()
    for t in leading:
        if len(t.factors) != 1:
            return None
        base = t.factors[0][0]
        assert isinstance(base, Sym)
        covered.append(base.name)
        signs.add(t.coef > 0)
    if sorted(covered) != sorted(v.name for v in d.variables) or len(signs) != 1:
        return None
    if not _ok(compare(write_sum(terms), d.body, ())):
        return None
    return write_sum(leading), 1 if signs.pop() else -1


def growth(d: Definition, compare: Compare) -> int | None:
    """``1`` when ``f(p) \\to +\\infty`` as ``|p| \\to \\infty`` by the form of
    its terms of the highest degree (:func:`leading_part`), ``-1`` for
    ``-\\infty``, ``None`` when that form does not show it."""
    found = leading_part(d, compare)
    return None if found is None else found[1]


DIRECTIONS: Final[dict[int, tuple[tuple[int, ...], ...]]] = {
    1: ((1,),),
    2: ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1)),
    3: (
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (1, 1, 0),
        (1, 0, 1),
        (0, 1, 1),
        (1, -1, 0),
        (1, 0, -1),
        (0, 1, -1),
        (1, 1, 1),
    ),
}
"""The directions ``u`` of the lines ``t \\mapsto f(t u)`` along which ``f``
is followed to show it has no maximum (minimum), both ways."""


def line_body(d: Definition, u: Sequence[int], t: Sym = LINE_PARAMETER) -> Expr:
    """``f(t u)``: each variable replaced by its multiple of ``t``."""
    return substitute(d.body, dict(zip(d.variables, line_point(u, t), strict=True)))


def line_point(u: Sequence[int], t: Sym = LINE_PARAMETER) -> Point:
    """``t u``: ``(t, 0)``, ``(-t, 2t)``."""
    return tuple(
        Int(0) if k == 0 else t if k == 1 else Neg(t) if k == -1 else mul(num(k), t) for k in u
    )


def unbounded_along_a_line(d: Definition, sign: int, facts: Facts) -> Verification | None:
    """A line along which ``f`` tends to ``+\\infty`` (``sign`` 1) or
    ``-\\infty``, by the verifier's own limits; ``None`` when none of
    :data:`DIRECTIONS` shows it."""
    t = line_parameter(d)
    for u in DIRECTIONS.get(len(d.variables), ()):
        for way in (1, -1):
            direction = tuple(way * k for k in u)
            body = line_body(d, direction, t)
            found = limit_of(body, t, _INF, None, facts)
            if found is None or found.value is None:
                continue
            with mpmath.workdps(30):
                hit = bool(mpmath.isinf(found.value)) and (found.value > 0) == (sign > 0)
            if hit:
                where = ", ".join(str(k) for k in direction)
                return Verification(
                    found.status, f"f(t({where})) tends to {'+' if sign > 0 else '-'}infinity"
                )
    return None


_INF: Final = Const(ConstKind.INF)


QUADRATIC: Final = "a quadratic with a definite Hessian"
GROWTH: Final = "a polynomial that grows in every direction"


def global_proof(d: Definition, sign: int, compare: Compare, n: Numbers) -> str | None:
    """Why ``f`` takes a largest (``sign`` 1) or smallest value on ℝⁿ, at a
    critical point: :data:`QUADRATIC` (its own Hessian is a definite matrix
    of numbers of that sign), :data:`GROWTH` (:func:`leading_part`); ``None``
    when neither shows it."""
    h = _constant_hessian(d)
    if h is not None and classify(h, n) == ("max" if sign > 0 else "min"):
        return QUADRATIC
    if growth(d, compare) == -sign:
        return GROWTH
    return None


def extreme_check_several(c: Claim, d: Definition, compare: Compare, facts: Facts) -> Verification:
    """``\\text{maximum: } f(a, b) = v`` (or ``minimum``) on ℝⁿ, proven
    global (see the module), or ``\\text{no maximum}`` by a line."""
    sign = 1 if c.kind == "maximum" else -1
    word = c.kind
    if not defined_everywhere(d):
        return _unknown("f or a partial derivative is not defined everywhere")
    n = Numbers(compare)
    proof = global_proof(d, sign, compare, n)
    line = None if proof is not None else unbounded_along_a_line(d, sign, facts)
    if not c.items:
        if proof is not None:
            return _failed(f"f has a {word}: {proof}")
        return line if line is not None else _unknown(f"no {word} not shown")
    if line is not None:
        return _failed(f"f has no {word}: {line.method}")
    found = gradient_points(d, compare, facts)
    if isinstance(found, Verification):
        return found
    points, status = found
    if proof is None:
        return _unknown(f"not shown to be the {word} on all of R^n")
    if proof == QUADRATIC:
        expected, how = points, proof
    else:
        values = [d.at(*p) for p in points]
        if not values:
            return _failed(f"f takes a {word} at a critical point, and has none")
        best = values[0]
        for v in values[1:]:
            s = n.sign(v, best)
            if s is None:
                return _unknown("the values at the critical points are not told apart")
            if sign * s > 0:
                best = v
        expected = [p for p, v in zip(points, values, strict=True) if n.sign(v, best) == 0]
        how = proof
    claimed: list[Point] = []
    statuses = [status]
    for item in c.items:
        got = _value_ok(item, d, compare, word)
        if isinstance(got, Verification):
            return got
        claimed.append(got[0])
        statuses.append(got[1])
    if not _same_points(claimed, expected, n):
        return _failed(f"the {word} is taken at {len(expected)} point(s), not those listed")
    final = _worst(*statuses, VStatus.NUMERIC if n.numeric else VStatus.PASSED)
    return Verification(final, f"the {word} on R^n: {how}")


SEVERAL_CLAIMS: Final[dict[str, Callable[[Claim, Definition, Compare, Facts], Verification]]] = {
    "local_max": local_check_several,
    "local_min": local_check_several,
    "saddle": local_check_several,
    "maximum": extreme_check_several,
    "minimum": extreme_check_several,
}
"""The certificates of the claims about a function of several variables."""

__all__ = [
    "DIRECTIONS",
    "GROWTH",
    "LINE_PARAMETER",
    "QUADRATIC",
    "SEVERAL_CLAIMS",
    "classify",
    "critical_check_several",
    "defined_everywhere",
    "extreme_check_several",
    "global_proof",
    "gradient_key",
    "gradient_points",
    "growth",
    "hessian",
    "holds_everywhere",
    "key_path",
    "kind_at",
    "leading_minors",
    "leading_part",
    "line_body",
    "line_parameter",
    "line_point",
    "local_check_several",
    "never_zero",
    "nonzero_factors",
    "nonzero_reduction_check",
    "own_partial",
    "partial_key",
    "sign_class",
    "unbounded_along_a_line",
]
