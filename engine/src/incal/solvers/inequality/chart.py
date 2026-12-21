r"""Polynomial and rational inequalities by a sign chart (docs/06 §4).

The steps, each only when it changes something:

1. multiply out and collect like terms on each side
   (``ineq.simplify_sides``), or read the inequality from right to left
   (``ineq.swap_sides``);
2. move every term to the left, to compare it with 0 (``ineq.move_all``);
3. with the unknown in a denominator, write the left side as one fraction
   over the common denominator (``ineq.common_denominator``). It is not
   multiplied out: the sign of the denominator changes, and with it the
   direction of the inequality;
4. divide by the number that makes the coefficients of the polynomial (the
   numerator) whole with a positive leading one (``ineq.divide``, turning
   the inequality around for a negative number);
5. factor, as for equations: the common power of ``x``, rational roots,
   two numbers with the right product and sum (``eq.factor_*``); a
   fraction's numerator and denominator in one step
   (``ineq.factor_fraction``);
6. the sign chart (``ineq.sign_chart``): the left side can change sign
   only where a factor is 0. Those numbers split the line into intervals;
   one test number in each (a check step each) gives the sign there, and
   the intervals with the right sign, with the zeros for ``\le`` and
   ``\ge`` and without the zeros of the denominator, are the solutions,
   in interval notation. A factor of degree 2 or more has its zeros found
   as an equation (a check step with its steps).

A left side already written as a product, or as a fraction of products,
compared with 0 goes to the sign chart directly. A factor of degree 3 or
more whose zeros the equation methods do not find leaves the inequality to
the answer engines.
"""

from __future__ import annotations

import functools
import math
from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction

import mpmath

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import mul, num, sub
from incal.ir.nodes import (
    At,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.equation import solve_equation
from incal.solvers.equation.common import Steps, is_polynomial, plain, polynomial
from incal.solvers.equation.polynomial import Factor, factorize, product
from incal.solvers.inequality import sets
from incal.solvers.inequality.common import (
    TURNED,
    Relation,
    Solver,
    holds,
    is_inequality,
    scaled,
    sides,
)
from incal.solvers.inequality.sets import INF, NEG_INF
from incal.solvers.integral.common import as_poly, rewrite_step
from incal.verify.evaluate import mp_value
from incal.verify.relations import finite_values
from incal.verify.signs import exact_at, read, simplest

MAX_DEGREE = 12
"""Inequalities of a higher degree are left to the answer engines."""

MAX_POINTS = 24
"""At most this many zeros on one sign chart."""


def solve_by_signs(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for a polynomial inequality of degree 2 or more, or one with
    the unknown in a denominator; ``None`` when it is not one or a zero
    cannot be found."""
    if not is_inequality(goal):
        return None
    assert isinstance(goal, Relation)
    written = _written(goal, x)
    if written is not None:
        top, bottom = written
        return _chart(Steps(goal), top, bottom, x, ctx)
    found = sides(goal, x)
    if found is not None:
        return _polynomial(goal, found, x, ctx)
    return _rational(goal, x, ctx)


# -- a product or a fraction of products, compared with 0 -------------------------------------
def _written(goal: Relation, x: Sym) -> tuple[list[Factor], list[Factor]] | None:
    """The factors of the numerator and of the denominator of a left side
    written as a product (``x^2 (x - 1)``) or a fraction of products
    (``\\frac{x - 1}{(x + 2)^2}``) of polynomials, compared with 0."""
    if rational_value(goal.rhs) != 0:
        return None
    lhs = goal.lhs.arg if isinstance(goal.lhs, Neg) else goal.lhs
    top_expr, bottom_expr = (lhs.num, lhs.den) if isinstance(lhs, Frac) else (lhs, None)
    top = _product_factors(top_expr, x)
    if top is None:
        return None
    if bottom_expr is None:
        if len(top) < 2 and not any(f.power > 1 for f in top):
            return None  # one polynomial: multiply out and factor it
        return top, []
    bottom = _product_factors(bottom_expr, x)
    if bottom is None or not bottom:
        return None
    if any(poly.degree(f.p) >= 2 for f in top) and len(top) == 1 and top[0].power == 1:
        return None  # an unfactored numerator: factored in its own step
    return top, bottom


def _product_factors(e: Expr, x: Sym) -> list[Factor] | None:
    """The polynomial factors with ``x`` of a product of numbers and
    polynomials (powers with whole exponents allowed)."""
    parts = e.factors if isinstance(e, Mul) else (e,)
    out: list[Factor] = []
    for part in parts:
        base, power = part, 1
        if isinstance(part, Pow):
            n = rational_value(part.exp)
            if n is None or n.denominator != 1 or n < 1:
                return None
            base, power = part.base, int(n)
        if base.free_of(x):
            if rational_value(base) is None:
                return None
            continue
        if not is_polynomial(base, x):
            return None
        p = as_poly(base, x)
        if p is None or poly.degree(p) < 1:
            return None
        out.append(Factor(p, power))
    return out


# -- polynomials -----------------------------------------------------------------------------
def _polynomial(
    goal: Relation, found: tuple[poly.Poly, poly.Poly], x: Sym, ctx: Context
) -> Derivation | None:
    left, right = found
    p = poly.sub(left, right)
    if not 2 <= poly.degree(p) <= MAX_DEGREE:
        return None
    kind = type(goal)
    s = Steps(goal)
    if not (plain(goal.lhs, x) and plain(goal.rhs, x)):
        s.go(
            kind(polynomial(left, x), polynomial(right, x)),
            "ineq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    if poly.degree(left) < 1 <= poly.degree(right):
        left, right, kind = right, left, TURNED[kind]
        p = poly.sub(left, right)
        s.go(
            kind(polynomial(left, x), polynomial(right, x)),
            "ineq.swap_sides",
            "ineq-swap-sides",
            level=Level.MINOR,
        )
    if right:
        _move_all(s, kind, polynomial(p, x), right)
    q = tuple(Fraction(c) for c in poly.integer_coefficients(p))
    c = p[-1] / q[-1]
    if c != 1:
        kind, key, number = scaled(kind, c)
        s.go(kind(polynomial(q, x), Int(0)), "ineq.divide", key, {"c": number})
    final = kind

    def statement(e: Expr) -> Expr:
        return final(e, Int(0))

    factors = factorize(s, q, x, statement)
    return _chart(s, factors, [], x, ctx)


def _move_all(s: Steps, kind: type[Relation], new_lhs: Expr, right: poly.Poly) -> None:
    """``L kind R`` to ``L - R kind 0``."""
    current = s.current
    assert isinstance(current, Relation)
    key, term = "ineq-move-all", current.rhs
    if poly.degree(right) == 0 and right[0] < 0:
        key, term = "ineq-move-all-add", num(-right[0])
    elif isinstance(current.rhs, Neg):
        key, term = "ineq-move-all-add", current.rhs.arg
    s.go(kind(new_lhs, Int(0)), "ineq.move_all", key, {"term": term})


# -- the unknown in a denominator -------------------------------------------------------------
def _rational(goal: Relation, x: Sym, ctx: Context) -> Derivation | None:
    dens = _denominators(sub(goal.lhs, goal.rhs), x)
    if not dens:
        return None
    reading = read(sub(goal.lhs, goal.rhs), x, {})
    if reading is None:
        return None
    n0, d0, _ = reading
    polys = [p for _, p in dens]
    coprime = all(
        poly.degree(poly.gcd(a, b)) == 0 for i, a in enumerate(polys) for b in polys[i + 1 :]
    )
    if coprime:
        d_poly: poly.Poly = (Fraction(1),)
        for p in polys:
            d_poly = poly.mul(d_poly, p)
        d_expr = mul(*(e for e, _ in dens))
    else:
        d_poly = polys[0]
        for p in polys[1:]:
            d_poly, rest = poly.divide(poly.mul(d_poly, p), poly.gcd(d_poly, p))
            if rest:
                return None
        d_expr = polynomial(d_poly, x)
    n, rest = poly.divide(poly.mul(n0, d_poly), d0)
    if rest or not n or poly.degree(n) > MAX_DEGREE or poly.degree(d_poly) > MAX_DEGREE:
        return None
    kind = type(goal)
    s = Steps(goal)
    combined = Frac(polynomial(n, x), d_expr)
    if rational_value(goal.rhs) != 0:
        current = goal
        key, term = "ineq-move-all", current.rhs
        if isinstance(current.rhs, Neg):
            key, term = "ineq-move-all-add", current.rhs.arg
        elif (value := rational_value(current.rhs)) is not None and value < 0:
            key, term = "ineq-move-all-add", num(-value)
        s.go(kind(sub(goal.lhs, goal.rhs), Int(0)), "ineq.move_all", key, {"term": term})
    if not (
        isinstance(goal.lhs, Frac) and rational_value(goal.rhs) == 0 and goal.lhs.den == d_expr
    ):
        s.go(
            kind(combined, Int(0)),
            "ineq.common_denominator",
            "ineq-common-denominator",
            {"den": d_expr},
        )
    q = tuple(Fraction(c) for c in poly.integer_coefficients(n))
    c = n[-1] / q[-1]
    if c != 1:
        kind, key, number = scaled(kind, c)
        s.go(kind(Frac(polynomial(q, x), d_expr), Int(0)), "ineq.divide", key, {"c": number})
    top = _factors_of(q, x) if poly.degree(q) >= 1 else []
    d_content = Fraction(poly.integer_coefficients(d_poly)[-1]) / d_poly[-1]
    bottom = _factors_of(poly.scale(d_poly, d_content), x)
    top_expr = product(top, x) if top else num(q[0])
    bottom_expr = product(bottom, x)
    if d_content != 1:
        bottom_expr = mul(num(1 / d_content), bottom_expr)
    written = _product_factors(d_expr, x)
    if d_content == 1 and written is not None and _same_factors(written, bottom):
        bottom, bottom_expr = written, d_expr  # factored already: keep its order
    factored = kind(Frac(top_expr, bottom_expr), Int(0))
    if factored != s.current:
        s.go(factored, "ineq.factor_fraction", "ineq-factor-fraction")
    return _chart(s, top, bottom, x, ctx)


def _same_factors(a: list[Factor], b: list[Factor]) -> bool:
    """The same factors, in any order."""
    rest = list(b)
    for f in a:
        if f not in rest:
            return False
        rest.remove(f)
    return not rest


def _denominators(e: Expr, x: Sym) -> list[tuple[Expr, poly.Poly]] | None:
    """The denominators with ``x`` of ``e``, each once, as written and as
    polynomials; ``None`` when one is not a polynomial or ``e`` has
    anything but sums, products, quotients and whole powers."""
    out: list[tuple[Expr, poly.Poly]] = []

    def add_den(d: Expr) -> bool:
        if d.free_of(x):
            return True
        if not is_polynomial(d, x):
            return False
        p = as_poly(d, x)
        if p is None:
            return False
        if all(poly.trim(poly.sub(p, q)) for _, q in out):
            out.append((d, p))
        return True

    for _, node in e.walk():
        if isinstance(node, Frac):
            if not add_den(node.den):
                return None
        elif isinstance(node, Pow) and not node.free_of(x):
            n = rational_value(node.exp)
            if n is None or n.denominator != 1:
                return None
            if n < 0 and not add_den(node.base if n == -1 else Pow(node.base, Int(int(-n)))):
                return None
    return out


def _factors_of(q: poly.Poly, x: Sym) -> list[Factor]:
    """``q`` (whole coefficients, positive leading one) factored as for
    equations, its steps not shown."""
    return factorize(Steps(Eq(polynomial(q, x), Int(0))), q, x)


# -- the sign chart --------------------------------------------------------------------------
def _chart(
    s: Steps, top: Sequence[Factor], bottom: Sequence[Factor], x: Sym, ctx: Context
) -> Derivation | None:
    """From ``factored kind 0`` to the solutions, by the signs between the
    zeros of the factors."""
    current = s.current
    assert isinstance(current, Relation)
    kind, lhs = type(current), current.lhs
    notes: list[Step] = []
    zeros: list[Expr] = []
    poles: list[Expr] = []
    for factors, out in ((top, zeros), (bottom, poles)):
        for f in factors:
            found = _zeros(f.p, x, ctx)
            if found is None:
                return None
            values, note = found
            out.extend(values)
            if note is not None:
                notes.append(note)
    points = _ordered([*zeros, *poles])
    if points is None or len(points) > MAX_POINTS:
        return None
    is_pole = [any(sets.compare(p, q) == 0 for q in poles) for p in points]
    bounds = [NEG_INF, *points, INF]
    tests: list[Step] = []
    pieces: list[sets.RealSet] = []
    for i in range(len(bounds) - 1):
        lo, hi = bounds[i], bounds[i + 1]
        t = _between(lo, hi)
        if t is None:
            return None
        value = exact_at(lhs, x, t)
        if value is None or value == 0:
            return None
        if kind is not Ne:
            tests.append(_test(lhs, x, t, value, Interval(lo, hi, True, True)))
        if holds(kind, value, Fraction(0)):
            pieces.append((sets.Piece(lo, hi, False, False),))
        if i < len(points) and not is_pole[i] and holds(kind, Fraction(0), Fraction(0)):
            pieces.append(sets.point(points[i]))
    combined = sets.unite(pieces)
    if combined is None:
        return None
    answer = sets.to_answer(combined, x)
    params: dict[str, Param] = {"x": x}
    real_zeros = [p for p, pole in zip(points, is_pole, strict=True) if not pole]
    real_poles = [p for p, pole in zip(points, is_pole, strict=True) if pole]
    if not points:
        key = "ineq-sign-constant"
    elif real_poles:
        params["poles"] = _where(x, real_poles)
        key = f"ineq-sign-chart-poles-{_NAMES[kind]}"
        if real_zeros:
            key = f"ineq-sign-chart-fraction-{_NAMES[kind]}"
            params["zeros"] = _where(x, real_zeros)
    else:
        key = f"ineq-sign-chart-{_NAMES[kind]}"
        params["zeros"] = _where(x, real_zeros)
    step = rewrite_step("ineq.sign_chart", key, current, answer, params)
    s.steps.append(replace(step, children=(*notes, *tests)))
    s.current = answer
    return s.derivation()


_NAMES: dict[type[Expr], str] = {Lt: "lt", Le: "le", Gt: "gt", Ge: "ge", Ne: "ne"}


def _where(x: Sym, values: list[Expr]) -> Expr:
    """``x = a`` or ``x = a or x = b or …``."""
    items = tuple(Eq(x, v) for v in values)
    return items[0] if len(items) == 1 else Or(items)


def _zeros(p: poly.Poly, x: Sym, ctx: Context) -> tuple[list[Expr], Step | None] | None:
    """The real zeros of a factor, with a check step that finds them when
    it is of degree 2 or more (the equation's own steps)."""
    if poly.degree(p) == 1:
        return [num(-p[0] / p[1])], None
    equation = Eq(polynomial(p, x), Int(0))
    d = solve_equation(equation, x, ctx)
    if d is None:
        return None
    values = finite_values(d.result, x)
    if values is None:
        return None
    note = Step(
        rule_id="ineq.zeros",
        kind=StepKind.CHECK,
        level=Level.MINOR,
        title=Msg.of("ineq-zeros.title", {"poly": equation.lhs}),
        explanation=Msg.of("ineq-zeros", {"poly": equation.lhs}),
        before=equation,
        after=d.result,
        focus_before=((),),
        focus_after=((),),
        children=d.steps,
        cost=float(len(d.steps)),
    )
    return list(values), note


def _ordered(values: list[Expr]) -> list[Expr] | None:
    """The numbers from left to right, each once."""
    try:
        ordered = sorted(values, key=functools.cmp_to_key(sets.compare))
        out: list[Expr] = []
        for v in ordered:
            if not out or sets.compare(out[-1], v) != 0:
                out.append(v)
    except sets.UnorderedError:
        return None
    return out


def _between(lo: Expr, hi: Expr) -> Fraction | None:
    """A simple rational number strictly between two neighbouring points
    (``0`` when it is one)."""
    if lo == NEG_INF and hi == INF:
        return Fraction(0)
    if lo == NEG_INF:
        h = _approx(hi)
        t = None if h is None else (Fraction(0) if h > 0 else Fraction(math.ceil(h) - 1))
    elif hi == INF:
        low = _approx(lo)
        t = None if low is None else (Fraction(0) if low < 0 else Fraction(math.floor(low) + 1))
    else:
        low, h = _approx(lo), _approx(hi)
        if low is None or h is None:
            return None
        exact = rational_value(lo) is not None and rational_value(hi) is not None
        margin = Fraction(0) if exact else Fraction(1, 10**40)
        if not low + margin < h - margin:
            return None
        t = simplest(low + margin, h - margin)
    if t is None:
        return None
    try:
        inside = sets.compare(lo, num(t)) < 0 < sets.compare(hi, num(t))
    except sets.UnorderedError:
        return None
    return t if inside else None


def _approx(e: Expr) -> Fraction | None:
    """``e`` exactly when rational, else its value at 60 digits."""
    q = rational_value(e)
    if q is not None:
        return q
    with mpmath.workdps(60):
        v = mp_value(e, {})
        if v is None or mpmath.im(v) != 0:
            return None
        sign, man, exp, _ = mpmath.re(v)._mpf_
        value = Fraction(int(man)) * Fraction(2) ** int(exp)
        return -value if sign else value


def _test(lhs: Expr, x: Sym, t: Fraction, value: Fraction, cell: Interval) -> Step:
    """The check step ``lhs`` at ``x = t`` is ``value``."""
    key = "ineq-test-positive" if value > 0 else "ineq-test-negative"
    params: dict[str, Param] = {"x": x, "t": num(t), "value": num(value), "cell": cell}
    return Step(
        rule_id="ineq.test_point",
        kind=StepKind.CHECK,
        level=Level.MINOR,
        title=Msg.of(f"{key}.title", params),
        explanation=Msg.of(key, params),
        before=At(lhs, x, num(t)),
        after=num(value),
        focus_before=((),),
        focus_after=((),),
    )
