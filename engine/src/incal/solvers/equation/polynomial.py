r"""Polynomial equations that are not a pure power (docs/06 §4): move every
term to the left, factor, and use the zero product; a quadratic that does
not factor over the rationals by the quadratic formula.

The steps, each only when it changes something:

1. multiply out and collect like terms on each side (``eq.simplify_sides``);
   swap the sides when only the right one has the unknown
   (``eq.swap_sides``);
2. move every term to the left (``eq.move_all``);
3. divide by the common factor of the coefficients, or multiply to clear
   fractions or to make the leading coefficient positive (``eq.divide``);
4. factor: take out the common power of ``x`` (``eq.factor_out``); from
   degree 3, take out rational roots one at a time (``eq.factor_root``);
   a quadratic, also one in ``x^2``, with rational roots by two numbers
   with the right product and sum (``eq.factor_quadratic``);
5. a product is 0 when one of its factors is (``eq.zero_product``);
6. solve each factor (``eq.solve_each``) with the methods of
   :func:`incal.solvers.equation.solve_equation`.

A quadratic with no rational root takes the quadratic formula instead
(``eq.quadratic_formula``, then ``eq.simplify_roots``); so does a
quadratic in ``x^2`` (``a x^4 + b x^2 + c``), whose two values of ``x^2``
are then solved by roots. An equation written as a product equal to 0
(``x(x-3)=0``) goes to the zero product directly.

A factor of degree 3 or more without a rational root (other than a
quadratic in ``x^2``) is not solved here: the whole equation is left to
the answer engines.

Factors are kept with integer coefficients, primitive, and a positive
leading coefficient (by Gauss's lemma the factors of such a polynomial
over the rationals can be taken so), so the product is the polynomial
itself, not a multiple of it.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import mul, num
from incal.ir.nodes import EMPTY_SET, REALS, Eq, Expr, In, Int, Mul, Neg, Or, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import (
    Steps,
    equation,
    is_polynomial,
    is_value,
    plain,
    polynomial,
    sides,
)
from incal.solvers.equation.values import formula_values, simplified_formula_values
from incal.solvers.integral.common import as_poly

Solver = Callable[[Eq, Sym, Context], Derivation | None]
"""Solves one equation (each factor's, after the zero product)."""

MAX_DEGREE = 12
"""Equations of a higher degree are left to the answer engines."""

X: poly.Poly = (Fraction(0), Fraction(1))


@dataclass(frozen=True, slots=True)
class Factor:
    """A factor ``p^power`` of the left side."""

    p: poly.Poly
    power: int = 1


def solve_polynomial(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for a polynomial equation of degree 2 to :data:`MAX_DEGREE`,
    or ``None`` when a factor of degree 3 or more is left that has no
    rational root."""
    s = Steps(goal)
    written = _written_factors(goal, x)
    if written is not None:
        _zero_product(s, [Eq(f, Int(0)) for f in written], power=len(written) == 1)
    else:
        factors = _prepare(s, goal, x)
        if factors is None:
            return None
        if len(factors) == 1 and factors[0].power == 1:
            r = factors[0].p
            if poly.degree(r) == 2:
                _formula(s, x, r)
                return s.derivation()
            if not _even_quartic(r):
                return None
            _formula_square(s, x, r)
            if isinstance(s.current, Or) and not solve_each(s, x, ctx, solve):
                return None
            return s.derivation()
        items = [_item(f, x) for f in factors]
        _zero_product(s, items, power=len(items) == 1)
    if not solve_each(s, x, ctx, solve):
        return None
    return s.derivation()


# -- a product written equal to 0 ---------------------------------------------------------
def _written_factors(goal: Eq, x: Sym) -> list[Expr] | None:
    """The factors with ``x`` of ``goal`` when it reads ``product = 0`` with
    at least two of them, or one raised to a power."""
    if rational_value(goal.rhs) != 0:
        return None
    lhs = goal.lhs.arg if isinstance(goal.lhs, Neg) else goal.lhs
    parts = lhs.factors if isinstance(lhs, Mul) else (lhs,) if isinstance(lhs, Pow) else None
    if parts is None:
        return None
    bases: list[Expr] = []
    powered = False
    for part in parts:
        base = part
        if isinstance(part, Pow):
            n = rational_value(part.exp)
            if n is None or n.denominator != 1 or n < 1:
                return None
            base, powered = part.base, powered or n > 1
        p = as_poly(base, x)
        if p is None or not p or not is_polynomial(base, x):
            return None
        if poly.degree(p) >= 1 and base not in bases:
            bases.append(base)
    if len(bases) >= 2 or (len(bases) == 1 and powered):
        return bases
    return None


# -- to "polynomial = 0", factored ---------------------------------------------------------
def _prepare(s: Steps, goal: Eq, x: Sym) -> list[Factor] | None:
    q = zero_form(s, goal, x, (2, MAX_DEGREE))
    return None if q is None else factorize(s, q, x)


def zero_form(s: Steps, goal: Eq, x: Sym, degrees: tuple[int, int]) -> poly.Poly | None:
    """Steps to ``q = 0`` for a polynomial equation whose degree is in the
    range ``degrees``: the sides multiplied out, every term moved to the
    left, and ``q`` with integer coefficients, primitive, and a positive
    leading coefficient. ``None`` (and no steps) for other equations."""
    found = sides(goal, x)
    if found is None:
        return None
    left, right = found
    p = poly.sub(left, right)
    if not degrees[0] <= poly.degree(p) <= degrees[1]:
        return None
    if not (plain(goal.lhs, x) and plain(goal.rhs, x)):
        s.go(equation(left, right, x), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
    if poly.degree(left) < 1 <= poly.degree(right):
        left, right = right, left
        p = poly.sub(left, right)
        s.go(equation(left, right, x), "eq.swap_sides", "eq-swap-sides", level=Level.MINOR)
    if right:
        current = s.current
        assert isinstance(current, Eq)
        message, term = "eq-subtract", current.rhs
        if poly.degree(right) == 0 and right[0] < 0:
            message, term = "eq-add", num(-right[0])
        elif isinstance(current.rhs, Neg):
            message, term = "eq-add", current.rhs.arg
        s.go(Eq(polynomial(p, x), Int(0)), "eq.move_all", message, {"term": term})
    q = tuple(Fraction(c) for c in poly.integer_coefficients(p))
    c = p[-1] / q[-1]
    if c != 1:
        params: dict[str, Param]
        if c == -1:
            message, params = "eq-multiply", {"c": num(Fraction(-1))}
        elif c.denominator == 1:
            message, params = "eq-divide", {"c": num(c)}
        else:
            message, params = "eq-multiply", {"c": num(1 / c)}
        s.go(Eq(polynomial(q, x), Int(0)), "eq.divide", message, params)
    return q


def factorize(
    s: Steps, q: poly.Poly, x: Sym, make: Callable[[Expr], Expr] | None = None
) -> list[Factor]:
    """Factor ``q`` (integer coefficients, primitive, positive leading
    coefficient), one step for each factor found. ``make`` writes the
    statement whose left side is ``q`` factored so far (``q = 0`` when not
    given; an inequality passes ``q < 0`` and the like)."""
    if make is None:
        make = _equals_zero
    factors = [Factor(q)]
    k = next(i for i, c in enumerate(q) if c)
    if k:
        rest = q[k:]
        factors = [Factor(X, k)] + ([Factor(rest)] if poly.degree(rest) > 0 else [])
        s.go(
            make(product(factors, x)),
            "eq.factor_out",
            "eq-factor-out",
            {"factor": factor_expr(Factor(X, k), x)},
        )
    last = factors[-1]
    if last.p == X:
        return factors
    r = last.p
    if poly.degree(r) >= 3 and not _even_quartic(r):
        while poly.degree(r) >= 3:
            roots = poly.rational_roots(r)
            if not roots:
                break
            rho = min(roots, key=lambda v: (abs(v), v < 0, v.denominator))
            linear = (Fraction(-rho.numerator), Fraction(rho.denominator))
            quotient, remainder = poly.divide(r, linear)
            assert not remainder
            factors = [*_with(factors[:-1], Factor(linear)), Factor(quotient)]
            key = "eq-factor-root" if r[-1] == 1 else "eq-factor-root-rational"
            s.go(
                make(product(factors, x)),
                "eq.factor_root",
                key,
                {
                    "x": x,
                    "root": num(rho),
                    "factor": polynomial(linear, x),
                    "quotient": polynomial(quotient, x),
                    "constant": num(r[0]),
                    "leading": num(r[-1]),
                },
            )
            r = quotient
    split = _split_quadratic(r, x)
    if split is not None:
        parts, key, params = split
        factors = factors[:-1]
        for f in parts:
            factors = _with(factors, f)
        s.go(make(product(factors, x)), "eq.factor_quadratic", key, params)
    return factors


def _equals_zero(e: Expr) -> Expr:
    return Eq(e, Int(0))


def _even_quartic(r: poly.Poly) -> bool:
    """``a x^4 + b x^2 + c``: a quadratic in ``x^2``."""
    return poly.degree(r) == 4 and r[1] == 0 and r[3] == 0


def _split_quadratic(r: poly.Poly, x: Sym) -> tuple[list[Factor], str, dict[str, Param]] | None:
    """``a u^2 + b u + c`` (``u = x`` or ``x^2``) as two factors when its
    roots are rational: by two numbers whose product is ``ac`` and whose
    sum is ``b``."""
    if poly.degree(r) == 2:
        e = 1
    elif _even_quartic(r):
        e = 2
    else:
        return None
    a, b, c = int(r[2 * e]), int(r[e]), int(r[0])
    d = b * b - 4 * a * c
    root_d = math.isqrt(d) if d >= 0 else -1
    if root_d * root_d != d:
        return None
    r1, r2 = Fraction(-b - root_d, 2 * a), Fraction(-b + root_d, 2 * a)

    def linear(rho: Fraction) -> poly.Poly:
        return poly.trim(
            [Fraction(-rho.numerator)] + [Fraction(0)] * (e - 1) + [Fraction(rho.denominator)]
        )

    parts = [Factor(linear(r1), 2)] if r1 == r2 else [Factor(linear(r1)), Factor(linear(r2))]
    if _expand(parts) != r:
        return None  # not reached for primitive r (Gauss's lemma); refuse rather than guess
    unknown: Expr = x if e == 1 else Pow(x, Int(2))
    if a == 1:
        p, q = -r1.numerator, -r2.numerator
        key = "eq-factor-sum-product"
    else:
        p, q = -r1.denominator * r2.numerator, -r2.denominator * r1.numerator
        key = "eq-factor-ac"
    params: dict[str, Param] = {
        "poly": polynomial(r, x),
        "factored": product(parts, x),
        "u": unknown,
        "product": num(a * c),
        "sum": num(b),
        "p": num(p),
        "q": num(q),
    }
    return parts, key if e == 1 else f"{key}-square", params


def _expand(factors: list[Factor]) -> poly.Poly:
    out: poly.Poly = (Fraction(1),)
    for f in factors:
        out = poly.mul(out, poly.power(f.p, f.power))
    return out


def _with(factors: list[Factor], new: Factor) -> list[Factor]:
    """``factors`` times ``new``: a repeated factor raises its power; ``x``
    comes first, then the linear factors by their root, then the others."""
    out = list(factors)
    for i, f in enumerate(out):
        if f.p == new.p:
            out[i] = Factor(f.p, f.power + new.power)
            return out

    def key(f: Factor) -> tuple[int, Fraction]:
        if f.p == X:
            return (0, Fraction(0))
        if poly.degree(f.p) == 1:
            return (1, -f.p[0] / f.p[1])
        return (2, Fraction(0))

    at = next((i for i, f in enumerate(out) if key(f) > key(new)), len(out))
    return [*out[:at], new, *out[at:]]


def factor_expr(f: Factor, x: Sym) -> Expr:
    """The factor as an expression: ``p`` or ``p^n``."""
    base = x if f.p == X else polynomial(f.p, x)
    return base if f.power == 1 else Pow(base, Int(f.power))


def product(factors: list[Factor], x: Sym) -> Expr:
    """The product of the factors, in their order."""
    return mul(*(factor_expr(f, x) for f in factors))


def _item(f: Factor, x: Sym) -> Eq:
    """The equation a factor gives: ``x = 0`` for a power of ``x``."""
    return Eq(x, Int(0)) if f.p == X else Eq(polynomial(f.p, x), Int(0))


# -- zero product, and each factor ------------------------------------------------------------
def _zero_product(s: Steps, items: list[Eq], *, power: bool) -> None:
    if power:
        s.go(items[0], "eq.zero_product", "eq-zero-power")
    else:
        s.go(Or(tuple(items)), "eq.zero_product", "eq-zero-product")


def solve_each(s: Steps, x: Sym, ctx: Context, solve: Solver) -> bool:
    """Solve the equations of the current ``or`` (or the one equation) one
    by one, each step shown on the whole statement; ``False`` if one cannot
    be solved."""
    start = s.current
    items: list[Expr] = list(start.items) if isinstance(start, Or) else [start]
    shown: list[Step] = []
    i = 0
    while i < len(items):
        item = items[i]
        if is_value(item, x):
            i += 1
            continue
        assert isinstance(item, Eq)
        d = solve(item, x, ctx)
        if d is None or not _is_answer(d.result, x):
            return False
        span = 1
        for st in d.steps:
            lifted = _lift(st, items, i, span, x)
            if lifted is None:
                return False
            shown.append(lifted[0])
            items, span = lifted[1], lifted[2]
        i += span
    unique = list(dict.fromkeys(items))
    final = _join(unique, x)
    if isinstance(start, Or) and shown:
        s.steps.append(
            Step(
                rule_id="eq.solve_each",
                kind=StepKind.GROUP,
                level=Level.MAJOR,
                title=Msg.of("eq-solve-each.title"),
                explanation=Msg.of("eq-solve-each"),
                before=start,
                after=_join(items, x),
                focus_before=((),),
                focus_after=((),),
                children=tuple(shown),
                cost=float(len(shown)),
            )
        )
    else:
        s.steps.extend(shown)
    s.current = _join(items, x)
    if len(unique) < len(items):
        s.go(final, "eq.same_solutions", "eq-same-solutions", level=Level.MINOR)
    return True


def _lift(
    st: Step, items: list[Expr], i: int, span: int, x: Sym
) -> tuple[Step, list[Expr], int] | None:
    """``st``, a step on the statement ``items[i : i + span]`` stand for,
    shown on the whole list: the new step, the new items and the new span.
    The sub-steps of a nested ``eq.solve_each`` lead from its start to its
    end, so they are shown on the whole list too."""
    spread = _spread(st.after, x)
    if spread is None:
        return None
    new = [*items[:i], *spread, *items[i + span :]]
    children = st.children
    if st.rule_id == "eq.solve_each":
        lifted: list[Step] = []
        inner, inner_span = items, span
        for child in st.children:
            found = _lift(child, inner, i, inner_span, x)
            if found is None:
                return None
            lifted.append(found[0])
            inner, inner_span = found[1], found[2]
        if inner != new:
            return None
        children = tuple(lifted)
    before, after = _join(items, x), _join(new, x)
    shown = replace(
        st,
        before=before,
        after=after,
        focus_before=_focus(before, i, span),
        focus_after=_focus(after, i, len(spread)),
        children=children,
    )
    return shown, new, len(spread)


def _is_answer(e: Expr, x: Sym) -> bool:
    items = e.items if isinstance(e, Or) else (e,)
    return e == In(x, EMPTY_SET) or all(is_value(i, x) for i in items)


def _spread(e: Expr, x: Sym) -> list[Expr] | None:
    """The items ``e`` puts in place of the equation it solves."""
    if isinstance(e, Or):
        return list(e.items)
    if e == In(x, EMPTY_SET):
        return []
    if e == In(x, REALS):
        return None
    return [e]


def _join(items: list[Expr], x: Sym) -> Expr:
    if not items:
        return In(x, EMPTY_SET)
    return items[0] if len(items) == 1 else Or(tuple(items))


def _focus(whole: Expr, start: int, length: int) -> tuple[tuple[int, ...], ...]:
    if isinstance(whole, Or) and length:
        return tuple((j,) for j in range(start, start + length))
    return ((),)


# -- the quadratic formula ----------------------------------------------------------------------
def _formula(s: Steps, x: Sym, r: poly.Poly) -> None:
    """``a x^2 + b x + c = 0`` with no rational root, by the formula."""
    a, b, c = int(r[2]), int(r[1]), int(r[0])
    d = b * b - 4 * a * c
    params: dict[str, Param] = {"x": x, "a": num(a), "b": num(b), "c": num(c), "d": num(d)}
    if d < 0:
        s.go(In(x, EMPTY_SET), "eq.quadratic_formula", "eq-no-real-root", params)
        return
    if d == 0:
        value = num(Fraction(-b, 2 * a))
        s.go(Eq(x, value), "eq.quadratic_formula", "eq-quadratic-formula-double", params)
        return
    v1, v2 = formula_values(a, b, d)
    s.go(Or((Eq(x, v1), Eq(x, v2))), "eq.quadratic_formula", "eq-quadratic-formula", params)
    w1, w2 = simplified_formula_values(a, b, d)
    if (w1, w2) != (v1, v2):
        simpler = Or((Eq(x, w1), Eq(x, w2)))
        s.go(simpler, "eq.simplify_roots", "eq-simplify-roots", level=Level.MINOR)


def _formula_square(s: Steps, x: Sym, r: poly.Poly) -> None:
    """``a x^4 + b x^2 + c = 0`` whose values of ``x^2`` are not rational:
    the quadratic formula for ``x^2``; the roots come after."""
    a, b, c = int(r[4]), int(r[2]), int(r[0])
    d = b * b - 4 * a * c
    square = Pow(x, Int(2))
    params: dict[str, Param] = {
        "x": x,
        "u": square,
        "a": num(a),
        "b": num(b),
        "c": num(c),
        "d": num(d),
    }
    if d < 0:
        s.go(In(x, EMPTY_SET), "eq.quadratic_formula", "eq-no-real-root-square", params)
        return
    u1, u2 = simplified_formula_values(a, b, d)
    values = Or((Eq(square, u1), Eq(square, u2)))
    s.go(values, "eq.quadratic_formula", "eq-quadratic-formula-square", params)
