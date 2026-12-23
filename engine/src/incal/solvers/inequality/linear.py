r"""Linear inequalities, solved like linear equations (docs/06 §4) except
that multiplying or dividing by a negative number turns the inequality
around.

The steps, each only when it changes something:

1. multiply out and collect like terms on each side
   (``ineq.simplify_sides``); subtract the terms of degree 2 or more that
   both sides share (``ineq.cancel``);
2. read the inequality from right to left when only the right side has
   the unknown (``ineq.swap_sides``: ``3 < x`` is ``x > 3``);
3. move the terms with the unknown to the left (``ineq.move_unknown``);
   when it cancels, the inequality left is true for every real number
   (``ineq.identity``) or for none (``ineq.contradiction``);
4. move the numbers to the right (``ineq.move_number``);
5. divide by the coefficient, turning the inequality around when it is
   negative (``ineq.divide``);
6. write the solutions in interval notation (``ineq.interval``).

A chain ``a < px + q \le b`` with numbers ``a``, ``b`` is solved on all
three parts at once (subtract ``q``, divide by ``p``). A side that is a
number other than a rational one (``2x + 1 < \ln 5``) is kept as it is.
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.algebra.simplify import CANCEL
from incal.algebra.terms import normalize
from incal.core.rules import Context
from incal.core.steps import Derivation, Level
from incal.ir.build import add, mul, num
from incal.ir.nodes import EMPTY_SET, REALS, And, Expr, Frac, In, Int, Neg, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.present.latex import is_chain
from incal.solvers.equation.common import Steps, coefficient, is_polynomial, plain, polynomial
from incal.solvers.inequality.common import (
    TURNED,
    Relation,
    Solver,
    holds,
    is_inequality,
    scaled,
    sides,
    to_intervals,
)
from incal.solvers.inequality.forms import is_number
from incal.solvers.integral.common import as_poly
from incal.verify.signs import number_sign


def solve_linear(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an inequality of degree at most 1 in ``x``, else ``None``."""
    if not is_inequality(goal):
        return None
    assert isinstance(goal, Relation)
    found = sides(goal, x)
    if found is None:
        return _constant_side(goal, x)
    left, right = found
    if poly.degree(poly.sub(left, right)) > 1:
        return None
    kind = type(goal)
    s = Steps(goal)

    def written(a: Fraction, b: Fraction, c: Fraction, d: Fraction) -> Expr:
        """``a x + b kind c x + d``."""
        return kind(polynomial(poly.trim([b, a]), x), polynomial(poly.trim([d, c]), x))

    if not (plain(goal.lhs, x) and plain(goal.rhs, x)):
        s.go(
            kind(polynomial(left, x), polynomial(right, x)),
            "ineq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    shared = poly.trim([c if i >= 2 else Fraction(0) for i, c in enumerate(left)])
    if shared:
        left, right = poly.sub(left, shared), poly.sub(right, shared)
        s.go(
            kind(polynomial(left, x), polynomial(right, x)),
            "ineq.cancel",
            "eq-cancel",
            {"term": polynomial(shared, x)},
        )
    a, b = coefficient(left, 1), coefficient(left, 0)
    c, d = coefficient(right, 1), coefficient(right, 0)
    if a == 0 and c != 0:
        a, b, c, d = c, d, a, b
        kind = TURNED[kind]
        s.go(written(a, b, c, d), "ineq.swap_sides", "ineq-swap-sides", level=Level.MINOR)
    if c != 0:
        term = mul(num(abs(c)), x) if abs(c) != 1 else x
        message = "eq-subtract" if c > 0 else "eq-add"
        a, c = a - c, Fraction(0)
        s.go(written(a, b, c, d), "ineq.move_unknown", message, {"term": term})
    return _finish(s, kind, (a, b, d), x)


def _finish(
    s: Steps, kind: type[Relation], numbers: tuple[Fraction, Fraction, Fraction], x: Sym
) -> Derivation | None:
    """From ``a x + b kind d``: the truth when ``a = 0``, else move ``b``,
    divide by ``a`` and write the interval."""
    a, b, d = numbers
    if a == 0:
        params = {"x": x, "statement": kind(num(b), num(d))}
        if holds(kind, b, d):
            s.go(In(x, REALS), "ineq.identity", "ineq-identity", params)
        else:
            s.go(In(x, EMPTY_SET), "ineq.contradiction", "ineq-contradiction", params)
        return s.derivation()
    unknown = polynomial((Fraction(0), a), x)
    if b != 0:
        s.go(
            kind(unknown, num(d - b)),
            "ineq.move_number",
            "eq-subtract" if b > 0 else "eq-add",
            {"term": num(abs(b))},
        )
    if a != 1:
        kind, key, c = scaled(kind, a)
        s.go(kind(x, num((d - b) / a)), "ineq.divide", key, {"c": c})
    return s.derivation() if to_intervals(s, x) else None


def _constant_side(goal: Relation, x: Sym) -> Derivation | None:
    """``a x + b kind K`` with rational ``a ≠ 0``, ``b`` and a real number
    ``K`` that is not rational (``2x + 1 < \\ln 5``)."""
    kind = type(goal)
    lhs, rhs = goal.lhs, goal.rhs
    s = Steps(goal)
    if lhs.free_of(x) and not rhs.free_of(x):
        lhs, rhs, kind = rhs, lhs, TURNED[kind]
        s.go(kind(lhs, rhs), "ineq.swap_sides", "ineq-swap-sides", level=Level.MINOR)
    if not is_number(rhs) or rational_value(rhs) is not None or not is_polynomial(lhs, x):
        return None
    p = as_poly(lhs, x)
    if p is None or poly.degree(p) != 1:
        return None
    a, b = p[1], p[0]
    unknown = polynomial((Fraction(0), a), x)
    if not plain(lhs, x):
        s.go(
            kind(polynomial(p, x), rhs),
            "ineq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    value = rhs
    if b != 0:
        value = add(rhs, num(-b))
        s.go(
            kind(unknown, value),
            "ineq.move_number",
            "eq-subtract" if b > 0 else "eq-add",
            {"term": num(abs(b))},
        )
    if a != 1:
        kind, key, c = scaled(kind, a)
        if a == -1:
            value = Neg(value)
        elif a.denominator == 1 and a > 0:
            value = Frac(value, num(a))
        elif a.denominator == 1:
            value = Neg(Frac(value, num(-a)))
        else:
            value = mul(num(1 / a), value)
        s.go(kind(x, value), "ineq.divide", key, {"c": c})
    return s.derivation() if to_intervals(s, x) else None


def solve_chain(goal: Expr, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for ``a < p x + q \\le b`` with rational ``a``, ``b``, ``p ≠ 0``
    and ``q`` (each relation ``<`` or ``\\le``, or both ``>`` or ``\\ge``)."""
    if not is_chain(goal):
        return None
    assert isinstance(goal, And)
    first, second = goal.items
    assert isinstance(first, Relation) and isinstance(second, Relation)
    lo, mid, hi = first.lhs, first.rhs, second.rhs
    ql, qh = rational_value(lo), rational_value(hi)
    p = as_poly(mid, x) if is_polynomial(mid, x) else None
    if ql is None or qh is None or p is None:
        return _chain_of_numbers(goal, x)
    if poly.degree(p) != 1:
        return None
    k1, k2 = type(first), type(second)

    def chain(low: Expr, middle: Expr, high: Expr) -> And:
        return And((k1(low, middle), k2(middle, high)))

    s = Steps(goal)
    if not plain(mid, x):
        s.go(
            chain(lo, polynomial(p, x), hi),
            "ineq.simplify_sides",
            "ineq-simplify-middle",
            level=Level.MINOR,
        )
    a, b = p[1], p[0]
    unknown = polynomial((Fraction(0), a), x)
    if b != 0:
        ql, qh = ql - b, qh - b
        key = "ineq-subtract-all" if b > 0 else "ineq-add-all"
        s.go(chain(num(ql), unknown, num(qh)), "ineq.move_number", key, {"term": num(abs(b))})
    if a != 1:
        new_k1, key, c = scaled(k1, a)
        k1, k2 = new_k1, TURNED[k2] if a < 0 else k2
        ql, qh = ql / a, qh / a
        key = key.replace("-positive", "-all-positive").replace("-negative", "-all-negative")
        s.go(chain(num(ql), x, num(qh)), "ineq.divide", key, {"c": c})
    return s.derivation() if to_intervals(s, x) else None


def _chain_of_numbers(goal: And, x: Sym) -> Derivation | None:
    """``-\\pi < x - \\pi < \\pi``: as :func:`solve_chain`, with real numbers
    other than the rational ones."""
    first, second = goal.items
    assert isinstance(first, Relation) and isinstance(second, Relation)
    low, mid, high = first.lhs, first.rhs, second.rhs
    b = normalize(substitute(mid, {x: Int(0)}), CANCEL)
    a = normalize(add(substitute(mid, {x: add(x, Int(1))}), Neg(mid)), CANCEL)
    line = normalize(add(mid, Neg(mul(a, x)), Neg(b)), CANCEL)
    signs = [number_sign(c) for c in (a, b)] if a.free_of(x) and b.free_of(x) else [None]
    if line != Int(0) or signs[0] is None or signs[0][0] == 0:
        return None
    if not (is_number(low) and is_number(high)):
        return None
    k1, k2 = type(first), type(second)
    s = Steps(goal)
    if b != Int(0):
        size, key = (b.arg, "ineq-add-all") if isinstance(b, Neg) else (b, "ineq-subtract-all")
        low, high = (normalize(add(e, Neg(b)), CANCEL) for e in (low, high))
        term = normalize(mul(a, x), CANCEL)
        s.go(And((k1(low, term), k2(term, high))), "ineq.move_number", key, {"term": size})
    if a != Int(1):
        turned = signs[0][0] < 0
        k1, k2 = (TURNED[k1], TURNED[k2]) if turned else (k1, k2)
        low, high = (normalize(Frac(e, a), CANCEL) for e in (low, high))
        key = f"ineq-divide-all-{'negative' if turned else 'positive'}"
        s.go(And((k1(low, x), k2(x, high))), "ineq.divide", key, {"c": a})
    return s.derivation() if to_intervals(s, x) else None
