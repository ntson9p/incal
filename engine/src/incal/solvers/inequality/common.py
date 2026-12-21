r"""Helpers of the inequality methods: relations, sides read as
polynomials, the steps every method shares (dividing with the sign turned
around, interval notation) and solving the parts of an ``and`` or an
``or`` one by one. Exact and deterministic; a helper may refuse (``None``
or ``False``) but never guesses."""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    Add,
    And,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, is_polynomial, plain, polynomial
from incal.solvers.inequality import sets
from incal.solvers.inequality.forms import is_set_answer, set_form
from incal.solvers.integral.common import as_poly

Relation = Lt | Le | Gt | Ge | Ne
RELATIONS = (Lt, Le, Gt, Ge, Ne)

Solver = Callable[[Expr, Sym, Context], Derivation | None]
"""Solves a statement (an inequality, an equation, an ``and`` or ``or``)."""

TURNED: dict[type[Expr], type[Relation]] = {Lt: Gt, Gt: Lt, Le: Ge, Ge: Le, Ne: Ne}
"""The relation after both sides are multiplied by a negative number (or
read from right to left)."""


def is_inequality(e: Expr) -> bool:
    """``a < b``, ``a \\le b``, ``a > b``, ``a \\ge b`` or ``a \\ne b``."""
    return isinstance(e, RELATIONS)


def relation(e: Expr) -> type[Relation]:
    kind = type(e)
    assert kind in TURNED
    return TURNED[TURNED[kind]]


def holds(kind: type[Relation], a: Fraction, b: Fraction) -> bool:
    """Is ``a kind b`` true for two numbers?"""
    if kind is Lt:
        return a < b
    if kind is Le:
        return a <= b
    if kind is Gt:
        return a > b
    if kind is Ge:
        return a >= b
    return a != b


def sides(e: Relation, x: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """Both sides as polynomials in ``x`` with rational coefficients."""
    if not (is_polynomial(e.lhs, x) and is_polynomial(e.rhs, x)):
        return None
    left, right = as_poly(e.lhs, x), as_poly(e.rhs, x)
    if left is None or right is None:
        return None
    return left, right


def scaled(kind: type[Relation], a: Fraction) -> tuple[type[Relation], str, Param]:
    """Both sides divided by ``a ≠ 0``: the new relation, the message (dividing
    by a whole number, else multiplying by ``1/a``) and its number. A
    negative ``a`` turns the inequality around; ``≠`` stays as it is."""
    if a == -1:
        verb, c = "multiply", Fraction(-1)
    elif a.denominator == 1:
        verb, c = "divide", a
    else:
        verb, c = "multiply", 1 / a
    if kind is Ne:
        return kind, f"eq-{verb}", num(c)
    if a < 0:
        return TURNED[kind], f"ineq-{verb}-negative", num(c)
    return kind, f"ineq-{verb}-positive", num(c)


def to_intervals(s: Steps, x: Sym) -> bool:
    """End with the solutions in interval notation (``False`` when the
    statement reached is not a solved one)."""
    found = set_form(s.current, x)
    if found is None:
        return False
    if found != s.current:
        empty = found == In(x, EMPTY_SET) and not isinstance(s.current, In)
        key = "ineq-interval-empty" if empty else "ineq-interval"
        s.go(found, "ineq.interval", key, level=Level.MINOR)
    return True


def solve_parts(s: Steps, x: Sym, ctx: Context, solve: Solver) -> bool:
    """Solve each part of the current ``and`` or ``or`` on its own (one
    step for each, its sub-steps inside), then intersect or join the sets.
    ``False`` if a part cannot be solved."""
    whole = s.current
    assert isinstance(whole, (And, Or))
    items = list(whole.items)
    for i, item in enumerate(items):
        if is_set_answer(item, x):
            continue
        d = solve(item, x, ctx)
        if d is None or not is_set_answer(d.result, x) or not d.steps:
            return False
        new = [*items[:i], d.result, *items[i + 1 :]]
        before, after = type(whole)(tuple(items)), type(whole)(tuple(new))
        s.steps.append(
            Step(
                rule_id="ineq.solve_part",
                kind=StepKind.GROUP,
                level=Level.MAJOR,
                title=Msg.of("ineq-solve-part.title", {"part": item}),
                explanation=Msg.of("ineq-solve-part", {"part": item}),
                before=before,
                after=after,
                focus_before=((i,),),
                focus_after=((i,),),
                children=d.steps,
                cost=float(len(d.steps)),
            )
        )
        s.current, items = after, new
    found = [sets.from_answer(i, x) for i in items]
    known = [f for f in found if f is not None]
    if len(known) < len(found):
        return False
    both = isinstance(whole, And)
    combined = sets.intersect(known) if both else sets.unite(known)
    if combined is None:
        return False
    if len(items) > 1:
        rule, key = ("ineq.intersect", "ineq-intersect") if both else ("ineq.unite", "ineq-unite")
        s.go(sets.to_answer(combined, x), rule, key)
    else:
        s.current = items[0]
    return True


def isolate(
    s: Steps, goal: Relation, x: Sym, target: Callable[[Expr], bool], what: str
) -> tuple[Expr, poly.Poly, type[Relation]] | None:
    """Steps that leave ``T kind B`` from ``goal``, where ``T`` is the only
    node with ``x`` that ``target`` accepts, written as a term ``T``,
    ``-T`` or ``cT`` of one side, and the other terms are polynomials:
    ``(T, B, kind)``. Reading from right to left and dividing by a negative
    number turn the inequality around. ``what`` names the messages
    (``abs``, ``root``, ``power``, ``log``)."""
    found = [n for _, n in goal.walk() if target(n) and not n.free_of(x)]
    if len(found) != 1:
        return None
    t = found[0]
    kind = type(goal)
    lhs, rhs = goal.lhs, goal.rhs
    swapped = not any(n == t for _, n in lhs.walk())
    if swapped:
        lhs, rhs, kind = rhs, lhs, TURNED[kind]
    terms = lhs.terms if isinstance(lhs, Add) else (lhs,)
    at = [i for i, term in enumerate(terms) if any(n == t for _, n in term.walk())]
    if len(at) != 1:
        return None
    term = terms[at[0]]
    c = _coefficient(term, t)
    rest = tuple(other for i, other in enumerate(terms) if i != at[0])
    others = Add(rest) if len(rest) > 1 else rest[0] if rest else Int(0)
    if c is None or not (is_polynomial(others, x) and is_polynomial(rhs, x)):
        return None
    p, q = as_poly(others, x), as_poly(rhs, x)
    if p is None or q is None:
        return None
    if swapped:
        s.go(kind(lhs, rhs), "ineq.swap_sides", f"ineq-swap-sides-{what}", level=Level.MINOR)
    moved = poly.sub(q, p)
    if rest:
        s.go(kind(term, polynomial(moved, x)), "ineq.isolate", f"eq-isolate-{what}")
    elif not plain(rhs, x):
        s.go(
            kind(term, polynomial(moved, x)),
            "ineq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    b = poly.scale(moved, 1 / c)
    if c == 1 and term != t:  # written 1·T
        s.go(
            kind(t, polynomial(b, x)), "ineq.simplify_sides", "eq-simplify-sides", level=Level.MINOR
        )
    elif c != 1:
        kind, key, number = scaled(kind, c)
        s.go(kind(t, polynomial(b, x)), "ineq.divide", key, {"c": number})
    return t, b, kind


def _coefficient(term: Expr, t: Expr) -> Fraction | None:
    """``c`` for a term ``t``, ``-t``, ``c t`` or ``-c t`` (a rational ``c ≠ 0``)."""
    sign = Fraction(1)
    if isinstance(term, Neg):
        sign, term = Fraction(-1), term.arg
    if term == t:
        return sign
    if isinstance(term, Mul) and len(term.factors) == 2 and term.factors[1] == t:
        c = rational_value(term.factors[0])
        if c:
            return sign * c
    return None


def then_solve(s: Steps, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Solve the statement reached so far by the other methods."""
    if is_set_answer(s.current, x):
        return s.derivation()
    d = solve(s.current, x, ctx)
    if d is None or not is_set_answer(d.result, x):
        return None
    s.steps.extend(d.steps)
    s.current = d.result
    return s.derivation()


def from_equation(goal: Eq, d: Derivation, x: Sym) -> Derivation | None:
    """An equation's solution (``x = a or x = b``) in interval notation."""
    s = Steps(goal)
    s.steps.extend(d.steps)
    s.current = d.result
    return s.derivation() if to_intervals(s, x) else None
