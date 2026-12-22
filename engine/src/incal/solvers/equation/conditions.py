r"""Solving an equation under conditions, then checking the candidates
(ADR-0017 §3).

Clearing denominators, squaring an even root and splitting an absolute
value keep the solutions only together with a condition: ``x \neq a``
where a denominator is 0, ``B \geq 0`` for ``\sqrt{A} = B``, ``B \geq 0``
for ``|u| = B``. The statement is then ``E \text{ and } C``:

1. ``E`` is solved by the usual methods; each of their steps is shown on
   the whole statement, with ``C`` carried along unchanged;
2. each solution of ``E`` (a *candidate*) is tested in ``C``, exactly or
   at 50 digits, and those that fail it are rejected
   (``eq.check_candidates``). When ``E`` has no solution, neither has the
   statement, and there is nothing to test.

Steps on ``E`` that are wrapped this way are checked by the verifier under
``C`` (:mod:`incal.verify.relations`, "structure"); the last step by
"candidates checked".
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction

import mpmath

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Eq,
    Expr,
    FiniteSet,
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
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps, is_polynomial, is_solved, plain, polynomial
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.integral.common import as_poly
from incal.verify.evaluate import mp_value
from incal.verify.relations import finite_values, holds_at

Solver = Callable[[Eq, Sym, Context], Derivation | None]
"""Solves one equation (:func:`incal.solvers.equation.solve_equation`)."""

Solve = Callable[[Expr, Sym, Context], Derivation | None]
"""Solves an equation or an ``or`` of equations."""


def under(conditions: tuple[Expr, ...], statement: Expr) -> Expr:
    """``statement and conditions`` (``statement`` alone without any); the
    items of a ``statement`` that is an ``and`` come first, flattened."""
    if not conditions:
        return statement
    if isinstance(statement, And):
        return And((*statement.items, *conditions))
    return And((statement, *conditions))


def finish(
    s: Steps,
    statement: Expr,
    conditions: tuple[Expr, ...],
    x: Sym,
    ctx: Context,
    *,
    solve: Solve,
) -> bool:
    """Solve ``statement`` (the current statement is ``statement and
    conditions``), then keep the candidates that satisfy the conditions.
    ``False`` when it is not solved, every real number solves it, or a
    condition cannot be decided at a candidate."""
    inner = solve(statement, x, ctx)
    if inner is None:
        return False
    values = finite_values(inner.result, x)
    if values is None:
        return False  # x ∈ ℝ, or not solved: an answer here would need a set
    steps = list(inner.steps)
    if not conditions:
        s.steps.extend(steps)
        s.current = inner.result
        return True
    for i, st in enumerate(steps):
        last = i == len(steps) - 1
        shown = wrap(st, conditions)
        if last and not values:
            shown = replace(shown, after=In(x, EMPTY_SET), focus_after=((),))
        s.steps.append(shown)
    if not values:
        s.current = In(x, EMPTY_SET)
        return True
    s.current = under(conditions, inner.result)
    return check(s, values, conditions, x)


def wrap(st: Step, conditions: tuple[Expr, ...]) -> Step:
    """``st`` shown on ``· and conditions``."""
    return replace(
        st,
        before=under(conditions, st.before),
        after=under(conditions, st.after),
        focus_before=_inside(st.before, st.focus_before),
        focus_after=_inside(st.after, st.focus_after),
        children=tuple(wrap(c, conditions) for c in st.children),
    )


def _inside(statement: Expr, paths: tuple[tuple[int, ...], ...]) -> tuple[tuple[int, ...], ...]:
    """Focus paths in ``statement`` as paths in ``under(…, statement)``: an
    ``and`` keeps its places (it is flattened in front), anything else is
    item 0."""
    if isinstance(statement, And):
        return paths
    return tuple((0, *p) for p in paths)


def check(s: Steps, values: tuple[Expr, ...], conditions: tuple[Expr, ...], x: Sym) -> bool:
    """The step from ``(x = a_1 or …) and conditions`` to the ``a_i`` that
    satisfy the conditions; ``False`` if one cannot be decided."""
    kept: list[Expr] = []
    rejected: list[Expr] = []
    for v in values:
        holds = [_holds(c, x, v) for c in conditions]
        if any(h is None for h in holds):
            return False
        (kept if all(holds) else rejected).append(v)
    condition = conditions[0] if len(conditions) == 1 else And(conditions)
    params: dict[str, Param] = {"x": x, "condition": condition}
    if not rejected:
        key = "eq-check-kept-one" if len(kept) == 1 else "eq-check-kept"
    else:
        if len(rejected) == 1:
            params["value"] = rejected[0]
        else:
            params["values"] = FiniteSet(tuple(rejected))
        key = "eq-check-" + ("rejected" if kept else "empty")
        key += "-one" if len(rejected) == 1 else "-many"
    s.go(answer(kept, x), "eq.check_candidates", key, params, level=Level.MAJOR)
    return True


def _holds(c: Expr, x: Sym, v: Expr) -> bool | None:
    """Is the condition ``c`` true at ``x = v``? A condition holds only where
    its sides are defined, so it is false where one is not."""
    found = holds_at(c, x, v)
    if found is not None or not isinstance(c, (Ne, Ge, Gt, Le, Lt, Eq)):
        return found
    for side in (c.lhs, c.rhs):
        if not _defined(substitute(side, {x: v})):
            return False
    return None


def _defined(e: Expr) -> bool:
    with mpmath.workdps(50):
        value = mp_value(e, {})
    return (
        value is not None
        and mpmath.isfinite(value)
        and abs(mpmath.im(value)) <= 1e-40 * max(1, abs(value))
    )


def answer(values: list[Expr], x: Sym) -> Expr:
    """``x = a_1 or …``, or ``x \\in \\varnothing``."""
    if not values:
        return In(x, EMPTY_SET)
    items = tuple(Eq(x, v) for v in values)
    return items[0] if len(items) == 1 else Or(items)


def solve_statement(solve: Solver) -> Solve:
    """Solves an equation with ``solve``, or each equation of an ``or``."""

    def run(statement: Expr, x: Sym, ctx: Context) -> Derivation | None:
        if isinstance(statement, Eq):
            if is_solved(statement, x):
                return Derivation.identity(statement)
            return solve(statement, x, ctx)
        if isinstance(statement, Or) and all(isinstance(i, Eq) for i in statement.items):
            s = Steps(statement)
            if not solve_each(s, x, ctx, solve):
                return None
            return s.derivation()
        if statement in (In(x, EMPTY_SET), In(x, REALS)):
            return Derivation.identity(statement)
        return None

    return run


# -- one term alone on the left --------------------------------------------------------------
def isolate_term(
    s: Steps, goal: Eq, x: Sym, target: Callable[[Expr], bool], kind: str
) -> tuple[Expr, poly.Poly] | None:
    """Steps that leave ``T = B`` from ``goal``, where ``T`` is the only node
    with ``x`` that ``target`` accepts, written as a term ``T``, ``-T`` or
    ``cT`` of one side, and the other terms are polynomials: ``(T, B)``.
    ``kind`` names the messages (``root``, ``abs``)."""
    found = [n for _, n in goal.walk() if target(n) and not n.free_of(x)]
    if len(found) != 1:
        return None
    t = found[0]
    lhs, rhs = goal.lhs, goal.rhs
    if t not in _nodes(lhs):
        lhs, rhs = rhs, lhs
    terms = lhs.terms if isinstance(lhs, Add) else (lhs,)
    at = [i for i, term in enumerate(terms) if t in _nodes(term)]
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
    if lhs is not goal.lhs:
        s.go(Eq(lhs, rhs), "eq.swap_sides", f"eq-swap-sides-{kind}", level=Level.MINOR)
    moved = poly.sub(q, p)
    if rest:
        s.go(Eq(term, polynomial(moved, x)), "eq.isolate", f"eq-isolate-{kind}")
    elif not plain(rhs, x):
        s.go(
            Eq(term, polynomial(moved, x)),
            "eq.simplify_sides",
            "eq-simplify-sides",
            level=Level.MINOR,
        )
    b = poly.scale(moved, 1 / c)
    if c == 1 and term != t:  # written 1·T
        s.go(Eq(t, polynomial(b, x)), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
    elif c != 1:
        params: dict[str, Param]
        if c == -1:
            message, params = "eq-multiply", {"c": num(Fraction(-1))}
        elif c.denominator == 1:
            message, params = "eq-divide", {"c": num(c)}
        else:
            message, params = "eq-multiply", {"c": num(1 / c)}
        s.go(Eq(t, polynomial(b, x)), "eq.divide", message, params)
    return t, b


def alone(
    goal: Eq, x: Sym, parts: Callable[[Expr], tuple[Expr, Expr] | None], kind: str
) -> tuple[Steps, tuple[Expr, Expr], Expr] | None:
    """``T = K`` (or ``K = T``, swapped) for a term ``T`` that ``parts``
    reads and a constant ``K`` that is not a rational number (rational ones
    go through :func:`isolate_term`): the steps so far, the parts and ``K``."""
    for lhs, rhs in ((goal.lhs, goal.rhs), (goal.rhs, goal.lhs)):
        found = parts(lhs)
        if found is None or not rhs.free_of(x) or rhs.free_symbols():
            continue
        if rational_value(rhs) is not None:
            return None
        s = Steps(goal)
        if lhs is not goal.lhs:
            s.go(Eq(lhs, rhs), "eq.swap_sides", f"eq-swap-sides-{kind}", level=Level.MINOR)
        return s, found, rhs
    return None


def _nodes(e: Expr) -> list[Expr]:
    return [n for _, n in e.walk()]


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
