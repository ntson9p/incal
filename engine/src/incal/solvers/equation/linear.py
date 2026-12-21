r"""Linear equations: ``a x + b = c x + d`` once each side is multiplied
out (docs/06 §4: isolate by inverse operations).

The steps, each only when it changes something:

1. multiply out and collect like terms on each side (``eq.simplify_sides``);
   then subtract the terms of degree 2 or more that both sides share
   (``eq.cancel``, as in ``x^2 + x = x^2 + 3``);
2. swap the sides when only the right one has the unknown
   (``eq.swap_sides``);
3. move the terms with the unknown to the left (``eq.move_unknown``);
4. move the numbers to the right (``eq.move_number``);
5. divide by the coefficient, or multiply by its reciprocal
   (``eq.divide``);

or, when the unknown cancels, the statement left is true for every real
number (``eq.identity``) or for none (``eq.contradiction``).
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import mul, num
from incal.ir.nodes import EMPTY_SET, REALS, Eq, In, Sym
from incal.solvers.equation.common import (
    coefficient,
    equation,
    plain,
    polynomial,
    sides,
    step,
)


def solve_linear(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for an equation of degree at most 1 in ``x``, else ``None``."""
    found = sides(goal, x)
    if found is None:
        return None
    left, right = found
    if poly.degree(poly.sub(left, right)) > 1:
        return None
    steps: list[Step] = []
    current: Eq = goal

    def go(
        new: Eq | In,
        rule_id: str,
        message: str,
        params: dict[str, Param] | None = None,
        level: Level = Level.MAJOR,
    ) -> None:
        nonlocal current
        steps.append(step(rule_id, message, current, new, params, level=level))
        if isinstance(new, Eq):
            current = new

    if not (plain(goal.lhs, x) and plain(goal.rhs, x)):
        go(equation(left, right, x), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
    if len(left) > 2:
        shared = poly.trim([Fraction(0), Fraction(0), *left[2:]])
        left, right = poly.sub(left, shared), poly.sub(right, shared)
        go(equation(left, right, x), "eq.cancel", "eq-cancel", {"term": polynomial(shared, x)})
    a, b = coefficient(left, 1), coefficient(left, 0)
    c, d = coefficient(right, 1), coefficient(right, 0)
    if a == 0 and c != 0:
        a, b, c, d = c, d, a, b
        go(
            equation(poly.trim([b, a]), poly.trim([d]), x),
            "eq.swap_sides",
            "eq-swap-sides",
            level=Level.MINOR,
        )
    if c != 0:
        term = mul(num(abs(c)), x) if abs(c) != 1 else x
        message = "eq-subtract" if c > 0 else "eq-add"
        a -= c
        go(
            equation(poly.trim([b, a]), poly.trim([d]), x),
            "eq.move_unknown",
            message,
            {"term": term},
        )
        c = Fraction(0)
    if a == 0:
        if b == d:
            go(In(x, REALS), "eq.identity", "eq-identity", {"x": x})
        else:
            go(In(x, EMPTY_SET), "eq.contradiction", "eq-contradiction", {"x": x})
        return Derivation(goal, steps[-1].after, tuple(steps), float(len(steps)))
    if b != 0:
        message = "eq-subtract" if b > 0 else "eq-add"
        go(
            equation(poly.trim([Fraction(0), a]), poly.trim([d - b]), x),
            "eq.move_number",
            message,
            {"term": num(abs(b))},
        )
        d -= b
    if a != 1:
        solved = Eq(x, num(d / a))
        if a == -1:
            go(solved, "eq.divide", "eq-multiply", {"c": num(Fraction(-1))})
        elif a.denominator == 1:
            go(solved, "eq.divide", "eq-divide", {"c": num(a)})
        else:
            go(solved, "eq.divide", "eq-multiply", {"c": num(1 / a)})
    if not steps:
        return Derivation.identity(goal)
    return Derivation(goal, steps[-1].after, tuple(steps), float(len(steps)))
