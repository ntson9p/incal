"""Derivative rules. Expected answers come from the SymPy oracle
(CLAUDE.md); the tests check our steps reach an equivalent answer and that
every step verifies."""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, deriv, frac, mul, power, sin, sqrt, sub, sym
from incal.ir.nodes import Apply, Derivative, Expr, Int, Neg, Root
from incal.present.latex import to_latex
from incal.solvers.derivative import has_derivative, solve_derivative, solve_derivative_partial
from incal.verify import equivalent, verify_derivation, worst_status

x, a = sym("x"), sym("a")
CTX = Context(variable=x)

PROBLEMS: list[Expr] = [
    deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), x),
    deriv(power(x, -3), x),
    deriv(sqrt(x), x),
    deriv(frac(Int(1), x), x),
    deriv(frac(Int(3), power(x, 2)), x),
    deriv(frac(power(x, 2), Int(2)), x),
    deriv(Neg(power(x, 4)), x),
    Derivative(power(x, 5), x, 2),
    Derivative(sub(power(x, 3), mul(Int(4), x)), x, 3),
    deriv(sub(power(x, 3), mul(Int(4), power(x, 2))), x),
    deriv(mul(a, power(x, 2)), x),
    deriv(power(x, a), x),
    deriv(Int(7), x),
    deriv(a, x),
    deriv(x, x),
    deriv(frac(add(power(x, 3), x), Int(4)), x),
    deriv(power(x, frac(Int(2), Int(3))), x),
]


@pytest.mark.parametrize("problem", PROBLEMS, ids=to_latex)
def test_solves_and_agrees_with_oracle(problem: Expr) -> None:
    assert isinstance(problem, Derivative)
    d = solve_derivative(problem, CTX)
    assert d is not None
    assert not has_derivative(d.result)
    d = verify_derivation(d)
    assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)
    expected = oracle.differentiate(problem.expr, problem.var, problem.order)
    assert equivalent(d.result, expected).status in (VStatus.PASSED, VStatus.NUMERIC)


def test_sum_rule_is_a_goal_with_subproblems() -> None:
    p = deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), x)
    d = solve_derivative(p, CTX)
    assert d is not None
    top = d.steps[0]
    assert top.rule_id == "diff.sum"
    assert [c.rule_id for c in top.children] == [
        "diff.sum",
        "core.subproblem",
        "core.subproblem",
        "core.subproblem",
        "core.combine",
    ]
    assert to_latex(d.result) == "6x + 5"


def test_power_rule_path() -> None:
    d = solve_derivative(deriv(mul(Int(4), power(x, 3)), x), CTX)
    assert d is not None
    assert d.rule_ids()[:2] == ("diff.constant_multiple", "diff.power")
    assert to_latex(d.result) == "12x^{2}"


def test_unsupported_function_leaves_a_derivative() -> None:
    # f(x^2) for an unknown f: no rule (the chain rule needs a known outer function)
    p = deriv(add(sin(x), Apply("f", (power(x, 2),))), x)
    assert solve_derivative(p, CTX) is None
    partial = solve_derivative_partial(p, CTX)
    assert partial.result == p  # without a fallback the sum rule needs every part


def test_odd_root_is_not_rewritten_as_power() -> None:
    # x^(1/3) is not the real cube root for x < 0: odd roots have their own rule
    p = deriv(Root(x, Int(3)), x)
    d = solve_derivative(p, CTX)
    assert d is not None
    assert "diff.root_as_power" not in d.rule_ids()
    assert d.rule_ids()[0] == "diff.odd_root"
    assert worst_status(verify_derivation(d).steps) != VStatus.FAILED


def test_constant_divisor_zero_is_not_used() -> None:
    p = deriv(frac(x, Int(0)), x)
    d = solve_derivative_partial(p, CTX)
    assert "diff.constant_divisor" not in d.rule_ids()
