r"""A product or a fraction equal to 0 whose factors are not all polynomials
(P4.9c, :mod:`incal.solvers.equation.factored`), as derivatives give them.

Expected solutions come from SymPy: ``solveset`` over the reals on the
domain where the left side is real (``continuous_domain``), as ADR-0017
reads an equation; never from the engine itself."""

from __future__ import annotations

import pytest
import sympy
from sympy.calculus.util import continuous_domain

from incal.core.rules import Context
from incal.core.steps import Step, Verification, VStatus
from incal.ir.nodes import EMPTY_SET, Eq, Expr, In, Int, Sym
from incal.oracle import symbolic_equal, to_sympy
from incal.parse import parse_latex
from incal.solvers.equation import solve_equation
from incal.verify import equivalent
from incal.verify.check import verify_derivation
from incal.verify.relations import finite_values, same_solutions

X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)

CASES = (
    r"e^{-x}(1-x)=0",
    r"xe^x(x+2)=0",
    r"-2xe^{-x^2}=0",
    r"x\ln x=0",
    r"x\sqrt{4-x^2}=0",
    r"\frac{1-\ln x}{x^2}=0",
    r"\frac{4-2x^2}{\sqrt{4-x^2}}=0",
    r"\frac{5x-10}{3x^{1/3}}=0",
    r"\frac{4(x-1)}{3\sqrt[3]{x^2}}=0",
    r"\frac{2x(x^2-4)}{|x^2-4|}=0",
    r"\frac{\ln x}{x-2}=0",
    r"\frac{2}{3\sqrt[3]{x}}=0",
    r"\frac{3}{\ln x}=0",
)


def _goal(latex: str) -> tuple[Eq, Sym]:
    goal = parse_latex(latex).expr
    assert isinstance(goal, Eq) and goal.rhs == Int(0)
    return goal, Sym("x")


def _expected(goal: Eq) -> list[float]:
    """SymPy's real solutions on the domain of the left side (``solveset``
    over the reals, which leaves out the zeros of denominators, when SymPy
    cannot state the domain of a real cube root)."""
    lhs = to_sympy(goal.lhs).subs(sympy.Symbol("x"), X)
    try:
        domain = continuous_domain(lhs, X, sympy.S.Reals)
    except NotImplementedError:
        domain = sympy.S.Reals
    found = sympy.Intersection(sympy.solveset(sympy.Eq(lhs, 0), X, domain), domain)
    assert isinstance(found, sympy.FiniteSet) or found == sympy.S.EmptySet, found
    return sorted(float(sympy.N(v, 30)) for v in found)


def _numbers(answer: Expr, x: Sym) -> list[float]:
    values = finite_values(answer, x)
    assert values is not None, answer
    return sorted(float(sympy.N(to_sympy(v), 30)) for v in values)


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


@pytest.mark.parametrize("latex", CASES)
def test_solutions_match_sympy_and_every_step_verifies(latex: str) -> None:
    goal, x = _goal(latex)
    found = solve_equation(goal, x, Context(variable=x))
    assert found is not None, latex
    got, want = _numbers(found.result, x), _expected(goal)
    assert len(got) == len(want), (latex, got, want)
    assert all(abs(p - q) < 1e-12 * max(1.0, abs(q)) for p, q in zip(got, want, strict=True))
    checked = verify_derivation(found, None, unknown=x)
    statuses = {s.rule_id: s.verification.status for s in _walk(checked.steps) if s.verification}
    assert all(v in OK for v in statuses.values()), (latex, statuses)


def test_fraction_sets_the_numerator_to_zero_and_keeps_the_denominator() -> None:
    goal, x = _goal(r"\frac{\ln x}{x-2}=0")
    found = solve_equation(goal, x, Context(variable=x))
    assert found is not None
    rules = [s.rule_id for s in found.steps]
    assert rules[0] == "eq.zero_fraction"
    assert rules[-1] == "eq.check_candidates"


def test_a_root_of_the_denominator_is_rejected() -> None:
    goal, x = _goal(r"\frac{2x(x^2-4)}{|x^2-4|}=0")
    found = solve_equation(goal, x, Context(variable=x))
    assert found is not None
    assert finite_values(found.result, x) == (Int(0),)


def test_a_fraction_with_a_number_on_top_has_no_solution() -> None:
    goal, x = _goal(r"\frac{2}{3\sqrt[3]{x}}=0")
    found = solve_equation(goal, x, Context(variable=x))
    assert found is not None
    assert found.result == In(x, EMPTY_SET)
    assert [s.rule_id for s in found.steps] == ["eq.fraction_never_zero"]


def test_a_product_states_where_its_factors_are_defined() -> None:
    goal, x = _goal(r"x\ln x=0")
    found = solve_equation(goal, x, Context(variable=x))
    assert found is not None
    assert [s.rule_id for s in found.steps][:2] == ["eq.state_domain", "eq.zero_product"]
    assert finite_values(found.result, x) == (Int(1),)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, symbolic_equal, where)


def test_the_verifier_rejects_a_wrong_zero_fraction_step() -> None:
    """``N = 0`` without ``D \\neq 0`` is not the same statement."""
    goal, x = _goal(r"\frac{x^2-4}{x-2}=0")
    wrong = parse_latex(r"x^2-4=0").expr
    assert same_solutions(goal, wrong, x, _compare).status not in OK


def test_the_verifier_rejects_a_fraction_said_never_zero() -> None:
    goal, x = _goal(r"\frac{x}{x+1}=0")
    assert same_solutions(goal, In(x, EMPTY_SET), x, _compare).status not in OK
