"""Linear equations whose numbers are real but not all rational (P4.7e):
the method's steps, the verifier's reading of a statement without the
unknown, and the two systems of the corpus that need them (oth001,
oth002).

Expected solutions come from SymPy's ``solveset`` over the reals (the
oracle), never from the engine itself."""

from __future__ import annotations

from dataclasses import replace

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Verification, VStatus
from incal.ir.build import sym
from incal.ir.nodes import EMPTY_SET, REALS, And, Eq, Expr, In, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route
from incal.solvers.equation import solve_equation
from incal.solvers.equation.real_linear import solve_real_linear
from incal.verify import equivalent
from incal.verify.check import verify_derivation
from incal.verify.relations import finite_values, same_solutions

x = sym("x")
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _goal(latex: str) -> tuple[Eq, Sym]:
    problem = route(parse_latex(latex).expr, "solve")
    assert problem.kind == "equation" and isinstance(problem.goal, Eq)
    assert problem.variable is not None
    return problem.goal, problem.variable


def _sympy_values(goal: Eq, var: Sym) -> sympy.Set:
    return sympy.solveset(
        sympy.Eq(to_sympy(goal.lhs), to_sympy(goal.rhs)), to_sympy(var), sympy.S.Reals
    )


def _same_set(answer: Expr, var: Sym, expected: sympy.Set) -> bool:
    if answer == In(var, REALS):
        return expected == sympy.S.Reals
    if answer == In(var, EMPTY_SET):
        return expected == sympy.S.EmptySet
    values = finite_values(answer, var)
    assert values is not None, answer
    assert isinstance(expected, sympy.FiniteSet), expected
    if len(values) != len(expected):
        return False
    return all(
        any(sympy.expand(to_sympy(v) - e) == 0 or (to_sympy(v) - e).equals(0) for e in expected)
        for v in values
    )


REAL_LINEAR = [
    (r"2x + \sqrt{3} = 5", ["eq.move_number", "eq.divide"]),
    (r"\pi - 2y = 1", ["eq.move_number", "eq.divide"]),
    (r"(\pi - y) - y = 1", ["eq.simplify_sides", "eq.move_number", "eq.divide"]),
    (
        r"\sqrt{2}y + y = 1",
        ["eq.simplify_sides", "eq.divide", "eq.rationalize", "eq.simplify_sides"],
    ),
    (r"x\sqrt{2} = 2", ["eq.divide", "eq.rationalize", "eq.simplify_sides"]),
    (r"\pi x = 3", ["eq.divide"]),
    (r"(1+\sqrt{2})x = 3", ["eq.divide", "eq.rationalize", "eq.simplify_sides"]),
    (r"x + 1 = \ln 5", ["eq.move_number"]),
    (
        r"\sqrt{3}x - 1 = x",
        ["eq.move_unknown", "eq.move_number", "eq.divide", "eq.rationalize", "eq.simplify_sides"],
    ),
    (r"-\sqrt{2}x = 4", ["eq.divide", "eq.rationalize", "eq.simplify_sides"]),
    (r"\frac{x}{\sqrt{2}} = 1", ["eq.divide"]),
    (r"\frac{\pi x}{2} = 1", ["eq.divide"]),
    (
        r"2 - \sqrt{3}x = \sqrt{3}",
        ["eq.move_number", "eq.divide", "eq.rationalize", "eq.simplify_sides"],
    ),
    (r"x + \pi = x + 3", ["eq.move_unknown", "eq.contradiction"]),
    (
        r"\sqrt{2}x + \sqrt{2}x = 3",
        ["eq.simplify_sides", "eq.divide", "eq.rationalize", "eq.simplify_sides"],
    ),
]


@pytest.mark.parametrize(("latex", "rules"), REAL_LINEAR)
def test_real_coefficients_are_solved_with_verified_steps(latex: str, rules: list[str]) -> None:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    d = verify_derivation(found, unknown=var)
    assert [s.rule_id for s in d.steps] == rules
    assert all(s.verification.status in OK for s in d.steps), [
        (s.rule_id, s.verification) for s in d.steps
    ]
    assert _same_set(d.result, var, _sympy_values(goal, var)), d.result


def test_a_surd_denominator_is_rationalized_and_the_answer_has_none() -> None:
    doc = solve(r"\sqrt{2}y + y = 1", "solve")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"y = \sqrt{2} - 1"
    titles = [s["title_text"] for s in doc["steps"]]
    assert "Rationalize the denominator" in titles


def test_the_method_leaves_other_equations() -> None:
    for latex in (r"2x + 3 = 7", r"\sqrt{2}x^2 = 1", r"\frac{\pi}{x} = 1", r"\sin x = \pi"):
        goal, var = _goal(latex)
        assert solve_real_linear(goal, var, Context(variable=var)) is None, latex
    two = Eq(parse_latex(r"x + \sqrt{2}y").expr, parse_latex("1").expr)  # y is not a number
    assert solve_real_linear(two, x, Context(variable=x)) is None


def test_a_wrong_value_fails_verification() -> None:
    goal, var = _goal(r"(1+\sqrt{2})x = 3")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    wrong = Eq(var, parse_latex(r"3\sqrt{2} + 3").expr)
    bad = replace(found.steps[-1], after=wrong)
    broken = replace(found, result=wrong, steps=(*found.steps[:-1], bad))
    d = verify_derivation(broken, unknown=var)
    assert d.steps[-1].verification.status == VStatus.FAILED


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


@pytest.mark.parametrize(
    ("latex", "status"),
    [(r"\pi = 3", VStatus.NUMERIC), (r"\sqrt{2} = 1", VStatus.PASSED), ("e = 2", VStatus.NUMERIC)],
)
def test_a_false_statement_without_the_unknown_has_no_solution(latex: str, status: VStatus) -> None:
    found = same_solutions(parse_latex(latex).expr, In(x, EMPTY_SET), x, _compare)
    assert found.status == status, found


@pytest.mark.parametrize("latex", [r"\pi = \pi", r"\sqrt{2}\sqrt{2} = 2", r"\ln e = 1"])
def test_a_true_statement_is_not_read_as_having_no_solution(latex: str) -> None:
    found = same_solutions(parse_latex(latex).expr, In(x, EMPTY_SET), x, _compare)
    assert found.status not in OK, found


SYSTEMS = [
    (r"\begin{cases} x+y=\pi \\ x-y=1 \end{cases}", "oth001"),
    (r"\begin{cases} \sqrt{2}x+y=1 \\ x-y=0 \end{cases}", "oth002"),
]


@pytest.mark.parametrize(("latex", "name"), SYSTEMS)
def test_systems_with_real_numbers_have_full_steps(latex: str, name: str) -> None:
    doc = solve(latex, "solve")
    assert doc["status"] == "full_steps", name
    assert doc["verification"]["status"] == "passed", doc["verification"]
    system = parse_latex(latex).expr
    assert isinstance(system, And)
    xs, ys = to_sympy(x), to_sympy(sym("y"))
    equations = [
        sympy.Eq(to_sympy(i.lhs), to_sympy(i.rhs)) for i in system.items if isinstance(i, Eq)
    ]
    expected = sympy.solve(equations, [xs, ys], dict=True)
    assert len(expected) == 1
    assert doc["answer"] is not None
    values: dict[str, sympy.Expr] = {}
    for part in doc["answer"]["latex"].split(r" \text{ and } "):
        item = parse_latex(part).expr
        assert isinstance(item, Eq) and isinstance(item.lhs, Sym)
        values[item.lhs.name] = to_sympy(item.rhs)
    assert sympy.expand(values["x"] - expected[0][xs]) == 0
    assert sympy.expand(values["y"] - expected[0][ys]) == 0


def test_a_value_put_in_place_of_a_whole_side_has_no_brackets() -> None:
    doc = solve(r"\begin{cases} \sqrt{2}x+y=1 \\ x-y=0 \end{cases}", "solve")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"x = \sqrt{2} - 1 \text{ and } y = \sqrt{2} - 1"
