"""Equations end to end (ADR-0017, P4.0): routing, the linear method, the
SymPy bridge for real solutions, and Solution documents.

Expected solutions come from SymPy's ``solveset`` over the reals (the
oracle), never from the engine itself."""

from __future__ import annotations

from dataclasses import replace

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, deriv, mul, power, sym
from incal.ir.nodes import EMPTY_SET, REALS, Domain, Eq, Expr, In, Int, Or, Sym
from incal.oracle import OracleError, solve_real, to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.solvers.equation import solve_equation
from incal.solvers.equation.isolate import solve_linear
from incal.verify.check import verify_derivation
from incal.verify.relations import finite_values

x, y = sym("x"), sym("y")


def _goal(latex: str, task: str = "solve") -> tuple[Eq, Sym]:
    problem = route(parse_latex(latex).expr, task)
    assert problem.kind == "equation" and isinstance(problem.goal, Eq)
    assert problem.variable is not None
    return problem.goal, problem.variable


def _sympy_solutions(goal: Eq, var: Sym) -> sympy.Set:
    return sympy.solveset(
        sympy.Eq(to_sympy(goal.lhs), to_sympy(goal.rhs)), to_sympy(var), sympy.S.Reals
    )


def _as_set(answer: Expr, var: Sym) -> sympy.Set:
    """The engine's solved statement as a SymPy set, to compare."""
    if answer == In(var, REALS):
        return sympy.S.Reals
    values = finite_values(answer, var)
    assert values is not None, answer
    return sympy.FiniteSet(*(to_sympy(v) for v in values))


# -- routing -------------------------------------------------------------------------
def test_equations_route_to_solve() -> None:
    eq = Eq(add(mul(Int(2), x), Int(3)), Int(7))
    for task in ("auto", "solve"):
        p = route(eq, task)
        assert (p.task, p.kind, p.variable, p.goal) == ("solve", "equation", x, eq)
    t = sym("t")
    assert route(Eq(power(t, 2), Int(4))).variable == t


def test_y_equals_f_keeps_its_v1_reading() -> None:
    p = route(Eq(y, power(x, 2)))
    assert p.kind == "derivative" and p.notes == ("assume-explicit-function",)
    # y = 3 has one letter: an equation, solved for y
    p2 = route(Eq(y, Int(3)))
    assert (p2.kind, p2.variable) == ("equation", y)


@pytest.mark.parametrize(
    ("expr", "key"),
    [
        (power(x, 2), "route-solve-form"),
        (Eq(Int(2), Int(2)), "route-solve-no-unknown"),
        (Eq(add(sym("a"), sym("b")), Int(3)), "route-solve-unknown"),
        (Eq(mul(sym("p"), sym("V")), mul(sym("n"), sym("R"), sym("T"))), "route-solve-unknown"),
        (Eq(deriv(power(x, 2), x), Int(4)), "route-solve-calculus"),
    ],
)
def test_solve_refuses_what_it_cannot_take(expr: Expr, key: str) -> None:
    with pytest.raises(RouteError) as err:
        route(expr, "solve")
    assert err.value.key == key


def test_auto_leaves_other_equations_unsupported() -> None:
    with pytest.raises(RouteError) as err:
        route(Eq(add(power(x, 2), power(y, 2)), Int(25)))
    assert err.value.key == "route-unsupported"


# -- the linear method ---------------------------------------------------------------
LINEAR = [
    (r"2x+3=7", ["eq.move_number", "eq.divide"]),
    (r"3x-5=x+7", ["eq.move_unknown", "eq.move_number", "eq.divide"]),
    (r"\frac{x}{2}+1=4", ["eq.move_number", "eq.divide"]),
    (r"2(x+1)=3x-4", ["eq.simplify_sides", "eq.move_unknown", "eq.move_number", "eq.divide"]),
    (r"10=5x", ["eq.swap_sides", "eq.divide"]),
    (r"-x+4=1", ["eq.move_number", "eq.divide"]),
    (r"\frac{2}{3}x=4", ["eq.divide"]),
    (r"x+x=4", ["eq.simplify_sides", "eq.divide"]),
    (r"3x-\frac{x}{2}=5", ["eq.simplify_sides", "eq.divide"]),
    (r"-3=x", ["eq.swap_sides"]),
    (r"0.5x=2", ["eq.divide"]),
    (r"x=5", []),
    (r"(x+1)^2=x^2+5", ["eq.simplify_sides", "eq.cancel", "eq.move_number", "eq.divide"]),
    (r"x^3-2x=x^3+4", ["eq.cancel", "eq.divide"]),
    (r"2(x+1)=2x+2", ["eq.simplify_sides", "eq.identity"]),
    (r"2(x+1)=2x+5", ["eq.simplify_sides", "eq.move_unknown", "eq.contradiction"]),
    (r"x^2+1=x^2", ["eq.cancel", "eq.contradiction"]),
    (r"4t-1=2t", ["eq.move_unknown", "eq.move_number", "eq.divide"]),
]


@pytest.mark.parametrize(("latex", "rules"), LINEAR)
def test_linear_equations_are_solved_with_verified_steps(latex: str, rules: list[str]) -> None:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    d = verify_derivation(found, unknown=var)
    assert [s.rule_id for s in d.steps] == rules
    assert all(s.verification.status == VStatus.PASSED for s in d.steps), [
        (s.rule_id, s.verification) for s in d.steps
    ]
    assert _as_set(d.result, var) == _sympy_solutions(goal, var)


def test_the_linear_method_leaves_other_equations() -> None:
    for latex in (r"x^2-5x+6=0", r"e^{x}=5", r"\frac{1}{x}=2"):
        goal, var = _goal(latex)
        assert solve_linear(goal, var, Context(variable=var)) is None
    goal, var = _goal(r"\sin x+\cos x=1")  # a later work package
    assert solve_equation(goal, var, Context(variable=var)) is None
    goal, var = _goal(r"\sin x=1")  # the trigonometric method (P4.5)
    assert solve_equation(goal, var, Context(variable=var)) is not None
    goal, var = _goal(r"e^{x}=5")  # the exponential method (P4.4)
    assert solve_equation(goal, var, Context(variable=var)) is not None
    goal, var = _goal(r"\frac{1}{x}=2")  # the rational method (P4.3)
    assert solve_equation(goal, var, Context(variable=var)) is not None


def test_a_wrong_step_fails_verification() -> None:
    goal, var = _goal(r"2x+3=7")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    last = found.steps[-1]
    bad = replace(last, after=Eq(var, Int(3)))
    broken = replace(found, result=Eq(var, Int(3)), steps=(*found.steps[:-1], bad))
    d = verify_derivation(broken, unknown=var)
    assert d.steps[-1].verification.status == VStatus.FAILED


# -- SymPy's real solutions ---------------------------------------------------------
def test_solve_real_reads_finite_sets_in_increasing_order() -> None:
    goal, var = _goal(r"x^2-2=0")
    answer = solve_real(goal, var)
    assert isinstance(answer, Or)
    values = finite_values(answer, var)
    assert values is not None
    assert [to_sympy(v) for v in values] == [-sympy.sqrt(2), sympy.sqrt(2)]


def test_solve_real_reads_every_number_and_no_number() -> None:
    assert solve_real(Eq(add(x, x), mul(Int(2), x)), x) == In(x, REALS)
    assert solve_real(Eq(add(power(x, 2), Int(1)), Int(0)), x) == In(x, EMPTY_SET)


def test_solve_real_reads_families_with_an_integer_parameter() -> None:
    goal, var = _goal(r"\sin(x)=0")
    answer = solve_real(goal, var)
    ks = [s for s in answer.free_symbols() if s != var]
    assert len(ks) == 1 and ks[0].name == "k" and ks[0].domain is Domain.INTEGER
    # a family for k: SymPy agrees that each member solves the equation
    for item in answer.items if isinstance(answer, Or) else (answer,):
        assert isinstance(item, Eq)
        value = to_sympy(item.rhs).subs(to_sympy(ks[0]), 3)
        assert sympy.sin(value).equals(0)
    # the parameter avoids letters the equation uses
    goal2, var2 = _goal(r"\cos(k)=1")
    answer2 = solve_real(goal2, var2)
    assert {s.name for s in answer2.free_symbols()} == {"k", "m"}


@pytest.mark.parametrize("latex", [r"|x|=x", r"x^5-x+1=0"])
def test_solve_real_refuses_answers_it_cannot_state(latex: str) -> None:
    goal, var = _goal(latex)
    with pytest.raises(OracleError):
        solve_real(goal, var)


# -- documents -----------------------------------------------------------------------
def test_full_steps_document_for_a_linear_equation() -> None:
    doc = solve(r"3x-5=x+7")
    assert doc["status"] == "full_steps"
    assert doc["problem"]["task"] == "solve"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "x = 6"
    assert doc["answer"]["text"] == "x = 6" and doc["answer"]["alt_forms"] == []
    assert doc["verification"]["status"] == "passed"
    assert [s["title"] for s in doc["steps"]] == [
        r"Subtract \(x\) from both sides",
        r"Add \(5\) to both sides",
        r"Divide both sides by \(2\)",
    ]
    assert all(s["verification"]["status"] == "passed" for s in doc["steps"])


def test_every_real_number_and_no_solution_documents() -> None:
    every = solve(r"2(x+1)=2x+2")
    assert every["status"] == "full_steps"
    assert every["answer"] is not None and every["answer"]["latex"] == r"x \in \mathbb{R}"
    none = solve(r"2(x+1)=2x+5")
    assert none["status"] == "full_steps"
    assert none["answer"] is not None and none["answer"]["latex"] == r"x \in \varnothing"
    assert none["verification"]["status"] == "passed"


QUARTIC = r"x^4-2x^3-3x^2+4x+2=0"
"""``(x^2 - 2)(x^2 - 2x - 1)``: two quadratic factors without rational
roots, which no method of P4.1 finds."""


def test_answer_only_from_sympy_with_a_complete_check() -> None:
    doc = solve(QUARTIC)
    assert doc["status"] == "answer_only" and doc["steps"] == []
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == (
        r"x = -\sqrt{2} \text{ or } x = 1 - \sqrt{2} \text{ or } x = \sqrt{2}"
        r" \text{ or } x = 1 + \sqrt{2}"
    )
    assert [a["latex"] for a in doc["answer"]["alt_forms"]] == [
        r"x \in \left\{-\sqrt{2}, 1 - \sqrt{2}, \sqrt{2}, 1 + \sqrt{2}\right\}"
    ]
    # Sturm's count proves there is no other real solution
    assert doc["verification"]["status"] == "passed"


def test_families_state_their_integer_condition() -> None:
    # SymPy's families, with no method for the equation yet (a sin x + b cos x = c)
    doc = solve(r"\sin x+\cos x=1")
    assert doc["status"] == "answer_only"
    assert [c["latex"] for c in doc["conditions"]] == [r"k \in \mathbb{Z}"]
    # completeness of SymPy's families is not checked: not "passed"
    assert doc["verification"]["status"] == "unknown"
    # with steps (P4.5): the general solution's certificate shows it complete
    doc = solve(r"\sin(x)=0")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"x = \pi k"
    assert [c["latex"] for c in doc["conditions"]] == [r"k \in \mathbb{Z}"]
    assert doc["verification"]["status"] == "passed"


def test_an_oracle_set_that_fails_the_check_is_not_shown() -> None:
    # SymPy 1.14's real solutions of this equation are {-2, 3}; at -2 the
    # difference of the two sides is 2πi, not 0 (equations_v1.md, log006).
    goal = parse_latex(r"\ln x+\ln(x-1)=\ln 6").expr
    assert isinstance(goal, Eq)
    values = finite_values(solve_real(goal, Sym("x")), Sym("x"))
    assert [to_latex(v) for v in values or ()] == ["-2", "3"]
    doc = solve(r"\ln x+\ln(x-1)=\ln 6")
    assert doc["verification"]["status"] != "failed"
    shown = "" if doc["answer"] is None else doc["answer"]["latex"]
    assert "-2" not in shown
    # -2 is dropped from SymPy's set (ln(-2) is not real); 3 is kept
    assert shown == "x = 3"


def test_no_oracle_gives_numerical_roots() -> None:
    """Without SymPy's exact answer, the quartic's roots come numerically
    (ADR-0017 §7): one value within half a unit of its last digit of each of
    SymPy's real roots (``±\\sqrt{2}``, ``1 \\pm \\sqrt{2}``)."""
    doc = solve(QUARTIC, use_oracle=False)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "numeric"
    assert doc["answer"] is not None
    pieces = doc["answer"]["latex"].split(r" \text{ or } ")
    assert all(p.startswith(r"x \approx ") for p in pieces)
    values = sorted(float(p.removeprefix(r"x \approx ")) for p in pieces)
    x = sympy.Symbol("x")
    roots = sorted(float(r) for r in sympy.real_roots(x**4 - 2 * x**3 - 3 * x**2 + 4 * x + 2))
    assert len(values) == len(roots) == 4
    assert all(abs(v - r) <= 0.5e-4 + 1e-12 for v, r in zip(values, roots, strict=True))
    linear = solve(r"2x+3=7", use_oracle=False)
    assert linear["status"] == "full_steps"


def test_route_errors_are_unsolved_with_their_key() -> None:
    # as in v1: the input parses, but the problem is not one we solve yet
    doc = solve(r"a+b=3", "solve")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "route-solve-unknown"
    assert doc["error"]
