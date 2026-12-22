r"""Rational, radical and absolute-value equations with steps (P4.3): the
conditions each method keeps, the candidates it checks, and the steps on
``E \text{ and } C`` that the verifier must pass.

Expected solutions come from SymPy: ``solveset`` over the reals on the
domain where both sides are real (``continuous_domain``), as ADR-0017
reads an equation; never from the engine itself."""

from __future__ import annotations

import random
from dataclasses import replace

import pytest
import sympy
from sympy.calculus.util import continuous_domain

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, In, Int, Or, Sym
from incal.oracle import solve_real, to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import route
from incal.solvers.equation import solve_equation
from incal.verify.check import verify_derivation
from incal.verify.relations import finite_values

X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _goal(latex: str) -> tuple[Eq, Sym]:
    problem = route(parse_latex(latex).expr, "solve")
    assert isinstance(problem.goal, Eq) and problem.variable is not None
    return problem.goal, problem.variable


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


def _domain(f: sympy.Expr) -> sympy.Set:
    # a real odd root reaches SymPy as |u|^(1/n)·sign(u); sign is real everywhere
    return continuous_domain(f.replace(sympy.sign, lambda _: sympy.S.One), X, sympy.S.Reals)


def _expected(goal: Eq) -> list[float]:
    lhs, rhs = to_sympy(goal.lhs), to_sympy(goal.rhs)
    domain = sympy.Intersection(_domain(lhs), _domain(rhs))
    found = sympy.Intersection(sympy.solveset(sympy.Eq(lhs, rhs), X, domain), domain)
    assert isinstance(found, sympy.FiniteSet) or found == sympy.S.EmptySet, found
    return sorted(float(sympy.N(v, 30)) for v in found)


def _numbers(answer: Expr, var: Sym) -> list[float]:
    values = finite_values(answer, var)
    assert values is not None, answer
    return sorted(float(sympy.N(to_sympy(v), 30)) for v in values)


def _same(a: list[float], b: list[float]) -> bool:
    return len(a) == len(b) and all(
        abs(p - q) < 1e-12 * max(1.0, abs(q)) for p, q in zip(a, b, strict=True)
    )


def _solved(latex: str) -> tuple[Eq, Sym, Expr, list[Step]]:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None, latex
    d = verify_derivation(found, unknown=var)
    steps = _walk(d.steps)
    assert all(s.verification is not None and s.verification.status in OK for s in steps), [
        (s.rule_id, s.verification) for s in steps
    ]
    assert _same(_numbers(d.result, var), _expected(goal)), (latex, to_latex(d.result))
    return goal, var, d.result, list(d.steps)


# -- each method, end to end --------------------------------------------------------------
CASES = [
    # rational
    (r"\frac{1}{x}=4", ["eq.state_domain", "eq.clear_denominators", "eq.swap_sides"]),
    (r"\frac{x}{x-1}=\frac{1}{x-1}", ["eq.state_domain", "eq.clear_denominators"]),
    (r"x+\frac{1}{x}=\frac{5}{2}", None),
    (r"\frac{x^2-4}{x-2}=0", None),
    (r"\frac{1}{x-1}+\frac{1}{x+1}=\frac{2}{x^2-1}", None),
    (r"\frac{x}{x^2+1}=\frac{1}{2}", ["eq.clear_denominators"]),
    (r"\frac{1}{x^2-2}=1", None),
    (r"x^{-1}=2", None),
    (r"\frac{3}{x}-\frac{1}{x^2}=2", None),
    (r"\frac{1}{x}=0", None),
    # a product of fractions: its denominator is the product of theirs (P4.9d-3)
    (r"\frac{1}{x}\cdot\frac{1}{x}=1", ["eq.state_domain", "eq.clear_denominators"]),
    (r"\frac{1}{x}\cdot\frac{1}{x+1}=\frac{1}{6}", None),
    (r"\frac{2}{x}\cdot\frac{1}{x}+1=3", None),
    (r"\frac{1}{x}\cdot\frac{x}{x+1}=2", None),
    # radical
    (r"\sqrt{x}=3", ["eq.raise_power"]),
    (r"\sqrt{x}=-2", ["eq.root_negative"]),
    (r"\sqrt{x+1}=x-1", None),
    (r"\sqrt[3]{x-1}=x-1", None),
    (r"\sqrt[4]{x}=2", ["eq.raise_power"]),
    (r"\sqrt[4]{5x^2-4}=x", None),
    (r"\sqrt{x+2}=\sqrt{2x-3}", None),
    (r"\sqrt{x}=\sqrt{-x-2}", None),
    (r"3-\sqrt{x}=1", None),
    (r"-2\sqrt{x+3}=-4", None),
    (r"x=\sqrt{x+6}", None),
    (r"\sqrt{x^2+1}=x", None),
    (r"\frac{1}{2}\sqrt{x}=x", None),
    # absolute value
    (r"|x|=5", ["eq.abs_split"]),
    (r"|x|=-1", ["eq.abs_negative"]),
    (r"|x+4|=0", None),
    (r"|3x-2|=x+2", None),
    (r"|x-1|=2x+1", None),
    (r"|x-1|=|x+3|", None),
    (r"\left|x^2-5\right|=4", None),
    (r"5-2|x|=1", None),
    (r"|x^2-1|=x+1", None),
]


@pytest.mark.parametrize(("latex", "rules"), CASES, ids=[c[0] for c in CASES])
def test_equations_with_conditions_are_solved_with_verified_steps(
    latex: str, rules: list[str] | None
) -> None:
    _, _, _, steps = _solved(latex)
    if rules is not None:
        assert [s.rule_id for s in steps][: len(rules)] == rules


def test_the_least_common_denominator_and_the_conditions() -> None:
    _, _, _, steps = _solved(r"\frac{1}{x-1}+\frac{1}{x+1}=\frac{2}{x^2-1}")
    stated, cleared = steps[0], steps[1]
    assert to_latex(stated.after).endswith(r"\text{ and } x \neq -1 \text{ and } x \neq 1")
    assert to_latex(dict(cleared.explanation.params)["lcd"]) == "(x + 1)(x - 1)"  # type: ignore[arg-type]
    assert to_latex(cleared.after) == r"2x = 2 \text{ and } x \neq -1 \text{ and } x \neq 1"
    last = steps[-1]
    assert last.rule_id == "eq.check_candidates"
    assert last.explanation.key == "eq-check-empty-one"


def test_an_irrational_zero_of_a_denominator_is_a_condition() -> None:
    _, _, _, steps = _solved(r"\frac{1}{x^2-2}=1")
    assert to_latex(steps[0].after).endswith(r"\text{ and } x^{2} - 2 \neq 0")


def test_numbers_in_denominators_join_the_least_common_denominator() -> None:
    _, _, _, steps = _solved(r"\frac{x}{2}=\frac{8}{x}")
    cleared = next(s for s in steps if s.rule_id == "eq.clear_denominators")
    assert to_latex(dict(cleared.explanation.params)["lcd"]) == "2x"  # type: ignore[arg-type]


def test_the_condition_of_an_even_root_is_kept_and_checked() -> None:
    _, var, result, steps = _solved(r"\sqrt{x+1}=x-1")
    squared = steps[0]
    assert to_latex(squared.after) == r"x + 1 = (x - 1)^{2} \text{ and } x - 1 \ge 0"
    last = steps[-1]
    assert last.rule_id == "eq.check_candidates"
    assert last.explanation.key == "eq-check-rejected-one"
    assert to_latex(dict(last.explanation.params)["value"]) == "0"  # type: ignore[arg-type]
    assert result == Eq(var, Int(3))


def test_steps_on_the_equation_carry_the_condition_and_point_inside() -> None:
    _, _, _, steps = _solved(r"|3x-2|=x+2")
    inner = [s for s in steps if s.rule_id not in ("eq.abs_split", "eq.check_candidates")]
    assert inner
    for s in inner:
        assert isinstance(s.before, And) and isinstance(s.after, And)
        assert all(p[:1] == (0,) for p in (*s.focus_before, *s.focus_after))
        for child in s.children:
            assert isinstance(child.after, And)


def test_no_candidate_means_no_check_step() -> None:
    _, var, result, steps = _solved(r"\frac{1}{x}=0")
    assert result == In(var, EMPTY_SET)
    assert steps[-1].rule_id != "eq.check_candidates"
    assert isinstance(steps[-1].before, And)


@pytest.mark.parametrize(
    "latex",
    [
        r"\sqrt{x}+\sqrt{x-5}=5",  # two roots, not alone on the two sides
        r"\sqrt{x}=\ln x",  # the other side is not a polynomial
        r"|x|+|x-1|=3",  # two absolute values on one side
        r"\frac{x}{x}=1",  # every x ≠ 0: not a list of values
        r"|x|=x",  # every x ≥ 0
        r"\sqrt{x}\sqrt{x}=4",
    ],
)
def test_what_the_methods_leave_to_the_answer_engines(latex: str) -> None:
    goal, var = _goal(latex)
    assert solve_equation(goal, var, Context(variable=var)) is None


def test_keeping_a_rejected_candidate_fails_verification() -> None:
    goal, var = _goal(r"\sqrt{x+1}=x-1")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    last = found.steps[-1]
    assert last.rule_id == "eq.check_candidates"
    wrong = replace(last, after=Or((Eq(var, Int(0)), Eq(var, Int(3)))))
    broken = replace(found, result=wrong.after, steps=(*found.steps[:-1], wrong))
    d = verify_derivation(broken, unknown=var)
    assert d.steps[-1].verification is not None
    assert d.steps[-1].verification.status == VStatus.FAILED


def test_squaring_without_the_condition_is_not_verified() -> None:
    goal, var = _goal(r"\sqrt{x+1}=x-1")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    first = found.steps[0]
    assert isinstance(first.after, And)
    dropped = replace(first, after=first.after.items[0])
    broken = replace(found, steps=(dropped,))
    d = verify_derivation(broken, unknown=var)
    assert d.steps[0].verification is not None
    assert d.steps[0].verification.status not in OK


# -- random equations against SymPy -----------------------------------------------------
def _check_random(latex: str) -> bool:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    if found is None:
        return False
    d = verify_derivation(found, unknown=var)
    assert all(
        s.verification is not None and s.verification.status in OK for s in _walk(d.steps)
    ), latex
    assert _same(_numbers(d.result, var), _expected(goal)), (latex, to_latex(d.result))
    return True


def test_random_rational_equations_against_sympy() -> None:
    rng = random.Random(4301)
    solved = 0
    for _ in range(40):
        p, q = rng.randint(-4, 4), rng.randint(-4, 4)
        a, b, c = rng.randint(-5, 5) or 1, rng.randint(-5, 5), rng.randint(-3, 3)
        latex = rf"\frac{{{a}}}{{x-({p})}}+\frac{{{b}x}}{{x-({q})}}={c}"
        solved += _check_random(latex)
    assert solved >= 30


def test_random_radical_equations_against_sympy() -> None:
    rng = random.Random(4302)
    solved = 0
    for _ in range(40):
        a, b = rng.choice([1, 2, 3, -1]), rng.randint(-6, 9)
        c, d = rng.choice([0, 1, -1, 2]), rng.randint(-4, 6)
        n = rng.choice([2, 2, 2, 3, 4])
        index = "" if n == 2 else f"[{n}]"
        latex = rf"\sqrt{index}{{{a}x+({b})}}={c}x+({d})"
        solved += _check_random(latex)
    assert solved >= 30


def test_random_absolute_value_equations_against_sympy() -> None:
    rng = random.Random(4303)
    solved = 0
    for _ in range(40):
        a, b = rng.choice([1, 2, 3, -1, -2]), rng.randint(-6, 6)
        c, d = rng.choice([0, 1, -1, 2, -3]), rng.randint(-5, 5)
        k = rng.choice([1, 1, 2])
        latex = rf"{k}|{a}x+({b})|={c}x+({d})"
        solved += _check_random(latex)
    assert solved >= 30


# -- documents -------------------------------------------------------------------------
def test_documents_explain_the_condition_and_the_check() -> None:
    doc = solve(r"\sqrt{x+1}=x-1")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "x = 3"
    assert doc["verification"]["status"] == "passed"
    texts = [s["explanation"] for s in doc["steps"]]
    assert r"we keep \(x - 1 \ge 0\)" in texts[0]
    assert texts[-1].startswith(r"The candidate \(x = 0\) does not satisfy")


# -- the domain of the equation, in the answer check -------------------------------------
def test_a_cancelled_denominator_does_not_make_every_number_a_solution() -> None:
    # x/x = 1 holds for x ≠ 0 only; SymPy cancels x/x and answers ℝ
    doc = solve(r"\frac{x}{x}=1")
    assert doc["status"] == "unsolved" and doc["answer"] is None
    doc = solve(r"\frac{x^2-1}{x-1}=x+1")
    assert doc["status"] == "unsolved" and doc["answer"] is None


def test_a_value_outside_the_domain_is_not_a_solution() -> None:
    # SymPy cancels x/x and lists 0, where the left side is 0/0
    goal, var = _goal(r"\frac{x}{x}x(x-2)=0")
    sympy_values = _numbers(solve_real(goal, var), var)
    assert sympy_values == [0.0, 2.0]
    doc = solve(r"\frac{x}{x}x(x-2)=0")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "passed"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "x = 2"


def test_a_written_product_of_roots_is_not_read_as_a_polynomial() -> None:
    # \sqrt{x}\sqrt{x} is x only for x ≥ 0: no step may read it as x
    goal, var = _goal(r"\sqrt{x}\sqrt{x}=4")
    assert solve_equation(goal, var, Context(variable=var)) is None
