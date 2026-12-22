r"""Exponential and logarithmic equations with steps (P4.4): equal powers,
a power equal to a number, polynomials in one power, the definition of
the logarithm, equal logarithms with their condition, sums of logarithms
under the conditions where they are defined, and polynomials in one
logarithm.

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
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, In, Int, Sym
from incal.oracle import to_sympy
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


def _expected(goal: Eq) -> list[float] | None:
    """SymPy's real solutions, or ``None`` when it does not list them. A
    logarithm to base ``b`` reaches SymPy as ``log(u)/log(b)``; when
    ``solveset`` leaves that as a condition set, the equation times the
    nonzero number ``log(b)`` (the same solutions) is tried as well."""
    lhs, rhs = to_sympy(goal.lhs), to_sympy(goal.rhs)
    domain = sympy.Intersection(
        continuous_domain(lhs, X, sympy.S.Reals), continuous_domain(rhs, X, sympy.S.Reals)
    )
    difference = lhs - rhs
    bases = sorted(
        (a for a in difference.atoms(sympy.log) if a.is_number and a.is_nonzero),
        key=sympy.default_sort_key,
    )
    factors = [sympy.S.One, *bases]
    for m in factors:
        equation = sympy.Eq(sympy.expand(difference * m), 0) if m != 1 else sympy.Eq(lhs, rhs)
        found = sympy.Intersection(sympy.solveset(equation, X, domain), domain)
        if isinstance(found, sympy.FiniteSet) or found == sympy.S.EmptySet:
            return sorted(float(sympy.N(v, 30)) for v in found)
    return None


def _numbers(answer: Expr, var: Sym) -> list[float]:
    values = finite_values(answer, var)
    assert values is not None, answer
    return sorted(float(sympy.N(to_sympy(v), 30)) for v in values)


def _same(a: list[float], b: list[float]) -> bool:
    return len(a) == len(b) and all(
        abs(p - q) < 1e-12 * max(1.0, abs(q)) for p, q in zip(a, b, strict=True)
    )


def _solved(latex: str) -> tuple[Sym, Expr, list[Step]]:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None, latex
    d = verify_derivation(found, unknown=var)
    steps = _walk(d.steps)
    assert all(s.verification is not None and s.verification.status in OK for s in steps), [
        (s.rule_id, s.verification) for s in steps
    ]
    expected = _expected(goal)
    assert expected is not None, f"SymPy does not list the solutions of {latex}"
    assert _same(_numbers(d.result, var), expected), (latex, to_latex(d.result))
    return var, d.result, list(d.steps)


# -- each method, end to end --------------------------------------------------------------
CASES = [
    # a power equal to a number
    (r"e^x=5", ["eq.take_log"]),
    (r"2^x=3", ["eq.take_log"]),
    (r"2^x=32", ["eq.same_base", "eq.equate_exponents"]),
    (r"3^x=3", ["eq.same_base", "eq.equate_exponents"]),
    (r"3^{x+1}=27", ["eq.same_base", "eq.equate_exponents"]),
    (r"27^x=9", ["eq.same_base", "eq.equate_exponents"]),
    (r"10^x=\frac{1}{100}", ["eq.same_base", "eq.equate_exponents"]),
    (r"\left(\frac{1}{2}\right)^x=8", ["eq.same_base", "eq.equate_exponents"]),
    (r"e^{3x-1}=1", ["eq.same_base", "eq.equate_exponents"]),
    (r"2^{x^2}=16", None),
    (r"e^x=-1", ["eq.exp_positive"]),
    (r"2^x=0", ["eq.exp_positive"]),
    (r"3\cdot 2^x=48", ["eq.divide"]),
    (r"2^x\ln 2=0", ["eq.divide", "eq.exp_positive"]),
    (r"-3^{-x}\ln 3=0", ["eq.divide", "eq.divide", "eq.exp_positive"]),
    (r"5-2^x=1", None),
    (r"2^{x+1}+3=11", ["eq.isolate"]),
    (r"e^x+1=0", ["eq.isolate", "eq.exp_positive"]),
    (r"7=e^{2x}", ["eq.swap_sides", "eq.take_log"]),
    # a constant that is not rational
    (r"2^x=\sqrt{2}", ["eq.same_base", "eq.equate_exponents"]),
    (r"e^x=\sqrt{3}", ["eq.take_log"]),
    (r"e^x=1-\sqrt{2}", ["eq.exp_positive"]),
    # two powers
    (r"e^{2x}=e^{x+3}", ["eq.equate_exponents"]),
    (r"4^x=2^{x+3}", ["eq.same_base", "eq.equate_exponents"]),
    (r"8^x=4^{x+1}", ["eq.same_base", "eq.equate_exponents"]),
    (r"2^x=2^3", ["eq.equate_exponents"]),
    (r"2^{x+1}=2^x", ["eq.equate_exponents"]),
    # a polynomial in one power
    (r"9^x-4\cdot 3^x+3=0", ["eq.power_polynomial", "eq.factor_power", "eq.zero_product"]),
    (r"e^{2x}-3e^x+2=0", ["eq.power_polynomial", "eq.factor_power", "eq.zero_product"]),
    (r"4^x-5\cdot 2^x+4=0", None),
    (r"4^x-2^{x+1}-8=0", ["eq.power_polynomial", "eq.factor_power", "eq.zero_product"]),
    (r"e^{2x}=3e^x-2", ["eq.power_polynomial", "eq.collect_power", "eq.factor_power"]),
    (r"2^{x+1}+2^x=12", ["eq.power_polynomial", "eq.collect_power", "eq.divide"]),
    (r"3^{x+2}-3^x=72", ["eq.power_polynomial", "eq.collect_power", "eq.divide"]),
    (r"2^{x+1}-2^x=0", ["eq.power_polynomial", "eq.collect_power", "eq.exp_positive"]),
    # the definition of the logarithm
    (r"\ln x=2", ["eq.log_definition"]),
    (r"\ln x=-1", ["eq.log_definition"]),
    (r"\log_2 x=5", ["eq.log_definition"]),
    (r"\log_3 x=-2", ["eq.log_definition"]),
    (r"\log x=2", ["eq.log_definition"]),
    (r"\log_{3}(x+1)=2", ["eq.log_definition"]),
    (r"\ln(2x-1)=0", ["eq.log_definition"]),
    (r"\ln\left(x^2\right)=2", ["eq.log_definition"]),
    (r"\log_2\left(x^2-1\right)=3", ["eq.log_definition"]),
    (r"3\ln x+1=7", ["eq.isolate", "eq.divide", "eq.log_definition"]),
    (r"\ln x=\frac{1+\sqrt{5}}{2}", ["eq.log_definition"]),
    # equal logarithms
    (r"\ln(x+3)=\ln(2x)", ["eq.equate_logs"]),
    (r"\ln x=\ln(-x)", ["eq.equate_logs"]),
    (r"\ln x=\ln 5", ["eq.equate_logs"]),
    # sums of logarithms
    (r"2\ln x=\ln 9", ["eq.state_domain", "eq.log_combine", "eq.equate_logs"]),
    (
        r"\ln x-\ln(x-2)=\ln 3",
        ["eq.state_domain", "eq.log_arrange", "eq.log_combine", "eq.equate_logs"],
    ),
    (r"\log_2 x+\log_2(x-2)=3", ["eq.state_domain", "eq.log_combine", "eq.log_definition"]),
    (
        r"\log_2 x-\log_2(x-1)=1",
        ["eq.state_domain", "eq.log_arrange", "eq.log_number", "eq.log_combine"],
    ),
    (r"\ln x=1+\ln 2", ["eq.state_domain", "eq.log_number", "eq.log_combine"]),
    (r"\ln x+\ln x=2", ["eq.state_domain", "eq.log_combine"]),
    (r"\ln(x-1)+\ln(x+1)=\ln 3", ["eq.state_domain", "eq.log_combine", "eq.equate_logs"]),
    (r"\log_2(x+1)-\log_2(x-1)=1", None),
    # a polynomial in one logarithm
    (r"\ln^2 x-3\ln x+2=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"(\ln x)^2=4", ["eq.root", "eq.solve_each"]),
    (r"\ln^2 x-\ln x-1=0", ["eq.quadratic_formula", "eq.solve_each"]),
    (r"\ln^2 x+1=0", None),
]


@pytest.mark.parametrize(("latex", "rules"), CASES, ids=[c[0] for c in CASES])
def test_exponential_and_logarithmic_equations_are_solved_with_verified_steps(
    latex: str, rules: list[str] | None
) -> None:
    _, _, steps = _solved(latex)
    if rules is not None:
        assert [s.rule_id for s in steps][: len(rules)] == rules


def test_a_number_is_written_as_a_power_of_the_base() -> None:
    _, _, steps = _solved(r"5^{2x-1}=125")
    written = steps[0]
    assert to_latex(written.after) == "5^{2x - 1} = 5^{3}"
    assert written.explanation is not None
    assert written.explanation.key == "eq-write-as-power"


def test_powers_of_one_number_are_written_with_a_common_base() -> None:
    _, _, steps = _solved(r"4^x=2^{x+3}")
    assert to_latex(steps[0].after) == "2^{2x} = 2^{x + 3}"
    assert to_latex(steps[1].after) == "2x = x + 3"


def test_a_power_that_is_not_a_simple_one_takes_a_logarithm() -> None:
    _, result, steps = _solved(r"2^x=3")
    assert steps[0].explanation is not None and steps[0].explanation.key == "eq-take-log"
    assert to_latex(result) == r"x = \log_{2}(3)"
    _, result, steps = _solved(r"e^{x+1}=5")
    assert steps[0].explanation is not None and steps[0].explanation.key == "eq-take-ln"
    assert to_latex(steps[0].after) == r"x + 1 = \ln 5"


def test_a_polynomial_in_a_power_is_factored_in_that_power() -> None:
    _, _, steps = _solved(r"9^x-4\cdot 3^x+3=0")
    assert to_latex(steps[0].after) == r"(3^{x})^{2} - 4 \cdot 3^{x} + 3 = 0"
    assert to_latex(steps[1].after) == r"(3^{x} - 1)(3^{x} - 3) = 0"


def test_a_shifted_exponent_is_a_number_times_the_power() -> None:
    _, _, steps = _solved(r"2^{x+1}+2^x=12")
    assert to_latex(steps[0].after) == r"2 \cdot 2^{x} + 2^{x} = 12"
    assert to_latex(steps[1].after) == r"3 \cdot 2^{x} = 12"
    _, _, steps = _solved(r"4^x-2^{x+1}-8=0")
    assert to_latex(steps[0].after) == r"(2^{x})^{2} - 2 \cdot 2^{x} - 8 = 0"


def test_the_definition_of_the_logarithm_gives_a_number() -> None:
    _, _, steps = _solved(r"\log_3 x=-2")
    assert to_latex(steps[0].after) == r"x = \frac{1}{9}"
    _, result, _ = _solved(r"\ln x=2")
    assert to_latex(result) == "x = e^{2}"


def test_equal_logarithms_keep_one_argument_positive() -> None:
    var, result, steps = _solved(r"\ln x=\ln(-x)")
    assert to_latex(steps[0].after) == r"x = -x \text{ and } x > 0"
    last = steps[-1]
    assert last.rule_id == "eq.check_candidates"
    assert last.explanation is not None and last.explanation.key == "eq-check-empty-one"
    assert result == In(var, EMPTY_SET)


def test_logarithms_are_combined_under_the_conditions_where_they_are_defined() -> None:
    var, result, steps = _solved(r"\ln x-\ln(x-2)=\ln 3")
    stated = steps[0]
    assert to_latex(stated.after).endswith(r"\text{ and } x > 0 \text{ and } x - 2 > 0")
    assert to_latex(steps[1].after).startswith(r"\ln x = \ln(x - 2) + \ln 3 \text{ and }")
    assert to_latex(steps[2].after).startswith(r"\ln x = \ln(3(x - 2)) \text{ and }")
    for s in steps[1:-1]:
        assert isinstance(s.before, And) and isinstance(s.after, And)
        assert all(p[:1] == (0,) for p in (*s.focus_before, *s.focus_after))
    assert steps[-1].rule_id == "eq.check_candidates"
    assert result == Eq(var, Int(3))


def test_a_repeated_logarithm_is_combined_into_a_power() -> None:
    _, _, steps = _solved(r"\ln x+\ln x=2")
    combined = next(s for s in steps if s.rule_id == "eq.log_combine")
    assert to_latex(combined.after) == r"\ln(x^{2}) = 2 \text{ and } x > 0"


def test_terms_in_another_order_are_not_rearranged() -> None:
    _, result, steps = _solved(r"\ln x=1+\ln 2")
    assert "eq.log_arrange" not in [s.rule_id for s in steps]
    assert to_latex(result) == "x = 2e"


def test_a_polynomial_in_a_logarithm_is_solved_for_it_then_for_x() -> None:
    _, _, steps = _solved(r"\ln^2 x-3\ln x+2=0")
    assert to_latex(steps[0].after) == r"(\ln x - 1)(\ln x - 2) = 0"
    each = [s for s in steps if s.rule_id == "eq.solve_each"]
    assert len(each) == 1  # one pass over the factors, not one for t and one for x
    assert to_latex(each[0].after) == r"x = e \text{ or } x = e^{2}"


@pytest.mark.parametrize(
    "latex",
    [
        r"\log_2 x=\log_4 x",  # two bases
        r"2^x=3^x",  # two bases that are not powers of one number
        r"2^x=x+3",  # the unknown outside the exponent too
        r"\ln x=x-1",
        r"\frac{1}{2}\ln x=\ln 3",  # a coefficient that is not whole
        r"\sin x+\cos x=1",  # a sin x + b cos x = c: a later work package
    ],
)
def test_what_the_methods_leave_to_the_answer_engines(latex: str) -> None:
    goal, var = _goal(latex)
    assert solve_equation(goal, var, Context(variable=var)) is None


# -- wrong steps --------------------------------------------------------------------------
def _broken(latex: str, index: int, after: Expr) -> VStatus:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    steps = list(found.steps[: index + 1])
    steps[index] = replace(steps[index], after=after)
    d = verify_derivation(replace(found, result=after, steps=tuple(steps)), unknown=var)
    v = d.steps[index].verification
    assert v is not None
    return v.status


def test_a_wrong_exponent_is_not_verified() -> None:
    _, var = _goal(r"2^x=32")
    assert _broken(r"2^x=32", 1, Eq(var, Int(4))) not in OK


def test_equal_logarithms_without_the_condition_are_not_verified() -> None:
    goal, var = _goal(r"\ln x=\ln(-x)")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    first = found.steps[0]
    assert isinstance(first.after, And)
    assert _broken(r"\ln x=\ln(-x)", 0, first.after.items[0]) not in OK


def test_combining_without_the_conditions_is_not_verified() -> None:
    goal, var = _goal(r"2\ln x=\ln 9")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    combined = next(s for s in found.steps if s.rule_id == "eq.log_combine")
    assert isinstance(combined.after, And)
    index = found.steps.index(combined)
    # the same step with the conditions dropped from both sides
    bare = replace(combined, before=goal, after=combined.after.items[0])
    d = verify_derivation(replace(found, result=bare.after, steps=(bare,)), unknown=var)
    v = d.steps[0].verification
    assert index == 1 and v is not None and v.status not in OK


# -- random equations against SymPy -----------------------------------------------------
def _check_random(latex: str) -> bool:
    goal, var = _goal(latex)
    expected = _expected(goal)
    found = solve_equation(goal, var, Context(variable=var))
    if found is None or expected is None:
        return False
    d = verify_derivation(found, unknown=var)
    assert all(
        s.verification is not None and s.verification.status in OK for s in _walk(d.steps)
    ), latex
    assert _same(_numbers(d.result, var), expected), (latex, to_latex(d.result))
    return True


def test_random_exponential_equations_against_sympy() -> None:
    rng = random.Random(4401)
    solved = 0
    for _ in range(40):
        base = rng.choice(["2", "3", "4", "9", "e", r"\frac{1}{2}"])
        p, q = rng.choice([1, 2, -1, 3]), rng.randint(-3, 3)
        k = rng.choice([1, 1, 2, 3])
        if rng.random() < 0.5 and base not in ("e", r"\frac{1}{2}"):
            c = k * int(base) ** rng.randint(0, 3)
        else:
            c = rng.randint(-4, 30)
        latex = rf"{k}\cdot {{{base}}}^{{{p}x+({q})}}={c}"
        solved += _check_random(latex)
    assert solved >= 30


def test_random_two_power_equations_against_sympy() -> None:
    rng = random.Random(4402)
    solved = 0
    for _ in range(30):
        a, b = rng.choice([(2, 4), (2, 8), (3, 9), (4, 8), (9, 27), (5, 25), (2, 2)])
        p, q, r, s = (
            rng.randint(-3, 3) or 1,
            rng.randint(-4, 4),
            rng.randint(-3, 3),
            rng.randint(-4, 4),
        )
        latex = rf"{a}^{{{p}x+({q})}}={b}^{{{r}x+({s})}}"
        solved += _check_random(latex)
    assert solved >= 25


def test_random_logarithmic_equations_against_sympy() -> None:
    rng = random.Random(4403)
    solved = 0
    for _ in range(40):
        base = rng.choice([r"\ln", r"\log_2", r"\log_3", r"\log_{10}"])
        p, q = rng.choice([1, 2, -1, 3]), rng.randint(-5, 5)
        k = rng.randint(-2, 3)
        latex = rf"{base}({p}x+({q}))={k}"
        solved += _check_random(latex)
    assert solved >= 30


def test_random_sums_of_logarithms_against_sympy() -> None:
    rng = random.Random(4404)
    solved = 0
    for _ in range(30):
        base = rng.choice([r"\ln", r"\log_2", r"\log_3"])
        p, q = rng.randint(-4, 4), rng.randint(-4, 4)
        sign = rng.choice(["+", "-"])
        right = rng.choice(["1", "2", "3", rf"{base} 6", rf"{base} 2"])
        latex = rf"{base}(x+({p})){sign}{base}(x+({q}))={right}"
        solved += _check_random(latex)
    assert solved >= 15


# -- documents -------------------------------------------------------------------------
def test_documents_explain_the_domain_and_the_check() -> None:
    doc = solve(r"\log_2 x+\log_2(x-2)=3")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "x = 4"
    # the product rule holds where x > 2 only: checked at 50 digits there
    assert doc["verification"]["status"] in ("passed", "numeric")
    texts = [s["explanation"] for s in doc["steps"]]
    assert texts[0].startswith("A logarithm is defined only for a positive argument")
    assert texts[-1].startswith(r"The candidate \(x = -2\) does not satisfy")


def test_documents_for_a_power_and_a_logarithm() -> None:
    doc = solve(r"2^x=3")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"x = \log_{2}(3)"
    doc = solve(r"\ln x=2")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "x = e^{2}"
