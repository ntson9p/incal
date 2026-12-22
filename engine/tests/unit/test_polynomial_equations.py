"""Polynomial equations with steps (P4.1): pure powers and roots, the
factoring methods, the zero product, the quadratic formula (also in
``x^2``), and the certificates their steps need.

Expected solutions come from SymPy (``solveset`` over the reals,
``integer_nthroot``, ``sqrt``), never from the engine itself."""

from __future__ import annotations

import random
from fractions import Fraction

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import add, mul, power, sqrt, sym
from incal.ir.nodes import EMPTY_SET, REALS, Eq, Expr, In, Int, Or, Sym
from incal.ir.normal import rational_value
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route
from incal.solvers.equation import solve_equation
from incal.solvers.equation.values import (
    formula_values,
    integer_root,
    nth_root,
    simplified_formula_values,
    take_out_powers,
)
from incal.verify import equivalent
from incal.verify.check import verify_derivation
from incal.verify.relations import finite_values, same_solutions

x = sym("x")
X = sympy.Symbol("x", real=True)


def _goal(latex: str) -> tuple[Eq, Sym]:
    problem = route(parse_latex(latex).expr, "solve")
    assert isinstance(problem.goal, Eq) and problem.variable is not None
    return problem.goal, problem.variable


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


def _numbers(answer: Expr, var: Sym) -> list[float] | None:
    """The real solutions as sorted floats (``None`` for every number)."""
    if answer == In(var, REALS):
        return None
    values = finite_values(answer, var)
    assert values is not None, answer
    return sorted(float(sympy.N(to_sympy(v), 30)) for v in values)


def _expected(goal: Eq, var: Sym) -> list[float] | None:
    found = sympy.solveset(
        sympy.Eq(to_sympy(goal.lhs), to_sympy(goal.rhs)), to_sympy(var), sympy.S.Reals
    )
    if found == sympy.S.Reals:
        return None
    assert isinstance(found, sympy.FiniteSet) or found == sympy.S.EmptySet, found
    return sorted(float(sympy.N(v, 30)) for v in found)


def _same(a: list[float] | None, b: list[float] | None) -> bool:
    if a is None or b is None:
        return a is b
    if len(a) != len(b):
        return False
    return all(abs(p - q) < 1e-12 * max(1.0, abs(q)) for p, q in zip(a, b, strict=True))


def _solved(latex: str) -> tuple[Eq, Sym, list[str], Expr, list[Step]]:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None, latex
    d = verify_derivation(found, unknown=var)
    return goal, var, [s.rule_id for s in d.steps], d.result, _walk(d.steps)


# -- exact roots ----------------------------------------------------------------------
def test_integer_roots_and_perfect_powers_against_sympy() -> None:
    rng = random.Random(4101)
    for _ in range(300):
        n = rng.randint(2, 7)
        m = rng.choice([rng.randint(0, 10**6), rng.randint(1, 10**3) ** n, rng.randint(1, 10**40)])
        root, exact = sympy.integer_nthroot(m, n)
        assert integer_root(m, n) == (int(root) if exact else None)
        outside, inside = take_out_powers(m, n) if m else (0, 0)
        if m:
            assert outside**n * inside == m
            # what stays inside has no n-th power of a prime below 1000
            assert all(inside % p**n for p in range(2, 1000) if sympy.isprime(p))


@pytest.mark.parametrize(
    ("k", "n", "latex"),
    [
        (Fraction(8), 2, r"2\sqrt{2}"),
        (Fraction(1, 2), 2, r"\frac{\sqrt{2}}{2}"),
        (Fraction(9, 4), 2, r"\frac{3}{2}"),
        (Fraction(1, 3), 2, r"\frac{\sqrt{3}}{3}"),
        (Fraction(16), 4, "2"),
        (Fraction(54), 3, r"3\sqrt[3]{2}"),
        (Fraction(2, 9), 2, r"\frac{\sqrt{2}}{3}"),
    ],
)
def test_nth_roots_are_simplified_and_equal_to_sympys(k: Fraction, n: int, latex: str) -> None:
    from incal.present.latex import to_latex  # noqa: PLC0415

    r = nth_root(k, n)
    assert to_latex(r) == latex
    assert (
        sympy.simplify(to_sympy(r) - sympy.root(sympy.Rational(k.numerator, k.denominator), n)) == 0
    )


def test_formula_values_simplify_to_the_same_numbers() -> None:
    rng = random.Random(4102)
    for _ in range(100):
        a, b, c = rng.randint(1, 9), rng.randint(-12, 12), rng.randint(-12, 12)
        d = b * b - 4 * a * c
        if d <= 0:
            continue
        expected = sorted(sympy.solve(a * X**2 + b * X + c, X), key=float)
        for values in (formula_values(a, b, d), simplified_formula_values(a, b, d)):
            got = sorted((to_sympy(v) for v in values), key=float)
            assert all(sympy.simplify(g - e) == 0 for g, e in zip(got, expected, strict=True))


# -- pure powers -------------------------------------------------------------------------
POWERS = [
    (r"x^2=4", ["eq.root"]),
    (r"2x^2-8=0", ["eq.move_number", "eq.divide", "eq.root"]),
    (r"x^2+1=0", ["eq.move_number", "eq.root"]),
    (r"x^2=0", ["eq.root"]),
    (r"x^3=-8", ["eq.root"]),
    (r"x^3=2", ["eq.root"]),
    (r"x^4=16", ["eq.root"]),
    (r"x^6-1=0", ["eq.move_number", "eq.root"]),
    (r"x^2=8", ["eq.root"]),
    (r"3x^2=1", ["eq.divide", "eq.root"]),
    (r"-x^2+4=0", ["eq.move_number", "eq.divide", "eq.root"]),
    (r"4=x^2", ["eq.swap_sides", "eq.root"]),
    (r"x^3+x^2=x^2+8", ["eq.cancel", "eq.root"]),
]


@pytest.mark.parametrize(("latex", "rules"), POWERS)
def test_pure_powers_end_with_a_root(latex: str, rules: list[str]) -> None:
    goal, var, found, result, steps = _solved(latex)
    assert found == rules
    # exact for rational values; an irrational root (the cube root of 2)
    # is checked at 50 digits here, symbolically in the pipeline
    statuses = {s.verification.status if s.verification else None for s in steps}
    assert statuses <= {VStatus.PASSED, VStatus.NUMERIC}
    values = finite_values(result, var) or ()
    if all(rational_value(v) is not None for v in values):
        assert statuses == {VStatus.PASSED}
    assert _same(_numbers(result, var), _expected(goal, var))


# -- factoring, zero product, formula ----------------------------------------------------
POLYNOMIALS = [
    (r"x^2-5x+6=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"2x^2-x-3=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"x^2-4x+4=0", ["eq.factor_quadratic", "eq.zero_product", "eq.move_number"]),
    (r"4x^2-4x+1=0", ["eq.factor_quadratic", "eq.zero_product", "eq.move_number", "eq.divide"]),
    (r"x^2+2x-1=0", ["eq.quadratic_formula", "eq.simplify_roots"]),
    (r"x^2+x-1=0", ["eq.quadratic_formula"]),
    (r"x^2-2x+5=0", ["eq.quadratic_formula"]),
    (r"x^2=2x", ["eq.move_all", "eq.factor_out", "eq.zero_product", "eq.solve_each"]),
    (
        r"5x=x^2+6",
        ["eq.move_all", "eq.divide", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (
        r"\frac{1}{2}x^2-x-4=0",
        ["eq.divide", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (
        r"x^3-6x^2+11x-6=0",
        ["eq.factor_root", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (
        r"2x^3-3x^2-11x+6=0",
        ["eq.factor_root", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (
        r"x^3-3x+2=0",
        ["eq.factor_root", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (
        r"x^3-5x^2+6x=0",
        ["eq.factor_out", "eq.factor_quadratic", "eq.zero_product", "eq.solve_each"],
    ),
    (r"x^3+x=0", ["eq.factor_out", "eq.zero_product", "eq.solve_each"]),
    (r"x^4-5x^2+4=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"x^4+x^2+1=0", ["eq.quadratic_formula"]),
    (r"x^4-5x^2+2=0", ["eq.quadratic_formula", "eq.solve_each"]),
    (r"x^5-5x^3+2x=0", ["eq.factor_out", "eq.zero_product", "eq.solve_each"]),
    (r"x(x-3)=0", ["eq.zero_product", "eq.solve_each"]),
    (r"(x-1)^2=0", ["eq.zero_product", "eq.move_number"]),
    (r"(x^2-2)(x^2+1)=0", ["eq.zero_product", "eq.solve_each"]),
    (
        r"(x+1)^2=4",
        [
            "eq.simplify_sides",
            "eq.move_all",
            "eq.factor_quadratic",
            "eq.zero_product",
            "eq.solve_each",
        ],
    ),
    (r"(x-1)(2x-2)=0", ["eq.zero_product", "eq.solve_each", "eq.same_solutions"]),
    # a number factor that is not rational, such as \pi or \sqrt{2}
    (r"\pi(x-1)(x+2)=0", ["eq.divide", "eq.zero_product", "eq.solve_each"]),
    (r"\sqrt{2}x(x-3)=0", ["eq.divide", "eq.zero_product", "eq.solve_each"]),
]


@pytest.mark.parametrize(("latex", "rules"), POLYNOMIALS)
def test_polynomial_equations_with_verified_steps(latex: str, rules: list[str]) -> None:
    goal, var, found, result, steps = _solved(latex)
    assert found == rules
    statuses = [s.verification.status if s.verification else None for s in steps]
    assert all(st in (VStatus.PASSED, VStatus.NUMERIC) for st in statuses), [
        (s.rule_id, s.verification) for s in steps
    ]
    assert _same(_numbers(result, var), _expected(goal, var))


def test_factors_are_sorted_and_repeated_ones_raised_to_a_power() -> None:
    from incal.present.latex import to_latex  # noqa: PLC0415

    _, _, _, _, steps = _solved(r"x^3-3x+2=0")
    factored = [s.after for s in steps if s.rule_id == "eq.factor_quadratic"]
    assert [to_latex(e) for e in factored] == [r"(x + 2)(x - 1)^{2} = 0"]


def test_leftover_factors_without_rational_roots_go_to_the_answer_engines() -> None:
    for latex in (r"x^3-2=x", r"x^4-2x^3-3x^2+4x+2=0", r"x^{13}=x+1"):
        goal, var = _goal(latex)
        assert solve_equation(goal, var, Context(variable=var)) is None


def test_random_polynomial_equations_against_sympy() -> None:
    """Products of linear and quadratic factors, multiplied out, some
    terms moved to the right. Each one with at most one quadratic factor
    without rational roots is solved with verified steps, equal to SymPy's
    solutions; the others are left to the answer engines, never wrong."""
    rng = random.Random(4103)
    solved = refused = 0
    for _ in range(80):
        factors = []
        for _ in range(rng.randint(1, 3)):
            if rng.random() < 0.6:
                factors.append(rng.choice([1, 1, 2, 3, -1]) * X + rng.randint(-6, 6))
            else:
                b = 0 if rng.random() < 0.4 else rng.randint(-5, 5)
                factors.append(rng.choice([1, 1, 2]) * X**2 + b * X + rng.randint(-6, 6))
        expr = sympy.expand(sympy.Mul(*factors) * rng.choice([1, 2, -1]))
        if sympy.degree(expr, X) < 1:
            continue
        right = sum((t for t in sympy.Add.make_args(expr) if rng.random() < 0.3), sympy.S.Zero)
        latex = f"{sympy.latex(expr - right)}={sympy.latex(-right)}"
        goal, var = _goal(latex)
        found = solve_equation(goal, var, Context(variable=var))
        if found is None:
            refused += 1
            irreducible = [f for f, _ in sympy.factor_list(expr)[1] if sympy.degree(f, X) >= 2]
            assert len(irreducible) >= 2 or any(sympy.degree(f, X) > 2 for f in irreducible), latex
            continue
        solved += 1
        d = verify_derivation(found, unknown=var)
        assert all(
            s.verification is not None
            and s.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
            for s in _walk(d.steps)
        ), latex
        assert _same(_numbers(d.result, var), _expected(goal, var)), latex
    assert solved >= 60 and refused >= 1


# -- certificates the steps need ---------------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> object:
    return equivalent(a, b, None, where)


def test_dropping_an_item_without_solution_is_certified() -> None:
    root2 = sqrt(Int(2))
    before = Or((Eq(x, root2), Eq(power(x, 2), Int(-1))))
    assert same_solutions(before, Eq(x, root2), x, _compare).status == VStatus.PASSED  # type: ignore[arg-type]
    wrong = Or((Eq(x, root2), Eq(power(x, 2), Int(1))))
    assert same_solutions(wrong, Eq(x, root2), x, _compare).status != VStatus.PASSED  # type: ignore[arg-type]
    nothing = Or((Eq(power(x, 2), Int(-1)), Eq(power(x, 2), Int(-4))))
    assert same_solutions(nothing, In(x, EMPTY_SET), x, _compare).status == VStatus.PASSED  # type: ignore[arg-type]


def test_roots_of_a_power_equal_to_an_irrational_number() -> None:
    k = add(Int(2), sqrt(Int(3)))
    goal = Eq(power(x, 2), k)
    r = sqrt(k)
    good = Or((Eq(x, r), Eq(x, mul(Int(-1), r))))
    assert same_solutions(goal, good, x, _compare).status in (VStatus.PASSED, VStatus.NUMERIC)  # type: ignore[arg-type]
    one = Eq(x, r)
    assert same_solutions(goal, one, x, _compare).status == VStatus.FAILED  # type: ignore[arg-type]
    negative = Eq(power(x, 2), add(Int(1), mul(Int(-1), sqrt(Int(3)))))
    assert same_solutions(negative, In(x, EMPTY_SET), x, _compare).status in (  # type: ignore[arg-type]
        VStatus.PASSED,
        VStatus.NUMERIC,
    )


# -- documents -----------------------------------------------------------------------------
def test_document_for_a_cubic() -> None:
    doc = solve(r"x^3-6x^2+11x-6=0")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"x = 1 \text{ or } x = 2 \text{ or } x = 3"
    assert doc["verification"]["status"] == "passed"
    titles = [s["title"] for s in doc["steps"]]
    assert titles == [
        r"Take out the factor \(x - 1\)",
        r"Factor \(x^{2} - 5x + 6\)",
        "Set each factor equal to 0",
        "Solve each equation",
    ]
    assert len(doc["steps"][-1]["children"]) == 3
    explanation = doc["steps"][0]["explanation"]
    assert "divisors of the constant term" in explanation


def test_document_for_the_quadratic_formula() -> None:
    doc = solve(r"x^2+2x-1=0")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"x = -1 + \sqrt{2} \text{ or } x = -1 - \sqrt{2}"
    first = doc["steps"][0]
    assert first["title"] == "Use the quadratic formula"
    assert r"\frac{-b \pm \sqrt{b^2 - 4ac}}{2a}" in first["explanation"]
    assert r"b^2 - 4ac = 8" in first["explanation"]
