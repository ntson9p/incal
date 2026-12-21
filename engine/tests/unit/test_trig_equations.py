r"""Trigonometric equations with steps (P4.5): the general solution of
``f(u) = c`` from the unit circle, the reciprocal functions, a linear
argument, polynomials in one function, common factors, homogeneous
equations divided by a power of the cosine, the Pythagorean identity,
double angles, and the families combined or tidied at the end.

Expected solutions come from SymPy (``solveset`` on a window of the real
line, here [-10, 10]); the engine's families are listed on the same window
and compared number by number. The secant, cosecant and cotangent reach
SymPy as one over the cosine, one over the sine and cosine over sine:
SymPy 1.14's ``solveset(sec(x) - 3, x, Interval(-10, 10))`` is ``{0}``.
"""

from __future__ import annotations

import math
import random
from dataclasses import replace

import mpmath
import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, Verification, VStatus
from incal.ir.nodes import EMPTY_SET, Domain, Eq, Expr, In, Or, Sym
from incal.ir.subst import substitute
from incal.oracle import solve_real, symbolic_equal, to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import route
from incal.solvers.equation import solve_equation
from incal.verify import equivalent
from incal.verify.check import verify_derivation
from incal.verify.evaluate import mp_value
from incal.verify.relations import same_solutions, solution_families

X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)
WINDOW = (-10, 10)
K = Sym("k", Domain.INTEGER)


def _goal(latex: str) -> tuple[Eq, Sym]:
    problem = route(parse_latex(latex).expr, "solve")
    assert isinstance(problem.goal, Eq) and problem.variable is not None
    return problem.goal, problem.variable


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


def _sympy_window(goal: Eq) -> list[float]:
    """SymPy's real solutions in the window, in increasing order."""
    difference = to_sympy(goal.lhs) - to_sympy(goal.rhs)
    difference = (
        difference.replace(sympy.sec, lambda a: 1 / sympy.cos(a))
        .replace(sympy.csc, lambda a: 1 / sympy.sin(a))
        .replace(sympy.cot, lambda a: sympy.cos(a) / sympy.sin(a))
    )
    found = sympy.solveset(difference, X, sympy.Interval(*WINDOW))
    assert isinstance(found, sympy.FiniteSet) or found == sympy.S.EmptySet, found
    return sorted(float(sympy.N(v, 30)) for v in found)


def _window(answer: Expr, var: Sym) -> list[float]:
    """The engine's solutions in the window: each value, and each family
    ``a + p k`` for every integer ``k`` that lands there."""
    read = solution_families(answer, var)
    assert read is not None, to_latex(answer)
    values, families = read
    out = [_real(v) for v in values]
    for a, p in families:
        start, period = _real(a), _real(p)
        assert period != 0
        reach = math.ceil((WINDOW[1] - WINDOW[0]) / abs(period))
        reach += abs(math.ceil(start / period)) + 1
        out += [start + period * k for k in range(-reach, reach + 1)]
    inside = sorted(v for v in out if WINDOW[0] <= v <= WINDOW[1])
    return [v for i, v in enumerate(inside) if i == 0 or v - inside[i - 1] > 1e-9]


def _real(e: Expr) -> float:
    """The value of a real constant, at 30 digits."""
    with mpmath.workdps(30):
        v = mp_value(e, {})
    assert v is not None and abs(mpmath.im(v)) < 1e-20, to_latex(e)
    return float(mpmath.re(v))


def _same(a: list[float], b: list[float]) -> bool:
    return len(a) == len(b) and all(abs(p - q) < 1e-9 for p, q in zip(a, b, strict=True))


def _solved(latex: str) -> tuple[Sym, Expr, list[Step]]:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None, latex
    d = verify_derivation(found, unknown=var)
    steps = _walk(d.steps)
    assert all(s.verification is not None and s.verification.status in OK for s in steps), [
        (s.rule_id, s.verification) for s in steps
    ]
    assert _same(_window(d.result, var), _sympy_window(goal)), (latex, to_latex(d.result))
    return var, d.result, list(d.steps)


# -- each method, end to end --------------------------------------------------------------
CASES = [
    # one function equal to a number: special angles, inverse functions, no solution
    (r"\sin x=\frac{1}{2}", ["eq.trig_general"]),
    (r"\cos x=-\frac{\sqrt{2}}{2}", ["eq.trig_general"]),
    (r"\tan x=-\sqrt{3}", ["eq.trig_general"]),
    (r"\sin x=\frac{2}{3}", ["eq.trig_general"]),
    (r"\cos x=-\frac{1}{5}", ["eq.trig_general"]),
    (r"\tan x=-3", ["eq.trig_general"]),
    (r"\sin x=-2", ["eq.trig_general"]),
    (r"3\sin x-1=2", ["eq.isolate", "eq.divide", "eq.trig_general"]),
    # the reciprocal functions
    (r"\cot x=\sqrt{3}", ["eq.trig_reciprocal", "eq.trig_general"]),
    (r"\csc x=-2", ["eq.trig_reciprocal", "eq.trig_general"]),
    (r"\sec x=-1", ["eq.trig_reciprocal", "eq.trig_general"]),
    (r"\sec x=3", ["eq.trig_reciprocal", "eq.trig_general"]),
    # a linear argument
    (r"\cos(4x+\pi)=0", ["eq.trig_general", "eq.isolate", "eq.divide", "eq.trig_shift"]),
    (
        r"\sin\left(\frac{\pi}{4}-2x\right)=\frac{1}{2}",
        ["eq.trig_general", "eq.isolate", "eq.divide", "eq.trig_relabel", "eq.trig_shift"],
    ),
    (r"\tan\left(\frac{x}{4}\right)=-1", ["eq.trig_general", "eq.divide"]),
    # a polynomial in one function, a common factor
    (r"2\sin^2 x+\sin x=0", ["eq.factor_out", "eq.zero_product", "eq.solve_each"]),
    (r"\cos^2 x-\cos x-2=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"3\tan^2 x+2\tan x-1=0", ["eq.factor_quadratic", "eq.zero_product", "eq.solve_each"]),
    (r"\sin^2 x+\sin x\cos x=0", ["eq.factor_out", "eq.zero_product", "eq.solve_each"]),
    # homogeneous, the Pythagorean identity, double angles
    (r"3\sin^2 x=\cos^2 x", ["eq.trig_divide_cos"]),
    (r"\cos^2 x-\sin^2 x=\frac{1}{2}", ["eq.trig_pythagorean"]),
    (r"\sin 2x+\sin x=0", ["eq.trig_double_angle", "eq.factor_out"]),
    (r"\cos 2x+\sin^2 x=0", ["eq.trig_double_angle"]),
]


@pytest.mark.parametrize(("latex", "rules"), CASES, ids=[c[0] for c in CASES])
def test_trigonometric_equations_are_solved_with_verified_steps(
    latex: str, rules: list[str]
) -> None:
    _, _, steps = _solved(latex)
    assert [s.rule_id for s in steps][: len(rules)] == rules


def _key(step: Step) -> str:
    assert step.explanation is not None
    return step.explanation.key


def test_a_special_value_gives_the_angles_of_one_turn() -> None:
    _, result, steps = _solved(r"\sin x=\frac{1}{2}")
    assert to_latex(result) == r"x = \frac{\pi}{6} + 2\pi k \text{ or } x = \frac{5\pi}{6} + 2\pi k"
    assert _key(steps[0]) == "eq-trig-general-sin"


def test_another_value_uses_the_inverse_function() -> None:
    _, result, steps = _solved(r"\sin x=\frac{1}{3}")
    assert _key(steps[0]) == "eq-trig-general-sin-inverse"
    assert to_latex(result) == (
        r"x = \arcsin\left(\frac{1}{3}\right) + 2\pi k \text{ or } "
        r"x = \pi - \arcsin\left(\frac{1}{3}\right) + 2\pi k"
    )


def test_a_value_out_of_range_has_no_solution() -> None:
    _, result, steps = _solved(r"\cos x=-\frac{3}{2}")
    assert result == In(Sym("x"), EMPTY_SET)
    assert _key(steps[0]) == "eq-trig-range-cos"
    _, result, steps = _solved(r"\csc x=0")
    assert result == In(Sym("x"), EMPTY_SET)
    assert _key(steps[0]) == "eq-trig-range-csc"


def test_a_reciprocal_function_becomes_the_function_it_inverts() -> None:
    _, _, steps = _solved(r"\sec x=2")
    assert to_latex(steps[0].after) == r"\cos x = \frac{1}{2}"
    _, result, steps = _solved(r"\cot x=0")
    assert _key(steps[0]) == "eq-trig-cot-zero"
    assert to_latex(result) == r"x = \frac{\pi}{2} + \pi k"


def test_a_negative_coefficient_of_x_is_relabelled_and_shifted() -> None:
    _, result, steps = _solved(r"\cos\left(\frac{\pi}{2}-x\right)=\frac{1}{2}")
    assert [s.rule_id for s in steps][-2:] == ["eq.trig_relabel", "eq.trig_shift"]
    assert _key(steps[-1]) == "eq-trig-shift"
    assert to_latex(result) == r"x = \frac{\pi}{6} + 2\pi k \text{ or } x = \frac{5\pi}{6} + 2\pi k"


def test_families_are_listed_in_order() -> None:
    _, result, steps = _solved(r"2\sin^2 x-\sin x-1=0")
    assert steps[-1].rule_id == "eq.trig_shift" and _key(steps[-1]) == "eq-trig-order"
    assert to_latex(result) == (
        r"x = \frac{\pi}{2} + 2\pi k \text{ or } x = \frac{7\pi}{6} + 2\pi k"
        r" \text{ or } x = \frac{11\pi}{6} + 2\pi k"
    )


def test_a_start_of_a_whole_period_is_dropped() -> None:
    # 2x - π/4 = π/4 + 2πk or 7π/4 + 2πk: x = π/4 + πk or x = π + πk, and π + πk is πk
    _, result, _ = _solved(r"\cos\left(2x-\frac{\pi}{4}\right)=\frac{\sqrt{2}}{2}")
    assert to_latex(result) == r"x = \pi k \text{ or } x = \frac{\pi}{4} + \pi k"


def test_families_that_repeat_sooner_are_combined() -> None:
    _, result, steps = _solved(r"\sin x\cos x=0")
    assert steps[-1].rule_id == "eq.trig_combine"
    assert to_latex(result) == r"x = \frac{\pi k}{2}"


def test_a_homogeneous_equation_is_divided_by_a_power_of_the_cosine() -> None:
    _, _, steps = _solved(r"\sin^2 x-3\sin x\cos x+2\cos^2 x=0")
    assert steps[0].rule_id == "eq.trig_divide_cos"
    assert _key(steps[0]) == "eq-trig-divide-cos-power"
    assert to_latex(steps[0].after) == r"\tan^{2} x - 3\tan x + 2 = 0"


def test_even_powers_of_the_cosine_become_the_sine() -> None:
    _, _, steps = _solved(r"2\cos^2 x+3\sin x-3=0")
    assert steps[0].rule_id == "eq.trig_pythagorean"
    assert to_latex(steps[0].after) == r"2(1 - \sin^{2} x) + 3\sin x - 3 = 0"


def test_a_double_angle_is_written_with_the_single_angle() -> None:
    _, _, steps = _solved(r"\sin 2x=\cos x")
    assert to_latex(steps[0].after) == r"2\sin x\cos x = \cos x"


def test_powers_of_a_function_print_as_powers_after_the_substitution() -> None:
    _, _, steps = _solved(r"\cos 2x=\cos^2 x")
    texts = [to_latex(s.after) for s in _walk(tuple(steps))]
    assert r"\cos^{2} x - 1 = 0" in texts
    assert not any(r"(\cos x)^{2}" in t for t in texts)
    _, _, steps = _solved(r"4\cos^2 x-4\cos x+1=0")
    explanation = steps[0].explanation
    assert explanation is not None
    assert all(r"(\cos x)" not in to_latex(v) for _, v in explanation.params if isinstance(v, Expr))


@pytest.mark.parametrize(
    "latex",
    [
        r"\sin x+\cos x=1",  # a sin x + b cos x = c: a later work package
        r"\sin 3x=\sin x",  # sin A = sin B
        r"\sin x+\sin 3x=0",  # sums to products
        r"\tan x=\sin x",  # the tangent next to the sine
        r"\sin(x^2)=1",  # an argument that is not linear
        r"\sin x=\frac{x}{2}",  # the unknown outside the functions
    ],
)
def test_what_the_methods_leave_to_the_answer_engines(latex: str) -> None:
    goal, var = _goal(latex)
    assert solve_equation(goal, var, Context(variable=var)) is None


# -- the verifier: right and wrong steps ---------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, symbolic_equal, where)


def _statement(text: str) -> Expr:
    """A statement in x, with ``k`` an integer; ``\\text{ or }`` between
    its items; ``"empty"`` for no solution."""
    if text == "empty":
        return In(Sym("x"), EMPTY_SET)
    items = [substitute(parse_latex(t).expr, {Sym("k"): K}) for t in text.split(r"\text{ or }")]
    return items[0] if len(items) == 1 else Or(tuple(items))


def test_the_window_check_catches_a_missing_family_or_a_wrong_period() -> None:
    goal, var = _goal(r"\sin x=\frac{1}{2}")
    expected = _sympy_window(goal)
    right = _statement(r"x=\frac{\pi}{6}+2\pi k \text{ or } x=\frac{5\pi}{6}+2\pi k")
    assert _same(_window(right, var), expected)
    assert not _same(_window(_statement(r"x=\frac{\pi}{6}+2\pi k"), var), expected)
    period = _statement(r"x=\frac{\pi}{6}+2\pi k \text{ or } x=\frac{5\pi}{6}+\pi k")
    assert not _same(_window(period, var), expected)


RIGHT = [
    (r"\sin x=\frac12", r"x=\frac{\pi}{6}+2\pi k \text{ or } x=\frac{5\pi}{6}+2\pi k"),
    (r"\sin x=2", "empty"),
    (r"\sin x=-1", r"x=\frac{3\pi}{2}+2\pi k"),
    (r"\sin x=0", r"x=\pi k"),
    (r"\cos x=0", r"x=\frac{\pi}{2}+\pi k"),
    (r"\tan x=\sqrt{3}", r"x=\frac{\pi}{3}+\pi k"),
    (
        r"\cos(2x)=\frac{\sqrt{2}}{2}",
        r"2x=\frac{\pi}{4}+2\pi k \text{ or } 2x=\frac{7\pi}{4}+2\pi k",
    ),
    (r"2x+\frac{\pi}{3}=\frac{\pi}{6}+2\pi k", r"2x=-\frac{\pi}{6}+2\pi k"),
    (r"2x=-\frac{\pi}{6}+2\pi k", r"x=-\frac{\pi}{12}+\pi k"),
    (
        r"x=\frac{\pi}{4}+\frac{\pi k}{2}",
        r"x=\frac{\pi}{4}+\pi k \text{ or } x=\frac{3\pi}{4}+\pi k",
    ),
    (r"x=\frac{\pi}{6}+2\pi k", r"x=\frac{13\pi}{6}+2\pi k"),
    (r"x=-\frac{7\pi}{6}+2\pi k", r"x=\frac{5\pi}{6}+2\pi k"),
    (r"x=0 \text{ or } x=\pi k", r"x=\pi k"),
    (r"\sin x=\cos x", r"\tan x=1"),
    (r"\sin^2 x-3\sin x\cos x+2\cos^2 x=0", r"\tan^2 x-3\tan x+2=0"),
    (r"2\cos^2 x+3\sin x-3=0", r"2(1-\sin^2 x)+3\sin x-3=0"),
    (
        r"\sin x=\frac13",
        r"x=\arcsin\left(\frac13\right)+2\pi k"
        r" \text{ or } x=\pi-\arcsin\left(\frac13\right)+2\pi k",
    ),
    (r"\sec x=2", r"x=\frac{\pi}{3}+2\pi k \text{ or } x=\frac{5\pi}{3}+2\pi k"),
    (r"\sec x=\frac12", "empty"),
    (r"\tan x=-1", r"x=\frac{3\pi}{4}+\pi k"),
]

WRONG = [
    (r"\sin x=\frac12", r"x=\frac{\pi}{6}+2\pi k"),  # a family missing
    (r"\sin x=\frac12", r"x=\frac{\pi}{3}+2\pi k \text{ or } x=\frac{5\pi}{6}+2\pi k"),
    (r"\tan x=\sqrt{3}", r"x=\frac{\pi}{3}+2\pi k"),  # half the solutions
    (r"\tan x=-1", r"x=\frac{\pi}{4}+\pi k"),  # SymPy 1.14 calls tan(π/4 + π k) = 1 too
    (r"2x=-\frac{\pi}{6}+2\pi k", r"x=-\frac{\pi}{12}+2\pi k"),
    (r"x=\frac{\pi}{6}+2\pi k", r"x=\frac{\pi}{6}+\pi k"),
    (r"x=\frac{\pi}{6}+2\pi k", r"x=\frac{7\pi}{6}+2\pi k"),  # shifted by half a period
    (r"\sin x=2\cos x", r"\tan x=1"),
    (r"\cos^2 x=0", r"\tan^2 x=0"),  # divided by the cosine where it is 0
    (r"\sin x=2", r"x=\frac{\pi}{2}+2\pi k"),
]


@pytest.mark.parametrize(("before", "after"), RIGHT, ids=[f"{a} => {b}" for a, b in RIGHT])
def test_right_steps_are_verified(before: str, after: str) -> None:
    v = same_solutions(_statement(before), _statement(after), Sym("x"), _compare)
    assert v.status in OK, v


@pytest.mark.parametrize(("before", "after"), WRONG, ids=[f"{a} => {b}" for a, b in WRONG])
def test_wrong_steps_are_not_verified(before: str, after: str) -> None:
    v = same_solutions(_statement(before), _statement(after), Sym("x"), _compare)
    assert v.status not in OK, v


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


def test_a_general_solution_with_a_wrong_angle_is_not_verified() -> None:
    wrong = _statement(r"x=\frac{\pi}{6}+2\pi k \text{ or } x=\frac{2\pi}{3}+2\pi k")
    assert _broken(r"\sin x=\frac{1}{2}", 0, wrong) is VStatus.FAILED


def test_a_combined_family_that_adds_solutions_is_not_verified() -> None:
    goal, var = _goal(r"\sin x\cos x=0")
    found = solve_equation(goal, var, Context(variable=var))
    assert found is not None
    last = len(found.steps) - 1
    assert found.steps[last].rule_id == "eq.trig_combine"
    assert _broken(r"\sin x\cos x=0", last, _statement(r"x=\frac{\pi k}{4}")) not in OK


# -- the oracle ---------------------------------------------------------------------------------
def test_the_oracle_works_around_sympys_tangent_of_a_family() -> None:
    right = substitute(parse_latex(r"\tan\left(\frac{3\pi}{4}+\pi k\right)+1").expr, {Sym("k"): K})
    wrong = substitute(parse_latex(r"\tan\left(\frac{3\pi}{4}+\pi k\right)-1").expr, {Sym("k"): K})
    zero = parse_latex("0").expr
    assert symbolic_equal(right, zero) is True
    assert symbolic_equal(wrong, zero) is not True


def test_the_oracle_reads_inverse_secants_as_real_families() -> None:
    goal, var = _goal(r"\sec x=3")
    found = solve_real(goal, var)
    read = solution_families(found, var)
    assert read is not None and not read[0] and len(read[1]) == 2


# -- random equations against SymPy -----------------------------------------------------
VALUES = {
    "sin": ["0", r"\frac{1}{2}", r"-\frac{1}{2}", r"\frac{\sqrt{2}}{2}", r"-\frac{\sqrt{3}}{2}"],
    "cos": ["1", "-1", r"\frac{\sqrt{3}}{2}", r"-\frac{\sqrt{2}}{2}", r"\frac{1}{4}", "2"],
    "tan": ["0", "1", "-1", r"\sqrt{3}", r"-\frac{\sqrt{3}}{3}", "2"],
}


def _check_random(latex: str) -> bool:
    goal, var = _goal(latex)
    found = solve_equation(goal, var, Context(variable=var))
    if found is None:
        return False
    d = verify_derivation(found, unknown=var)
    assert all(
        s.verification is not None and s.verification.status in OK for s in _walk(d.steps)
    ), latex
    assert _same(_window(d.result, var), _sympy_window(goal)), (latex, to_latex(d.result))
    return True


def test_random_equations_in_one_function_against_sympy() -> None:
    rng = random.Random(4501)
    solved = 0
    for _ in range(30):
        fn = rng.choice(sorted(VALUES))
        p = rng.choice(["", "2", "3", r"\frac{1}{2}", "-"])
        shift = rng.choice(["", r"+\frac{\pi}{6}", r"-\frac{\pi}{4}", r"+\pi"])
        a = rng.choice(["", "2", "3"])
        c = rng.choice(VALUES[fn])
        right = c if not a else f"{a}\\cdot{{{c}}}"
        latex = rf"{a}\{fn}\left({p}x{shift}\right)={right}"
        solved += _check_random(latex)
    assert solved == 30


def test_random_quadratics_in_one_function_against_sympy() -> None:
    rng = random.Random(4502)
    solved = 0
    roots = [(1, 2), (-1, 2), (1, 1), (-1, 1), (0, 1), (3, 1), (1, 3)]  # p/q
    for _ in range(25):
        fn = rng.choice(["sin", "cos", "tan"])
        (p1, q1), (p2, q2) = rng.sample(roots, 2)
        # (q1 f - p1)(q2 f - p2) = 0, expanded
        a, b, c = q1 * q2, -(q1 * p2 + q2 * p1), p1 * p2
        latex = rf"{a}\{fn}^2 x+({b})\{fn} x+({c})=0"
        solved += _check_random(latex)
    assert solved == 25


def test_random_homogeneous_equations_against_sympy() -> None:
    rng = random.Random(4503)
    solved = 0
    for _ in range(20):
        m, n = rng.sample([-2, -1, 0, 1, 2, 3], 2)
        # (sin x - m cos x)(sin x - n cos x) = 0, expanded
        latex = rf"\sin^2 x+({-(m + n)})\sin x\cos x+({m * n})\cos^2 x=0"
        solved += _check_random(latex)
    assert solved == 20


# -- documents -------------------------------------------------------------------------
def test_the_document_states_that_k_is_an_integer() -> None:
    doc = solve(r"\sin x=\frac{1}{2}", task="solve")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["text"] == "x = pi/6 + 2*pi*k or x = 5*pi/6 + 2*pi*k"
    assert [c["latex"] for c in doc["conditions"]] == [r"k \in \mathbb{Z}"]
    assert doc["verification"]["status"] == "passed"
    assert doc["steps"][0]["explanation"].startswith("On the unit circle the sine is the height")


def test_a_document_with_no_solution_has_no_integer() -> None:
    doc = solve(r"\sin x=2", task="solve")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"x \in \varnothing"
    assert doc["conditions"] == []
