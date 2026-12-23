"""Definite integrals done in pieces: absolute values removed by splitting
the interval where their arguments change sign, removable singularities
cancelled, and the exact zeros both rely on.

Every expected value comes from the oracle (SymPy) at test time and is
compared with ``equivalent``; the steps are verified one by one
(CLAUDE.md)."""

from __future__ import annotations

from itertools import pairwise

import mpmath
import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.nodes import Expr, Int, Integral, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import SolutionDoc, StepDoc
from incal.solvers.integral.zeros import number, sign_at, zeros_on
from incal.verify import equivalent
from incal.verify.evaluate import mp_value

x = Sym("x")
OK = (VStatus.PASSED, VStatus.NUMERIC)


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def _value(problem: str) -> Expr:
    goal = p(problem)
    assert isinstance(goal, Integral)
    assert goal.lower is not None and goal.upper is not None
    return oracle.integrate_definite(goal.expr, goal.var, goal.lower, goal.upper)


def _steps(steps: list[StepDoc]) -> list[StepDoc]:
    out: list[StepDoc] = []
    for s in steps:
        out.append(s)
        out.extend(_steps(s["children"]))
    return out


def _check_full_steps(problem: str, doc: SolutionDoc) -> set[str]:
    """Full steps, every step verified, the answer equal to the oracle's;
    returns the rule ids used."""
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    steps = _steps(doc["steps"])
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in steps)
    assert doc["answer"] is not None
    answer = p(doc["answer"]["latex"])
    assert equivalent(answer, _value(problem)).status in OK
    return {s["rule_id"] for s in steps}


ABSOLUTE = [
    # the corpus category absolute-value
    r"\int_{-1}^{1}|x|\,dx",
    r"\int_{-2}^{3}|x|\,dx",
    r"\int_0^3|x-1|\,dx",
    r"\int_{-1}^{2}|x^2-1|\,dx",
    r"\int_0^{2\pi}|\sin x|\,dx",
    r"\int_{-2}^{2}|x+1|\,dx",
    r"\int_{-1}^{1}e^{|x|}\,dx",
    r"\int_{0}^{\pi}\left|\cos x\right|dx",
    r"\int_0^4\left|x^2-4x+3\right|dx",
    # reversed bounds, a power, a product
    r"\int_{3}^{0}|x-1|\,dx",
    r"\int_{-1}^{3}|x-1|^{3}\,dx",
    r"\int_{0}^{3}x|x-1|\,dx",
    # zeros that are surds
    r"\int_{-2}^{2}|x^2-2|\,dx",
    r"\int_{-1}^{2}|2-x^2|\,dx",
    r"\int_{0}^{2}|x^2-x-1|\,dx",
    # zeros of sin and cos: several, and between bounds that are not multiples of π
    r"\int_{0}^{\pi}|\sin(2x)|\,dx",
    r"\int_{0}^{2\pi}|\cos x|\,dx",
    r"\int_{0}^{4}|\sin x|\,dx",
    # several and nested absolute values
    r"\int_{-1}^{2}\left(|x|+|x-1|\right)dx",
    r"\int_{-2}^{2}\left||x|-1\right|dx",
]


@pytest.mark.parametrize("problem", ABSOLUTE)
def test_absolute_values_are_split_at_sign_changes(problem: str) -> None:
    rules = _check_full_steps(problem, solve(problem))
    assert {"int.abs_split", "int.abs_sign", "int.add_parts"} <= rules


@pytest.mark.parametrize(
    "problem",
    [
        r"\int_1^2|x|\,dx",  # no zero inside: x ≥ 0 on the whole interval
        r"\int_0^2|(x-1)^2|\,dx",  # a double zero: no sign change, no split
    ],
)
def test_absolute_value_removed_without_a_split(problem: str) -> None:
    rules = _check_full_steps(problem, solve(problem))
    assert "int.abs_sign" in rules
    assert "int.abs_split" not in rules


def test_odd_integrand_with_an_absolute_value() -> None:
    problem = r"\int_{-1}^{1}x|x|\,dx"
    rules = _check_full_steps(problem, solve(problem))
    assert rules == {"int.odd_symmetry"}  # |-x| = |x|


def test_each_piece_states_its_sign() -> None:
    doc = solve(r"\int_{-1}^{2}|x^2-1|\,dx")
    signs = [s for s in _steps(doc["steps"]) if s["rule_id"] == "int.abs_sign"]
    assert len(signs) == 2  # [-1, 1] and [1, 2]
    for s in signs:
        assert s["explanation_key"] == "int-abs-sign"
        assert s["verification"]["status"] in ("passed", "numeric")


@pytest.mark.parametrize(
    "problem",
    [
        r"\int_0^2|x^3-2|\,dx",  # the zero of an irreducible cubic is not located
        r"\int_0^{a}|x-1|\,dx",  # a bound that is not a number
    ],
)
def test_absolute_value_not_split_without_exact_zeros(problem: str) -> None:
    doc = solve(problem)
    rules = {s["rule_id"] for s in _steps(doc["steps"])}
    assert "int.abs_split" not in rules
    assert "int.abs_sign" not in rules
    assert doc["verification"]["status"] != "failed"


REMOVABLE = [
    r"\int_0^2 \frac{x^2-1}{x-1}\,dx",
    r"\int_1^2 \frac{x^2-1}{x-1}\,dx",  # the singular point is a bound
    r"\int_0^3 \frac{x^2-3x+2}{x-1}\,dx",
    r"\int_{0}^{4}\frac{x-2}{\sqrt{x}-\sqrt{2}}\,dx",
    r"\int_{0}^{9}\frac{x-4}{\sqrt{x}-2}\,dx",
]


@pytest.mark.parametrize("problem", REMOVABLE)
def test_removable_singularity_is_cancelled(problem: str) -> None:
    rules = _check_full_steps(problem, solve(problem))
    assert {"int.removable_singularity", "int.ftc"} <= rules


@pytest.mark.parametrize(
    "problem",
    [
        # cancelling leaves a pole at x = 2: the integral diverges
        r"\int_0^3 \frac{x^2-1}{(x-1)(x-2)}\,dx",
        # nothing to cancel: an infinite discontinuity
        r"\int_{-1}^{8}\frac{dx}{\sqrt[3]{x}}",
    ],
)
def test_no_cancelling_across_a_pole(problem: str) -> None:
    """The integral is improper: the fundamental theorem is used only on
    the bounded intervals inside its definition as a limit."""
    doc = solve(problem)
    steps = _steps(doc["steps"])
    assert "int.removable_singularity" not in {s["rule_id"] for s in steps}
    assert all(s["before"].startswith("\\lim") for s in steps if s["rule_id"] == "int.ftc")
    assert doc["steps"][0]["rule_id"] == "int.improper_split"
    assert doc["verification"]["status"] != "failed"


# -- exact zeros -----------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("g", "lo", "hi"),
    [
        (r"x^2-2", "0", "2"),
        (r"x^3-x", "-2", "2"),
        (r"x(x^2-x-1)", "-1", "2"),
        (r"(x-1)^2(x+3)", "-4", "4"),
        (r"\sin x", r"-\pi", r"3\pi"),
        (r"\cos(2x)", "0", r"\pi"),
        (r"\sin\left(x-\frac{\pi}{3}\right)", "0", "4"),
        (r"\ln x", r"\frac{1}{2}", "2"),
        (r"x e^{x}", "-1", "1"),
        (r"x^2-x-1", "-1", "2"),
    ],
)
def test_zeros_are_exact_and_complete(g: str, lo: str, hi: str) -> None:
    f, a, b = p(g), p(lo), p(hi)
    found = zeros_on([f], x, a, b)
    assert found
    for z in found:  # each one is a zero
        assert equivalent(substitute(f, {x: z}), Int(0)).status in OK
    # and there is none in between: the sign is the same at many points of
    # each gap
    cuts = [number(c) for c in (a, *found, b)]
    for left, right in pairwise(cuts):
        assert left is not None and right is not None and left < right
        signs = {sign_at(f, x, left + (right - left) * mpmath.mpf(k) / 41) for k in range(1, 41)}
        assert len(signs) == 1 and None not in signs


def test_zeros_refused_when_not_exact() -> None:
    assert zeros_on([p(r"x^3-2")], x, Int(0), Int(2)) is None
    assert zeros_on([p(r"\sin(x^2)")], x, Int(0), Int(2)) is None
    assert zeros_on([p(r"x-\frac{1}{2}")], x, Int(0), Int(1), closed=True) is not None


@pytest.mark.parametrize(
    ("latex", "low", "high"),
    [(r"\ln(\ln x)", 2, 4), (r"\ln(\ln(2x+1))", 0, 3), (r"\ln(\ln(\ln x))", 4, 20)],
)
def test_the_zero_of_nested_logarithms(latex: str, low: int, high: int) -> None:
    f = parse_latex(latex).expr
    (x,) = f.free_symbols()
    found = zeros_on([f], x, Int(low), Int(high))
    assert found is not None
    values = [mp_value(z, {}) for z in found]
    assert len(values) == 1
    ends = (low + 1.1, high - 0.5)
    root = mpmath.findroot(lambda t: mp_value(f, {x: t}), ends, solver="anderson")
    assert abs(values[0] - root) < 1e-9


def test_zeros_on_a_closed_interval_include_the_bounds() -> None:
    g = p(r"x^2-1")
    assert zeros_on([g], x, Int(-1), Int(1)) == []
    closed = zeros_on([g], x, Int(-1), Int(1), closed=True)
    assert closed is not None and len(closed) == 2
    for z, bound in zip(closed, (Int(-1), Int(1)), strict=True):
        assert equivalent(z, bound).status in OK
