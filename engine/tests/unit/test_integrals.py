"""The integral solver (P2.1) and its pipeline integration (P2.0).

Every expected antiderivative comes from the oracle (SymPy) at test time and
is compared up to a constant; the solver's own steps are verified one by
one (CLAUDE.md)."""

from __future__ import annotations

import shutil
from collections.abc import Callable

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import Apply, Derivative, Expr, Int, Integral, Sym
from incal.oracle.engine import Candidate, Task
from incal.oracle.engines import GiacEngine, MaximaEngine
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.router import route
from incal.solvers.integral import integrate, realify
from incal.solvers.integral.definite import continuous_on
from incal.solvers.integral.table import TABLE_KINDS
from incal.verify import antiderivative, equivalent, verify_derivation, worst_status

Reference = Callable[[Expr, Sym], list[Expr]]
"""The ``reference`` fixture (tests/conftest.py): antiderivatives from the oracles."""

x = Sym("x")

SOLVED = [
    # table and linearity
    r"3x^2-4x+7",
    r"\frac{1}{x^3}",
    r"x^2\sqrt{x}",
    r"\frac{x^2+1}{x}",
    r"2^x",
    r"\cos(3x+1)",
    r"\sec x\tan x",
    r"\frac{1}{x^2+9}",
    r"\frac{1}{\sqrt{4-x^2}}",
    r"\csc x",
    r"(2x+1)^5",
    # trigonometric identities, conjugates and multiple angles
    r"\frac{\sin^2 x}{1-\cos x}",
    r"\frac{1}{1+\cos 2x}",
    r"\frac{\cos 2x}{\cos^2 x\sin^2 x}",
    r"\frac{1}{1+\sin x}",
    r"\frac{1}{\sin^2 x\cos^2 x}",
    r"\frac{\sin^2 x}{\cos^4 x}",
    r"\frac{\sin 2x}{1+\cos^2 x}",
    # exponentials with several bases
    r"3^x 2^x",
    r"\frac{2^x+3^x}{6^x}",
    # powers of an irreducible quadratic (reduction formula)
    r"\frac{1}{(x^2+4)^{2}}",
    r"\frac{1}{(x^2+1)^3}",
    r"\frac{1}{(x^2+2x+2)^2}",
    r"\frac{1}{(x-1)(x^2+1)^2}",
    r"\frac{1}{(2x^2+2x+5)^2}",
    r"\frac{3x+4}{(x^2+2x+5)^2}",
    r"\frac{x-1}{(3x^2+x+1)^3}",
    # u = x^2 and fractional trigonometric powers
    r"\frac{x}{1+x^4}",
    # roots of powers
    r"\sqrt{x^3}",
    r"\sqrt[4]{x^3}",
    r"\sqrt{x\sqrt{x\sqrt{x}}}",
    r"\sqrt{(2x+1)^3}",
    r"\sqrt{2x+1}",
    # substitution
    r"x e^{x^2}",
    r"\frac{x}{x^2+1}",
    r"\sin^2 x\cos x",
    r"\frac{\ln x}{x}",
    r"\frac{1}{x\ln x}",
    r"x\sqrt{x^2+1}",
    r"\frac{1}{1+\sqrt{x}}",
    r"\frac{1}{(1+x)x^{\frac{3}{2}}}",
    r"\frac{x^{\frac{3}{2}}}{1+x}",
    r"\frac{1}{e^x+1}",
    # parts
    r"x^2 e^x",
    r"x\sin x",
    r"\ln x",
    r"\arctan x",
    r"\arcsin x",
    r"(\ln x)^2",
    r"e^x\sin x",
    r"e^{2x}\cos(3x)",
    # rational functions
    r"\frac{1}{(x-1)(x+2)}",
    r"\frac{x^3}{x^2+1}",
    r"\frac{2x+3}{x^2+2x+5}",
    r"\frac{1}{-x^2-1}",
    r"\frac{x}{-x^2+x-2}",
    r"\frac{1}{x(x^2+1)}",
    r"\frac{1}{(x-1)^2(x+1)}",
    r"\frac{1}{x^4-1}",
    r"\frac{1}{\sqrt{3-2x-x^2}}",
    # trigonometric
    r"\sin^3 x",
    r"\cos^2 x",
    r"\sin^2 x\cos^2 x",
    r"\tan^3 x",
    r"\sec^4 x",
    r"\tan^3 x\sec x",
    r"\sin(3x)\cos(2x)",
    r"\sec^3 x",
    r"\csc^3 x",
    r"\frac{1}{\sec x}",
    r"\sin x\tan x",
    r"\frac{\sin^2 x}{\cos x}",
    # trigonometric substitution (sine, tangent, secant)
    r"\sqrt{9-x^2}",
    r"\frac{x^2}{\sqrt{1-x^2}}",
    r"\sqrt{x^2+1}",
    r"\frac{1}{(x^2+4)^{3/2}}",
    r"\frac{\sqrt{x^2-9}}{x^2}",
    r"\frac{x^2}{\sqrt{x^2-4}}",
    # algebraic substitution u = \sqrt{x^2 + c}
    r"\frac{x^3}{\sqrt{x^2+1}}",
    # hyperbolic functions: identities, the table, exponentials
    r"\sinh^2 x",
    r"\cosh^2(3x)",
    r"\sinh^2 x\cosh^2 x",
    r"\tanh^2 x",
    r"\coth^2 x",
    r"\tanh^3 x",
    r"\frac{1}{1+\cosh x}",
    r"\frac{\sinh^2 x}{\cosh^4 x}",
    r"\operatorname{sech} x",
    r"\operatorname{csch}(2x)",
    r"\sinh x\sinh 3x",
    r"\sinh 2x\cosh x",
    r"e^{x}\sinh x",
    r"e^{-x}\cosh x",
    r"e^{2x}\cosh x",
    r"\cosh x\cos x",
    r"\sin x\cos 3x",
    r"\cos x\cos 2x\cos 3x",
    # substitution u = 1/x, u = x^x; exponentials of logarithms
    r"\frac{e^{1/x}}{x^3}",
    r"\frac{1}{x^2}\sin\frac{1}{x}",
    r"x^{x}(1+\ln x)",
    r"e^{2\ln x+x}",
]

UNCASED = [
    # SymPy answers these with cases (Piecewise), so there is no single
    # oracle answer to compare with; the answer must still pass the
    # derivative check on the whole real domain (both branches x < -a and
    # x > a), which is what the secant substitution has to get right.
    r"\frac{\sqrt{4x^2-1}}{x}",
    r"\frac{\sqrt{x^2-4}}{x}",
    r"\frac{1}{x^2\sqrt{x^2-4}}",
    # real odd roots of negative numbers
    r"\frac{1}{\sqrt[3]{x^2}}",
]


def _walk(d: Derivation) -> list[Step]:
    return [s for top in d.steps for s in top.walk()]


@pytest.mark.parametrize("integrand", SOLVED)
def test_solved_with_verified_steps(integrand: str, reference: Reference) -> None:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    assert antiderivative(f, d.result, x).status != VStatus.FAILED
    # The oracle can integrate it too (two antiderivatives of f agree up to
    # a constant on each interval where f is real).
    answers = reference(f, x)
    if not answers:
        pytest.skip("no reference oracle answered")
    assert any(antiderivative(f, e, x).status != VStatus.FAILED for e in answers)


SYMPY_WEAK = [
    # SymPy 1.14 cannot integrate the first, answers the second with a
    # RootSum, and answers the third wrongly for real x (2^{4x}/ln 2 + x;
    # our verifier rejects it). Giac and Maxima are the oracles here, where
    # installed.
    r"\frac{\cos 2x}{\cos x-\sin x}",
    r"\frac{2^{2x}-1}{2^x-1}",
    r"\frac{2^{x}}{1+4^{x}}",
    # SymPy answers with cases, or gives up
    r"\frac{x}{\sqrt{1-x^4}}",
    r"\frac{\cos^3 x}{\sqrt{\sin x}}",
    r"\sinh(\ln x)",
    # SymPy answers with cases; parts, then u = \sqrt{x^2 - 1} with |x| = \sqrt{u^2 + 1}
    r"\operatorname{arcsec} x",
    r"\operatorname{arccsc} x",
    r"\cosh^{-1} x",
    # SymPy answers with a Meijer G function; u = \sqrt{x - 1}\sqrt{x + 1}
    r"\frac{x}{\sqrt{x-1}\sqrt{x+1}}",
]


@pytest.mark.parametrize("integrand", SYMPY_WEAK)
def test_solved_where_sympy_is_weak(integrand: str) -> None:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    assert antiderivative(f, d.result, x).status != VStatus.FAILED
    answers: list[Expr] = []
    for program, engine_type in (("giac", GiacEngine), ("maxima", MaximaEngine)):
        if shutil.which(program) is None:
            continue
        engine = engine_type()
        try:
            found = engine.solve(Task("integral.indefinite", f, x), 20.0)
        finally:
            engine.close()
        if isinstance(found, Candidate):
            answers.append(found.answer)
    if shutil.which("giac") or shutil.which("maxima"):
        assert any(antiderivative(f, a, x).status != VStatus.FAILED for a in answers)


@pytest.mark.parametrize("integrand", UNCASED)
def test_solved_on_both_branches(integrand: str) -> None:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    assert antiderivative(f, d.result, x).status != VStatus.FAILED


def test_secant_substitution_is_checked_for_x_above_a() -> None:
    f = parse_latex(r"\frac{x^2}{\sqrt{x^2-4}}").expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    (top,) = d.steps
    assert top.rule_id == "int.trig_substitution"
    rewrite = top.children[0]
    assert rewrite.rule_id == "int.trig_substitution_rewrite"
    assert rewrite.conditions_added  # x > 2, where θ = arcsec(x/2)
    assert not top.conditions_added  # the answer itself holds for x < -2 too


def test_every_message_exists() -> None:
    bundle = load_bundle("en")
    keys = {f"int-table-{k}" for k in TABLE_KINDS}
    for integrand in [*SOLVED, *UNCASED]:
        d = integrate(Integral(parse_latex(integrand).expr, x), Context(variable=x))
        assert d is not None
        for step in _walk(d):
            keys.add(step.title.key.removesuffix(".title"))
            if step.explanation is not None:
                keys.add(step.explanation.key)
    missing = sorted(k for k in keys if not bundle.has(k) or not bundle.has(f"{k}.title"))
    assert missing == []


def test_routing() -> None:
    p = route(parse_latex(r"\int x^2\,dx").expr)
    assert (p.kind, p.task, p.variable) == ("integral", "integrate", x)
    p = route(parse_latex(r"2\int x\,dx").expr)
    assert p.kind == "integral"
    p = route(parse_latex(r"x^2").expr, "integrate")
    assert p.kind == "integral"
    assert p.goal == Integral(parse_latex("x^2").expr, x)
    p = route(parse_latex(r"\int_0^1 x^2\,dx").expr)
    assert p.kind == "definite"
    p = route(Derivative(Integral(x, x), x))
    assert p.kind == "derivative"


def test_realify() -> None:
    log = Apply("ln", (x,))
    assert realify(log) == Apply("ln", (Apply("abs", (x,)),))
    assert realify(parse_latex(r"\ln(x^2+1)").expr) == parse_latex(r"\ln(x^2+1)").expr
    acosh = Apply("arcosh", (x,))
    f = parse_latex(r"\frac{1}{\sqrt{x^2-1}}").expr
    assert antiderivative(f, acosh, x).status == VStatus.FAILED
    assert antiderivative(f, realify(acosh), x).status != VStatus.FAILED


def test_pipeline_full_steps_and_constant() -> None:
    doc = solve(r"\int x e^{x}\,dx")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"].endswith("+ C")
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["steps"][-1]["rule_id"] == "int.constant_of_integration"
    # the constant gets another name when the problem uses C
    doc2 = solve(r"\int C x\,dx")
    assert doc2["answer"] is not None
    assert doc2["answer"]["latex"].endswith("+ K")


@pytest.mark.parametrize(
    ("problem", "conditions"),
    [
        # only what is not true of itself is said
        (r"\int \cos(\sqrt{2}x)\,dx", []),
        (r"\int \frac{dx}{x^2+\pi}", []),
        (r"\int \frac{dx}{x^2+a^2}", [r"a \neq 0"]),
        (r"\int \frac{dx}{x^2+a}", ["a > 0"]),
    ],
)
def test_conditions_are_for_letters(problem: str, conditions: list[str]) -> None:
    result = solve(problem)
    assert result["status"] == "full_steps"
    assert [c["latex"] for c in result["conditions"]] == conditions


def test_pipeline_gap_for_nonelementary_part() -> None:
    doc = solve(r"\int \left(x + \sin(x^2)\right)dx")  # a Fresnel integral
    assert doc["status"] == "partial_steps"
    rules = [s["rule_id"] for s in doc["steps"]]
    assert "core.gap" in rules
    assert "int.table" in rules


def test_pipeline_integrate_task() -> None:
    doc = solve("x^2", task="integrate")
    assert doc["status"] == "full_steps"


DEFINITE = [
    r"\int_0^1 x^2\,dx",
    r"\int_0^{\pi} \sin x\,dx",
    r"\int_1^e \ln x\,dx",
    r"\int_0^{\pi/4} \tan x\,dx",
    r"\int_0^1 x e^x\,dx",
    r"\int_0^1 \frac{1}{1+x^2}\,dx",
    r"\int_0^2 \sqrt{4-x^2}\,dx",
    r"\int_2^3 \frac{1}{x^2-1}\,dx",
    r"\int_0^{\pi/2} \sin^2 x\,dx",
    r"\int_1^2 \frac{x+1}{x}\,dx",
    r"\int_{-\pi}^{\pi} x^2\sin x\,dx",
    r"\int_{-1}^{1} x^3\,dx",
    r"\int_1^8 \frac{1}{x}\,dx",
    r"\int_{-2}^{-1} \frac{1}{x}\,dx",
]


def _value(problem: str) -> Expr:
    goal = parse_latex(problem).expr
    assert isinstance(goal, Integral)
    assert goal.lower is not None and goal.upper is not None
    return oracle.integrate_definite(goal.expr, goal.var, goal.lower, goal.upper)


@pytest.mark.parametrize("problem", DEFINITE)
def test_definite_full_steps(problem: str) -> None:
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(answer, _value(problem)).status != VStatus.FAILED


NO_FTC = [
    # f is not continuous on the interval: the integral is improper and
    # F(b) - F(a) would be wrong (-2 here)
    r"\int_{-1}^{1} \frac{1}{x^2}\,dx",
    r"\int_0^1 \frac{1}{\sqrt{x}}\,dx",
    r"\int_1^{\infty} \frac{1}{x^2}\,dx",
    # an antiderivative with a jump inside the interval (naive FTC gives 0)
    r"\int_0^{2\pi} \frac{1}{2+\cos x}\,dx",
]


@pytest.mark.parametrize("problem", NO_FTC)
def test_no_naive_ftc(problem: str) -> None:
    """``F(b) - F(a)`` is never applied to the whole integral (improper
    integrals start with their definition as a limit, :mod:`.improper`)."""
    doc = solve(problem)
    if doc["steps"]:
        assert doc["steps"][0]["rule_id"] != "int.ftc"
    assert doc["verification"]["status"] != "failed"
    answer = parse_latex(doc["answer"]["latex"]).expr
    assert equivalent(answer, _value(problem)).status != VStatus.FAILED


@pytest.mark.parametrize(
    "problem", [r"\int_{-1}^{1}\frac{\sin x}{1+x^4}\,dx", r"\int_{-1}^{1}e^{x^2}\sin x\,dx"]
)
def test_odd_symmetry(problem: str) -> None:
    """No elementary antiderivative, so no oracle answer either: the step
    to 0 is checked by quadrature."""
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert [s["rule_id"] for s in doc["steps"]] == ["int.odd_symmetry"]
    assert doc["verification"]["status"] in ("passed", "numeric")


def test_continuity_certificate() -> None:
    f = parse_latex(r"\frac{1}{(x-1)^2}").expr
    assert not continuous_on((f,), x, Int(0), Int(2))  # a double pole, no sign change
    assert continuous_on((f,), x, Int(2), Int(3))
    root = parse_latex(r"\sqrt{1-x^2}").expr
    assert continuous_on((root,), x, Int(-1), Int(1))  # zero radicand at the ends is fine
    assert not continuous_on((root,), x, Int(0), Int(2))
    assert not continuous_on((parse_latex(r"\tan x").expr,), x, Int(1), Int(2))
    assert continuous_on((parse_latex(r"x^2").expr,), x, Int(0), Sym("a"))
    assert not continuous_on((parse_latex(r"\frac{1}{x}").expr,), x, Int(1), Sym("a"))


def test_deterministic() -> None:
    a = solve(r"\int \frac{x+1}{x^2-5x+6}\,dx")
    b = solve(r"\int \frac{x+1}{x^2-5x+6}\,dx")
    assert a == b
