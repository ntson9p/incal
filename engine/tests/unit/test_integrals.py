"""The integral solver (P2.1) and its pipeline integration (P2.0).

Every expected antiderivative comes from the oracle (SymPy) at test time and
is compared up to a constant; the solver's own steps are verified one by
one (CLAUDE.md)."""

from __future__ import annotations

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import Apply, Derivative, Integral, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.router import route
from incal.solvers.integral import integrate, realify
from incal.solvers.integral.table import TABLE_KINDS
from incal.verify import antiderivative, verify_derivation, worst_status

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
    r"\sqrt{2x+1}",
    # substitution
    r"x e^{x^2}",
    r"\frac{x}{x^2+1}",
    r"\sin^2 x\cos x",
    r"\frac{\ln x}{x}",
    r"\frac{1}{x\ln x}",
    r"x\sqrt{x^2+1}",
    r"\frac{1}{1+\sqrt{x}}",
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
]

UNCASED = [
    # SymPy answers these with cases (Piecewise), so there is no single
    # oracle answer to compare with; the answer must still pass the
    # derivative check on the whole real domain (both branches x < -a and
    # x > a), which is what the secant substitution has to get right.
    r"\frac{\sqrt{4x^2-1}}{x}",
    r"\frac{\sqrt{x^2-4}}{x}",
    r"\frac{1}{x^2\sqrt{x^2-4}}",
]


def _walk(d: Derivation) -> list[Step]:
    return [s for top in d.steps for s in top.walk()]


@pytest.mark.parametrize("integrand", SOLVED)
def test_solved_with_verified_steps(integrand: str) -> None:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    assert antiderivative(f, d.result, x).status != VStatus.FAILED
    # The oracle can integrate it too (two antiderivatives of f agree up to
    # a constant on each interval where f is real).
    found = oracle.integrate(f, x)
    assert any(antiderivative(f, e, x).status != VStatus.FAILED for e in (found, realify(found)))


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


def test_pipeline_gap_for_nonelementary_part() -> None:
    doc = solve(r"\int \left(x + e^{x^2}\right)dx")
    assert doc["status"] == "partial_steps"
    rules = [s["rule_id"] for s in doc["steps"]]
    assert "core.gap" in rules
    assert "int.table" in rules


def test_pipeline_integrate_task_and_definite() -> None:
    doc = solve("x^2", task="integrate")
    assert doc["status"] == "full_steps"
    definite = solve(r"\int_0^1 x^2\,dx")
    assert definite["status"] in ("answer_only", "full_steps")
    assert definite["verification"]["status"] != "failed"


def test_deterministic() -> None:
    a = solve(r"\int \frac{x+1}{x^2-5x+6}\,dx")
    b = solve(r"\int \frac{x+1}{x^2-5x+6}\,dx")
    assert a == b
