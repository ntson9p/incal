"""Rationalizing substitutions, the Weierstrass substitution and the harmonic
form, partial fractions with parameters (cover-up rule) and over
biquadratic factors, symbolic squares in the table, and completing the
square under a root.

Every expected antiderivative comes from an oracle at test time (SymPy, or
Giac / Maxima where SymPy fails) and is compared up to a constant: both
must pass the derivative check on the whole real domain. The solver's own
steps are verified one by one (CLAUDE.md)."""

from __future__ import annotations

import shutil
from collections.abc import Callable

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.build import add, mul
from incal.ir.nodes import Apply, Expr, Frac, Int, Integral, Lt, Ne, Sym
from incal.ir.subst import substitute
from incal.oracle.engine import Candidate, Task
from incal.oracle.engines import GiacEngine, MaximaEngine
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.solvers.integral import integrate
from incal.solvers.integral.rational import cover_up
from incal.verify import antiderivative, verify_derivation, worst_status
from incal.verify.check import derivation_conditions

Reference = Callable[[Expr, Sym], list[Expr]]
"""The ``reference`` fixture (tests/conftest.py): antiderivatives from the oracles."""

x = Sym("x")
a, b = Sym("a"), Sym("b")
PI = parse_latex(r"\pi").expr

SYMPY_AGREES = [
    # several roots of x: u = x^{1/lcm}
    r"\frac{1}{\sqrt{x}-\sqrt[4]{x}}",
    r"\frac{1}{\sqrt{x}+\sqrt[4]{x}}",
    # harmonic form and the Weierstrass substitution
    r"\frac{1}{\sin x+\cos x}",
    r"\frac{1}{3+5\sin x}",
    r"\frac{1}{1+\sin x+\cos x}",
    r"\frac{1}{(\sin x+\cos x)^2}",
    r"\frac{1}{3\sin x-4\cos x}",
    # parameters
    r"\frac{1}{a^2x^2+1}",
    r"\frac{1}{x(x+a)}",
    r"\frac{1}{(x+a)(x+b)}",
    r"\frac{1}{(x-a)(x+a)}",
    r"\frac{x}{(x+a)(x+b)}",
    # biquadratic denominators
    r"\frac{1}{x^4+1}",
    r"\frac{1}{x^4+4}",
    r"\frac{1+x^2}{1+x^4}",
    r"\frac{1}{x^4+x^2+1}",
    r"\frac{1}{x^4-3x^2+1}",
    r"\frac{1}{x^4+x^2+4}",
    # completing the square under a root
    r"\frac{1}{\sqrt{x(4-x)}}",
    # clearing negative powers of e^x
    r"\frac{1}{e^x-e^{-x}}",
    # fractions and negative powers of e^x inside of a denominator
    r"\frac{1}{1+\frac{1}{x}}",
    r"\frac{1}{x-\frac{1}{x}}",
    r"\frac{2}{\frac{1}{x}+\frac{1}{x+1}}",
    r"\frac{1}{1+3e^{-x}}",
    r"\frac{1}{1+ae^{-x}}",
    r"\frac{1}{e^x+1}",
    r"\frac{e^x-1}{e^x+1}",
    r"\frac{2}{3-e^{2x}}",
    r"\frac{1}{a+e^x}",
    # multiplying by the conjugate
    r"\frac{1}{\sqrt{x+1}+\sqrt{x}}",
    r"\frac{1}{\sqrt{x+2}-\sqrt{x-1}}",
    r"\frac{x}{\sqrt{x^2+1}+x}",
    r"\frac{3}{\sqrt{2x+1}+\sqrt{2x-1}}",
]

SYMPY_WEAK = [
    # SymPy 1.14 gives up on these or answers wrongly for some real
    # parameter values; Giac and Maxima are the oracles here.
    r"\frac{1}{e^x+e^{-x}}",
    r"\sqrt{\frac{1-x}{1+x}}",
    r"\sqrt{\frac{x}{1-x}}",
    r"\frac{1}{2+\cos x}",
    r"\frac{1}{5+4\cos x}",
    r"\frac{1}{2-\sin x}",
    r"\frac{1}{2+\cos 2x}",
    r"\frac{1}{\sqrt{x}+\sqrt[3]{x}}",
    r"\frac{1}{\sqrt{a^2-x^2}}",
    r"\frac{1}{(x^2+a^2)^{3/2}}",
    r"\sqrt{a^2-x^2}",
]


def _solved(integrand: str) -> tuple[Expr, Derivation]:
    f = parse_latex(integrand).expr
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    # the answer holds on the whole real domain, not only where the steps
    # were checked (|x| < π for the Weierstrass substitution)
    assert antiderivative(f, d.result, x).status != VStatus.FAILED
    return f, d


def _walk(d: Derivation) -> list[Step]:
    return [s for top in d.steps for s in top.walk()]


def _rules(d: Derivation) -> set[str]:
    return {s.rule_id for s in _walk(d)}


@pytest.mark.parametrize("integrand", SYMPY_AGREES)
def test_solved_and_sympy_agrees(integrand: str, reference: Reference) -> None:
    f, _ = _solved(integrand)
    answers = reference(f, x)
    if not answers:
        pytest.skip("no reference oracle answered")
    assert any(antiderivative(f, e, x).status != VStatus.FAILED for e in answers)


@pytest.mark.parametrize("integrand", SYMPY_WEAK)
def test_solved_and_giac_or_maxima_agrees(integrand: str) -> None:
    f, _ = _solved(integrand)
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
        assert any(antiderivative(f, e, x).status != VStatus.FAILED for e in answers)


@pytest.mark.parametrize(
    ("integrand", "conjugate"),
    [
        (r"\frac{1}{\sqrt{x+1}+\sqrt{x}}", True),
        (r"\frac{1}{\sqrt{x+2}-\sqrt{x-1}}", True),
        (r"\frac{x}{\sqrt{x^2+1}+x}", True),
        # the conjugate leaves a denominator in x (1 - x): substitution does better
        (r"\frac{1}{1+\sqrt{x}}", False),
    ],
)
def test_the_conjugate_when_it_turns_the_denominator_into_a_number(
    integrand: str, conjugate: bool
) -> None:
    _, d = _solved(integrand)
    assert ("int.conjugate" in _rules(d)) is conjugate
    if conjugate:
        assert d.steps[0].rule_id == "int.conjugate"
        after = d.steps[0].after.walk()
        assert not any(isinstance(n, Frac) and not n.den.free_of(x) for _, n in after)


@pytest.mark.parametrize(
    ("integrand", "rule", "conditions"),
    [
        (r"\frac{1}{1+\frac{1}{x}}", "int.clear_fractions", ()),
        (r"\frac{1}{1+3e^{-x}}", "int.clear_exponential", ()),
        (r"\frac{1}{e^x+1}", "int.divide_exponential", ()),
        (r"\frac{e^x-1}{e^x+1}", "int.divide_exponential", ()),
        # 1 divided by a, but not when the quotient is a number
        (r"\frac{1}{a+e^x}", "int.divide_exponential", (Ne(a, Int(0)),)),
        (r"\frac{e^x-a}{e^x+a}", "int.divide_exponential", ()),
    ],
)
def test_a_denominator_is_cleared_first(
    integrand: str, rule: str, conditions: tuple[Expr, ...]
) -> None:
    _, d = _solved(integrand)
    assert d.steps[0].rule_id == rule
    assert derivation_conditions(d.steps) == conditions
    # x, not \ln|e^x|
    assert not any(n == Apply("ln", (Apply("abs", (_EXP,)),)) for _, n in d.result.walk())


_EXP = parse_latex("e^x").expr


def test_weierstrass_states_its_interval() -> None:
    f, d = _solved(r"\frac{1}{2+\cos x}")
    (top,) = d.steps
    assert top.rule_id == "int.weierstrass"
    rewrite = top.children[0]
    assert rewrite.rule_id == "int.weierstrass_rewrite"
    assert Lt(Apply("abs", (x,)), PI) in rewrite.conditions_added
    assert dict(rewrite.bindings)["t"] == Apply("tan", (parse_latex(r"\frac{x}{2}").expr,))
    # the answer jumps at x = π but is an antiderivative on (π, 3π) too:
    # F(x + 2π) is one of f(x + 2π) = f(x)
    shifted = substitute(d.result, {x: add(x, mul(Int(2), PI))})
    assert antiderivative(f, shifted, x).status != VStatus.FAILED


def test_harmonic_form_for_a_sine_plus_a_cosine() -> None:
    _, d = _solved(r"\frac{1}{\sin x+\cos x}")
    assert "int.harmonic_form" in _rules(d)
    assert "int.weierstrass" not in _rules(d)
    assert derivation_conditions(d.steps) == ()


def test_square_of_a_parameter_has_a_positive_root() -> None:
    # \sqrt{a^2} = |a|: arcsin(x/a) would be wrong for a < 0
    _, d = _solved(r"\frac{1}{\sqrt{a^2-x^2}}")
    assert Apply("abs", (a,)) in [n for _, n in d.result.walk()]
    assert Ne(a, Int(0)) in derivation_conditions(d.steps)
    _, d = _solved(r"\sqrt{a^2-x^2}")
    assert "int.trig_substitution" in _rules(d)


def test_symbolic_slope_states_it_is_not_zero() -> None:
    _, d = _solved(r"\frac{1}{a^2x^2+1}")
    assert Ne(a, Int(0)) in derivation_conditions(d.steps)


def test_cover_up_with_parameters() -> None:
    _, d = _solved(r"\frac{1}{(x+a)(x+b)}")
    assert "int.partial_fractions_linear" in _rules(d)
    assert derivation_conditions(d.steps) == (Ne(a, b),)
    _, d = _solved(r"\frac{1}{x(x+a)}")
    assert derivation_conditions(d.steps) == (Ne(a, Int(0)),)
    # numbers only: the rational method does it
    assert cover_up(parse_latex(r"\frac{1}{(x+1)(x+2)}").expr, x) is None
    # a repeated factor is not split this way
    assert cover_up(parse_latex(r"\frac{1}{(x+a)(x+a)}").expr, x) is None


def test_biquadratic_factors() -> None:
    _, d = _solved(r"\frac{1}{x^4+1}")
    assert "int.partial_fractions_biquadratic" in _rules(d)
    _, d = _solved(r"\frac{1}{x^4+4}")
    assert "int.partial_fractions" in _rules(d)  # (x^2 - 2x + 2)(x^2 + 2x + 2)


def test_one_substitution_for_several_roots() -> None:
    _, d = _solved(r"\frac{1}{\sqrt{x}-\sqrt[4]{x}}")
    (top,) = d.steps
    assert top.rule_id == "int.substitution"
    assert dict(top.bindings)["u"] == parse_latex(r"\sqrt[4]{x}").expr
    assert [s.rule_id for s in _walk(d)].count("int.substitution") == 1


def test_root_of_a_quotient() -> None:
    _, d = _solved(r"\sqrt{\frac{x-1}{x+1}}")
    (top,) = d.steps
    assert top.rule_id == "int.substitution"
    assert dict(top.bindings)["u"] == parse_latex(r"\sqrt{\frac{x-1}{x+1}}").expr
    # with values between -1 and 1 only, it is a quotient over one root
    _, d = _solved(r"\sqrt{\frac{1-x}{1+x}}")
    assert "int.one_root" in _rules(d)


def test_rewrites_used() -> None:
    _, d = _solved(r"\frac{1}{e^x+e^{-x}}")
    assert "int.exp_clear" in _rules(d)
    _, d = _solved(r"\frac{1}{\sqrt{x(4-x)}}")
    assert "int.complete_square" in _rules(d)
    # in a denominator, a product of linear factors is left to partial
    # fractions rather than a completed square
    _, d = _solved(r"\frac{1}{1+e^{-x}}")
    assert "int.complete_square" not in _rules(d)


def test_every_message_exists() -> None:
    bundle = load_bundle("en")
    keys: set[str] = set()
    for integrand in [*SYMPY_AGREES, *SYMPY_WEAK]:
        f = parse_latex(integrand).expr
        d = integrate(Integral(f, x), Context(variable=x))
        assert d is not None
        for step in _walk(d):
            keys.add(step.title.key.removesuffix(".title"))
            if step.explanation is not None:
                keys.add(step.explanation.key)
    missing = sorted(k for k in keys if not bundle.has(k) or not bundle.has(f"{k}.title"))
    assert missing == []


@pytest.mark.parametrize(
    "problem",
    [
        r"\int \frac{dx}{2+\cos x}",
        r"\int \frac{dx}{(x+a)(x+b)}",
        r"\int \frac{dx}{\sqrt{a^2-x^2}}",
    ],
)
def test_pipeline_full_steps(problem: str) -> None:
    doc = solve(problem)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["conditions"]


def test_an_integrand_whose_values_begin_far_from_0() -> None:
    r"""``\sqrt{2u-9}`` has values for ``u > 9/2`` only, where few of the usual places are."""
    doc = solve(r"\int \frac{1}{u\sqrt{2u-9}}\,du")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
