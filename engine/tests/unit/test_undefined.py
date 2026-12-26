r"""Problems without an answer because a part has no real value
(incal.pipeline_undefined): refused with the part and the reason, and nothing
else is. What is real is checked with SymPy in test_real_values.
"""

from __future__ import annotations

from typing import Any

import pytest
import sympy

from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_undefined import answer_refusal
from incal.present.messages import load_bundle
from incal.router import route

EXAMPLES = {
    "undefined-division": r"\int \frac{1}{0} dx",
    "undefined-division-zero": r"\int \frac{x}{\sin\pi} dx",
    "undefined-division-everywhere": r"\int \frac{x}{x-x} dx",
    "undefined-zero-power": r"\lim_{x\to 2} (x+0^0)",
    "undefined-zero-power-everywhere": r"\int (x-x)^0 dx",
    "undefined-log": r"\frac{d}{dx} \ln(-1)",
    "undefined-log-everywhere": r"\frac{d}{dx} \ln(-1-x^2)",
    "undefined-log-base": r"\int \log_{1} x dx",
    "undefined-log-base-everywhere": r"\frac{d}{dx} \log_{-1-x^2} 3",
    "undefined-root": r"\int \sqrt{-2} x dx",
    "undefined-root-everywhere": r"\int \sqrt{-1-x^2} dx",
    "undefined-power": r"\int (-8)^{1/3} dx",
    "undefined-power-everywhere": r"\frac{d}{dx} (-1-x^2)^{1/3}",
    "undefined-real-power": r"\int (-2)^{\pi} dx",
    "undefined-real-power-everywhere": r"\frac{d}{dx} (-1-x^2)^{\pi}",
    "undefined-arcsine": r"\frac{d}{dx} (x\arcsin 2)",
    "undefined-arcsine-everywhere": r"\frac{d}{dx} \arcsin(2+x^2)",
    "undefined-factorial": r"\int (-1)! dx",
    "undefined-function": r"\int \tan\frac{\pi}{2} dx",
    "undefined-function-everywhere": r"\frac{d}{dx} \operatorname{arcosh}(-x^2)",
    "undefined-together": r"\int \frac{\sqrt{x-2}}{\sqrt{1-x}} dx",
    "undefined-near": r"\lim_{x\to -1} \ln x",
    "undefined-near-sides": r"\lim_{x\to 0} (\sqrt{x}+\ln(-x)+a)",
    "undefined-near-above": r"\lim_{x\to 0^+} \sqrt{-x}",
    "undefined-near-below": r"\lim_{x\to 0^-} \sqrt{x}",
    "undefined-far-above": r"\lim_{n\to\infty} \ln(-n)",
    "undefined-far-below": r"\lim_{x\to -\infty} \sqrt{x}",
    "undefined-between": r"\int_{-2}^{-1} \ln x dx",
    "undefined-power-negative": r"\lim_{x\to -8} x^{1/3}",
    "undefined-complex-answer": r"\lim_{x\to 0} \sqrt{x^2-a^2}",
    "undefined-answer": r"\lim_{x\to 0} \sqrt{x+2a-a^2-2}",
    "undefined-at-point": r"\left.\frac{d}{dx} \ln x\right|_{x=-1}",
    "undefined-derivative-at-point": r"\left.\frac{d}{dx} |x|\right|_{x=0}",
}


@pytest.mark.parametrize(("key", "source"), EXAMPLES.items(), ids=EXAMPLES)
def test_each_reason_has_its_message(key: str, source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key
    assert doc["answer"] is None
    assert doc["steps"] == []
    assert doc["error"].count(r"\(") == doc["error"].count(r"\)")


def test_the_sign_is_seen_for_every_value_of_a_letter() -> None:
    """``x - 1 - a^2`` is negative near 0, whatever ``a`` is: no limit has to be found first."""
    assert solve(r"\lim_{x\to 0} \sqrt{x-1-a^2}")["error_key"] == "undefined-near"


def test_no_message_without_an_example() -> None:
    keys = {k for k in load_bundle("en").messages if k.startswith("undefined-")}
    assert keys == set(EXAMPLES)


def test_an_answer_with_such_a_part_is_not_shown() -> None:
    problem = route(parse_latex(r"\int x dx").expr)
    bad = parse_latex(r"x+\ln(-1)").expr
    refused = answer_refusal(problem, (), bad)
    assert refused is not None
    assert refused[0] == "undefined-answer"
    assert load_bundle("en").format(*refused).count(r"\ln(-1)") == 1
    assert answer_refusal(problem, (), parse_latex(r"x+\ln 2").expr) is None
    # an answer of a problem with i may have lost the i
    complex_problem = route(parse_latex(r"\int ix dx").expr)
    assert answer_refusal(complex_problem, (), bad) is None


@pytest.mark.parametrize(
    ("source", "task"),
    [
        (r"x = \frac{1}{0}", "auto"),
        (r"x^2 = \ln(-1)", "auto"),
        (r"x + \sqrt{-4} > 0", "auto"),
        (r"\begin{cases} x+y=\frac{1}{0} \\ x-y=1 \end{cases}", "auto"),
        (r"\sum_{k=1}^{n} \frac{k}{0}", "auto"),
        (r"\sum_{n=1}^{\infty} \frac{\ln(-1)}{n^2}", "auto"),
        (r"\prod_{k=1}^{n} \sqrt{-4}k", "auto"),
        (r"\frac{x}{0}", "domain"),
        (r"x+\ln(-1)", "extrema"),
        (r"x^2+\arcsin 2", "maximize"),
        (r"\sin x+\ln(-1) = \ln(-1)+\sin x", "prove"),
        (r"\ln(-1-x^2)", "extrema"),
        (r"\ln(-1-x^2)", "range"),
        (r"\sqrt{-1-x^2}", "maximize"),
        (r"\ln x, x=-1", "tangent_line"),
        (r"\sqrt{x}, x=0", "tangent_line"),
        (r"\int_0^{\frac{1}{0}} x dx", "auto"),
        (r"\lim_{x\to\ln(-1)} x", "auto"),
        (r"\frac{d^2}{dx^2} (x^2\ln(-1))", "auto"),
        (r"\frac{\partial}{\partial x} (xy\ln(-1))", "auto"),
        (r"\frac{d}{dx} \int_{-2}^{-1} \ln t \, dt", "auto"),
        (r"\int_0^1 \int_0^1 \sqrt{x-2} dx dy", "auto"),
    ],
)
def test_in_every_kind_of_problem(source: str, task: str) -> None:
    doc = solve(source, task=task)
    assert doc["status"] == "unsolved"
    assert (doc["error_key"] or "").startswith("undefined-"), doc["error_key"]


@pytest.mark.parametrize(
    ("source", "task", "answer"),
    [
        # no solution, an empty domain: these are answers
        (r"\ln(-1-x^2) = 0", "auto", r"x \in \varnothing"),
        (r"\sqrt{-1-x^2} > 0", "auto", r"x \in \varnothing"),
        (r"x^{1/3} = -2", "auto", r"x \in \varnothing"),
        (r"\ln(-1-x^2)", "domain", r"x \in \varnothing"),
        (r"\sqrt{x-2}+\sqrt{1-x}", "domain", r"x \in \varnothing"),
        (r"\sqrt{-x^2}", "domain", r"x \in \left\{0\right\}"),
        # one side is enough for a two-sided limit
        (r"\lim_{x\to 0} \sqrt{x}", "auto", "0"),
        (r"\lim_{x\to 0} x^{1/3}", "auto", "0"),
        (r"\lim_{x\to -8} \sqrt[3]{x}", "auto", "-2"),
        # the integrand is real up to the bounds
        (r"\int_0^1 \ln x dx", "auto", "-1"),
        (r"\int_0^8 x^{-1/3} dx", "auto", "6"),
    ],
)
def test_what_still_has_an_answer(source: str, task: str, answer: str) -> None:
    doc = solve(source, task=task)
    assert doc["answer"] is not None, doc.get("error")
    assert doc["answer"]["latex"] == answer


@pytest.mark.parametrize(
    "source",
    [
        r"\int e^{ix} dx",
        r"\int ix\ln(-1) dx",
        r"\frac{d}{dx} (i\sqrt{-4}x)",
        r"\frac{d}{dx} (\ln x+\ln a+\sqrt{-b})",
        r"\frac{d}{dx} (-2)^x",
        r"\int \sqrt{a}x dx",
        r"\int \frac{1}{a-b} dx",
    ],
)
def test_letters_and_complex_numbers_are_left(source: str) -> None:
    doc = solve(source)
    assert doc["status"] in ("full_steps", "partial_steps", "answer_only"), doc.get("error")


@pytest.mark.parametrize(
    "body",
    [
        r"|x|",
        r"x|x|",
        r"\sqrt{x^2}",
        r"\sin|x|",
        r"\ln(1+|x|)",
        r"|x^2-1|",
        r"|\sin x|",
        r"\frac{x}{1+|x|}",
        r"x^2\sqrt[3]{x}",
        r"\sqrt{x^2+1}",
    ],
)
@pytest.mark.parametrize("at", [0, 1])
def test_a_derivative_at_a_point_is_right_or_refused(body: str, at: int) -> None:
    """The difference quotient of SymPy, from both sides."""
    h = sympy.Symbol("h", positive=True)
    f = to_sympy(parse_latex(body).expr)
    (x,) = f.free_symbols

    def quotient(step: Any) -> Any:
        return sympy.limit((f.subs(x, at + step) - f.subs(x, at)) / step, h, 0)

    left, right = quotient(-h), quotient(h)
    doc = solve(rf"\left.\frac{{d}}{{dx}} {body}\right|_{{x={at}}}")
    if left != right:
        assert doc["error_key"] == "undefined-derivative-at-point"
    else:
        assert doc["answer"] is not None
        found = to_sympy(parse_latex(doc["answer"]["latex"]).expr)
        assert abs(sympy.N(found - right, 30)) < 1e-20


@pytest.mark.parametrize("task", ["extrema", "range", "monotonicity", "concavity"])
@pytest.mark.parametrize("source", [r"\sqrt{x-2}+\sqrt{1-x}", r"\sqrt{x-1}+\sqrt{1-x}"])
def test_a_function_on_no_interval_is_not_studied(source: str, task: str) -> None:
    doc = solve(source, task=task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "analysis-no-interval"


def test_a_denominator_that_cancels_to_nothing() -> None:
    """``x - x`` below a fraction bar once stopped the program."""
    for source in (r"\int \frac{x}{x-x} dx", r"\frac{d}{dx} \frac{2x}{3x-3x}"):
        assert solve(source)["error_key"] == "undefined-division-everywhere"
