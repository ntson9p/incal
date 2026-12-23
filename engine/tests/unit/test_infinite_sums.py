r"""Infinite sums and products of numbers from the problem to the answer (work
package P5.3): the methods, the forms of the answers, and the reasons when
there is no value. The values themselves are compared with SymPy and mpmath
in ``test_series_value_list.py``."""

from __future__ import annotations

from typing import Any

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.solvers.series.numbers import closing
from incal.verify.check import equivalent
from incal.verify.evaluate import mp_value


def rules(doc: Any) -> list[str]:
    assert doc["status"] == "full_steps", doc.get("error")
    return [s["rule_id"] for s in doc["steps"]]


@pytest.mark.parametrize(
    ("latex", "used", "answer"),
    [
        # geometric, and a polynomial times a power
        (
            r"\sum_{n=0}^{\infty} \left(\frac{1}{3}\right)^n",
            ["sum.geometric_series"],
            r"\frac{3}{2}",
        ),
        (
            r"\sum_{n=1}^{\infty} \frac{3 \cdot 2^n}{5^{n+1}}",
            ["conv.as_geometric", "sum.geometric_series"],
            r"\frac{2}{5}",
        ),
        (
            r"\sum_{n=1}^{\infty} \frac{n}{2^n}",
            ["sum.shift_and_subtract", "sum.geometric_series"],
            "2",
        ),
        (
            r"\sum_{n=1}^{\infty} \frac{1+2^n}{3^n}",
            ["sum.expand_term", "sum.split_series", "sum.geometric_series"],
            r"\frac{5}{2}",
        ),
        # partial sums with a formula
        (r"\sum_{n=1}^{\infty} \frac{1}{n(n+1)}", ["sum.definition", "sum.partial"], "1"),
        (
            r"\sum_{n=2}^{\infty} \ln\left(1-\frac{1}{n^2}\right)",
            ["sum.definition", "sum.partial"],
            r"-\ln 2",
        ),
        # series that are known
        (r"\sum_{n=0}^{\infty} \frac{2^n}{n!}", ["sum.known_series"], "e^{2}"),
        (r"\sum_{n=0}^{\infty} \frac{(-1)^n}{(2n)!}", ["sum.known_series"], r"\cos 1"),
        (r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{n}", ["sum.known_series"], r"\ln 2"),
        (r"\sum_{n=1}^{\infty} \frac{1}{n^4}", ["sum.known_series"], r"\frac{\pi^{4}}{90}"),
        (
            r"\sum_{n=0}^{\infty} \frac{1}{(2n+1)^2}",
            ["sum.standard_form", "sum.part_of_series", "sum.known_series"],
            r"\frac{\pi^{2}}{8}",
        ),
        (r"\sum_{n=1}^{\infty} \frac{\sin n}{n}", ["sum.known_series"], r"\frac{\pi - 1}{2}"),
        (
            r"\sum_{n=0}^{\infty} \frac{(-1)^n}{3n+1}",
            ["sum.as_integral"],
            r"\frac{\ln 2}{3} + \frac{\sqrt{3}\pi}{9}",
        ),
        # products
        (
            r"\prod_{n=2}^{\infty} \left(1-\frac{1}{n^2}\right)",
            ["product.definition", "product.partial"],
            r"\frac{1}{2}",
        ),
        (
            r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n^2}\right)",
            ["product.known"],
            r"\frac{\sinh \pi}{\pi}",
        ),
        (
            r"\prod_{n=1}^{\infty} \frac{4n^2}{4n^2-1}",
            ["product.split", "product.known"],
            r"\frac{\pi}{2}",
        ),
        (r"\prod_{n=1}^{\infty} e^{1/2^n}", ["product.exponents", "sum.geometric_series"], "e"),
        (r"\prod_{n=1}^{\infty} \left(1-\frac{4}{n^2}\right)", ["product.zero_factor"], "0"),
        (r"\prod_{n=1}^{\infty} \sin\frac{\pi}{2n}", ["product.tends_to_zero"], "0"),
        # a sum inside a sum, and an expression with several
        (
            r"\sum_{n=1}^{\infty} \frac{1}{2^n}\sum_{k=1}^{n} k",
            ["sum.power_1", "alg.simplify_terms", "sum.collect", "sum.shift_and_subtract"],
            "4",
        ),
        (
            r"\sum_{n=1}^{5} \frac{1}{n} + \sum_{n=1}^{\infty} \frac{1}{2^n}",
            ["sum.geometric_series"],
            r"\frac{197}{60}",
        ),
    ],
)
def test_the_method_and_the_answer(latex: str, used: list[str], answer: str) -> None:
    doc = solve(latex)
    assert rules(doc)[: len(used)] == used
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    assert doc["verification"]["status"] in ("passed", "numeric")


@pytest.mark.parametrize(
    ("latex", "answer", "decimal"),
    [
        # mpmath: zeta(3), qp(1/2), nsum(1/n**n), nprod, nsum
        (r"\sum_{n=1}^{\infty} \frac{1}{n^3}", "converges absolutely", "1.20205690315959"),
        (r"\prod_{n=1}^{\infty} \left(1-\frac{1}{2^n}\right)", "converges", "0.288788095086602"),
        (r"\sum_{n=1}^{\infty} \frac{1}{n^n}", "converges absolutely", "1.29128599706266"),
        (
            r"\sum_{n=1}^{\infty} \frac{(-1)^n}{\sqrt{n}}",
            "converges conditionally",
            "-0.604898643421630",
        ),
        # the first factors are negative
        (
            r"\prod_{n=1}^{\infty} \left(1-\frac{3}{e^n}\right)",
            "converges",
            "-0.0479194971824248",
        ),
        (
            r"\prod_{n=1}^{\infty} \left(1-\frac{5}{n^3}\right)",
            "converges",
            "-0.996053549373419",
        ),
        # 0 to every digit
        (r"\sum_{n=1}^{\infty} \arctan\frac{2}{-2n^2+2n+1}", "converges absolutely", "0"),
    ],
)
def test_a_decimal_stands_next_to_the_verdict(latex: str, answer: str, decimal: str) -> None:
    doc = solve(latex)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == rf"\text{{{answer}}}"
    (other,) = doc["answer"]["alt_forms"]
    assert other["latex"].endswith(rf"\approx {decimal}")


def test_an_expression_without_a_formula_is_a_decimal() -> None:
    doc = solve(r"1 + \sum_{n=1}^{\infty} \frac{1}{n^3}")
    assert rules(doc) == ["series.decimal"]
    assert doc["answer"] is not None
    assert doc["answer"]["latex"].endswith(r"\approx 2.2021")


@pytest.mark.parametrize(
    ("latex", "task", "answer"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{2^n}", "convergence", "converges absolutely"),
        (r"\prod_{n=1}^{\infty} e^{1/2^n}", "convergence", "converges"),
        (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)", "convergence", "diverges"),
        (r"\prod_{n=1}^{\infty} \left(1+\frac{1}{n}\right)", "auto", "diverges"),
        (r"\prod_{n=2}^{\infty} \left(1+\frac{1}{n\ln n}\right)", "auto", "diverges"),
        (r"\prod_{n=1}^{\infty} (-1)^n", "auto", "diverges"),
        (r"\sum_{n=1}^{\infty} \frac{1}{n}", "auto", "diverges"),
    ],
)
def test_the_verdict(latex: str, task: str, answer: str) -> None:
    doc = solve(latex, task=task)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == rf"\text{{{answer}}}"
    assert doc["answer"]["alt_forms"] == []


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{n} + 1", "series-part-diverges"),
        (
            r"\sum_{n=1}^{\infty} \frac{1}{n} - \sum_{n=1}^{\infty} \frac{1}{n+1}",
            "series-part-diverges",
        ),
        (r"\sum_{n=0}^{\infty} \frac{1}{n} + 1", "series-undefined-term"),
        (r"\prod_{n=0}^{\infty} \left(1+\frac{1}{n}\right)", "series-product-undefined-factor"),
        (r"\frac{1}{\sum_{n=1}^{\infty} \frac{1}{2^n} - 1}", "undefined-answer"),
        (r"\sqrt{\sum_{n=1}^{\infty} \frac{1}{2^n} - 2}", "undefined-answer"),
        (r"\sum_{n=0}^{\infty} (xy)^n", "series-which-letter"),
        (r"\prod_{n=1}^{\infty} \left(1-\frac{x^2}{n^2}\right)", "series-not-yet"),
        (r"\sum_{n=2}^{\infty} \sum_{k=2}^{\infty} \frac{1}{k^n}", "series-value-unknown"),
    ],
)
def test_no_value_with_a_reason(latex: str, key: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert doc["error_key"] == key
    assert doc["error"]


def test_zero_to_the_power_zero_is_one_in_a_value_too() -> None:
    doc = solve(r"\sum_{n=0}^{\infty} \frac{n^n}{(n^n)2^n}")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "2"
    assert [a["message_key"] for a in doc["assumptions"]] == ["series-zero-power"]


@pytest.mark.parametrize(
    ("before", "after"),
    [
        (r"\frac{\pi}{3\sqrt{3}}", r"\frac{\sqrt{3}\pi}{9}"),
        (r"\ln(2+\sqrt{2}) - \ln(2-\sqrt{2})", r"\ln\left(3 + 2\sqrt{2}\right)"),
        (r"\arctan(\sqrt{2}) + \arctan\frac{1}{\sqrt{2}}", r"\frac{\pi}{2}"),
        (r"\frac{\frac{\pi}{2}-1}{2}", r"\frac{\pi}{4} - \frac{1}{2}"),
        (r"-\frac{\pi^2-9}{12}", r"\frac{9 - \pi^{2}}{12}"),
        (r"\cosh 1 - \sinh 1", r"\frac{1}{e}"),
        (r"\frac{1}{\sqrt{2}-1}", r"1 + \sqrt{2}"),
    ],
)
def test_the_form_of_a_number(before: str, after: str) -> None:
    e = parse_latex(before).expr
    reached = closing(e)
    assert reached
    for _, state in reached:
        assert equivalent(e, state).status in (VStatus.PASSED, VStatus.NUMERIC)
    assert to_latex(reached[-1][1]) == after


def test_the_same_problem_has_the_same_answer() -> None:
    latex = r"\sum_{n=1}^{\infty} \frac{1}{\binom{2n}{n}}"
    assert solve(latex) == solve(latex)


@pytest.mark.parametrize(
    ("latex", "rule", "answer"),
    [
        (r"\prod_{n=1}^{\infty} \cos\frac{\pi}{n}", "product.zero_factor", "0"),
        (r"\prod_{n=1}^{\infty} \frac{n^2+1}{2n^2+1}", "product.tends_to_zero", "0"),
        (r"\prod_{n=3}^{\infty} \frac{-n^2+3n+3}{-2n^2-n}", "product.tends_to_zero", "0"),
        (r"\prod_{n=1}^{\infty} \frac{2n^2+n}{n^2+3n+1}", "conv.factors", r"\text{diverges}"),
        # the factors tend to a negative number: -2 and -1
        (r"\prod_{n=1}^{\infty} \frac{-2n^2+n}{n^2+3n+1}", "conv.factors", r"\text{diverges}"),
        (r"\prod_{n=3}^{\infty} \frac{-n^2-2n+2}{n^2-2n+1}", "conv.factors", r"\text{diverges}"),
        # the first two factors are negative
        (r"\prod_{n=2}^{\infty} \frac{n^2+2n}{n^2-3n-1}", "conv.product", r"\text{diverges}"),
    ],
)
def test_the_factors_decide_about_a_product(latex: str, rule: str, answer: str) -> None:
    doc = solve(latex)
    assert rules(doc) == [rule]
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    assert doc["verification"]["status"] in ("passed", "numeric")


@pytest.mark.parametrize(
    ("latex", "used"),
    [
        (r"\sum_{n=1}^{\infty} \arctan\left(\frac{n}{2^n}\right)", "conv.limit_comparison"),
        # one argument, 3 pi n^2 / (32 n^2 - ...): the terms tend to its sine
        (r"\sum_{n=2}^{\infty} \sin\frac{\pi n(3n+1)}{2(4n-1)^2}", "conv.term_test"),
        (r"\sum_{n=3}^{\infty} \cos\frac{\pi n(3-n)}{6n(4n+5)}", "conv.term_test"),
    ],
)
def test_a_function_of_an_argument_that_tends_to_a_number(latex: str, used: str) -> None:
    doc = solve(latex, task="convergence")
    assert doc["status"] == "full_steps"
    assert rules(doc)[-1] == used


def test_an_integral_beside_a_series_is_verified() -> None:
    doc = solve(r"\sum_{n=2}^{\infty} (-1)^n\frac{2n+1}{(4n+5)(n-1)}")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    answer = mp_value(parse_latex(doc["answer"]["latex"]).expr, {})
    assert answer is not None
    # mpmath: nsum of the terms two by two
    assert abs(answer - mpmath.mpf("0.260474476034115152163821338638")) < mpmath.mpf(10) ** -14
