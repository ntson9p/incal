r"""Finite products, and sums over a row of Pascal's triangle (P5.1). Every
answer is compared with SymPy, which multiplies or adds the terms of the
problem one by one (:mod:`sums_by_adding`)."""

from __future__ import annotations

import json
import re

import pytest
import sympy
from sums_by_adding import added, check, expression

from incal.core.steps import VStatus
from incal.ir.nodes import Expr
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify import equivalent

PROVEN = [
    (r"\prod_{k=1}^{n} k", 1),
    (r"\prod_{k=1}^{n} 2", 1),
    (r"\prod_{k=1}^{n} 2k", 1),
    (r"\prod_{k=1}^{n} k^2", 1),
    (r"\prod_{k=3}^{n} (k+2)", 3),
    (r"\prod_{k=m}^{n} k", 1),
    (r"\prod_{k=n}^{2n} k", 1),
    (r"\prod_{k=1}^{2n} (-1)^k k", 1),
    (r"\prod_{k=1}^{n} \left(-\frac{1}{2}\right)", 1),
    (r"\prod_{k=1}^{n} \frac{a}{k}", 1),
    (r"\prod_{k=1}^{n} \frac{x}{x+1}", 1),
    # odd numbers
    (r"\prod_{k=1}^{n} (2k-1)", 1),
    (r"\prod_{k=1}^{n} (2k+1)", 1),
    (r"\prod_{k=4}^{n} (2k-1)", 4),
    (r"\prod_{k=5}^{n} (2k-7)", 5),
    (r"\prod_{k=1}^{n} \frac{2k-1}{2k}", 1),
    (r"\prod_{k=1}^{n} \frac{4k^2}{4k^2-1}", 1),
    # telescoping products
    (r"\prod_{k=1}^{n} \frac{k+1}{k}", 1),
    (r"\prod_{k=1}^{n} \left(1+\frac{1}{k}\right)", 1),
    (r"\prod_{k=2}^{n} \left(1-\frac{1}{k^2}\right)", 2),
    (r"\prod_{k=2}^{n} \frac{k^3-1}{k^3+1}", 2),
    (r"\prod_{k=1}^{n} \frac{k}{k+2}", 1),
    (r"\prod_{k=1}^{n} \frac{(k+1)^2}{k(k+2)}", 1),
    (r"\prod_{k=1}^{n} \frac{3k-2}{3k+1}", 1),
    (r"\prod_{k=1}^{n} \frac{x+k+1}{x+k}", 1),
    (r"\prod_{k=m}^{n} \frac{k+1}{k}", 1),
    (r"\prod_{k=1}^{n} \frac{(k!)^2}{(k-1)!(k+1)!}", 1),
    # powers
    (r"\prod_{k=1}^{n} 2^k", 1),
    (r"\prod_{k=0}^{n} 3^{k^2}", 1),
    (r"\prod_{k=1}^{n} x^k", 1),
    (r"\prod_{k=1}^{n} \left(1+\frac{1}{k}\right)^k", 1),
    (r"\prod_{k=1}^{n} \frac{k^k}{(k+1)^{k+1}}", 1),
    # a factor 0
    (r"\prod_{k=0}^{n} k", 0),
    (r"\prod_{k=1}^{n} (k-3)", 3),
    # another letter in the factor
    (r"\prod_{k=0}^{m-1} (n-k)", 1),
    (r"\prod_{k=1}^{m} (n+k)", 1),
    (r"\prod_{k=1}^{m} \frac{n+1-k}{k}", 1),
    # products and sums together
    (r"\prod_{i=1}^{n} \prod_{j=1}^{i} 2", 1),
    (r"\prod_{i=1}^{n} \sum_{j=1}^{i} j", 1),
    (r"\sum_{k=1}^{n} k\prod_{j=1}^{k} j", 1),
    (r"\frac{1}{n!}\prod_{k=1}^{n} (2k)", 1),
    # numbers as bounds
    (r"\prod_{k=1}^{4} k^2", 1),
    (r"\prod_{k=1}^{5} (x-k)", 1),
    (r"\prod_{k=2}^{100} \left(1-\frac{1}{k^2}\right)", 1),
    (r"\prod_{k=1}^{20} \frac{k^2+1}{k}", 1),
    (r"\prod_{k=1}^{100} k", 1),
    (r"\prod_{k=1}^{500} 2k", 1),
    (r"\prod_{k=1}^{0} k", 1),
]


PASCAL = [
    # the binomial theorem
    (r"\sum_{k=0}^{n} \binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}", 1),
    (r"\sum_{k=0}^{n} \binom{n}{k} x^k", 0),
    (r"\sum_{k=0}^{n} \binom{n}{k} a^k b^{n-k}", 0),
    (r"\sum_{k=0}^{n} \binom{n}{k} 2^k 3^{n-k}", 0),
    (r"\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k} 3^k", 0),
    (r"\sum_{k=0}^{n} \binom{n}{k} x^k(1-x)^{n-k}", 0),
    (r"\sum_{k=0}^{n} 3\binom{n}{k} 5^{k+1}", 0),
    (r"\sum_{k=0}^{2n} \binom{2n}{k}", 0),
    (r"\sum_{k=1}^{n} \binom{n-1}{k-1}", 1),
    (r"\sum_{k=0}^{n} \binom{n+1}{k+1}", 0),
    (r"\sum_{k=0}^{n} \frac{n!}{k!(n-k)!}", 0),
    (r"\sum_{k=0}^{n} \frac{x^k}{k!(n-k)!}", 0),
    # terms missing at an end
    (r"\sum_{k=1}^{n} \binom{n}{k}", 1),
    (r"\sum_{k=2}^{n} \binom{n}{k}", 2),
    (r"\sum_{k=3}^{n-1} \binom{n}{k} 2^k", 4),
    (r"\sum_{k=1}^{n-1} \binom{n}{k}", 2),
    # a polynomial or a fraction in front
    (r"\sum_{k=0}^{n} k\binom{n}{k}", 0),
    (r"\sum_{k=1}^{n} k\binom{n}{k}", 1),
    (r"\sum_{k=0}^{n} k^2\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} k^3\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} (2k+1)\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} (-1)^k k\binom{n}{k}", 2),
    (r"\sum_{k=0}^{n} k\binom{n}{k} x^k(1-x)^{n-k}", 0),
    (r"\sum_{k=0}^{n} \frac{1}{k+1}\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} \frac{(-1)^k}{k+1}\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} \frac{x^k}{k+1}\binom{n}{k}", 0),
    # two rows
    (r"\sum_{k=0}^{n} \binom{n}{k}^2", 0),
    (r"\sum_{k=0}^{m} \binom{n}{k}\binom{5}{m-k}", 0),
    # with other terms
    (r"\sum_{k=0}^{n} \left(\binom{n}{k}+k\right)", 0),
    (r"\sum_{k=0}^{n} \binom{n}{k}(1+2^k)", 0),
]
"""Terms with the upper bound in them: proven by a recurrence for the sum, and
by comparing the terms."""


@pytest.mark.parametrize(("source", "first"), PROVEN + PASCAL)
def test_proven_for_every_bound(source: str, first: int) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["steps"]
    assert doc["verification"]["status"] == "passed", doc["verification"]
    check(source, doc, first)


NUMERIC = [
    (r"\prod_{k=1}^{n} \sqrt{\frac{k+1}{k}}", 1),
    (r"\prod_{k=1}^{n} \sqrt[3]{k^2}", 1),
    (r"\prod_{k=1}^{n} e^{2k-1}", 1),
    (r"\prod_{k=1}^{n} 4^{\frac{1}{k(k+1)}}", 1),
    (r"\prod_{k=2}^{n} \log_{k}(k+1)", 2),
    (r"\prod_{k=1}^{n} \pi k", 1),
    (r"\prod_{k=1}^{n} \frac{n+k}{n}", 1),
    (r"\prod_{k=1}^{n-1} (n-k)", 2),
    (r"\prod_{k=1}^{n} (n-k)", 1),
    (r"\prod_{k=0}^{n} (1+x^{2^k})", 1),
    (r"\prod_{k=0}^{n} \cos(2^k x)", 1),
    (r"\prod_{k=1}^{n} \cos\frac{x}{2^k}", 1),
    (r"\prod_{k=1}^{n} \cos\frac{\pi}{2^{k+1}}", 1),
    # logarithms
    (r"\sum_{k=1}^{n} \ln k", 1),
    (r"\sum_{k=1}^{n} \ln(2k)", 1),
    (r"\sum_{k=1}^{n} \log_{2} k", 1),
    (r"\sum_{k=1}^{n} (k+3\ln k)", 1),
    (r"\sum_{k=1}^{100} \ln k", 1),
    (r"2\sum_{k=1}^{100} \ln k+1", 1),
]


@pytest.mark.parametrize(("source", "first"), NUMERIC)
def test_checked_at_many_values(source: str, first: int) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["verification"]["status"] == "numeric"
    check(source, doc, first)


def _conditions(source: str) -> list[str]:
    return [c["latex"] for c in solve(source)["conditions"]]


def test_conditions() -> None:
    assert _conditions(r"\prod_{k=1}^{n} k") == [r"n \ge 1"]
    assert _conditions(r"\prod_{k=1}^{n} (k-3)") == [r"n \ge 3"]
    assert _conditions(r"\prod_{k=m}^{n} k") == [r"n \ge m", r"m \ge 1"]
    assert _conditions(r"\prod_{k=0}^{m-1} (n-k)") == [r"m \ge 1", r"n \ge m"]
    assert _conditions(r"\prod_{k=0}^{m} (n-k)") == [r"m \ge 0", r"n \ge m + 1"]
    assert _conditions(r"\prod_{k=0}^{n} (1+x^{2^k})") == [r"n \ge 0", r"x \neq 1"]
    assert _conditions(r"\prod_{k=0}^{n} \cos(2^k x)") == [r"n \ge 0", r"\sin x \neq 0"]
    assert _conditions(r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}") == [r"n \ge 1"]
    assert _conditions(r"\sum_{k=0}^{n} (-1)^k k\binom{n}{k}") == [r"n \ge 2"]
    assert _conditions(r"\sum_{k=0}^{n} k\binom{n}{k}") == [r"n \ge 0"]


@pytest.mark.parametrize(
    "source",
    [
        r"\prod_{k=1}^{n} (k^2+1)",
        r"\prod_{k=1}^{n} (3k-1)",
        r"\prod_{k=1}^{n} (x+k)",
        r"\prod_{k=1}^{n} k!",
        r"\prod_{k=1}^{n} k^k",
        r"\prod_{k=1}^{n} \sin k",
    ],
)
def test_no_formula(source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "product-no-formula"


def test_a_factor_without_a_value() -> None:
    doc = solve(r"\prod_{k=0}^{n} \frac{k+1}{k}")
    assert doc["error_key"] == "product-undefined-factor"
    assert "k = 0" in doc["error"]
    assert added(expression(r"\prod_{k=0}^{4} \frac{k+1}{k}"), {}).is_finite is not True


def test_multiplied_as_a_decimal() -> None:
    source = r"\prod_{k=1}^{100} \left(1+\frac{1}{k^2}\right)"
    doc = solve(source)
    assert doc["status"] == "full_steps"
    assert doc["steps"][0]["rule_id"] == "prod.decimal"
    assert doc["answer"] is not None
    exact = sympy.N(added(expression(source), {}), 40)
    decimal = doc["answer"]["alt_forms"][0]["latex"].split(r"\approx")[1]
    assert abs(sympy.N(expression(decimal), 40) - exact) < sympy.Float("1e-13")


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        (r"\prod_{k=1}^{n} \frac{2k-1}{2k}", r"\frac{(2n)!}{4^{n}(n!)^{2}}"),
        (r"\prod_{k=1}^{n} (2k+1)", r"\frac{(2n + 1)!}{2^{n} \cdot n!}"),
        (r"\prod_{k=1}^{m} \frac{n+1-k}{k}", r"\binom{n}{m}"),
        (r"\prod_{k=1}^{n} \left(-\frac{1}{2}\right)", r"\left(-\frac{1}{2}\right)^{n}"),
        (r"\prod_{k=1}^{n} \left(1+\frac{1}{k}\right)^k", r"\frac{(n + 1)^{n}}{n!}"),
        (r"\prod_{k=1}^{n} \frac{x-k}{x-k+1}", r"\frac{x - n}{x}"),
        (r"\prod_{k=1}^{500} 2k", r"2^{500} \cdot 500!"),
        (r"\sum_{k=1}^{100} \ln k", r"\ln(100!)"),
        (r"\sum_{k=2}^{n} \binom{n}{k}", "2^{n} - n - 1"),
        (r"\sum_{k=0}^{n} \frac{1}{k+1}\binom{n}{k}", r"\frac{2^{n + 1} - 1}{n + 1}"),
        (r"\sum_{k=0}^{n} \binom{n}{k} x^k(1-x)^{n-k}", "1"),
    ],
)
def test_the_form_of_the_answer(source: str, answer: str) -> None:
    doc = solve(source)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        (r"\prod_{k=1}^{100} k", "100!"),
        (r"2\sum_{k=1}^{100} \ln k+1", r"2\ln(100!) + 1"),
        (r"\frac{1}{n!}\prod_{k=1}^{300} (k+4)+1", r"\frac{304!}{24 \cdot n!} + 1"),
        (r"\prod_{k=m}^{50} (k+2)^2", r"\left(\frac{52!}{(m + 1)!}\right)^{2}"),
        (r"\prod_{k=1}^{100} \left(\frac{k}{k+1}\right)^k", r"\frac{101!}{101^{101}}"),
        (
            r"\sum_{k=3}^{300} 2\ln\frac{k-1}{3k+3}",
            r"2\ln 2 - 594\ln 3 - 2\ln 300 - 2\ln 301",
        ),
    ],
)
def test_no_very_long_numbers(source: str, answer: str) -> None:
    """The parser reads numbers of up to 100 digits; so every answer can be
    an input again."""
    doc = solve(source)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    check(source, doc, 1)
    longest = max(re.findall(r"\d+", json.dumps(doc["steps"])), key=len)
    assert len(longest) <= 100


def test_an_upper_bound_limited_by_another_letter() -> None:
    """``m \\le n``: the certificate takes ``n`` large enough for its steps,
    and still refuses a wrong formula."""

    def expr(latex: str) -> Expr:
        return parse_latex(latex).expr

    product = expr(r"\prod_{k=0}^{m-1} (n-k)")
    right, wrong = expr(r"\frac{n!}{(n-m)!}"), expr(r"\frac{n!}{(n-m)! m}")
    needed = (expr(r"\binom{n}{m} \ge 1"),)  # m <= n
    assert equivalent(product, right, None, needed).status is VStatus.PASSED
    assert equivalent(product, wrong, None, needed).status is VStatus.FAILED
