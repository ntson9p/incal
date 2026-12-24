r"""Sums of sines, tangents, arctangents and absolute values, sums from
``-n`` to ``n``, and parts of a row of Pascal's triangle (P5.1). Every answer
is compared with SymPy, which adds the terms of the problem one by one
(:mod:`sums_by_adding`)."""

from __future__ import annotations

import pytest
from sums_by_adding import check

from incal.core.steps import VStatus
from incal.ir.nodes import Expr, Frac
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.verify import equivalent

FORMS = [
    # sines and cosines
    (r"\sum_{k=1}^{n} \sin((2k-1)x)", 1, r"\frac{1 - \cos(2nx)}{2\sin x}"),
    (
        r"\sum_{k=-n}^{n} \cos(kx)",
        0,
        r"\frac{\sin\left(\frac{(2n + 1)x}{2}\right)}{\sin\left(\frac{x}{2}\right)}",
    ),
    (r"\sum_{k=-n}^{n} \sin(kx)", 0, "0"),
    (r"\sum_{k=1}^{n} \sin^2(kx)", 1, r"\frac{2n + 1}{4} - \frac{\sin((2n + 1)x)}{4\sin x}"),
    (r"\sum_{k=1}^{n} \sin(kx)\cos(kx)", 1, r"\frac{\cos x - \cos((2n + 1)x)}{4\sin x}"),
    (r"\sum_{k=1}^{n} \cos\frac{2\pi k}{n}", 2, "0"),
    (r"\sum_{k=1}^{n} \cos\frac{4\pi k}{n}", 3, "0"),
    (r"\sum_{k=1}^{n-1} \sin\frac{k\pi}{n}", 2, r"\cot\left(\frac{\pi}{2n}\right)"),
    (r"\sum_{k=1}^{n-1} \sin^2\frac{k\pi}{n}", 2, r"\frac{n}{2}"),
    (r"\sum_{k=0}^{10} \cos\frac{k\pi}{10}", 1, "0"),
    # tangents and their inverse
    (r"\sum_{k=1}^{n} \tan(kx)\tan((k+1)x)", 1, r"\frac{\tan((n + 1)x)}{\tan x} - n - 1"),
    (
        r"\sum_{k=1}^{n} \frac{1}{\cos(kx)\cos((k+1)x)}",
        1,
        r"\frac{\tan((n + 1)x) - \tan x}{\sin x}",
    ),
    (r"\sum_{k=1}^{n} \frac{1}{\sin(2^k x)}", 1, r"\cot x - \cot(2^{n}x)"),
    (r"\sum_{k=0}^{n} 2^k\tan(2^k x)", 0, r"\cot x - 2^{n + 1}\cot(2^{n + 1}x)"),
    (r"\sum_{k=1}^{n} \arctan\frac{1}{k^2+k+1}", 1, r"\arctan(n + 1) - \frac{\pi}{4}"),
    (r"\sum_{k=1}^{n} \arctan\frac{1}{2k^2}", 1, r"\arctan(2n + 1) - \frac{\pi}{4}"),
    # differences of neighbours
    (r"\sum_{k=1}^{n} \sqrt{1+\frac{1}{k^2}+\frac{1}{(k+1)^2}}", 1, r"\frac{n(n + 2)}{n + 1}"),
    (
        r"\sum_{k=1}^{n} \frac{\sqrt{k+1}-\sqrt{k}}{\sqrt{k^2+k}}",
        1,
        r"1 - \frac{1}{\sqrt{n + 1}}",
    ),
    (r"\sum_{k=1}^{n} \frac{2^k}{(2^k-1)(2^{k+1}-1)}", 1, r"1 - \frac{1}{2^{n + 1} - 1}"),
    (
        r"\sum_{k=1}^{n} \frac{6^k}{(3^{k+1}-2^{k+1})(3^k-2^k)}",
        1,
        r"2 - \frac{2^{n + 1}}{3^{n + 1} - 2^{n + 1}}",
    ),
    (
        r"\sum_{k=0}^{n} \frac{2^k}{1+x^{2^k}}",
        0,
        r"\frac{1}{x - 1} - \frac{2^{n + 1}}{x^{2^{n + 1}} - 1}",
    ),
    (r"\sum_{k=2}^{n} \frac{1}{\log_k(100!)}", 2, r"\frac{\ln(n!)}{\ln(100!)}"),
    (r"\sum_{k=2}^{100} \frac{1}{\log_k(100!)}", 1, "1"),
    # absolute values and symmetric bounds
    (r"\sum_{k=-n}^{n} |k|", 0, "n(n + 1)"),
    (r"\sum_{k=-n}^{-1} \frac{1}{k(k-1)}", 1, r"\frac{n}{n + 1}"),
    (r"\sum_{k=-n}^{n} \frac{1}{4k^2-1}", 0, r"-\frac{1}{2n + 1}"),
    (r"\sum_{k=-n}^{n} k^3", 0, "0"),
    (r"\sum_{k=-n}^{n} k^2", 0, r"\frac{n(n + 1)(2n + 1)}{3}"),
    (r"\sum_{k=1-n}^{n-1} (n-|k|)", 1, "n^{2}"),
    (r"\sum_{k=-n}^{n} x^k", 0, r"\frac{x^{2n + 1} - 1}{x^{n}(x - 1)}"),
    (r"\sum_{k=1}^{100} |k-50|", 1, "2500"),
    (r"\sum_{k=0}^{n} |2k-7|", 4, "n(n - 6) + 25"),
    # parts of a row of Pascal's triangle
    (r"\sum_{k=0}^{n} \binom{2n+1}{k}", 0, "4^{n}"),
    (r"\sum_{k=n+1}^{2n+1} \binom{2n+1}{k}", 0, "4^{n}"),
    (r"\sum_{k=0}^{n} \binom{2n}{k}", 0, r"2^{2n - 1} + \frac{\binom{2n}{n}}{2}"),
    (r"\sum_{k=0}^{n-1} \binom{2n}{k}", 1, r"2^{2n - 1} - \frac{\binom{2n}{n}}{2}"),
    (r"\sum_{k=0}^{n} \binom{2n}{2k}", 1, "2^{2n - 1}"),
    (r"\sum_{k=0}^{n} \binom{n}{2k+1}", 1, "2^{n - 1}"),
    (r"\sum_{k=0}^{m} (-1)^k\binom{n}{k}", 1, r"(-1)^{m}\binom{n - 1}{m}"),
    (r"\sum_{k=m}^{n} \binom{n}{k}\binom{k}{m}", 0, r"\binom{n}{m} \cdot 2^{n - m}"),
    (r"\sum_{k=0}^{n} \binom{n}{k}\binom{n}{k+1}", 0, r"\binom{2n}{n - 1}"),
    (r"\sum_{k=0}^{n} k\binom{n}{k}^2", 1, r"n\binom{2n - 1}{n - 1}"),
    (r"\sum_{k=1}^{n} k^2\binom{n}{k}^2", 1, r"n^{2}\binom{2n - 2}{n - 1}"),
    (r"\sum_{k=1}^{n-1} k\binom{n}{k}", 2, r"n \cdot 2^{n - 1} - n"),
    (
        r"\sum_{k=0}^{n} \frac{1}{k+2}\binom{n}{k}",
        0,
        r"\frac{n \cdot 2^{n + 1} + 1}{(n + 1)(n + 2)}",
    ),
    (r"\sum_{k=0}^{n} \frac{(-1)^k}{k+2}\binom{n}{k}", 0, r"\frac{1}{(n + 1)(n + 2)}"),
    (r"\sum_{k=0}^{n} \frac{1}{n-k+1}\binom{n}{k}", 0, r"\frac{2^{n + 1} - 1}{n + 1}"),
    (
        r"\sum_{k=0}^{n} \binom{n}{k}\cos(kx)",
        0,
        r"\left(2\cos\left(\frac{x}{2}\right)\right)^{n}\cos\left(\frac{nx}{2}\right)",
    ),
    # products
    (r"\prod_{k=1}^{n-1} \sin\frac{k\pi}{n}", 2, r"\frac{n}{2^{n - 1}}"),
    (
        r"\prod_{k=1}^{n} (2\cos(2^k x)-1)",
        1,
        r"\frac{2\cos(2^{n + 1}x) + 1}{2\cos(2x) + 1}",
    ),
    # a few terms between bounds with letters
    (r"\sum_{k=n}^{n+1} \frac{1}{k}", 1, r"\frac{1}{n} + \frac{1}{n + 1}"),
    (r"\sum_{k=n}^{n+2} k", 0, "3(n + 1)"),
    (r"\prod_{k=n}^{n+2} k", 0, "n(n + 1)(n + 2)"),
    (r"\sum_{k=n}^{n-1} k", 1, "0"),
    # large powers stay powers
    (r"\sum_{k=1}^{200} \frac{k}{2^k}", 1, r"2 - \frac{101}{2^{199}}"),
    (r"\sum_{k=1}^{10} \frac{2^k}{1+3^{2^k}}", 1, r"\frac{1}{4} - \frac{2048}{3^{2048} - 1}"),
]


@pytest.mark.parametrize(("source", "first", "answer"), FORMS)
def test_the_answer(source: str, first: int, answer: str) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    check(source, doc, first)


VALUES = [
    (r"\sum_{k=1}^{n} \cos^2(kx)", 1),
    (r"\sum_{k=1}^{n} \sin^3(kx)", 1),
    (r"\sum_{k=1}^{n} \sin^2(kx)\cos^2(kx)", 1),
    (r"\sum_{k=1}^{n} \sin(kx)\sin((k+1)x)", 1),
    (r"\sum_{k=0}^{n} \sin(a+kb)", 0),
    (r"\sum_{k=0}^{n} (-1)^k\sin(kx)", 0),
    (r"\sum_{k=0}^{n} (-1)^k\cos(kx)", 0),
    (r"\sum_{k=0}^{n} r^k\cos(kx)", 0),
    (r"\sum_{k=0}^{n} r^k\sin(kx)", 0),
    (r"\sum_{k=0}^{n} 2^k\sin(kx)", 0),
    (r"\sum_{k=1}^{n} k\sin(kx)", 1),
    (r"\sum_{k=1}^{n} k\cos(kx)", 1),
    (r"\sum_{k=1}^{n} k^2\cos(kx)", 1),
    (r"\sum_{k=1}^{n} k\sin\frac{k\pi}{n}", 1),
    (r"\sum_{k=1}^{n} \cos\frac{(2k-1)\pi}{2n+1}", 1),
    (r"\sum_{k=1}^{10} \sin(k)", 1),
    (r"\sum_{k=1}^{n} \sinh(kx)", 1),
    (r"\sum_{k=0}^{n} \cosh(kx)", 0),
    (r"\sum_{k=1}^{n} \frac{1}{\sin(kx)\sin((k+1)x)}", 1),
    (r"\sum_{k=1}^{n} \frac{1}{2^k}\tan\frac{x}{2^k}", 1),
    (r"\sum_{k=1}^{n} \arctan\frac{2}{k^2}", 1),
    (r"\sum_{k=2}^{n} \frac{\ln\left(1+\frac{1}{k}\right)}{\ln k\ln(k+1)}", 2),
    (r"\sum_{k=-m}^{n} k^2", 1),
    (r"\sum_{k=-2n}^{n} k", 0),
    (r"\sum_{k=-n}^{n} (k^2+k)", 0),
    (r"\sum_{k=1}^{n} |k-5|", 5),
    (r"\sum_{k=0}^{n} |k^2-4k+3|", 3),
    (r"\sum_{k=n}^{2n} \binom{2n}{k}", 0),
    (r"\sum_{k=1}^{n} \binom{2n}{2k-1}", 1),
    (r"\sum_{k=2}^{m} (-1)^{k+1}\binom{n}{k}", 2),
    (r"\sum_{k=0}^{n} \binom{n}{k}\binom{k}{m}x^k", 1),
    (r"\sum_{k=m}^{n} (-1)^k\binom{n+1}{k}\binom{k}{m}", 1),
    (r"\sum_{k=1}^{n} \binom{n}{k}\binom{n}{k-1}", 1),
    (r"\sum_{k=0}^{n} \binom{m}{k}\binom{n}{k}", 0),
    (r"\sum_{k=2}^{n} k\binom{n}{k}", 2),
    (r"\sum_{k=0}^{n} \frac{1}{(k+1)(k+2)}\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} \frac{(-1)^k}{k+3}\binom{n}{k}", 0),
    (r"\sum_{k=0}^{n} \binom{n}{k}\sin(2kx+a)", 0),
    (r"\prod_{k=1}^{n} (2\cos\frac{x}{2^k}-1)", 1),
    (r"\prod_{k=1}^{10} \sin\frac{k\pi}{11}", 1),
    (r"\sum_{k=n}^{n+5} \frac{1}{k}", 1),
    (r"\sum_{k=n}^{n+4} k^2", 1),
]


@pytest.mark.parametrize(("source", "first"), VALUES)
def test_the_value(source: str, first: int) -> None:
    doc = solve(source)
    assert doc["status"] == "full_steps"
    check(source, doc, first)


@pytest.mark.parametrize(
    ("source", "answer", "ends"),
    [
        (r"\sum_{i=1}^{n} (i^4-(i-1)^4)", "n^{4}", r"\left(1 - 0\right) + \left(16 - 1\right)"),
        (r"\sum_{i=1}^{100} (5^i-5^{i-1})", "5^{100} - 1", r"\left(5 - 1\right)"),
        (r"\sum_{k=0}^{n} ((k+1)^3-k^3)", "(n + 1)^{3}", r"\left(1 - 0\right)"),
        (r"\sum_{k=1}^{n} (k(k+1)-(k-1)k)", "n(n + 1)", r"\left(2 - 0\right)"),
    ],
)
def test_a_difference_as_it_is_written(source: str, answer: str, ends: str) -> None:
    """It cancels at once; the powers are not added up one by one."""
    doc = solve(source)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    assert doc["steps"][0]["rule_id"] == "sum.telescope"
    assert ends in doc["steps"][0]["explanation"]
    check(source, doc, 1)


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (r"\sum_{k=1}^{n} \cos\frac{2\pi k}{n}", [r"n \ge 2"]),  # the sum is 1 at n = 1
        (r"\sum_{k=1}^{n} \cos\frac{4\pi k}{n}", [r"n \ge 3"]),
        (r"\sum_{k=-m}^{n} k^2", [r"m \ge 0", r"n \ge 0"]),
        (r"\sum_{k=1}^{n} |k-5|", [r"n \ge 5"]),
        (r"\sum_{k=0}^{n} \binom{n}{2k}", [r"n \ge 1"]),
        (r"\sum_{k=m}^{n} (-1)^k\binom{n}{k}\binom{k}{m}", [r"m \ge 0", r"n \ge m + 1"]),
        (r"\sum_{k=1}^{n} \sin(kx)", [r"n \ge 1", r"\sin\left(\frac{x}{2}\right) \neq 0"]),
        (r"\sum_{k=1}^{n} \sinh(kx)", [r"n \ge 1", r"x \neq 0"]),
    ],
)
def test_conditions(source: str, expected: list[str]) -> None:
    assert [c["latex"] for c in solve(source)["conditions"]] == expected


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=-n}^{n} \frac{1}{k}",
        r"\sum_{k=-n}^{n} \frac{1}{k^2}",
        r"\sum_{k=-n}^{n-1} \frac{1}{k}",
        r"\sum_{k=-n}^{n+1} \frac{1}{k+2}\binom{k+2}{2}",
        r"\sum_{k=-n}^{-1} \frac{k+3}{k+3}",
        r"\sum_{k=-n}^{n} \frac{k-50}{k-50}",
        r"\sum_{k=1-n}^{50} \frac{1}{2^k-1}",
        r"\sum_{k=n}^{n+1} \frac{1}{k-n}",
    ],
)
def test_a_term_without_a_value(source: str) -> None:
    doc = solve(source)
    assert doc["answer"] is None
    assert doc["error_key"] == "sum-undefined-term"


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=1}^{n} \tan(kx)",
        r"\sum_{k=1}^{n} \arctan k",
        r"\sum_{k=0}^{m} \binom{n}{k}",
        r"\sum_{k=1}^{n} \sin(k^2)",
        r"\prod_{k=1}^{n} \tan(kx)",
    ],
)
def test_no_formula(source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None


def _sides(total: str, value: str) -> tuple[Expr, Expr]:
    """Read together, so that ``n`` is a whole number on both sides."""
    both = parse_latex(rf"\frac{{{total}}}{{{value}}}").expr
    assert isinstance(both, Frac)
    return both.num, both.den


@pytest.mark.parametrize(
    ("total", "right", "wrong"),
    [
        (r"\sum_{k=-n}^{n} k^2", r"\frac{n(n+1)(2n+1)}{3}", r"\frac{n(n+1)(2n+1)}{6}"),
        (r"\sum_{k=-2n}^{-n} k", r"-\frac{3n(n+1)}{2}", r"-\frac{3n^2}{2}"),
        (r"\sum_{k=-m}^{n} 1", "n+m+1", "n+m"),
        (r"\prod_{k=-n}^{-1} k", "(-1)^n n!", "n!"),
    ],
)
def test_the_certificate_with_bounds_that_fall(total: str, right: str, wrong: str) -> None:
    """The induction adds terms below: ``-n - 1`` comes before ``-n``."""
    assert equivalent(*_sides(total, right), None).status is VStatus.PASSED
    assert equivalent(*_sides(total, wrong), None).status is VStatus.FAILED
