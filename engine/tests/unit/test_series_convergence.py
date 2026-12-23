r"""Convergence of series of numbers with steps (work package P5.2).

The verdicts are references from SymPy (``tools/series_references.py``),
stored in ``tests/data/series_convergence.toml``.
"""

from __future__ import annotations

import tomllib
from pathlib import Path
from typing import Any

import pytest

from incal.pipeline import solve

DATA = Path(__file__).parent.parent / "data" / "series_convergence.toml"
ROWS = tomllib.loads(DATA.read_text())["series"]


def checked(steps: list[Any]) -> list[str]:
    """The verification statuses of the steps, at every level."""
    out: list[str] = []
    for s in steps:
        out.append(s["verification"]["status"])
        out.extend(checked(s.get("children") or []))
    return out


def rules(source: str, task: str = "auto") -> list[str]:
    doc = solve(source, task=task)
    assert doc["status"] == "full_steps", doc
    return [s["rule_id"] for s in doc["steps"]]


@pytest.mark.parametrize("row", ROWS, ids=[r["latex"] for r in ROWS])
def test_the_verdict_is_that_of_the_oracle_and_every_step_is_verified(row: dict[str, Any]) -> None:
    doc = solve(row["latex"], task="convergence")
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == rf"\text{{{row['verdict']}}}"
    assert doc["verification"]["status"] in ("passed", "numeric")
    assert set(checked(doc["steps"])) <= {"passed", "numeric"}


@pytest.mark.parametrize(
    ("body", "expected"),
    [
        # the form names the series
        (r"\frac{1}{n^2}", ["conv.p_series"]),
        (r"\left(\frac{2}{3}\right)^n", ["conv.geometric"]),
        (r"\frac{3 \cdot 2^n}{5^{n+1}}", ["conv.as_geometric", "conv.geometric"]),
        (
            r"\frac{1+2^n}{3^n}",
            ["conv.split_term", "conv.geometric", "conv.geometric", "conv.split"],
        ),
        # the terms do not tend to 0
        (r"\frac{n}{2n+1}", ["lim.rational_infinity", "conv.term_test"]),
        (r"\cos n", ["lim.dense_values", "conv.term_test"]),
        (r"\frac{n^n}{\left(n+\frac{1}{n}\right)^n}", ["conv.limit", "conv.term_test"]),
        # powers of n: comparison
        (r"\frac{1}{n^2+n}", ["conv.bound", "conv.p_series", "conv.comparison"]),
        (
            r"\frac{n+1}{n^3-n+2}",
            ["conv.quotient", "lim.rational_infinity", "conv.p_series", "conv.limit_comparison"],
        ),
        (
            r"\frac{\sqrt{n+1}-\sqrt{n}}{n}",
            ["conv.conjugate", "conv.bound", "conv.p_series", "conv.comparison"],
        ),
        (r"\frac{1}{3^{\ln n}}", ["conv.log_powers", "conv.p_series"]),
        (r"\left|\frac{(-1)^n}{n}\right|", ["conv.sizes", "conv.p_series"]),
        (r"\sin(\ln n)", ["lim.dense_values", "conv.term_test"]),
        # factorials and powers: ratio; a power with n below and above: root
        (r"\frac{2^n}{n!}", ["conv.ratio", "lim.quotient_zero", "conv.ratio_test"]),
        (
            r"\left(\frac{n}{2n+1}\right)^n",
            ["conv.root", "lim.rational_infinity", "conv.root_test"],
        ),
        (
            r"\frac{\binom{2n}{n}}{5^n}",
            ["conv.binomials", "conv.ratio", "lim.rational_infinity", "conv.ratio_test"],
        ),
        # the smaller power below is left out first
        (
            r"\frac{n^2}{5^n+n}",
            [
                "conv.quotient",
                "conv.limit",
                "conv.ratio",
                "lim.rational_infinity",
                "conv.ratio_test",
                "conv.limit_comparison",
            ],
        ),
        # logarithms: the integral test
        (r"\frac{1}{(n+1)\ln^2(n+1)}", ["conv.falls", "conv.integral", "conv.integral_test"]),
        # signs
        (
            r"\frac{(-1)^n}{n}",
            [
                "conv.size",
                "conv.p_series",
                "conv.falls",
                "lim.quotient_zero",
                "conv.alternating",
                "conv.conditional",
            ],
        ),
        (r"\frac{(-1)^n}{n^3}", ["conv.size", "conv.p_series", "conv.absolute"]),
        (
            r"\frac{\sin n}{n^2}",
            ["conv.bound", "conv.p_series", "conv.comparison", "conv.absolute"],
        ),
        (r"\frac{2+(-1)^n}{n}", ["conv.bound", "conv.p_series", "conv.comparison"]),
        (
            r"\frac{\sin n+\cos n}{n^2}",
            ["conv.bound", "conv.p_series", "conv.comparison", "conv.absolute"],
        ),
        (r"\frac{e^{\sin n}}{n}", ["conv.bound", "conv.p_series", "conv.comparison"]),
        (
            r"\frac{(-1)^{n(n+1)/2}}{n}",
            [
                "conv.size",
                "conv.p_series",
                "conv.sums",
                "conv.falls",
                "lim.quotient_zero",
                "conv.dirichlet",
                "conv.conditional",
            ],
        ),
    ],
)
def test_the_method_is_the_one_of_a_textbook(body: str, expected: list[str]) -> None:
    assert rules(rf"\sum_{{n=1}}^{{\infty}} {body}", "convergence") == expected


def test_dirichlets_test() -> None:
    used = rules(r"\sum_{n=1}^{\infty} \frac{\sin n}{n}", "convergence")
    assert used[:4] == ["conv.sums", "conv.falls", "lim.quotient_zero", "conv.dirichlet"]
    assert used[-1] == "conv.conditional"


def test_the_size_of_a_sine_is_compared_with_its_square() -> None:
    used = rules(r"\sum_{n=1}^{\infty} \frac{|\sin n|}{n}")
    assert used[:2] == ["conv.bound", "conv.power_reduction"]
    assert used[-2:] == ["conv.split", "conv.comparison"]


def test_zero_to_the_power_zero_is_read_as_one() -> None:
    doc = solve(r"\sum_{n=0}^{\infty} \frac{n^n}{(n!)^2 9^n}")
    assert doc["status"] == "full_steps"
    assert [a["message_key"] for a in doc["assumptions"]] == ["series-zero-power"]
    assert solve(r"\sum_{n=1}^{\infty} \frac{n^n}{(n!)^2 9^n}")["assumptions"] == []
    # a finite sum has no such convention: its value would depend on it
    assert solve(r"\sum_{k=0}^{3} k^k")["error_key"] == "sum-undefined-term"


def test_a_sign_below_the_fraction_bar_can_make_the_series_diverge() -> None:
    # The sizes are like 1/\sqrt{n} and the signs alternate, but the sizes
    # do not decrease: Leibniz's test does not apply, and the series diverges.
    used = rules(r"\sum_{n=2}^{\infty} \frac{(-1)^n}{\sqrt{n}+(-1)^n}")
    assert used[0] == "conv.sign_conjugate"
    assert used[-1] == "conv.split"


@pytest.mark.parametrize("task", ["auto", "convergence"])
def test_both_tasks_answer(task: str) -> None:
    doc = solve(r"\sum_{n=1}^{\infty} \frac{1}{\sqrt{n}}", task=task)
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"\text{diverges}"


def test_another_index_and_another_start() -> None:
    doc = solve(r"\sum_{k=3}^{\infty} \frac{1}{(k-2)^2}", task="convergence")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"\text{converges absolutely}"


@pytest.mark.parametrize(
    ("source", "key"),
    [
        (r"\sum_{n=1}^{\infty} \frac{1}{n-3}", "series-undefined-term"),
        (r"\sum_{n=0}^{\infty} \frac{1}{n}", "series-undefined-term"),
        (r"\sum_{n=1}^{\infty} \frac{1}{\ln n}", "series-undefined-term"),
        (r"\sum_{n=1}^{\infty} \frac{\ln(100-n)}{n^2}", "series-undefined-term"),
        (r"\sum_{n=1}^{\infty} \frac{\sqrt{n-3}}{n^2}", "series-undefined-term"),
        # whether it converges is an open problem: how near n is to a
        # multiple of \pi (the Flint Hills series)
        (r"\sum_{n=1}^{\infty} \frac{1}{n^3\sin^2 n}", "series-convergence-unknown"),
    ],
)
def test_no_answer_with_a_reason(source: str, key: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert doc["error_key"] == key
    assert doc["error"]


def test_the_sentences_are_true_for_quotients() -> None:
    # "x tends to 0 while \ln x grows" was said of \frac{\ln x}{x}
    doc = solve(r"\lim_{x\to\infty}\frac{\ln x}{x}")
    (step,) = doc["steps"]
    assert step["rule_id"] == "lim.growth_log"
    assert "grow without bound" in str(step["explanation"])
    assert "tends to 0 while" not in str(step["explanation"])
    doc = solve(r"\lim_{x\to 0^{+}}x\ln x")
    assert "tends to 0 while" in str(doc["steps"][0]["explanation"])
