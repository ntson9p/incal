r"""The corpora of transforms and Fourier series (P5.16) and the checks of their answers.

The references were written by tools/transform_corpus_check.py, which has not seen an answer
of incal: integrals, sums and solutions worked out with numbers. The checks have to accept a
right answer in any form and refuse one that is wrong in one sign, one number, one place or
one condition. The CI job `transforms` runs all problems."""

from __future__ import annotations

import tomllib
from collections import Counter
from functools import cache
from pathlib import Path
from typing import Any, cast

import pytest

from incal.corpus import answer_issues, load_corpus, run_corpus
from incal.corpus_transforms import FAMILIES, answer_issue
from incal.parse import parse_latex
from incal.present.schema import SolutionDoc
from incal.router import route

CORPORA = Path(__file__).parents[1] / "corpora"
FILES = {
    "laplace_v1": 110,
    "fourier_series_v1": 60,
    "fourier_transforms_v1": 70,
    "z_transforms_v1": 80,
    "mellin_v1": 50,
}
REFERENCES = ("values", "weighed", "cos", "runs", "impulses")
WITHOUT_REFERENCE = {"ilap034", "leq013", "fs030", "fsx010"}
"""What tests/corpora/transforms_v1.md says about them"""


@cache
def rows(name: str) -> dict[str, dict[str, Any]]:
    data = tomllib.loads((CORPORA / f"{name}.toml").read_text("utf-8"))
    assert {data["family"]} <= FAMILIES
    return {row["id"]: row for row in data["problem"]}


def row_of(pid: str) -> dict[str, Any]:
    (found,) = [rows(name)[pid] for name in FILES if pid in rows(name)]
    return found


# -- the files -------------------------------------------------------------------------------------
@pytest.mark.parametrize("name", FILES)
def test_the_file_is_complete(name: str) -> None:
    corpus = load_corpus(CORPORA / f"{name}.toml")
    assert len(corpus.problems) == FILES[name]
    assert max(Counter((p.latex, p.task) for p in corpus.problems).values()) == 1
    for p in corpus.problems:
        raw = rows(name)[p.id]
        has_numbers = any(f"oracle_{key}" in raw for key in REFERENCES)
        assert has_numbers == (p.id not in WITHOUT_REFERENCE), p.id
        assert p.expect_status in ("full_steps", "unsolved"), p.id


@pytest.mark.parametrize("name", FILES)
def test_every_input_is_read_as_a_problem_of_its_kind(name: str) -> None:
    for pid, row in rows(name).items():
        if row["expect_status"] == "unsolved":
            continue
        problem = route(parse_latex(row["latex"], task=row["task"]).expr, row["task"])
        if name == "fourier_series_v1":
            assert problem.fourier is not None, pid
        elif row["category"] == "equation":
            assert problem.ode is not None, pid
        elif row["category"] == "recurrence":
            assert problem.recurrence is not None, pid
        else:
            assert problem.kind == "transform", pid


# -- right answers ---------------------------------------------------------------------------------
SOLVED = {
    "laplace_v1": ("lap010", "lap028", "ilap012", "leq001"),
    "fourier_series_v1": ("fs001", "fs020", "fss001", "fsx003"),
    "fourier_transforms_v1": ("fou001", "fou010", "ifou001"),
    "z_transforms_v1": ("zt001", "izt020", "zrec001"),
    "mellin_v1": ("mel001", "imel001"),
}


@pytest.mark.parametrize("name", FILES)
def test_right_answers_pass(name: str) -> None:
    problems = [p for p in load_corpus(CORPORA / f"{name}.toml").problems if p.id in SOLVED[name]]
    assert len(problems) == len(SOLVED[name])
    entries = run_corpus(problems)
    assert answer_issues(problems, entries) == (len(problems), [])


# -- made-up answers -------------------------------------------------------------------------------
def said(pid: str, latex: str, *conditions: str) -> str | None:
    """What the check says about an answer that is made up."""
    doc = {
        "answer": {"latex": latex, "alt_forms": [], "note": ""},
        "conditions": [{"latex": c} for c in conditions],
    }
    return answer_issue(row_of(pid), cast(SolutionDoc, doc))


SAW = r"f(x) = 1 + 4\sum_{n=1}^{\infty}"
RIGHT: list[tuple[str, ...]] = [
    ("lap001", r"\frac{72}{s^{5}} - \frac{10}{s^{3}} + \frac{7}{s}", "s > 0"),
    ("lap001", r"\frac{7s^{4} - 10s^{2} + 72}{s^{5}}", "s > 0"),
    ("lap010", r"\frac{s^{2} - b^{2}}{(s^{2} + b^{2})^{2}}", "s > 0"),
    ("lap020", r"\frac{e^{-4(s + 1)}}{s + 1}", "s > -1"),
    ("ilap001", r"2 - \frac{5t^{3}}{6} + te^{6t}"),
    ("ilap005", r"\frac{1 - e^{-4t}}{4}"),
    ("ilap012", r"\frac{2}{9}(3t - \sin(3t))"),
    ("leq001", r"y = e^{-2t} + 3e^{-3t}"),
    ("leq005", r"x = \frac{(t + 2)\sin(3t)}{6}"),
    ("fs001", rf"{SAW} \frac{{(-1)^{{n + 1}}}}{{n}}\sin(nx)", r"-\pi < x < \pi"),
    ("fs001", rf"{SAW} \left(-\frac{{\cos(n\pi)}}{{n}}\right)\sin(nx)", r"-\pi < x < \pi"),
    (
        "fss001",
        r"f(x) = \frac{20}{\pi}\sum_{k=0}^{\infty} \frac{1}{2k + 1}"
        r"\sin\left(\frac{(2k + 1)\pi x}{2}\right)",
        "0 < x < 2",
    ),
    (
        "fss001",
        r"f(x) = \frac{10}{\pi}\sum_{n=1}^{\infty} \frac{1 - (-1)^{n}}{n}"
        r"\sin\left(\frac{n\pi x}{2}\right)",
        "0 < x < 2",
    ),
    ("fou001", r"\frac{1}{3 + i\omega}"),
    ("fou001", r"\frac{3 - i\omega}{\omega^{2} + 9}"),
    ("fou010", r"\frac{\pi}{2}e^{i\omega - 2\left|\omega\right|}"),
    ("ifou001", r"(3e^{-5t} - e^{-t})u(t)"),
    ("zt001", r"\frac{4z}{z - 3} - \frac{2z}{z - 1}", r"\left|z\right| > 3"),
    ("zt001", r"\frac{2z(z + 1)}{(z - 1)(z - 3)}", r"\left|z\right| > 3"),
    ("izt001", r"3 \cdot (-5)^{n}", r"n \ge 0"),
    ("izt010", r"2\delta[n] - 4\delta[n - 1] + \delta[n - 3]"),
    ("zrec001", r"y[n] = \frac{6 \cdot 2^{n} - \left(\frac{1}{3}\right)^{n}}{5}", r"n \ge 0"),
    ("mel001", r"\frac{\Gamma(s)}{3^{s}}", "s > 0"),
    ("mel001", r"3^{-s}\frac{\Gamma(s + 1)}{s}", "s > 0"),
    ("imel001", r"x^{2}e^{-x}"),
]


@pytest.mark.parametrize("made", RIGHT, ids=lambda m: f"{m[0]} {m[1]}")
def test_other_right_forms_pass(made: tuple[str, ...]) -> None:
    assert said(*made) is None


WRONG: list[tuple[str, ...]] = [
    # a wrong number, sign or place
    ("lap001", r"\frac{72}{s^{5}} - \frac{5}{s^{3}} + \frac{7}{s}", "s > 0"),
    ("lap010", r"\frac{b^{2} - s^{2}}{(s^{2} + b^{2})^{2}}", "s > 0"),
    ("lap020", r"\frac{e^{-4s}}{s + 1}", "s > -1"),
    ("ilap001", r"2 - \frac{5t^{3}}{6} + te^{-6t}"),
    ("ilap012", r"\frac{2}{9}(3t + \sin(3t))"),
    ("leq001", r"y = e^{-2t} + 4e^{-3t}"),
    ("leq005", r"x = \frac{(t + 3)\sin(3t)}{6}"),
    ("fs001", rf"{SAW} \frac{{(-1)^{{n}}}}{{n}}\sin(nx)", r"-\pi < x < \pi"),
    ("fs001", r"f(x) = 4\sum_{n=1}^{\infty} \frac{(-1)^{n + 1}}{n}\sin(nx)", r"-\pi < x < \pi"),
    ("fou001", r"\frac{1}{3 - i\omega}"),
    ("fou010", r"\frac{\pi}{2}e^{-i\omega - 2\left|\omega\right|}"),
    ("ifou001", r"3e^{-5t} - e^{-t}"),
    ("zt001", r"\frac{4z}{z - 3} - \frac{2}{z - 1}", r"\left|z\right| > 3"),
    ("izt001", r"3 \cdot 5^{n}", r"n \ge 0"),
    ("izt010", r"2\delta[n] - 4\delta[n - 1] + \delta[n - 2]"),
    ("zrec001", r"y[n] = \frac{6 \cdot 2^{n} - \left(\frac{1}{3}\right)^{n}}{6}", r"n \ge 0"),
    ("mel001", r"3^{s}\Gamma(s)", "s > 0"),
    ("imel001", r"xe^{-x}"),
    # an impulse too many, or one that is lost
    ("lap001", r"\frac{72}{s^{5}} - \frac{10}{s^{3}} + \frac{7}{s} + 1", "s > 0"),
    ("ilap005", r"\frac{1 - e^{-4t}}{4} + \delta(t)"),
    ("fou001", r"\frac{1}{3 + i\omega} + \delta(\omega)"),
    ("ifou001", r"(3e^{-5t} - e^{-t})u(t) + \delta(t)"),
    # a condition that ends at another place, or none
    ("lap001", r"\frac{72}{s^{5}} - \frac{10}{s^{3}} + \frac{7}{s}", "s > 1"),
    ("lap020", r"\frac{e^{-4(s + 1)}}{s + 1}", "s > 0"),
    ("zt001", r"\frac{4z}{z - 3} - \frac{2z}{z - 1}", r"\left|z\right| > 1"),
    ("mel001", r"\frac{\Gamma(s)}{3^{s}}", "s > 1"),
    ("mel001", r"\frac{\Gamma(s)}{3^{s}}", "0 < s < 1"),
    # the series is not the function at the ends
    ("fs001", rf"{SAW} \frac{{(-1)^{{n + 1}}}}{{n}}\sin(nx)", r"-\pi \le x \le \pi"),
    # something else than an answer
    ("lap001", r"\mathcal{L}\{3t^{4} - 5t^{2} + 7\}", "s > 0"),
    ("fou001", r"\frac{1}{3 + i\omega + a}"),
    ("fs001", r"f(x) = 2x + 1", r"-\pi < x < \pi"),
]


@pytest.mark.parametrize("made", WRONG, ids=lambda m: f"{m[0]} {m[1]} {m[2:]}")
def test_wrong_answers_are_rejected(made: tuple[str, ...]) -> None:
    assert said(*made) is not None


def test_no_answer() -> None:
    doc = cast(SolutionDoc, {"answer": None, "conditions": []})
    assert answer_issue(row_of("lap001"), doc) == "no answer"
