r"""The corpora of ADR-0019 (work package P5.8) and the runner's checks for
them: finite sums and products, series, expansions and recurrences.

The files check: every input routes to its solver, ids are unique, no problem
is there twice, every problem has a gate and a reference
(``tools/series_corpus_check.py --check`` works out every reference again; the
CI job ``series`` runs it and solves every problem).

The answer checks (:mod:`incal.corpus_series`) run here on rows of the corpora
with right answers, and with wrong ones to see that each is rejected.
"""

from __future__ import annotations

import tomllib
from collections import Counter
from functools import cache
from pathlib import Path
from typing import Any, cast

import pytest

from incal.corpus import answer_issues, load_corpus, run_corpus
from incal.corpus_series import FAMILIES, answer_issue
from incal.parse import parse_latex
from incal.present.schema import SolutionDoc
from incal.router import route

CORPORA = Path(__file__).parent.parent / "corpora"
FILES = {
    "sums_v1": ("sum", 130),
    "series_v1": ("series", 190),
    "expansions_v1": ("expansion", 130),
    "recurrences_v1": ("recurrence", 110),
}
KINDS = {
    "sums_v1": {"sum", "product"},
    "series_v1": {"sum", "product", "convergence"},
    "expansions_v1": {"taylor", "expansion"},
    "recurrences_v1": {"recurrence", "generating"},
}


@cache
def rows(name: str) -> dict[str, dict[str, Any]]:
    data = tomllib.loads((CORPORA / f"{name}.toml").read_text("utf-8"))
    assert data["family"] == FILES[name][0]
    return {row["id"]: row for row in data["problem"]}


def row_of(pid: str) -> tuple[str, dict[str, Any]]:
    for name, (family, _) in FILES.items():
        if pid in rows(name):
            return family, rows(name)[pid]
    raise KeyError(pid)


# -- the files -------------------------------------------------------------------------------------
@pytest.mark.parametrize("name", FILES)
def test_the_file_is_complete(name: str) -> None:
    family, many = FILES[name]
    assert family in FAMILIES
    corpus = load_corpus(CORPORA / f"{name}.toml")
    assert len(corpus.problems) == many
    assert max(Counter((p.latex, p.task) for p in corpus.problems).values()) == 1
    for p in corpus.problems:
        raw = rows(name)[p.id]
        assert p.expect_status in ("full_steps", "unsolved"), p.id
        if p.expect_status == "full_steps":
            assert p.numbers, f"{p.id} has no reference"
            assert raw["oracle_by"], p.id


@pytest.mark.parametrize("name", FILES)
def test_every_input_routes(name: str) -> None:
    for pid, row in rows(name).items():
        problem = route(parse_latex(row["latex"]).expr, row.get("task", "auto"))
        assert problem.kind in KINDS[name], pid


# -- right answers ---------------------------------------------------------------------------------
SOLVED = {
    "sums_v1": ("poly001", "geom005", "tele004", "bino001", "bino010", "num006", "prod001"),
    "series_v1": ("conv004", "conv023", "val004", "val027", "pow004", "pow025", "pow041"),
    "expansions_v1": ("tay001", "tay033", "tay041", "exp002", "exp025", "exp043"),
    "recurrences_v1": ("rec001", "rec016", "rec036", "rec053", "rec068", "gen001", "gen022"),
}


@pytest.mark.parametrize("name", FILES)
def test_right_answers_pass(name: str) -> None:
    problems = [p for p in load_corpus(CORPORA / f"{name}.toml").problems if p.id in SOLVED[name]]
    assert len(problems) == len(SOLVED[name])
    entries = run_corpus(problems)
    assert answer_issues(problems, entries) == (len(problems), [])


# -- wrong answers ---------------------------------------------------------------------------------
def said(pid: str, latex: str, *conditions: str, note: str = "", decimal: str = "") -> str | None:
    """What the check says about an answer that is made up."""
    family, row = row_of(pid)
    row = {k: v for k, v in row.items() if k != "expect_value"}
    forms = [{"latex": decimal, "label": ""}] if decimal else []
    doc = {
        "answer": {"latex": latex, "alt_forms": forms, "note": note},
        "conditions": [{"latex": c} for c in conditions],
    }
    return answer_issue(row, family, row.get("task", "auto"), cast(SolutionDoc, doc))


LESS = [
    ("bino006", r"S_{n + 1} = \frac{2(2n + 1)}{n + 1}S_{n},\ S_{0} = 1"),
    ("num006", r"\sum_{k=1}^{20} \frac{1}{k} \approx 3.5977"),
    ("val004", r"\text{converges absolutely}"),
    ("pow041", r"\text{converges for } 1 < x < 5;\ \text{radius of convergence: } 2"),
    ("tay012", r"T_{2}(x) = 1 + x"),
    ("exp002", r"\frac{1}{\sin x} = \frac{1}{x} + O\left(x\right)"),
]


@pytest.mark.parametrize(("pid", "latex"), LESS)
def test_an_answer_that_says_less_than_before(pid: str, latex: str) -> None:
    family, row = row_of(pid)
    doc = cast(SolutionDoc, {"answer": {"latex": latex, "alt_forms": []}, "conditions": []})
    assert row["expect_value"] is True
    issue = answer_issue(row, family, row.get("task", "auto"), doc)
    assert issue == f"{latex}, where a formula was found before"


def test_no_answer() -> None:
    family, row = row_of("poly001")
    doc = cast(SolutionDoc, {"answer": None, "conditions": []})
    assert answer_issue(row, family, "auto", doc) == "no answer"


RIGHT = [
    ("bino001", (r"2^{n}",)),
    ("bino001", (r"2^{n}", r"n \ge 0")),
    ("bino006", (r"S_{n + 1} = \frac{2(2n + 1)}{n + 1}S_{n},\ S_{0} = 1",)),
    ("num006", (r"\sum_{k=1}^{20} \frac{1}{k} \approx 3.5977",)),
    ("num003", ("15050",)),
    ("conv004", (r"\text{converges conditionally}",)),
    ("val004", (r"\frac{\pi^{2}}{8}",)),
    ("pow004", (r"\text{converges for } -1 \le x \le 5;\ \text{radius of convergence: } 3",)),
    ("pow025", (r"\text{converges for } x \le -1 \text{ or } x > 1",)),
    ("pow041", (r"\frac{2}{5 - x}", r"1 < x < 5")),
    ("rec016", (r"a_{n} = 3 \cdot 2^{n} - 2 \cdot 3^{n}",)),
    ("rec036", (r"a_{n} = \frac{C_{1}}{2^{n}} + C_{2}\left(-\frac{1}{3}\right)^{n}",)),
    ("rec044", (r"a_{n} = C^{2^{n}}",)),
    ("gen002", (r"G(x) = \frac{3 - x}{(1 - x)^{2}}", r"-1 < x < 1")),
]


@pytest.mark.parametrize(("pid", "answer"), RIGHT)
def test_other_right_forms_pass(pid: str, answer: tuple[str, ...]) -> None:
    assert said(pid, *answer) is None


WRONG = [
    # finite sums and products
    ("bino001", (r"2^{n} - 1",), "not"),
    ("bino001", (r"2^{n}", r"n \ge 7"), "leave out too much"),
    ("geom003", (r"\frac{a(1 - r^{n})}{1 + r}",), "not"),
    ("bino006", (r"S_{n + 1} = \frac{2(2n + 1)}{n + 2}S_{n},\ S_{0} = 1",), "at 0"),
    ("bino006", (r"S_{n + 1} = \frac{2(2n + 1)}{n + 1}S_{n},\ S_{0} = 2",), "at 0"),
    ("bino006", (r"S_{0} = 1,\ S_{1} = 2",), "no value"),
    ("num006", (r"\sum_{k=1}^{20} \frac{1}{k} \approx 3.5978",), "decimal"),
    ("num003", ("15051",), "not"),
    # series of numbers
    ("conv004", (r"\text{converges absolutely}",), "reference"),
    ("conv004", (r"\text{diverges}",), "reference"),
    ("conv002", (r"\text{converges conditionally}",), "reference"),
    ("conv002", ("1",), "reference"),
    ("val004", (r"\frac{\pi^{2}}{6}",), "not"),
    ("val027", (r"\text{diverges}",), "reference"),
    # series with a letter
    (
        "pow004",
        (r"\text{converges for } -1 \le x < 5;\ \text{radius of convergence: } 3",),
        "x = 5",
    ),
    (
        "pow004",
        (r"\text{converges for } -1 \le x \le 5;\ \text{radius of convergence: } 6",),
        "radius",
    ),
    ("pow004", (r"\text{converges for } -1 \le x \le \frac{51}{10}",), "the end"),
    ("pow004", (r"\text{converges for all } x",), "diverges"),
    ("pow004", (r"\text{converges only for } x = 2;\ \text{radius of convergence: } 0",), "end"),
    ("pow002", (r"\text{converges for } -1 < x < 1",), "end"),
    ("pow002", (r"\text{diverges}",), "converges"),
    ("pow025", (r"\text{converges for } x > 1",), "x = -1"),
    ("pow041", (r"\frac{2}{5 - x}",), "diverges"),
    ("pow041", (r"\frac{2}{5 - x}", r"1 < x < 4"), "nothing is said"),
    ("pow041", (r"\frac{3}{5 - x}", r"1 < x < 5"), "not"),
    # recurrences
    ("rec016", (r"a_{n} = 3 \cdot 2^{n} - 3^{n}",), "not"),
    ("rec016", (r"a_{n} = C_{1} \cdot 2^{n} + C_{2} \cdot 5^{n}",), "not"),
    ("rec036", (r"a_{n} = \frac{C}{2^{n}}",), "not"),
    ("rec036", (r"a_{n} = \frac{C_{1}}{2^{n}} + C_{2}\left(\frac{1}{3}\right)^{n}",), "not"),
    ("rec036", (r"a_{n} = \frac{C_{1} + C_{2}}{2^{n}}",), "no constants"),
    ("rec036", (r"a_{n} = \frac{z}{2^{n}}",), "letters"),
    ("rec062", (r"a_{n} = \frac{3^{n} + 1}{2}",), "no formula for b"),
    ("rec062", (r"a_{n} = \frac{3^{n} + 1}{2},\ b_{n} = \frac{3^{n} + 1}{2}",), "b_{n}"),
    ("rec032", (r"a_{n + 4} = a_{n},\ a_{0} = 0,\ a_{1} = 1,\ a_{2} = 3,\ a_{3} = 3",), "a_"),
    ("rec032", (r"a_{n + 3} = a_{n},\ a_{0} = 0,\ a_{1} = 1,\ a_{2} = 2",), "a_"),
    # generating functions
    ("gen002", (r"G(x) = \frac{3 + x}{(1 - x)^{2}}", r"-1 < x < 1"), "G is"),
    ("gen002", (r"G(x) = \frac{3 - x}{(1 - x)^{2}}", r"0 < x < 1"), "nothing is said"),
    ("gen002", (r"a_{n} = 2n + 3",), "no generating function"),
    ("gen022", (r"G(x) = \frac{x}{1 - x - x^{2}},\ a_{n} = 2^{n}",), "a_{n}"),
]


@pytest.mark.parametrize(("pid", "answer", "why"), WRONG)
def test_wrong_answers_are_rejected(pid: str, answer: tuple[str, ...], why: str) -> None:
    issue = said(pid, *answer)
    assert issue is not None
    assert why in issue


def test_a_wrong_decimal_beside_the_answer_is_rejected() -> None:
    verdict = r"\text{converges absolutely}"
    series = r"\sum_{n=1}^{\infty} \frac{1}{n^{3}} \approx "
    assert said("val027", verdict, decimal=series + "1.20205690315959") is None
    assert "decimal" in str(said("val027", verdict, decimal=series + "1.20205690315958"))


EXP = r"e^{-3x} = \sum_{n=0}^{\infty} \frac{(-3)^{n}x^{n}}{n!} = 1 - 3x + \frac{9x^{2}}{2}"
CSC = r"\frac{1}{\sin x} = \frac{1}{x} + \frac{x}{6} + \frac{7x^{3}}{360}"
ROOT = r"\ln(1 + x) = \ln x + \sum_{n=1}^{\infty} \frac{(-1)^{n + 1}}{nx^{n}}"
EXPANSIONS = [
    ("tay001", EXP + r" + \cdots;\ \text{for all } x", None),
    ("tay001", EXP.replace(r"\frac{9", r"\frac{8") + r" + \cdots;\ \text{for all } x", "a term"),
    (
        "tay001",
        EXP.replace("(-3)", "3", 1) + r" + \cdots;\ \text{for all } x",
        "is not the function",
    ),
    ("tay001", EXP + r" + \cdots;\ \text{for } -2 < x < 2", "holds"),
    ("tay012", r"T_{5}(x) = 1", "is not the polynomial"),
    (
        "tay041",
        r"T_{6}(x) = 1 + x + \frac{x^{2}}{2} - \frac{x^{4}}{8} - \frac{x^{5}}{15}",
        "degree",
    ),
    ("tay041", r"T_{5}(x) = 1 + x + \frac{x^{2}}{2} - \frac{x^{4}}{8} - \frac{x^{5}}{15}", None),
    ("tay041", r"T_{5}(x) = 1 + x + \frac{x^{2}}{2} - \frac{x^{4}}{8}", "is not the polynomial"),
    (
        "tay041",
        r"T_{5}(x) = 1 + x + \frac{x^{2}}{2} - \frac{x^{4}}{8} - \frac{x^{5}}{15} "
        r"- \frac{x^{6}}{240}",
        "larger than 5",
    ),
    ("exp002", CSC + r" + \frac{31x^{5}}{15120} + O\left(x^{7}\right)", None),
    ("exp002", CSC + r" + O\left(x^{5}\right)", "ends before"),
    ("exp002", CSC + r" + \frac{31x^{5}}{15120} + O\left(x^{8}\right)", "the size in O"),
    ("exp002", CSC + r" + \frac{31x^{5}}{15120} + O\left(x^{6}\right)", "the size in O"),
    ("exp002", CSC + r" + \frac{32x^{5}}{15120} + O\left(x^{7}\right)", "a term"),
    ("exp045", ROOT + r";\ \text{for } x \ge 1", None),
    ("exp045", ROOT + r";\ \text{for } x > 1", "holds for x = 1"),
    ("exp045", ROOT + r";\ \text{for } x > 0", "does not hold"),
]


@pytest.mark.parametrize(("pid", "answer", "why"), EXPANSIONS)
def test_expansions(pid: str, answer: str, why: str | None) -> None:
    issue = said(pid, answer)
    if why is None:
        assert issue is None
    else:
        assert issue is not None
        assert why in issue
