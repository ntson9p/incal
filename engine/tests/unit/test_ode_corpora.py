r"""The corpora of differential equations (P5.14) and the checks of their answers.

The references were written by tools/ode_corpus_check.py, which has not seen an answer of
incal: solutions that were followed by numbers. The checks have to accept a right answer in
any form and refuse one that is wrong in one sign, one coefficient or one lost solution.
The CI job `odes` runs all problems."""

from __future__ import annotations

import tomllib
from collections import Counter
from functools import cache
from pathlib import Path
from typing import Any, cast

import pytest

from incal.corpus import answer_issues, load_corpus, run_corpus
from incal.corpus_odes import FAMILIES, answer_issue, form_of
from incal.parse import parse_latex
from incal.present.schema import SolutionDoc
from incal.router import route

CORPORA = Path(__file__).parents[1] / "corpora"
FILES = {
    "ode_first_v1": 160,
    "ode_higher_v1": 160,
    "ode_systems_v1": 60,
    "ode_series_v1": 60,
    "ode_tables_v1": 40,
}
REFERENCES = ("runs", "near", "table", "solutions", "values")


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
        assert raw["oracle_by"], p.id
        assert any(f"oracle_{key}" in raw for key in REFERENCES), f"{p.id} has no reference"
        assert p.expect_status == "full_steps", p.id
        assert raw["expect_form"], p.id


@pytest.mark.parametrize("name", FILES)
def test_every_input_is_a_differential_equation(name: str) -> None:
    for pid, row in rows(name).items():
        problem = route(parse_latex(row["latex"]).expr, row["task"])
        assert problem.ode is not None, pid
        *functions, variable = row["oracle_names"]
        assert [problem.ode.x.name, *problem.ode.names] == [variable, *functions], pid


# -- right answers ---------------------------------------------------------------------------------
SOLVED = {
    "ode_first_v1": ("sep103", "exa117", "imp101", "imp104", "val101", "app101"),
    "ode_higher_v1": ("hom201", "for201", "var201", "val209", "app203", "app213"),
    "ode_systems_v1": ("lins01", "lins03", "fors03", "nons01"),
    "ode_series_v1": ("ordp01", "ordp10", "sinp01", "othp05"),
    "ode_tables_v1": ("eult01", "heut01", "runt01"),
}


@pytest.mark.parametrize("name", FILES)
def test_right_answers_pass(name: str) -> None:
    problems = [p for p in load_corpus(CORPORA / f"{name}.toml").problems if p.id in SOLVED[name]]
    assert len(problems) == len(SOLVED[name])
    entries = run_corpus(problems)
    assert answer_issues(problems, entries) == (len(problems), [])


# -- made-up answers -------------------------------------------------------------------------------
def said(pid: str, latex: str, *conditions: str, more: str = "") -> str | None:
    """What the check says about an answer that is made up."""
    row = {k: v for k, v in row_of(pid).items() if k != "expect_form"}
    forms = [{"latex": more, "label": ""}] if more else []
    doc = {
        "answer": {"latex": latex, "alt_forms": forms, "note": ""},
        "conditions": [{"latex": c} for c in conditions],
    }
    return answer_issue(row, cast(SolutionDoc, doc))


AND = r" \text{ and } "
OR = r" \text{ or } "
COOLED = (
    r"\frac{\ln \left|\frac{T - T_{s}}{T + T_{s}}\right|"
    r" - 2\arctan\left(\frac{T}{T_{s}}\right)}{4T_{s}^{3}}"
    rf" = C - kt{OR}T = T_{{s}}{OR}T = -T_{{s}}"
)

RIGHT = [
    # y' = x^3/(2y): one formula with both signs, two formulas, a relation
    ("sep101", r"y = \pm \sqrt{\frac{x^{4}}{4} + C}"),
    (
        "sep101",
        rf"y = \sqrt{{\frac{{x^{{4}} + C}}{{4}}}}{OR}y = -\frac{{\sqrt{{x^{{4}} + C}}}}{{2}}",
    ),
    ("sep101", r"y^{2} = \frac{x^{4}}{4} + C"),
    ("sep101", r"4y^{2} - x^{4} = C"),
    ("sep103", r"P = \frac{Ce^{t}}{1 + Ce^{t}}" + OR + "P = 1"),
    ("sep103", r"P = \frac{1}{1 + Ce^{-t}}" + OR + "P = 0"),
    ("lin103", r"y = Ce^{3x} + 6xe^{3x}"),
    ("imp101", r"y = Cx - 2C^{2}" + OR + r"y = \frac{x^{2}}{8}"),
    ("app101", r"T = T_{0}e^{-kt} + T_{a}(1 - e^{-kt})"),
    # order 2: other names and another form of the constants
    ("hom201", r"y = C_{1}e^{4x} + C_{2}e^{-3x}"),
    ("hom201", r"y = e^{\frac{x}{2}}(C_{1}\cosh(\frac{7x}{2}) + C_{2}\sinh(\frac{7x}{2}))"),
    ("var201", r"y = \frac{C_{1}x^{4} + C_{2}}{x^{2}}"),
    ("val209", r"y = \frac{\sinh x}{\sinh 1}"),
    # systems
    (
        "lins01",
        rf"x = C_{{1}}e^{{2t}} + C_{{2}}e^{{3t}}{AND}y = 2C_{{1}}e^{{2t}} + C_{{2}}e^{{3t}}",
    ),
    # an open integral, and the same function with another lower end
    ("othp05", r"y = \int_{0}^{x} \sqrt{1 + t^{3}}\,dt + C"),
    ("othp05", r"y = \int_{1}^{x} \sqrt{1 + t^{3}}\,dt + C"),
    # first terms, more or fewer of them
    ("othp02", r"y = 1 + x + x^{2} + \frac{4x^{3}}{3} + \frac{7x^{4}}{6} + O(x^{5})"),
    ("othp02", r"y = 1 + x + x^{2} + O(x^{3})"),
    ("eult01", r"y(0.5) \approx 2.6104"),
    # a solution that has come so close to T_s that its rounded value is T_s
    ("app118", COOLED),
]


@pytest.mark.parametrize(("pid", "latex"), RIGHT)
def test_other_right_forms_pass(pid: str, latex: str) -> None:
    assert said(pid, latex) is None


WRONG = [
    # a wrong number, sign or exponent
    ("sep101", r"y = \pm \sqrt{\frac{x^{4}}{3} + C}"),
    ("sep101", r"y^{2} = C - \frac{x^{4}}{4}"),
    ("lin101", r"y = 2 + Ce^{5x}"),
    ("lin103", r"y = e^{3x}(5x + C)"),
    ("app101", r"T = T_{a} + e^{kt}(T_{0} - T_{a})"),
    ("hom201", r"y = C_{1}e^{3x} + C_{2}e^{-4x}"),
    ("app201", r"x = x_{0}\cos(t\sqrt{\frac{k}{m}}) + v_{0}\sin(t\sqrt{\frac{k}{m}})"),
    ("lins03", rf"x = \cos(2t) + 3\sin(2t){AND}y = 3\cos(2t) + \sin(2t)"),
    # a lost solution
    ("sep101", r"y = \sqrt{\frac{x^{4}}{4} + C}"),
    ("sep103", r"P = \frac{1}{1 + Ce^{-t}}"),
    ("imp103", r"y = 2x^{2} + C"),
    ("var201", r"y = C_{1}x^{2}"),
    ("lins01", rf"x = C_{{1}}e^{{2t}}{AND}y = 2C_{{1}}e^{{2t}}"),
    ("non201", r"y = C_{1}\tan(C_{1}x + C_{2})"),
    # a part that is no solution, next to right ones
    ("sep103", rf"P = \frac{{1}}{{1 + Ce^{{-t}}}}{OR}P = 0{OR}P = 2"),
    ("imp101", rf"y = Cx - 2C^{{2}}{OR}y = \frac{{x^{{2}}}}{{4}}"),
    # another starting value
    ("val101", r"y = \sqrt{x^{2} + 9}"),
    ("val201", r"y = 2e^{x} - e^{4x} + 1"),
    ("val209", r"y = \frac{e^{x + 1} - e^{1 - x}}{e^{2} + 1}"),
    # constants where the values fix them, and none where they do not
    ("val101", r"y = -\sqrt{x^{2} + C}"),
    ("lin101", r"y = 2 + 3e^{-5x}"),
    # one coefficient of first terms, however late
    ("othp02", r"y = 1 + x + x^{2} + \frac{4x^{3}}{3} + \frac{7x^{4}}{6} + x^{5} + O(x^{6})"),
    ("othp02", r"y = 1 + x + x^{2} + \frac{4x^{3}}{3} + O(x^{5})"),
    ("ordp10", r"y = 1 - \frac{x^{2}}{6} + \frac{x^{3}}{18} - \frac{x^{4}}{71} + O(x^{5})"),
    ("ordp01", r"y = C_{1}\sum_{k=0}^{\infty} \frac{x^{3k}}{3^{k} \cdot k!}"),
    ("othp05", r"y = \int_{0}^{x} \sqrt{1 - t^{3}}\,dt + C"),
    # the last digit of a table
    ("eult01", r"y(0.5) \approx 2.6105"),
    ("heut01", r"y(0.3) \approx 2.30608813, y(0.2) \approx 2.5"),
    # something else than an answer
    ("sep101", r"y = \pm \sqrt{\frac{x^{4}}{4} + C + z}"),
    ("sep101", r"\text{no solution: } y \in \varnothing"),
    ("app118", COOLED.replace("4T", "5T")),
    ("app118", COOLED.replace(" - 2", " + 2")),
    ("app118", COOLED.replace("- kt", "+ kt")),
]


@pytest.mark.parametrize(("pid", "latex"), WRONG)
def test_wrong_answers_are_rejected(pid: str, latex: str) -> None:
    assert said(pid, latex) is not None


def test_where_the_answer_holds() -> None:
    r"""`e^yy' = \cos x` with `y(0) = 0` has its solution between -π/2 and 3π/2, where the
    sine is not -1."""
    right = r"y = \ln(\sin x + 1)"
    assert said("val104", right, r"-\frac{\pi}{2} < x < \frac{3\pi}{2}") is None
    # `oracle_ends` of a problem whose answer has values behind the end
    ends = [r for r in rows("ode_first_v1").values() if "oracle_ends" in r]
    assert len(ends) > 10


def test_no_answer() -> None:
    doc = cast(SolutionDoc, {"answer": None, "conditions": []})
    assert answer_issue(row_of("sep101"), doc) == "no answer"


@pytest.mark.parametrize(
    ("latex", "form"),
    [
        (r"y = Ce^{x}", "formula"),
        (r"y = e^{x}\left(\int_{0}^{x} \frac{1}{t^{3} + 2}\,dt + C\right)", "integral"),
        (r"y \approx 1.32e^{-0.5x}", "decimals"),
        (r"y = \sum_{k=0}^{\infty} \frac{x^{2k}}{k!}", "series"),
        (r"y = 1 + x + O(x^{2})", "terms"),
        (r"y = 1 + x + O\left((x - 1)^{2}\right)", "terms"),
    ],
)
def test_the_form_of_an_answer(latex: str, form: str) -> None:
    assert form_of(latex) == form


def test_a_weaker_form_than_before_is_refused() -> None:
    row = {**row_of("othp05"), "expect_form": "integral"}
    terms = r"y = C + x + \frac{x^{4}}{8} + O(x^{7})"
    doc = {"answer": {"latex": terms, "alt_forms": []}, "conditions": []}
    issue = answer_issue(row, cast(SolutionDoc, doc))
    assert issue == f"{terms}, where the form 'integral' was found before"
    assert answer_issue({**row, "expect_form": "terms"}, cast(SolutionDoc, doc)) is None
