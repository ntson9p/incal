r"""Recurrences from the LaTeX to the document (work package P5.7): the form of
the answers, notes and conditions, the reasons when there is no formula, and
the steps. The formulas themselves are checked against the elements in
``test_recurrence_list.py``."""

from __future__ import annotations

import re
from collections.abc import Iterator
from typing import Any

import pytest

from incal.pipeline import solve


def every_step(steps: list[Any]) -> Iterator[Any]:
    for s in steps:
        yield s
        yield from every_step(s["children"])


def answer(latex: str) -> Any:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc.get("error")
    return doc


# -- answers ---------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "said"),
    [
        ("a_{n+1}=2a_n+1,a_0=0", "a_{n} = 2^{n} - 1"),
        ("a_{n+1}=2a_n+1", r"a_{n} = C \cdot 2^{n} - 1"),
        ("a_{n+2}=5a_{n+1}-6a_n", r"a_{n} = C_{1} \cdot 2^{n} + C_{2} \cdot 3^{n}"),
        ("T(n)=2T(n-1)+1,T(1)=1", "T(n) = 2^{n} - 1"),
        ("a_{n+1}=a_n+n,a_0=1", r"a_{n} = \frac{n^{2} - n + 2}{2}"),
        (
            "F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1",
            r"F_{n} = \frac{1}{\sqrt{5}}\left(\frac{1 + \sqrt{5}}{2}\right)^{n}"
            r" - \frac{1}{\sqrt{5}}\left(\frac{1 - \sqrt{5}}{2}\right)^{n}",
        ),
        (
            "a_{n+1}=2a_n,b_{n+1}=a_n+b_n,a_0=1,b_0=0",
            r"a_{n} = 2^{n},\ b_{n} = 2^{n} - 1",
        ),
        ("T(n)=2T(n/2)+n,T(1)=1", r"T(n) = n\log_{2}(n) + n"),
        (
            r"a_{n+1}=\frac{1}{1-a_n},a_0=2",
            r"a_{n + 3} = a_{n},\ a_{0} = 2,\ a_{1} = -1,\ a_{2} = \frac{1}{2}",
        ),
        ("a_{n+1}=a_n^2-2,a_0=2", "a_{n} = 2"),
    ],
)
def test_the_form_of_the_answer(latex: str, said: str) -> None:
    doc = answer(latex)
    assert doc["answer"]["latex"] == said
    assert doc["verification"]["status"] == "passed"


@pytest.mark.parametrize(
    ("latex", "stated"),
    [
        ("a_{n+1}=2a_n,a_0=1", []),
        ("a_{n+1}=2a_n,a_1=1", [r"n \ge 1"]),
        ("a_{n+1}=ra_n+d", [r"r \neq 1"]),
        ("a_{n+1}=ra_n", []),
        (r"a_{n+1}=\frac{a_n}{1+a_n}", [r"Cn + 1 \neq 0"]),
        (r"\frac{a_{n+1}}{a_n}=2", [r"C \neq 0"]),
        (r"\frac{a_{n+1}-1}{a_n}=2", [r"a_{n} \neq 0"]),
        (r"a_{n+1}=\sqrt{a_n^2+1}", [r"C \ge 0"]),
        # what is given comes first, and what follows from it is not said again
        (r"a_{n+1}=ra_n+b,a_0=c,r\ne 1", [r"r \neq 1"]),
        ("a_{n+1}=ra_n+b,a_0=c,r>1", ["r > 1"]),
        (r"a_{n+1}=pa_n+q^n,a_0=1,p\ne q", [r"p \neq q", r"p \neq 0"]),
        (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=c,c>0", ["c > 0"]),
        # a power of 2, which the note says
        ("T(n)=2T(n/2)+n,T(1)=1", []),
    ],
)
def test_conditions(latex: str, stated: list[str]) -> None:
    assert [c["latex"] for c in answer(latex)["conditions"]] == stated


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        ("a_{n+1}=2a_n+1", "recurrence-one-constant"),
        ("a_{n+2}=5a_{n+1}-6a_n", "recurrence-constants"),
        ("a_{n+2}=5a_{n+1}-6a_n,a_0=1", "recurrence-one-constant"),
        ("T(n)=2T(n/2)+n,T(1)=1", "recurrence-powers-only"),
        ("a_{n+1}=2a_n+1,a_0=0", None),
    ],
)
def test_notes(latex: str, key: str | None) -> None:
    assert answer(latex)["answer"].get("note_key") == key


def test_reading_brackets_as_an_index_is_an_assumption() -> None:
    doc = answer("T(n)=2T(n-1)+1,T(1)=1")
    (said,) = doc["assumptions"]
    assert "sequence" in said["message"]


def test_a_letter_that_is_taken_is_not_used_for_the_constant() -> None:
    said = answer("a_{n+1}=2a_n+C")["answer"]["latex"]
    assert "C_{" in said or "K" in said or "A" in said


def test_first_values_with_a_gap_and_values_that_say_nothing_new() -> None:
    plain = answer("F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1")["answer"]["latex"]
    for more in ("F_0=0,F_5=5", "F_0=0,F_1=1,F_2=1", "F_1=1,F_0=0,F_6=8"):
        assert answer(f"F_n=F_{{n-1}}+F_{{n-2}},{more}")["answer"]["latex"] == plain


# -- no formula ------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "key", "said"),
    [
        ("a_{n+1}=a_n^2+1,a_0=1", "recurrence-no-formula-elements", "a_{4} = 677"),
        (r"a_{n+1}=\sin a_n,a_0=1", "recurrence-no-formula-elements", "0.841471"),
        ("a_{n+1}=a_n^2+1", "recurrence-no-formula", ""),
        ("F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1,F_2=5", "recurrence-contradiction", "F_{2}"),
        ("F_n=F_{n-1}+F_{n-2},F_0=a,F_1=b,F_2=a", "recurrence-does-not-fit", "F_{2}"),
        (r"a_{n+1}=\frac{1}{a_n-1},a_0=2", "recurrence-stops", "a_{2}"),
        (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=-\frac{1}{20}", "recurrence-stops", "a_{20}"),
        # found by the formula, not by the first elements
        (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=-\frac{1}{100}", "recurrence-stops", "a_{100}"),
        (r"a_{n+1}=\ln a_n,a_0=2", "recurrence-stops", "a_{3}"),
        (r"\frac{a_{n+1}}{a_n}=2,a_0=0", "recurrence-stops", "a_{1}"),
        ("a_{n+1}^2=a_n^2+1,a_0=1", "recurrence-sign", "a_n > 0"),
        ("T(n)=2T(n/2)+n,T(3)=2", "recurrence-power-start", "2"),
        ("a_{n+1}=2a_n,a_{n+1}=3a_n", "route-recurrence-count", ""),
        ("a_{n+1}=ra_n+1,r>1,r<0", "route-conditions-never", ""),
    ],
)
def test_reasons(latex: str, key: str, said: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "unsolved" and doc["answer"] is None
    assert doc["error_key"] == key
    assert said in doc["error"]


# -- steps -----------------------------------------------------------------------------------------
MANY = [
    "a_{n+1}=2a_n+1,a_0=0",
    "a_{n+1}=2a_n+3^n",
    r"a_n=a_{n-1}+\frac1n,a_0=0",
    "a_{n+1}=(n+1)a_n+n!,a_0=1",
    "F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1",
    "a_{n+2}+2a_{n+1}+5a_n=0",
    "a_{n+2}-4a_{n+1}+4a_n=2^n",
    r"a_{n+2}+a_n=\sin\frac{n\pi}{2}",
    r"a_{n+1}=\frac{3a_n+1}{a_n+3}",
    r"a_{n+1}=1+\frac{1}{a_n},a_0=1",
    "a_{n+1}=2a_n^2,a_0=3",
    "a_{n+2}=a_{n+1}a_n,a_0=1,a_1=2",
    "a_{n+1}=4a_n(1-a_n),a_0=\\frac14",
    r"a_{n+1}=\sqrt{2a_n^2+1},a_0=0",
    r"a_{n+1}=\frac{1}{1-a_n},a_0=2",
    "a_{n+1}=3a_n+b_n+1,b_{n+1}=a_n+3b_n,a_0=0,b_0=0",
    "a_{n+1}=a_n+b_n,b_{n+1}=b_n+c_n,c_{n+1}=c_n,a_0=0,b_0=0,c_0=1",
    "T(n)=3T(n/2)+n,T(1)=1",
    r"T(n)=2T(n/2)+\frac{n}{\log_2 n},T(2)=1",
]


@pytest.mark.parametrize("latex", MANY)
def test_every_step_is_verified_and_explained(latex: str) -> None:
    doc = answer(latex)
    steps = list(every_step(doc["steps"]))
    assert steps
    for s in steps:
        assert s["verification"]["status"] in ("passed", "numeric"), s["rule_id"]
        for said in (s["title"], s["explanation"]):
            assert said and not re.search(r"\{ ?\$|\brec-[a-z]", said), said
    assert steps[-1] is not None and doc["steps"][-1]["after"]


@pytest.mark.parametrize(
    ("latex", "rules"),
    [
        (
            "a_{n+2}-5a_{n+1}+6a_n=0,a_0=1,a_1=4",
            ["rec.characteristic", "rec.roots", "rec.general", "rec.constants", "rec.result"],
        ),
        ("a_{n+1}=3a_n,a_0=5", ["rec.geometric", "rec.result"]),
        ("a_{n+1}=a_n+3,a_0=2", ["rec.arithmetic", "rec.result"]),
        (r"a_{n+1}=\frac{1}{1-a_n},a_0=2", ["rec.period"]),
        ("T(n)=2T(n/2)+1,T(1)=1", ["rec.powers", "rec.inner", "rec.back-powers"]),
    ],
)
def test_the_method(latex: str, rules: list[str]) -> None:
    assert [s["rule_id"] for s in answer(latex)["steps"]] == rules


def test_the_same_input_gives_the_same_document() -> None:
    for latex in MANY[:12]:
        first, again = solve(latex), solve(latex)
        for doc in (first, again):
            doc.pop("timings", None)
        assert first == again
