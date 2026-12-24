r"""Sums by a recurrence (P5.7, Zeilberger's algorithm): closed forms, simpler
sums, formulas for even and odd ``n``, and the recurrence itself where there is
no closed form. Every answer is compared with SymPy, which adds the terms of
the problem one by one (:mod:`sums_by_adding`)."""

from __future__ import annotations

import re
from collections.abc import Iterator
from typing import Any

import pytest
from sums_by_adding import check, check_relations

from incal.pipeline import solve


def answer(latex: str) -> Any:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc.get("error")
    return doc


def every_step(steps: list[Any]) -> Iterator[Any]:
    for s in steps:
        yield s
        yield from every_step(s["children"])


# -- closed forms ----------------------------------------------------------------------------------
FORMS = [
    # products of central binomial coefficients
    (r"\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}", 0, "4^{n}"),
    (r"\sum_{k=1}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}", 1, r"4^{n} - \binom{2n}{n}"),
    # parts of rows, where the recurrence has a rest
    (r"\sum_{k=0}^{n-1} \binom{n}{k}\binom{2n}{k}", 1, r"\binom{3n}{n} - \binom{2n}{n}"),
    (r"\sum_{k=n}^{2n} \binom{2n}{k}^2", 0, r"\frac{\binom{2n}{n}^{2} + \binom{4n}{2n}}{2}"),
    (
        r"\sum_{k=0}^{n} \frac{1}{k+1}\binom{2k}{k}\binom{2n-2k}{n-k}",
        0,
        r"\binom{2n + 1}{n}",
    ),
    (
        r"\sum_{k=0}^{n} \frac{1}{(k+1)(n-k+1)}\binom{2k}{k}\binom{2n-2k}{n-k}",
        0,
        r"\frac{1}{n + 1}\binom{2n + 2}{n}",
    ),
    (r"\sum_{k=0}^{n} \binom{2n}{2k}\binom{2k}{k}4^{n-k}", 0, r"\binom{4n}{2n}"),
    # alternating sums
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{2n-k}{n}", 0, "1"),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{2n-2k}{n}", 0, "2^{n}"),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{2k}{n}", 0, "(-2)^{n}"),
    (r"\sum_{j=0}^{m} \binom{m}{j}\binom{m+j}{j}(-1)^j", 0, "(-1)^{m}"),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{n+k}{k}\frac{1}{k+1}", 1, "0"),
    (r"\sum_{k=0}^{2n} (-1)^k\binom{2n}{k}^2", 0, r"(-1)^{n}\binom{2n}{n}"),
    (r"\sum_{k=0}^{2n+1} (-1)^k\binom{2n+1}{k}^2", 0, "0"),
    (
        r"\sum_{k=0}^{2n} (-1)^k\binom{2n}{k}\binom{2k}{k}\binom{4n-2k}{2n-k}",
        0,
        r"\binom{2n}{n}^{2}",
    ),
    # Dixon
    (r"\sum_{k=-n}^{n} (-1)^k\binom{2n}{n+k}^3", 0, r"\frac{(3n)!}{(n!)^{3}}"),
    # fractions
    (r"\sum_{k=0}^{n} \binom{n}{k}\frac{(-1)^k}{(k+1)(k+2)}", 0, r"\frac{1}{n + 2}"),
    (r"\sum_{k=0}^{n} \binom{n}{k}\frac{(-1)^k}{2k-1}", 0, r"-\frac{4^{n}(n!)^{2}}{(2n)!}"),
    (
        r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\frac{1}{x+k}",
        0,
        r"\frac{n!}{\prod_{k=0}^{n} (x + k)}",
    ),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\frac{x}{x+k}", 0, r"\prod_{k=1}^{n} \frac{k}{k + x}"),
    (r"\sum_{k=1}^{n} \frac{(-1)^k}{k+1}\binom{n}{k}", 1, r"-\frac{n}{n + 1}"),
    # one over binomial coefficients
    (r"\sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{2n}{k}}", 0, r"\frac{2n + 1}{n + 1}"),
    (r"\sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{2n-1}{k}}", 1, "2"),
    (
        r"\sum_{k=0}^{n} \frac{(-1)^k}{\binom{n}{k}}",
        0,
        r"\frac{(n + 1)((-1)^{n} + 1)}{n + 2}",
    ),
    (r"\sum_{k=0}^{n} (-1)^k k!(n-k)!", 0, r"\frac{(n + 1)!((-1)^{n} + 1)}{n + 2}"),
    # parts of rows, diagonals of Pascal's triangle
    (r"\sum_{k=0}^{n} \binom{2n-1}{k}", 1, r"4^{n - 1} + \frac{1}{2}\binom{2n}{n}"),
    (r"\sum_{k=0}^{n} \binom{2n}{n+k}", 0, r"\frac{4^{n} + \binom{2n}{n}}{2}"),
    (r"\sum_{k=0}^{n} k\binom{2n}{n+k}", 0, r"\frac{n}{2}\binom{2n}{n}"),
    (r"\sum_{k=0}^{n} \binom{2n-k}{n}2^k", 0, "4^{n}"),
    (r"\sum_{k=n}^{2n} \binom{k}{n}2^{-k}", 0, "1"),
    (r"\sum_{k=0}^{n} \binom{3n}{3k}", 0, r"\frac{8^{n} + 2(-1)^{n}}{3}"),
    (r"\sum_{k=0}^{n} 2^k\binom{n-k}{k}", 0, r"\frac{2^{n + 1} + (-1)^{n}}{3}"),
    (r"\sum_{k=0}^{n} \binom{n+k}{2k}2^{n-k}", 0, r"\frac{2 \cdot 4^{n} + 1}{3}"),
    # a first index that is not the natural one
    (
        r"\sum_{k=2}^{n} (-1)^k\binom{n}{k}\binom{2k}{k}4^{-k}",
        2,
        r"\binom{2n}{n} \cdot 4^{-n} - 1 + \frac{n}{2}",
    ),
    (r"\sum_{k=3}^{n} \binom{n}{k}^2", 3, r"\binom{2n}{n} - \frac{n^{4} - 2n^{3} + 5n^{2} + 4}{4}"),
    (r"\sum_{k=1}^{2n} (-1)^k\binom{2n}{k}^2", 1, r"(-1)^{n}\binom{2n}{n} - 1"),
    (r"\sum_{k=-n}^{n} (-1)^k\binom{2n}{n+k}^2", 0, r"\binom{2n}{n}"),
    # inside a larger expression
    (r"\frac{1}{4^n}\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}", 0, "1"),
    # one step shorter by comparing the terms
    (r"\sum_{k=0}^{n} \frac{1}{k!(n-k)!}", 0, r"\frac{2^{n}}{n!}"),
    (r"\sum_{k=0}^{n} \binom{n}{k}^2 k", 1, r"n\binom{2n - 1}{n - 1}"),
    (r"\sum_{k=0}^{n} \binom{a}{k}\binom{b}{n-k}", 0, r"\binom{a + b}{n}"),
    (r"\sum_{k=0}^{n} \binom{k}{m}", 0, r"\binom{n + 1}{m + 1}"),
    # the coefficients of a sum that is a simpler one
    (r"\sum_{k=1}^{n} \frac{(-1)^{k+1}}{k}\binom{n}{k}", 1, r"\sum_{k=1}^{n} \frac{1}{k}"),
    (r"\sum_{k=1}^{n} \frac{(-1)^k}{k}\binom{n}{k}", 1, r"-\sum_{k=1}^{n} \frac{1}{k}"),
    (r"\sum_{k=1}^{n} \frac{3(-1)^k}{k}\binom{n}{k}", 1, r"-3\sum_{k=1}^{n} \frac{1}{k}"),
    (
        r"\sum_{k=0}^{n} \binom{n}{k}k!(-1)^{n-k}",
        0,
        r"n!\sum_{k=0}^{n} \frac{(-1)^{k}}{k!}",
    ),
]


@pytest.mark.parametrize(("source", "first", "said"), FORMS)
def test_closed_forms(source: str, first: int, said: str) -> None:
    doc = answer(source)
    assert doc["answer"]["latex"] == said
    assert doc["verification"]["status"] == "passed", doc["verification"]
    check(source, doc, first)


ROOTS = [
    (r"\sum_{k=0}^{n} \binom{n-k}{k}", 0),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n-k}{k}", 0),
    (r"\sum_{k=0}^{n} \binom{n}{2k}2^k", 0),
    (r"\sum_{k=0}^{n} \binom{n}{3k}", 1),
    (r"\sum_{k=0}^{n} \binom{n+k}{2k}", 0),
    (r"\sum_{k=0}^{n} \binom{n}{2k+1}5^k", 1),
    (r"\sum_{k=0}^{n} \binom{2n+1}{2k}3^k", 0),
]


@pytest.mark.parametrize(("source", "first"), ROOTS)
def test_closed_forms_with_roots(source: str, first: int) -> None:
    """Fibonacci numbers and others with roots or angles in their formula."""
    doc = answer(source)
    assert doc["steps"][0]["rule_id"] == "sum.recurrence"
    check(source, doc, first)


# -- the recurrence is the answer ------------------------------------------------------------------
RECURRENCES = [
    # Franel, with (n+1)^2 a_{n+1} = (7n^2+7n+2) a_n + 8n^2 a_{n-1} in the literature
    (
        r"\sum_{k=0}^{n} \binom{n}{k}^3",
        0,
        r"(n + 2)^{2}S_{n + 2} = (7n^{2} + 21n + 16)S_{n + 1} + 8(n + 1)^{2}S_{n},"
        r"\ S_{0} = 1,\ S_{1} = 2",
    ),
    (r"\sum_{k=0}^{n} \binom{n}{k}^4", 0, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}^5", 0, None),
    (
        r"\sum_{k=0}^{n} \binom{n}{k}\binom{n+k}{k}",
        0,
        r"(n + 2)S_{n + 2} = 3(2n + 3)S_{n + 1} - (n + 1)S_{n},\ S_{0} = 1,\ S_{1} = 3",
    ),
    (r"\sum_{k=0}^{n} \binom{n}{k}^2\binom{n+k}{k}", 0, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}^2\binom{n+k}{k}^2", 0, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}\binom{2k}{k}", 0, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}^2\binom{2k}{k}", 0, None),
    (r"\sum_{k=0}^{n} \binom{3k}{k}\binom{3n-3k}{n-k}", 0, None),
    # Legendre
    (
        r"\sum_{k=0}^{n} \binom{n}{k}\binom{n+k}{k}\left(\frac{x-1}{2}\right)^k",
        0,
        r"(n + 2)S_{n + 2} = x(2n + 3)S_{n + 1} - (n + 1)S_{n},\ S_{0} = 1,\ S_{1} = x",
    ),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\frac{x^k}{k!}", 0, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}^2 x^{2k}", 0, None),
    # first order, with a rest
    (r"\sum_{k=0}^{n} \frac{n!}{k!}", 0, r"S_{n + 1} = (n + 1)S_{n} + 1,\ S_{0} = 1"),
    (
        r"\sum_{k=1}^{n} \frac{1}{n+k}",
        1,
        r"S_{n + 1} = S_{n} + \frac{1}{2(n + 1)(2n + 1)},\ S_{1} = \frac{1}{2}",
    ),
    (r"\sum_{k=n}^{2n} \frac{1}{k}", 1, None),
    (r"\sum_{k=n}^{2n} \frac{1}{k!}", 0, None),
    (r"\sum_{k=1}^{n} \frac{1}{\binom{n}{k}}", 1, None),
    (r"\sum_{k=0}^{n} \binom{3n}{k}", 0, None),
    (r"\sum_{k=n}^{3n} \binom{3n}{k}", 0, None),
    # second order, with a rest
    (r"\sum_{k=1}^{n} \frac{(-1)^{k-1}}{k^2}\binom{n}{k}", 1, None),
    (r"\sum_{k=0}^{n} \binom{n}{k}\frac{1}{(k+1)^2}", 0, None),
    (r"\sum_{k=1}^{n} \binom{n}{k}^3", 1, None),
    (r"\sum_{k=1}^{n} \frac{1}{k}\binom{2n}{k}", 1, None),
    # another letter
    (r"\sum_{k=0}^{n} (-1)^k\binom{m}{k}\binom{m}{n-k}", 0, None),
    (r"\sum_{k=m}^{m+n} \binom{k}{m}\binom{n}{k-m}", 0, None),
]


@pytest.mark.parametrize(("source", "first", "said"), RECURRENCES)
def test_the_recurrence_is_the_answer(source: str, first: int, said: str | None) -> None:
    doc = answer(source)
    assert doc["answer"]["note_key"] == "answer-only-a-recurrence"
    assert said is None or doc["answer"]["latex"] == said
    assert doc["verification"]["status"] == "passed", doc["verification"]
    check_relations(source, doc, first)


# the first value of n is before the other letter in all of them
WITH_LETTERS = [
    r"\sum_{k=0}^{n-1} \binom{m}{k}\binom{n}{k}^2\left(-\frac{1}{4}\right)^k",
    r"\sum_{k=0}^{n} \binom{m}{k}\binom{n}{k}\binom{2k}{k}",
    r"\sum_{k=0}^{n} (-2)^k\binom{n}{k}\binom{m}{k}\binom{2n-k}{n}",
]


@pytest.mark.parametrize("source", WITH_LETTERS)
def test_a_recurrence_has_values_for_every_other_letter(source: str) -> None:
    """``\\frac{1}{n-m}\\binom{m}{n+1}`` has none for ``n = m``, which is one of the
    values looked at."""
    doc = answer(source)
    assert doc["answer"]["note_key"] == "answer-only-a-recurrence"
    assert doc["verification"]["status"] == "passed"
    check_relations(source, doc, 1)


@pytest.mark.parametrize(
    ("source", "front"),
    [
        (r"\sum_{k=0}^{n+1} \binom{m}{k}(n-2k)", "n - m"),
        (r"\sum_{k=0}^{n} x^k\binom{m}{k}\frac{1}{\binom{n}{k}}", "(x - 1)(n + 1)"),
    ],
)
def test_where_a_recurrence_does_not_give_the_next_value(source: str, front: str) -> None:
    doc = answer(source)
    assert doc["answer"]["note_key"] == "answer-only-a-recurrence-letters"
    assert rf"\({front}\) is 0" in doc["answer"]["note"]
    assert doc["answer"]["latex"].startswith(rf"{front if front[0] == '(' else f'({front})'}S_")
    check_relations(source, doc)


PARTS = [
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}^2", r"S_{2m} = (-1)^{m}\binom{2m}{m}"),
    (r"\sum_{k=0}^{n} (-1)^k\binom{2k}{k}\binom{2n-2k}{n-k}", r"S_{2m} = 4^{m}\binom{2m}{m}"),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{2k}{k}2^{n-k}", r"S_{2m} = \binom{2m}{m}"),
    (
        r"\sum_{k=0}^{n} (-2)^{-k}\binom{n}{k}\binom{2k}{k}",
        r"S_{2m} = \frac{1}{4^{m}}\binom{2m}{m}",
    ),
    (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}^3", None),
]


@pytest.mark.parametrize(("source", "said"), PARTS)
def test_one_formula_for_even_and_one_for_odd(source: str, said: str | None) -> None:
    doc = answer(source)
    assert doc["answer"]["note_key"] == "answer-even-and-odd"
    even, odd = doc["answer"]["latex"].split(r",\ ")
    assert said is None or even == said
    assert odd == "S_{2m + 1} = 0"
    assert doc["verification"]["status"] == "passed", doc["verification"]
    check_relations(source, doc)


# -- conditions ------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "stated"),
    [
        (r"\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}", [r"n \ge 0"]),
        # 1 for n = 0
        (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\binom{n+k}{k}\frac{1}{k+1}", [r"n \ge 1"]),
        (r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}(x-k)^2", [r"n \ge 3"]),
        # the terms have no value for n = 0
        (r"\sum_{k=0}^{n} \frac{1}{n+k}", [r"n \ge 1"]),
        (r"\sum_{k=0}^{n} \frac{\binom{n}{k}}{\binom{2n-1}{k}}", [r"n \ge 1"]),
        (r"\sum_{k=4}^{n} \binom{n}{k}^2", [r"n \ge 4"]),
        (r"\sum_{k=0}^{n} \binom{k}{m}", [r"n \ge 0", r"m \ge 0"]),
        # m/(n+m) has no value for n = m = 0
        (
            r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\frac{1}{\binom{m+k}{k}}",
            [r"n \ge 0", r"m \ge 1"],
        ),
    ],
)
def test_conditions(source: str, stated: list[str]) -> None:
    assert [c["latex"] for c in answer(source)["conditions"]] == stated


# -- steps -----------------------------------------------------------------------------------------
MANY = [
    r"\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}",
    r"\sum_{k=0}^{n} \binom{n}{k}^3",
    r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}^2",
    r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}^3",
    r"\sum_{k=-n}^{n} (-1)^k\binom{2n}{n+k}^3",
    r"\sum_{k=1}^{n} \frac{(-1)^k}{k}\binom{n}{k}",
    r"\sum_{k=0}^{n} (-1)^k\binom{n}{k}\frac{1}{x+k}",
    r"\sum_{k=0}^{n} \frac{(-1)^k}{\binom{n}{k}}",
    r"\sum_{k=2}^{n} (-1)^k\binom{n}{k}\binom{2k}{k}4^{-k}",
    r"\sum_{k=n}^{2n} \binom{2n}{k}^2",
    r"\sum_{k=0}^{n} \binom{n-k}{k}",
    r"\sum_{k=0}^{n} \binom{n}{k}k!(-1)^{n-k}",
    r"\frac{1}{4^n}\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}",
    r"\sum_{k=0}^{n} \frac{1}{n+k}",
]


@pytest.mark.parametrize("source", MANY)
def test_every_step_is_verified_and_explained(source: str) -> None:
    steps = list(every_step(answer(source)["steps"]))
    assert any(s["rule_id"].startswith("zeil.") for s in steps)
    for s in steps:
        assert s["verification"]["status"] in ("passed", "numeric"), s["rule_id"]
        for said in (s["title"], s["explanation"]):
            assert said and not re.search(r"\{ ?\$|\b(zeil|rec|sum)-[a-z]", said), said


@pytest.mark.parametrize(
    ("source", "rules"),
    [
        (
            r"\sum_{k=0}^{n} \binom{n}{k}^3",
            ["zeil.name", "zeil.certificate", "zeil.add-up", "zeil.values"],
        ),
        (r"\sum_{k=0}^{n} \binom{2k}{k}\binom{2n-2k}{n-k}", ["sum.recurrence"]),
        (r"\sum_{k=n}^{2n} \binom{k}{n}2^{-k}", ["sum.shift_index", "sum.recurrence"]),
        # an easier method is preferred
        (r"\sum_{k=0}^{n} \binom{n}{k}", ["sum.binomial_theorem"]),
        (r"\sum_{k=1}^{n} k\cdot k!", ["sum.difference", "sum.telescope"]),
    ],
)
def test_the_method(source: str, rules: list[str]) -> None:
    assert [s["rule_id"] for s in answer(source)["steps"]] == rules


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=0}^{n} \sqrt{k}\binom{n}{k}",
        r"\sum_{k=0}^{n} \binom{n}{k}k^n",
        r"\sum_{k=0}^{n} 2^{k^2}\binom{n}{k}",
        r"\sum_{k=0}^{n} \binom{2k}{k}",
        r"1+\sum_{k=0}^{n} \binom{n}{k}^3",
    ],
)
def test_sums_that_we_do_not_solve(source: str) -> None:
    doc = solve(source)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert doc["error"]


def test_the_same_input_gives_the_same_document() -> None:
    for latex in MANY[:8]:
        first, again = solve(latex), solve(latex)
        for doc in (first, again):
            doc.pop("timings", None)  # type: ignore[typeddict-item]
        assert first == again
