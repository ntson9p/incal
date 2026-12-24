r"""Solution documents for the task ``series`` (ADR-0019 §5, P5.6): on which
side the answer holds, the notes, and the reasons without an answer. The
expansions themselves are compared with references in
``test_expansion_list.py``."""

from __future__ import annotations

import json

import pytest

from incal.pipeline import solve
from incal.present.messages import load_bundle

FIRST = "expansion-first-terms"


def _solve(source: str) -> dict[str, object]:
    return dict(solve(source, task="series"))


def _answer(source: str) -> tuple[str, str]:
    """The answer and its note."""
    doc = solve(source, task="series")
    assert doc["answer"] is not None, doc["error"]
    assert doc["verification"]["status"] in ("passed", "numeric")
    return doc["answer"]["latex"], str(doc["answer"].get("note") or "")


# -- no answer -------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "key", "part"),
    [
        (r"\cos x,\ x=\infty", "expansion-oscillates", r"\cos x"),
        (r"x+\sin x,\ x=-\infty", "expansion-oscillates", r"\sin x"),
        (r"\sin(\ln x)", "expansion-oscillates", r"\sin(\ln x)"),
        (r"\sin\frac{1}{x},\ x=0,\ n=3", "expansion-oscillates", r"\frac{1}{x}"),
        (r"\ln(-x^2)", "expansion-undefined", r"\ln(-x^{2})"),
        (r"\sqrt{x},\ x=0^-", "expansion-undefined", r"\sqrt{x}"),
        (r"x+\arcsin x,\ x=1^+", "expansion-undefined", r"\arcsin x"),
        (r"\ln x,\ x=-1", "expansion-undefined", r"\ln x"),
        (r"\Gamma(x)", "expansion-unknown", ""),
    ],
)
def test_the_reason_without_an_expansion(source: str, key: str, part: str) -> None:
    doc = solve(source, task="series")
    assert (doc["status"], doc["error_key"], doc["answer"]) == ("unsolved", key, None)
    assert part in str(doc["error"])


def test_every_reason_and_note_has_a_text() -> None:
    names = load_bundle("en").messages
    keys = ("degree", "undefined", "zero", "oscillates", "unknown", "one-side", "other-side")
    assert {f"expansion-{k}" for k in (*keys, "first-terms", "other-side-unknown")} <= set(names)


# -- the two sides ---------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "where"),
    [
        (r"\sqrt{x^2+x^3}", "x > 0"),
        (r"\sqrt{x^2+x^3},\ x=0^+", "x > 0"),
        (r"\sqrt{x^2+x^3},\ x=0^-", "x < 0"),
        (r"\sqrt{\sin x}", "x > 0"),
        (r"\frac{|x|}{x}", "x > 0"),
        (r"\ln(\sin x),\ x=\pi^-", r"x < \pi"),
        (r"\arccos x,\ x=1", "x < 1"),
    ],
)
def test_an_answer_for_one_side_says_so(source: str, where: str) -> None:
    assert _answer(source)[0].endswith(rf";\ \text{{for }} {where}")


@pytest.mark.parametrize(
    "source", [r"\frac{1}{\sin x}", r"\tan x,\ x=\frac{\pi}{2}", r"\sqrt{x^2+1},\ x=-\infty"]
)
def test_first_terms_for_both_sides_do_not_name_one(source: str) -> None:
    latex, note = _answer(source)
    assert r"\text{for }" not in latex and r"O" in latex
    assert "For" not in note


@pytest.mark.parametrize(
    ("f", "a"),
    [
        (r"\sqrt{x^2+x^3}", "0"),
        (r"\frac{|x|}{x}", "0"),
        (r"\frac{|x|}{x(x+\frac12)}", "0"),
        (r"\sqrt{x^2}\ln(1+x)", "0"),
        (r"\frac{|x|}{x(x+1)(x+2)}", "0"),
        (r"\frac{|\sin x|}{x}", "0"),
        (r"\operatorname{arccot} x", "0"),
        (r"\arctan\frac{1}{x}", "0"),
        (r"\sqrt{(x-1)^2e^x}", "1"),
        (r"\ln|x|", "0"),
    ],
)
def test_the_note_has_the_answer_for_the_left_side(f: str, a: str) -> None:
    """The note is the answer that ``x = a^-`` gets, with its set. When one
    answer holds on both sides there is no note about a side."""
    latex, note = _answer(rf"{f},\ x={a}")
    left, _, valid = _answer(rf"{f},\ x={a}^-")[0].partition(r";\ \text{for } ")
    right = _answer(rf"{f},\ x={a}^+")[0]
    if "For " in note:
        assert latex == right
        assert rf"For \({valid}\): \({left}\)." in note
    else:
        assert latex == right and latex.startswith(left)


@pytest.mark.parametrize(
    ("source", "condition"),
    [
        (r"\sqrt{x}", "x < 0"),
        (r"\ln(x-1),\ x=1", "x < 1"),
        (r"x^x", "x < 0"),
        (r"\arcsin x,\ x=1", "x > 1"),
        (r"\operatorname{arcosh} x,\ x=1", "x < 1"),
    ],
)
def test_a_side_without_real_values_is_named(source: str, condition: str) -> None:
    text = rf"The function has no real values for \({condition}\) close to this point."
    assert _answer(source)[1].endswith(text)


@pytest.mark.parametrize(
    ("source", "where"),
    [
        (r"|x|+x,\ x=0^-", r"\text{for } x \le 0"),
        (r"|x|+x,\ x=-\infty", r"\text{for } x \le 0"),
        (r"x-x", r"\text{for all } x"),
        (r"\sqrt{x^2}-|x|", r"\text{for all } x"),
        (r"\sin^2 x+\cos^2 x-1", r"\text{for all } x"),
        (r"\frac{x-x}{x}", r"\text{for } x \neq 0"),
    ],
)
def test_a_function_that_is_0(source: str, where: str) -> None:
    assert _answer(source)[0].endswith(rf" = 0;\ {where}")


@pytest.mark.parametrize(
    ("source", "where"),
    [
        # further than the next number at which a part of the function turns
        (r"|x^2+x||x|,\ x=-1", r"\text{for } x \ge -1"),
        (r"|x-1|+|x+1|,\ x=3", r"\text{for } x \ge 1"),
        (r"|x|+|x-1|+|x-2|,\ x=1", r"\text{for } 1 \le x \le 2"),
        (r"|x^2-3x+2|", r"\text{for } x \le 1 \text{ or } x \ge 2"),
        (r"|x|e^x,\ x=2", r"\text{for } x \ge 0"),
        (r"\frac{|x|}{x},\ x=2", r"\text{for } x > 0"),
        (r"\sqrt{x^4+2x^2+1}", r"\text{for all } x"),
        # not all numbers for which the series converges
        (r"\left|\frac{x-1}{x+1}\right|", r"\text{for } -1 < x < 1"),
        (r"\frac{1}{1+|x-1|}", r"\text{for } -2 < x \le 1"),
    ],
)
def test_the_largest_set(source: str, where: str) -> None:
    assert _answer(source)[0].endswith(rf";\ {where}")


# -- degrees ---------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "order"),
    [
        (r"\frac{1}{\sin x},\ n=-1", None),
        (r"\frac{1}{\sin x},\ n=0", "O(x)"),
        (r"\frac{1}{\sin x},\ n=1", "O(x^{3})"),
        (r"\frac{1}{\sin x},\ n=2", "O(x^{3})"),
        (r"\frac{1}{\sin x},\ n=3", "O(x^{5})"),
        (r"\sqrt{x^2+x},\ x=\infty,\ n=1", r"O\left(\frac{1}{x^{2}}\right)"),
        (r"\sqrt{x^2+x},\ x=\infty,\ n=2", r"O\left(\frac{1}{x^{3}}\right)"),
        (r"\frac{\cos x}{x},\ x=0,\ n=4", "O(x^{5})"),
    ],
)
def test_all_terms_up_to_the_degree(source: str, order: str | None) -> None:
    if order is None:
        assert _solve(source)["error_key"] == "route-taylor-degree"
        return
    latex, note = _answer(source)
    assert latex.endswith(rf" + {order}")
    assert FIRST not in note and "first terms" not in note


def test_a_degree_that_is_never_reached() -> None:
    r"""``\sqrt[3]{e^{-x}...}``: every term is larger than each power of
    ``\frac{1}{x}``."""
    latex, note = _answer(r"\frac{\ln x}{\ln(x)+1},\ x=\infty,\ n=2")
    assert "O" in latex
    assert "cannot be written up to that power" in note


def test_a_sum_that_ends_needs_no_order() -> None:
    assert _answer(r"\frac{x^2+1}{x},\ n=5") == (
        r"\frac{x^{2} + 1}{x} = \frac{1}{x} + x;\ \text{for } x \neq 0",
        "",
    )


# -- the same document each time -------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\frac{e^x}{x^3}",
        r"\sqrt{x^2+x},\ x=\infty",
        r"\frac{|x|}{x(x+\frac12)}",
        r"n!",
        r"\cos x,\ x=\infty",
    ],
)
def test_the_document_is_always_the_same(source: str) -> None:
    one, two = (json.dumps(solve(source, task="series"), sort_keys=True) for _ in range(2))
    assert one == two
