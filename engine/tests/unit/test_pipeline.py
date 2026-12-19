"""End to end: LaTeX → steps → verified → Solution document."""

from __future__ import annotations

import json

import pytest

from incal import engine_version
from incal.pipeline import problem_hash, solve
from incal.present.schema import SCHEMA_ID, StepDoc


def _all_steps(steps: list[StepDoc]) -> list[StepDoc]:
    out: list[StepDoc] = []
    for s in steps:
        out.append(s)
        out.extend(_all_steps(s["children"]))
    return out


def test_full_steps_document() -> None:
    doc = solve(r"\frac{d}{dx}\left(3x^2+5x-7\right)")
    assert doc["schema"] == SCHEMA_ID
    assert doc["engine_version"] == engine_version()
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "6x + 5"
    assert doc["problem"]["task"] == "differentiate"
    assert doc["problem"]["text"] == "d/dx(3*x^2 + 5*x - 7)"
    assert doc["verification"]["status"] in ("passed", "numeric")
    steps = _all_steps(doc["steps"])
    assert steps[0]["rule_id"] == "diff.sum"
    assert steps[0]["title"] == "Apply the sum rule"
    assert all(s["verification"]["status"] != "failed" for s in steps)
    assert [s["id"] for s in doc["steps"][0]["children"]][:2] == ["s1.1", "s1.2"]
    assert "timings_ms" not in doc
    json.dumps(doc)  # serializable


def test_explanations_carry_math() -> None:
    doc = solve(r"\frac{d}{dx}x^5")
    power = next(s for s in _all_steps(doc["steps"]) if s["rule_id"] == "diff.power")
    assert power["explanation_key"] == "diff-power"
    assert r"\(n = 5\)" in power["explanation"]
    assert r"\frac{d}{dx}(x^{n}) = nx^{n - 1}" in power["explanation"]


def test_highlights_mark_the_changed_part() -> None:
    doc = solve(r"\frac{d}{dx}\left(3x^2+5x-7\right)")
    sub = doc["steps"][0]["children"][1]  # d/dx(3x^2) = 6x
    inner = sub["children"][1]  # power rule inside 3·d/dx(x^2)
    assert inner["rule_id"] == "diff.power"
    assert r"\htmlClass{hl-1}" in inner["before"]


def test_alt_form_from_oracle() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^{-3}\right)")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "-3x^{-4}"
    assert [a["latex"] for a in doc["answer"]["alt_forms"]] == [r"-\frac{3}{x^{4}}"]


def test_partial_steps_close_the_gap() -> None:
    doc = solve(r"\frac{d}{dx}\left(3\sin x\right)")
    assert doc["status"] == "partial_steps"
    gap = doc["steps"][-1]
    assert gap["kind"] == "gap" and gap["rule_id"] == "core.gap"
    assert gap["verification"]["status"] != "failed"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"3\cos x"


def test_answer_only_when_no_rule_applies() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^2\sin x\right)")
    assert doc["status"] == "answer_only"
    assert doc["steps"] == []
    assert doc["answer"] is not None
    assert doc["verification"]["status"] in ("passed", "numeric")


def test_without_oracle_steps_still_verify() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^3-4x^2\right)", use_oracle=False)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "3x^{2} - 8x"
    doc2 = solve(r"\frac{d}{dx}\left(3\sin x\right)", use_oracle=False)
    assert doc2["status"] == "unsolved"


def test_task_differentiate_wraps_the_expression() -> None:
    doc = solve("x^3+2x", task="differentiate")
    assert doc["status"] == "full_steps"
    assert doc["problem"]["latex"] == r"\frac{d}{dx}(x^{3} + 2x)"


def test_invalid_input() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^2+")
    assert doc["status"] == "invalid_input"
    assert doc["answer"] is None
    assert doc["error"]
    assert doc["problem"]["hash"] == problem_hash("auto", None, r"\frac{d}{dx}\left(x^2+")


def test_unsupported_task() -> None:
    doc = solve("x^2+1")
    assert doc["status"] == "unsolved"
    assert "derivative" in doc["error"]
    doc2 = solve("x^2+1", task="integrate")
    assert doc2["status"] == "unsolved"


def test_timings_on_request() -> None:
    doc = solve(r"\frac{d}{dx}x", timings=True)
    assert set(doc["timings_ms"]) >= {"parse", "steps", "oracle", "verify"}


@pytest.mark.parametrize("latex", [r"\frac{d}{dx}\left(3x^2+5x-7\right)", r"\frac{d}{dx}\sqrt{x}"])
def test_same_input_same_document(latex: str) -> None:
    assert json.dumps(solve(latex)) == json.dumps(solve(latex))
