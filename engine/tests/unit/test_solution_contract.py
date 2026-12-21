"""Every solution document has exactly the shape of
:class:`incal.present.schema.SolutionDoc`, the v1 contract (docs/09 §1.3):
every required key, no key the types do not name, values of the declared
types, and nothing JSON cannot carry. The JSON Schema that clients get
(``service/contract/solution.schema.json``) is generated from the same
types, so a key added here without being declared fails this test, and a
declared one changes the committed schema.

The problems cover every status the engine gives on its own and every
optional part of the document; the expected statuses are not the point
(other tests own them), only that each document conforms.
"""

from __future__ import annotations

import json
import types
import typing
from typing import Any, Literal, NotRequired, Required, Union, get_args, get_origin, get_type_hints

import pytest

from incal.pipeline import solve
from incal.present.schema import SCHEMA_ID, SolutionDoc

PROBLEMS = [
    # derivatives
    r"\frac{d}{dx}\left(x^2\sin x\right)",
    r"\frac{d^{2}}{dx^{2}}e^{3x}",
    r"\frac{\partial}{\partial y}\left(x^2 y^3\right)",
    r"\frac{d}{dx}x^{x}",  # logarithmic differentiation: a method note
    # integrals: indefinite, definite, improper, with an assumption
    r"\int x e^{x}\,dx",
    r"\int_0^{1} x^2\,dx",
    r"\int_1^{\infty}\frac{1}{x^2}\,dx",
    r"\int \log x\,dx",
    r"\int_0^{2\pi}\frac{dx}{2+\cos x}",
    # limits: steps, series, one-sided, "does not exist", parameters
    r"\lim_{x\to 0}\frac{\sin x}{x}",
    r"\lim_{x\to 0}\frac{\cos x-1+\frac{x^2}{2}}{x^4}",
    r"\lim_{x\to 0^+}x\ln x",
    r"\lim_{x\to 0}\frac{1}{x}",
    r"\lim_{x\to 0}\frac{\sin ax}{\sin bx}",
    # equations (Phase 4): steps, SymPy's answer, a family with k ∈ ℤ, none
    r"3x-5=x+7",
    r"x^3-6x^2+11x-6=0",
    r"x^4-2x^3-3x^2+4x+2=0",
    r"\sin(x)=0",
    r"2(x+1)=2x+5",
    # failures
    r"\int x^{",
    r"\frac{d^{11}}{dx^{11}}\sin x",
    r"\lim_{x\to 0}",
    "",
]


def problems_of(value: Any, tp: Any, path: str) -> list[str]:
    """Where ``value`` does not have the type ``tp`` (empty when it does)."""
    origin = get_origin(tp)
    if typing.is_typeddict(tp):
        if not isinstance(value, dict):
            return [f"{path}: an object was expected, not {type(value).__name__}"]
        hints = get_type_hints(tp)
        required = required_keys(tp)
        out = [f"{path}.{k}: missing" for k in sorted(required - value.keys())]
        out += [f"{path}.{k}: not in the contract" for k in sorted(value.keys() - hints.keys())]
        for key in sorted(value.keys() & hints.keys()):
            out += problems_of(value[key], hints[key], f"{path}.{key}")
        return out
    if origin is Literal:
        return [] if value in get_args(tp) else [f"{path}: {value!r} not in {get_args(tp)}"]
    if origin in (Union, types.UnionType):
        options = [problems_of(value, arg, path) for arg in get_args(tp)]
        return [] if any(not o for o in options) else [f"{path}: {value!r} is no {tp}"]
    if origin is list:
        if not isinstance(value, list):
            return [f"{path}: a list was expected"]
        (item,) = get_args(tp)
        return [p for i, v in enumerate(value) for p in problems_of(v, item, f"{path}[{i}]")]
    if origin is dict:
        if not isinstance(value, dict):
            return [f"{path}: an object was expected"]
        _, item = get_args(tp)
        return [p for k, v in value.items() for p in problems_of(v, item, f"{path}.{k}")]
    if tp is type(None):
        return [] if value is None else [f"{path}: null was expected"]
    if tp is str:
        return [] if isinstance(value, str) else [f"{path}: a string was expected"]
    if tp is int:
        ok = isinstance(value, int) and not isinstance(value, bool)
        return [] if ok else [f"{path}: an integer was expected"]
    if tp is float:
        ok = isinstance(value, (int, float)) and not isinstance(value, bool)
        return [] if ok else [f"{path}: a number was expected"]
    return [f"{path}: the checker does not know {tp}"]


def required_keys(tp: Any) -> set[str]:
    """The keys a TypedDict requires. ``__required_keys__`` cannot tell
    under ``from __future__ import annotations`` (the schema module uses
    it), so the resolved annotations are read."""
    total = getattr(tp, "__total__", True)
    out = set()
    for key, hint in get_type_hints(tp, include_extras=True).items():
        origin = get_origin(hint)
        if origin is Required or (total and origin is not NotRequired):
            out.add(key)
    return out


def as_sent(doc: SolutionDoc) -> Any:
    """The document as a client receives it (strict JSON: no NaN)."""
    return json.loads(json.dumps(doc, allow_nan=False))


@pytest.mark.parametrize("latex", PROBLEMS)
@pytest.mark.parametrize("timings", [False, True])
def test_documents_have_exactly_the_contract_shape(latex: str, timings: bool) -> None:
    doc = solve(latex, timings=timings)
    assert problems_of(as_sent(doc), SolutionDoc, "$") == []
    assert doc["schema"] == SCHEMA_ID
    assert ("timings_ms" in doc) is timings
    if doc["status"] in ("unsolved", "invalid_input"):
        assert doc["error"] and doc["error_key"]


def test_the_sample_covers_every_part_of_the_contract() -> None:
    docs = [as_sent(solve(latex, timings=True)) for latex in PROBLEMS]
    statuses = {d["status"] for d in docs}
    assert {"full_steps", "answer_only", "unsolved", "invalid_input"} <= statuses
    assert any(d["assumptions"] for d in docs)
    assert any(d["conditions"] for d in docs)
    assert any(d["answer"] is None for d in docs)
    assert any(d["answer"] and d["answer"]["alt_forms"] for d in docs)

    def steps(items: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return [s for item in items for s in (item, *steps(item["children"]))]

    all_steps = [s for d in docs for s in steps(d["steps"])]
    assert any(s["children"] for s in all_steps)
    assert any(s["bindings"] for s in all_steps)
    assert any(s["conditions"] for s in all_steps)
    assert any(s["method_note"] for s in all_steps)
    assert {s["verification"]["status"] for s in all_steps} >= {"passed", "numeric"}


def test_the_checker_finds_what_does_not_conform() -> None:
    doc = as_sent(solve(r"\int x e^{x}\,dx"))
    doc["steps"][0]["extra"] = 1
    doc["verification"]["status"] = "maybe"
    del doc["problem"]["hash"]
    doc["answer"]["alt_forms"] = [{"latex": 1, "text": "x"}]
    found = problems_of(doc, SolutionDoc, "$")
    assert [p.split(": ", 1)[0] for p in found] == [
        "$.answer",  # an alternative form whose LaTeX is a number
        "$.problem.hash",
        "$.steps[0].extra",
        "$.verification.status",
    ]
    assert found[1:] == [
        "$.problem.hash: missing",
        "$.steps[0].extra: not in the contract",
        "$.verification.status: 'maybe' not in ('passed', 'numeric', 'unknown', 'failed')",
    ]
