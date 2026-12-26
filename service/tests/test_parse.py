"""POST /v1/parse: interpretation, assumptions, routing, errors."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import pytest
from fastapi.testclient import TestClient

from incal import router
from incal.parse import MAX_LENGTH, ParseResult, parse_latex
from incal.router import Problem, RouteError
from incal_service import app as app_module
from incal_service import reading


def test_reading_and_problem(client: TestClient) -> None:
    r = client.post("/v1/parse", json={"latex": r"\frac{d}{dx} x^2 e^x"})
    assert r.status_code == 200
    body = r.json()
    assert body["status"] == "ok"
    assert body["error"] is None
    assert body["interpretation"]["latex"]
    assert body["interpretation"]["text"]
    assert body["problem"]["task"] == "differentiate"
    assert len(body["problem"]["hash"]) == 16
    by_id = {a["id"]: a for a in body["assumptions"]}
    assert "const-e" in by_id
    e = by_id["const-e"]
    assert e["message"] and e["message"] != e["message_key"]  # localized
    assert e["chosen"]


def test_parse_matches_solve_hash(client: TestClient) -> None:
    latex = r"\frac{d}{dx}\left(x^2+1\right)"
    parsed = client.post("/v1/parse", json={"latex": latex}).json()
    solved = client.post("/v1/solve", json={"latex": latex}).json()
    assert parsed["problem"]["hash"] == solved["problem"]["hash"]


@pytest.mark.parametrize("latex", [r"\frac{1}{", "x +", "", r"\foo x", "(x+1"])
def test_bad_latex_is_an_error_object_not_a_500(client: TestClient, latex: str) -> None:
    r = client.post("/v1/parse", json={"latex": latex})
    assert r.status_code == 200
    body = r.json()
    assert body["status"] == "invalid_input"
    assert body["problem"] is None
    error = body["error"]
    assert error["key"].startswith("parse-")
    assert error["message"]
    start, end = error["span"]
    assert 0 <= start <= end <= max(len(latex), 1)


def test_route_error(client: TestClient, monkeypatch: pytest.MonkeyPatch) -> None:
    def refuse(expr: Any, task: str = "auto") -> Problem:
        raise RouteError("route-unsupported", "not routable")

    monkeypatch.setattr(router, "route", refuse)
    body = client.post("/v1/parse", json={"latex": "x^2"}).json()
    assert body["status"] == "unsupported"
    assert body["interpretation"]["text"] == "x^2"
    assert body["error"]["key"] == "route-unsupported"
    assert body["error"]["message"] != "not routable"  # localized from core.ftl


def test_engine_bug_is_not_a_500(client: TestClient, monkeypatch: pytest.MonkeyPatch) -> None:
    def crash(source: str) -> ParseResult:
        raise IndexError("parser bug")

    monkeypatch.setattr(reading, "parse_latex", crash)
    r = client.post("/v1/parse", json={"latex": "x"})
    assert r.status_code == 200
    body = r.json()
    assert body["status"] == "invalid_input"
    assert body["error"]["key"] == "service-parse-failed"
    assert "parser bug" not in r.text


def test_too_long_is_422(client: TestClient) -> None:
    r = client.post("/v1/parse", json={"latex": "x" * (MAX_LENGTH + 1)})
    assert r.status_code == 422
    assert r.json()["error"]["message"].startswith("latex:")


def test_overrides_refused_while_the_parser_lacks_them(
    client: TestClient, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(app_module, "parse_takes_overrides", lambda: False)
    r = client.post("/v1/parse", json={"latex": "e^x", "options": {"overrides": {"const-e": "x"}}})
    assert r.status_code == 422
    assert r.json()["error"]["details"][0]["loc"] == ["body", "options", "overrides"]


@dataclass(frozen=True)
class _FutureAssumption:
    id: str
    message_key: str
    chosen: str
    params: tuple[tuple[str, str], ...] = ()
    span: tuple[int, int] = (0, 1)
    alternatives: tuple[str, ...] = ("constant", "variable")


def test_overrides_span_and_alternatives_pass_through(
    client: TestClient, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Once the parser takes ``overrides`` and assumptions carry ``span`` and
    ``alternatives`` (work in progress in the engine), they flow through."""
    seen: dict[str, Any] = {}

    def future_parse(
        source: str, overrides: dict[str, str] | None = None, *, task: str = "auto"
    ) -> ParseResult:
        seen["overrides"] = overrides
        seen["task"] = task
        real = parse_latex(source)
        future = _FutureAssumption("const-e", "assume-const-e", "variable")
        return ParseResult(real.expr, (future,))  # type: ignore[arg-type]

    monkeypatch.setattr(app_module, "parse_takes_overrides", lambda: True)
    monkeypatch.setattr(reading, "parse_latex", future_parse)
    r = client.post(
        "/v1/parse",
        json={"latex": r"\frac{d}{dx}e^x", "options": {"overrides": {"const-e": "variable"}}},
    )
    assert r.status_code == 200, r.text
    assert seen == {"overrides": {"const-e": "variable"}, "task": "auto"}
    (assumption,) = r.json()["assumptions"]
    assert assumption["span"] == [0, 1]
    assert assumption["alternatives"] == ["constant", "variable"]
