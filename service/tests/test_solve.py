"""POST /v1/solve: answers, validation, cache, determinism, logs, failures."""

from __future__ import annotations

import logging
import os
from collections.abc import Iterator

import pytest
from fastapi.testclient import TestClient

from incal.parse import MAX_LENGTH
from incal.router import TASKS
from incal_service.service import render
from tests.conftest import ClientFactory, service_of, wait_until
from tests.fakes import SECRET

STATUSES = {"full_steps", "partial_steps", "answer_only", "unsolved", "invalid_input"}


def test_solves_with_the_engine(client: TestClient) -> None:
    r = client.post("/v1/solve", json={"latex": r"\frac{d}{dx}\left(3x^2+5x-7\right)"})
    assert r.status_code == 200
    assert r.headers["content-type"] == "application/json"
    doc = r.json()
    assert doc["schema"] == "incal.solution/1"
    assert doc["status"] in STATUSES
    assert doc["problem"]["task"] == "differentiate"
    assert "timings_ms" not in doc


def test_cache_hit_is_byte_identical(client: TestClient) -> None:
    body = {"latex": r"\frac{d}{dx}\left(x^4-2x\right)", "task": None, "locale": "en"}
    first = client.post("/v1/solve", json=body)
    second = client.post("/v1/solve", json=body)
    assert first.status_code == second.status_code == 200
    assert first.headers["x-incal-cache"] == "miss"
    assert second.headers["x-incal-cache"] == "hit"
    assert first.content == second.content


def test_fresh_solves_are_byte_identical(make_client: ClientFactory) -> None:
    """Two services with empty caches answer with the same bytes."""
    body = {"latex": r"\frac{d}{dx}\left(x^2+1\right)"}
    a = make_client(workers=1).post("/v1/solve", json=body)
    b = make_client(workers=1).post("/v1/solve", json=body)
    assert a.headers["x-incal-cache"] == b.headers["x-incal-cache"] == "miss"
    assert a.content == b.content


def test_timings_only_on_request(client: TestClient) -> None:
    latex = r"\frac{d}{dx}\left(x^5\right)"
    plain = client.post("/v1/solve", json={"latex": latex})
    timed = client.post("/v1/solve", json={"latex": latex, "options": {"timings": True}})
    assert "timings_ms" not in plain.json()
    assert "work_units" not in plain.json()
    timings = timed.json()["timings_ms"]
    assert "total" in timings
    fresh = client.post(
        "/v1/solve", json={"latex": r"\frac{d}{dx}x^7", "options": {"timings": True}}
    )
    assert {"queue", "worker", "total"} <= set(fresh.json()["timings_ms"])
    assert isinstance(fresh.json()["work_units"], int)
    # The cached copy never contains timings.
    assert render(timed.json(), None) == plain.text


def test_invalid_latex_is_200_invalid_input(client: TestClient) -> None:
    r = client.post("/v1/solve", json={"latex": r"\frac{1}{"})
    assert r.status_code == 200
    doc = r.json()
    assert doc["status"] == "invalid_input"
    assert doc["error"]
    assert doc["answer"] is None


def test_task_null_and_explicit_task(client: TestClient) -> None:
    latex = r"\frac{d}{dx}x^2"
    auto = client.post("/v1/solve", json={"latex": latex, "task": None}).json()
    named = client.post("/v1/solve", json={"latex": latex, "task": "auto"}).json()
    assert auto == named
    for task in TASKS:
        assert client.post("/v1/solve", json={"latex": latex, "task": task}).status_code == 200


@pytest.mark.parametrize(
    ("body", "field"),
    [
        ({"latex": "x", "task": "integrate-everything"}, "task"),
        ({"latex": "x", "locale": "xx"}, "locale"),
        ({"latex": "x" * (MAX_LENGTH + 1)}, "latex"),
        ({}, "latex"),
        ({"latex": 42}, "latex"),
        ({"latex": "x", "colour": "blue"}, "colour"),
        ({"latex": "x", "options": {"detail": "everything"}}, "options.detail"),
        ({"latex": "x", "options": {"overrides": {"Bad Id": "x"}}}, "options.overrides"),
        ({"latex": "x", "options": {"settings": {"angle_unit": "grad"}}}, "options.settings"),
    ],
)
def test_validation_errors_are_422_with_a_clear_message(
    client: TestClient, body: dict[str, object], field: str
) -> None:
    r = client.post("/v1/solve", json=body)
    assert r.status_code == 422
    error = r.json()["error"]
    assert error["key"] == "invalid-request"
    assert error["message"].startswith(field)
    assert error["details"]
    assert "input" not in error["details"][0]  # the request is not echoed


def test_unknown_task_message_lists_the_tasks(client: TestClient) -> None:
    r = client.post("/v1/solve", json={"latex": "x", "task": "nope"})
    message = r.json()["error"]["message"]
    assert all(t in message for t in TASKS)


def test_malformed_json_is_422(client: TestClient) -> None:
    r = client.post(
        "/v1/solve", content=b'{"latex": ', headers={"content-type": "application/json"}
    )
    assert r.status_code == 422
    assert r.json()["error"]["message"].startswith("body:")


def test_body_size_limit(client: TestClient) -> None:
    big = b'{"latex": "' + b"x" * 20000 + b'"}'
    r = client.post("/v1/solve", content=big, headers={"content-type": "application/json"})
    assert r.status_code == 413
    assert r.json()["error"]["key"] == "too-large"

    def chunks() -> Iterator[bytes]:  # no Content-Length: limited while streaming
        yield b'{"latex": "'
        for _ in range(40):
            yield b"x" * 1000
        yield b'"}'

    r = client.post("/v1/solve", content=chunks(), headers={"content-type": "application/json"})
    assert r.status_code == 413


def test_overrides_refused_while_the_engine_lacks_them(client: TestClient) -> None:
    from incal_service.engine import solve_takes_overrides  # noqa: PLC0415

    if solve_takes_overrides():  # pragma: no cover - once the engine has them
        pytest.skip("incal.pipeline.solve takes overrides now")
    r = client.post("/v1/solve", json={"latex": "e^x", "options": {"overrides": {"const-e": "v"}}})
    assert r.status_code == 422
    assert r.json()["error"]["message"].startswith("options.overrides:")


def test_unsolved_log(make_client: ClientFactory) -> None:
    client = make_client()
    store = service_of(client).store
    for status in ("unsolved", "answer_only", "partial_steps", "full_steps", "invalid_input"):
        assert client.post("/v1/solve", json={"latex": f"STATUS:{status}"}).status_code == 200
    # A cache hit counts as one more occurrence.
    again = client.post("/v1/solve", json={"latex": "STATUS:unsolved"})
    assert again.headers["x-incal-cache"] == "hit"
    rows = {row["input"]: row for row in store.unsolved()}
    assert set(rows) == {"STATUS:unsolved", "STATUS:answer_only", "STATUS:partial_steps"}
    row = rows["STATUS:unsolved"]
    assert row["count"] == 2
    assert row["status"] == "unsolved"
    assert row["task"] == "differentiate"
    assert row["family"] is None
    assert row["engine_version"]
    assert len(str(row["problem_hash"])) == 16


def test_engine_exception_is_500_without_details(
    make_client: ClientFactory, caplog: pytest.LogCaptureFixture
) -> None:
    client = make_client(workers=1)
    pids = service_of(client).pool.pids()
    caplog.set_level(logging.DEBUG)
    r = client.post("/v1/solve", json={"latex": "RAISE"})
    assert r.status_code == 500
    assert r.json()["error"]["key"] == "service-engine-error"
    assert SECRET not in r.text
    assert "Traceback" not in r.text
    assert SECRET not in caplog.text
    assert service_of(client).pool.pids() == pids  # a plain exception keeps the worker
    (row,) = service_of(client).store.unsolved()
    assert row["status"] == "error"


def test_worker_crash_is_500_and_the_worker_is_replaced(make_client: ClientFactory) -> None:
    client = make_client(workers=1)
    pool = service_of(client).pool
    (old,) = pool.pids()
    r = client.post("/v1/solve", json={"latex": "DIE"})
    assert r.status_code == 500
    assert r.json()["error"]["key"] == "service-worker-crashed"
    wait_until(lambda: pool.ready == 1)
    assert pool.pids() != (old,)
    assert client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x"}).status_code == 200


def test_memory_cap(make_client: ClientFactory) -> None:
    client = make_client(workers=1, memory_limit_mb=512)
    pool = service_of(client).pool
    (old,) = pool.pids()
    r = client.post("/v1/solve", json={"latex": "ALLOC:2048"})
    assert r.status_code == 500
    assert r.json()["error"]["key"] == "service-out-of-memory"
    wait_until(lambda: pool.ready == 1 and pool.pids() != (old,))
    with pytest.raises(ProcessLookupError):
        os.kill(old, 0)


def test_logs_hold_no_input(make_client: ClientFactory, caplog: pytest.LogCaptureFixture) -> None:
    client = make_client(workers=1)
    caplog.set_level(logging.INFO, logger="incal_service")
    latex = r"\frac{d}{dx}\left(x^9+11\right)"
    doc = client.post("/v1/solve", json={"latex": latex}).json()
    client.post("/v1/solve", json={"latex": latex})
    messages = [rec.getMessage() for rec in caplog.records if rec.name.startswith("incal")]
    solves = [m for m in messages if m.startswith("solve ")]
    assert len(solves) == 2
    assert all(doc["problem"]["hash"] in m for m in solves)
    assert not any("x^9" in m or "x^{9}" in m for m in messages)


def test_recycles_workers(make_client: ClientFactory) -> None:
    client = make_client(workers=1, worker_max_jobs=2)
    pool = service_of(client).pool
    (old,) = pool.pids()
    for n in (2, 3, 4):
        r = client.post("/v1/solve", json={"latex": rf"\frac{{d}}{{dx}}x^{n}"})
        assert r.status_code == 200
    wait_until(lambda: pool.stats.recycled >= 1 and pool.ready == 1)
    assert old not in pool.pids()
