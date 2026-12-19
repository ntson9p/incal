"""Shared fixtures: apps with a fresh database and a small worker pool."""

from __future__ import annotations

import itertools
import time
from collections.abc import Callable, Iterator
from contextlib import ExitStack
from dataclasses import replace
from pathlib import Path
from typing import Any, Protocol

import pytest
from fastapi.testclient import TestClient

from incal_service.app import create_app
from incal_service.config import Settings
from incal_service.service import SolverService
from incal_service.worker import SolveFn
from tests.fakes import fake_solve

BASE = Settings(
    db_path=":memory:",
    workers=2,
    queue_limit=4,
    sync_budget_s=3.0,
    time_limit_s=10.0,
    worker_startup_timeout_s=30.0,
)


class ClientFactory(Protocol):
    def __call__(self, *, solve_fn: SolveFn | None = ..., **changes: Any) -> TestClient: ...


@pytest.fixture
def make_client(tmp_path: Path) -> Iterator[ClientFactory]:
    """Start apps (lifespan included) with ``Settings`` changes; all are
    shut down at the end of the test."""
    counter = itertools.count()
    with ExitStack() as stack:

        def factory(*, solve_fn: SolveFn | None = fake_solve, **changes: Any) -> TestClient:
            db = tmp_path / f"service-{next(counter)}.sqlite3"
            settings = replace(BASE, db_path=str(db), **changes)
            client = TestClient(create_app(settings, solve_fn=solve_fn))
            stack.enter_context(client)
            return client

        yield factory


@pytest.fixture(scope="module")
def client(tmp_path_factory: pytest.TempPathFactory) -> Iterator[TestClient]:
    """One app per test module, for tests that only read."""
    db = tmp_path_factory.mktemp("db") / "service.sqlite3"
    settings = replace(BASE, db_path=str(db))
    with TestClient(create_app(settings, solve_fn=fake_solve)) as c:
        yield c


def service_of(client: TestClient) -> SolverService:
    service: SolverService = client.app.state.service  # type: ignore[attr-defined]
    return service


def wait_until(condition: Callable[[], bool], timeout: float = 15.0) -> None:
    deadline = time.monotonic() + timeout
    while not condition():
        if time.monotonic() > deadline:
            raise AssertionError("condition not reached in time")
        time.sleep(0.02)


def wait_job(client: TestClient, job_id: str, timeout: float = 15.0) -> dict[str, Any]:
    """Poll ``/v1/jobs/{id}`` until the job leaves ``pending``."""
    deadline = time.monotonic() + timeout
    while True:
        response = client.get(f"/v1/jobs/{job_id}")
        assert response.status_code == 200, response.text
        body: dict[str, Any] = response.json()
        if body["state"] != "pending":
            return body
        if time.monotonic() > deadline:
            raise AssertionError("job still pending")
        time.sleep(0.02)
