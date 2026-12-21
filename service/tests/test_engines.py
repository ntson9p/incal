"""The service end to end with the real engine (v1.0 hardening H3).

Every request here goes through HTTP, the worker pool and the pickled
pipe to the engine and back, with the production solve function. The
expected documents are the engine's own, from :func:`incal.pipeline.solve`
called in this process: the service must hand them over unchanged.
"""

from __future__ import annotations

import shutil
import time
from collections.abc import Iterator
from dataclasses import replace
from typing import Any

import pytest
from fastapi.testclient import TestClient

import incal.oracle.engines as engines_module
from incal.pipeline import solve
from incal_service.app import create_app
from incal_service.worker import oracle_versions
from tests.conftest import BASE

ENGINES = {"FriCAS": "fricas", "Giac": "giac", "Maxima": "maxima"}
ALL_ENGINES = all(shutil.which(exe) for exe in ENGINES.values())

NATIVE = [
    # integrals with steps: indefinite, definite, a special function
    r"\int x e^{x}\,dx",
    r"\int_0^{1} x^{2}\,dx",
    r"\int e^{x^2}\,dx",
    # limits with steps, and one answered by SymPy alone
    r"\lim_{x\to 0}\frac{\sin x}{x}",
    r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{x}",
    r"\lim_{x\to 0}\frac{\tan x-\sin x}{x^{3}}",
    r"\lim_{x\to 0^+} x^{x^{x}}",
    # the failures carry their keys
    r"\frac{d^{11}}{dx^{11}}\sin x",
    r"\int x^{",
    r"\lim_{x\to 0}",
]


@pytest.fixture(scope="module")
def engine_client(tmp_path_factory: pytest.TempPathFactory) -> Iterator[TestClient]:
    """The production solve function, with room for slow CI machines."""
    db = tmp_path_factory.mktemp("db") / "service.sqlite3"
    settings = replace(BASE, db_path=str(db), workers=1, sync_budget_s=60.0, time_limit_s=60.0)
    with TestClient(create_app(settings, solve_fn=None)) as client:
        yield client


def _comparable(doc: dict[str, Any]) -> dict[str, Any]:
    return {k: v for k, v in doc.items() if k != "timings_ms"}


@pytest.mark.parametrize("latex", NATIVE)
def test_the_service_hands_over_the_engines_document(engine_client: TestClient, latex: str) -> None:
    r = engine_client.post("/v1/solve", json={"latex": latex})
    assert r.status_code == 200
    expected = _comparable(dict(solve(latex)))
    assert r.json() == expected
    if expected["status"] in ("unsolved", "invalid_input"):
        assert expected["error_key"]


@pytest.mark.skipif(not ALL_ENGINES, reason="needs FriCAS, Giac and Maxima installed")
def test_answer_engines_answer_under_the_worker_memory_cap(engine_client: TestClient) -> None:
    """The workers cap their address space (1 GB by default); the answer
    engines they start must still run, and are reported with versions."""
    client = engine_client
    assert BASE.memory_limit_mb == 1024
    oracles = {o["name"]: o["version"] for o in client.get("/v1/version").json()["oracles"]}
    assert set(ENGINES) | {"SymPy"} <= set(oracles)
    # definite integrals the rules leave to the engines (integrals_v1: answer only)
    for latex in (
        r"\int_0^{2\pi}\frac{dx}{2+\cos x}",
        r"\int_0^{2\pi}\frac{dx}{5-3\cos x}",
        r"\int_{0}^{1} 2^x\;dx",
    ):
        doc = client.post("/v1/solve", json={"latex": latex}).json()
        assert doc["status"] == "answer_only", latex
        assert doc["verification"]["status"] in ("passed", "numeric"), latex
        assert any(name in doc["verification"]["method"] for name in ENGINES), latex


def test_an_engine_that_hangs_is_left_out_of_the_versions(monkeypatch: pytest.MonkeyPatch) -> None:
    """A starting worker waits a bounded time for the engines' versions: a
    broken engine must not keep the service from starting."""

    class Hangs:
        name = "fricas"

        def version(self) -> str:
            time.sleep(5)
            return "fricas 9.9"

    class Says:
        name = "sympy"

        def version(self) -> str:
            return "sympy 1.0"

    class Portfolio:
        engines = (Hangs(), Says())

    monkeypatch.setattr(engines_module, "default_portfolio", Portfolio)
    started = time.monotonic()
    assert oracle_versions(wait_s=0.2) == [("SymPy", "1.0")]
    assert time.monotonic() - started < 2
