"""POST /v1/feedback and the SQLite store."""

from __future__ import annotations

import sqlite3
from contextlib import closing
from pathlib import Path

import pytest

from incal_service.store import Store, cache_key
from tests.conftest import ClientFactory, service_of


def test_feedback_is_stored(make_client: ClientFactory) -> None:
    client = make_client(workers=1)
    doc = client.post("/v1/solve", json={"latex": r"\frac{d}{dx}x^2"}).json()
    report = {
        "problem_hash": doc["problem"]["hash"],
        "step_id": "s1.2",
        "kind": "unclear",
        "comment": "Why this rule?",
    }
    r = client.post("/v1/feedback", json=report)
    assert r.status_code == 201
    assert r.json() == {"status": "stored"}
    (row,) = service_of(client).store.feedback()
    assert set(row) == {
        "created_at",
        "problem_hash",
        "step_id",
        "kind",
        "comment",
        "engine_version",
    }
    assert {k: row[k] for k in report} == report
    assert row["engine_version"] == doc["engine_version"]


@pytest.mark.parametrize(
    "change",
    [
        {"problem_hash": "not-a-hash"},
        {"step_id": "step one"},
        {"kind": "angry"},
        {"comment": "x" * 2001},
        {"email": "someone@example.org"},
    ],
)
def test_feedback_validation(make_client: ClientFactory, change: dict[str, str]) -> None:
    client = make_client(workers=1)
    report = {"problem_hash": "0123456789abcdef", "kind": "wrong", **change}
    r = client.post("/v1/feedback", json=report)
    assert r.status_code == 422
    assert r.json()["error"]["key"] == "invalid-request"


def test_cache_key_is_canonical() -> None:
    base = cache_key("v1", "auto", "en", {"a": "1", "b": "2"}, "x")
    assert base == cache_key("v1", "auto", "en", {"b": "2", "a": "1"}, "x")
    assert len(base) == 64
    others = [
        cache_key("v2", "auto", "en", {"a": "1", "b": "2"}, "x"),
        cache_key("v1", "differentiate", "en", {"a": "1", "b": "2"}, "x"),
        cache_key("v1", "auto", "de", {"a": "1", "b": "2"}, "x"),
        cache_key("v1", "auto", "en", {"a": "1"}, "x"),
        cache_key("v1", "auto", "en", {"a": "1", "b": "2"}, "x "),
    ]
    assert len({base, *others}) == 6


def test_store_uses_wal_and_purges_old_versions(tmp_path: Path) -> None:
    path = tmp_path / "nested" / "db.sqlite3"
    store = Store(str(path))
    store.put_cached("k1", "old", "{}")
    store.put_cached("k2", "new", "{}")
    assert store.purge_other_versions("new") == 1
    assert store.get_cached("k1") is None
    assert store.get_cached("k2") == "{}"
    store.close()
    with closing(sqlite3.connect(path)) as db:
        assert db.execute("PRAGMA journal_mode").fetchone()[0] == "wal"
