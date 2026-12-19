"""SQLite storage: solution cache, unsolved log, feedback (ADR-0014).

One database file (``INCAL_DB_PATH``) in WAL mode, so readers never wait
for the writer and other processes (e.g. ``incal stats``) can read it while
the service runs.

Thread safety: one connection opened with ``check_same_thread=False`` and
guarded by a lock; every statement is a single indexed read or write that
takes well under a millisecond. The async code calls these methods through
``asyncio.to_thread`` so the event loop never waits on the disk.

What is stored — and what is not:

* ``cache``: key (sha256 of engine version, task, locale, overrides and
  input; :func:`cache_key`) → Solution JSON without ``timings_ms``.
  ``timeout`` results are never cached; entries of other engine versions
  are deleted at start-up.
* ``unsolved``: problems ending ``unsolved``, ``answer_only``,
  ``partial_steps``, ``timeout`` or ``error``, aggregated per problem with a
  count (docs/02 §5.3: the ranked list *is* the rule backlog).
* ``feedback``: problem hash, step id, kind, comment, engine version, time.

No IP addresses, client identifiers or other request metadata are stored.
"""

from __future__ import annotations

import hashlib
import json
import sqlite3
import threading
from collections.abc import Mapping
from datetime import UTC, datetime
from pathlib import Path

SCHEMA_VERSION = 1

_SCHEMA = """
CREATE TABLE IF NOT EXISTS cache (
    key            TEXT PRIMARY KEY,
    engine_version TEXT NOT NULL,
    doc            TEXT NOT NULL,
    created_at     TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS cache_engine ON cache (engine_version);

CREATE TABLE IF NOT EXISTS unsolved (
    id             INTEGER PRIMARY KEY,
    problem_hash   TEXT NOT NULL,
    task           TEXT NOT NULL,
    family         TEXT,
    input          TEXT NOT NULL,
    status         TEXT NOT NULL,
    engine_version TEXT NOT NULL,
    first_seen     TEXT NOT NULL,
    last_seen      TEXT NOT NULL,
    count          INTEGER NOT NULL DEFAULT 1,
    UNIQUE (problem_hash, input, task, status, engine_version)
);

CREATE TABLE IF NOT EXISTS feedback (
    id             INTEGER PRIMARY KEY,
    created_at     TEXT NOT NULL,
    problem_hash   TEXT NOT NULL,
    step_id        TEXT,
    kind           TEXT NOT NULL,
    comment        TEXT NOT NULL,
    engine_version TEXT NOT NULL
);
"""

UNSOLVED_STATUSES = frozenset({"unsolved", "answer_only", "partial_steps", "timeout", "error"})
"""Outcomes logged for the rule backlog (``error``: the engine raised or
the worker died)."""


def cache_key(
    engine_version: str, task: str, locale: str, overrides: Mapping[str, str], latex: str
) -> str:
    """sha256 over canonical JSON of everything that determines a solution."""
    canonical = json.dumps(
        [engine_version, task, locale, dict(sorted(overrides.items())), latex],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def _now() -> str:
    return datetime.now(UTC).isoformat(timespec="seconds")


class Store:
    """The service's SQLite database."""

    def __init__(self, path: str) -> None:
        if path != ":memory:":
            Path(path).parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        self._db = sqlite3.connect(path, check_same_thread=False, isolation_level=None)
        with self._lock:
            self._db.execute("PRAGMA journal_mode=WAL")
            self._db.execute("PRAGMA synchronous=NORMAL")
            self._db.execute("PRAGMA busy_timeout=5000")
            self._db.executescript(_SCHEMA)
            self._db.execute(f"PRAGMA user_version={SCHEMA_VERSION}")

    def close(self) -> None:
        with self._lock:
            self._db.close()

    def ping(self) -> bool:
        """True if the database answers."""
        try:
            with self._lock:
                self._db.execute("SELECT 1").fetchone()
        except sqlite3.Error:
            return False
        return True

    # -- cache -------------------------------------------------------------

    def get_cached(self, key: str) -> str | None:
        """The cached Solution JSON for ``key``, if any."""
        with self._lock:
            row = self._db.execute("SELECT doc FROM cache WHERE key = ?", (key,)).fetchone()
        return None if row is None else str(row[0])

    def put_cached(self, key: str, engine_version: str, doc_json: str) -> None:
        with self._lock:
            self._db.execute(
                "INSERT OR REPLACE INTO cache (key, engine_version, doc, created_at) "
                "VALUES (?, ?, ?, ?)",
                (key, engine_version, doc_json, _now()),
            )

    def purge_other_versions(self, engine_version: str) -> int:
        """Delete cache entries of other engine versions; returns how many."""
        with self._lock:
            cur = self._db.execute("DELETE FROM cache WHERE engine_version != ?", (engine_version,))
        return cur.rowcount

    # -- unsolved log --------------------------------------------------------

    def log_unsolved(
        self,
        *,
        problem_hash: str,
        task: str,
        family: str | None,
        latex: str,
        status: str,
        engine_version: str,
    ) -> None:
        """Record one more occurrence of an unsolved problem."""
        now = _now()
        with self._lock:
            self._db.execute(
                "INSERT INTO unsolved (problem_hash, task, family, input, status, "
                "engine_version, first_seen, last_seen) VALUES (?, ?, ?, ?, ?, ?, ?, ?) "
                "ON CONFLICT (problem_hash, input, task, status, engine_version) "
                "DO UPDATE SET count = count + 1, last_seen = excluded.last_seen",
                (problem_hash, task, family, latex, status, engine_version, now, now),
            )

    def unsolved(self) -> list[dict[str, object]]:
        """The unsolved log, most frequent first (for tools and tests)."""
        with self._lock:
            cur = self._db.execute(
                "SELECT problem_hash, task, family, input, status, engine_version, "
                "first_seen, last_seen, count FROM unsolved ORDER BY count DESC, id"
            )
            names = [d[0] for d in cur.description]
            return [dict(zip(names, row, strict=True)) for row in cur.fetchall()]

    # -- feedback --------------------------------------------------------------

    def add_feedback(
        self,
        *,
        problem_hash: str,
        step_id: str | None,
        kind: str,
        comment: str,
        engine_version: str,
    ) -> int:
        """Store one report; returns its row id."""
        with self._lock:
            cur = self._db.execute(
                "INSERT INTO feedback (created_at, problem_hash, step_id, kind, comment, "
                "engine_version) VALUES (?, ?, ?, ?, ?, ?)",
                (_now(), problem_hash, step_id, kind, comment, engine_version),
            )
        return int(cur.lastrowid or 0)

    def feedback(self) -> list[dict[str, object]]:
        """All reports, oldest first (for tools and tests)."""
        with self._lock:
            cur = self._db.execute(
                "SELECT created_at, problem_hash, step_id, kind, comment, engine_version "
                "FROM feedback ORDER BY id"
            )
            names = [d[0] for d in cur.description]
            return [dict(zip(names, row, strict=True)) for row in cur.fetchall()]
