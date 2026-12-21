"""Solving requests: cache, job registry and the worker pool together.

A request becomes an :class:`EngineRequest` and a cache key. A cache hit
answers at once. Otherwise the request joins an identical job already in
flight, or a new job is admitted to the pool (or refused: 503). The caller
waits up to the sync budget; a job still running then is announced with a
job id (202) and kept for ``job_ttl_s`` after it ends so it can be polled.

Determinism: a Solution is serialised by :func:`render` only; the cached
text is exactly the text a fresh solve produces, so repeated requests get
byte-identical bodies. ``timings_ms`` (and the engine's ``work_units``) is
added only on request and never cached.

Logging (INFO): problem hash, task, status and timings — never the input.
"""

from __future__ import annotations

import asyncio
import json
import logging
import secrets
import sqlite3
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import cast

from incal.present.schema import SolutionDoc
from incal_service.config import Settings
from incal_service.engine import engine_version
from incal_service.models import JobState
from incal_service.pool import Outcome, WorkerPool
from incal_service.reading import timeout_doc
from incal_service.store import UNSOLVED_STATUSES, Store, cache_key
from incal_service.worker import EngineRequest

log = logging.getLogger("incal_service")

ERROR_KEYS = {
    "MemoryError": "service-out-of-memory",
    "WorkerDied": "service-worker-crashed",
}


MEASUREMENTS = ("timings_ms", "work_units")
"""What the engine adds to a Solution with its timings (the workers always
ask for them): sent only when the client asks, never cached."""


def solution_body(
    doc: SolutionDoc | Mapping[str, object], timings: Mapping[str, float] | None
) -> dict[str, object]:
    """A Solution as sent: keys in the engine's order; ``timings_ms`` and
    the engine's ``work_units`` only when ``timings`` is given."""
    body = {k: v for k, v in doc.items() if k not in MEASUREMENTS}
    if timings is not None:
        body["timings_ms"] = dict(timings)
        if "work_units" in doc:
            body["work_units"] = doc["work_units"]
    return body


def dumps(value: object) -> str:
    """The one JSON encoding of the service: compact, UTF-8, no NaN."""
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def render(doc: SolutionDoc | Mapping[str, object], timings: Mapping[str, float] | None) -> str:
    """The JSON text of a Solution (also what the cache stores)."""
    return dumps(solution_body(doc, timings))


@dataclass(eq=False)
class Job:
    """One solve running in (or finished by) the pool."""

    id: str
    key: str
    request: EngineRequest
    timings: bool
    state: JobState = "pending"
    doc: SolutionDoc | None = None
    error_key: str | None = None
    finished: float | None = None
    announced: bool = False
    worker_ms: dict[str, float] = field(default_factory=dict)
    task: asyncio.Task[None] | None = None

    def solution_timings(self) -> dict[str, float] | None:
        """Engine phases plus queue and worker time, when asked for."""
        if not self.timings or self.doc is None:
            return None
        return {**self.doc.get("timings_ms", {}), **self.worker_ms}


@dataclass(frozen=True)
class Cached:
    """A cache hit: the stored Solution JSON (without timings)."""

    text: str
    status: str
    problem_hash: str


class QueueFullError(Exception):
    """The pool's queue is full."""


class SolverService:
    """Everything ``/v1/solve`` and ``/v1/jobs`` need."""

    def __init__(self, settings: Settings, store: Store, pool: WorkerPool) -> None:
        self.settings = settings
        self.store = store
        self.pool = pool
        self.jobs: dict[str, Job] = {}
        self._in_flight: dict[str, Job] = {}

    # -- requests ----------------------------------------------------------------

    @staticmethod
    def key_of(request: EngineRequest) -> str:
        return cache_key(
            engine_version(),
            request["task"],
            request["locale"],
            request["overrides"],
            request["latex"],
        )

    async def submit(self, request: EngineRequest, *, timings: bool) -> Cached | Job:
        """A cache hit, or the job computing ``request`` (new or joined).
        Raises :class:`QueueFullError` when no job can be admitted."""
        self._expire()
        key = self.key_of(request)
        job = self._in_flight.get(key)
        if job is not None:
            return job
        text = await self._db(self.store.get_cached, key)
        if text is not None:
            doc = json.loads(text)
            hit = Cached(text, str(doc["status"]), str(doc["problem"]["hash"]))
            if hit.status in UNSOLVED_STATUSES:
                await self._log_unsolved(request, doc)
            log.info(
                "solve hash=%s task=%s status=%s cache=hit",
                hit.problem_hash,
                request["task"],
                hit.status,
            )
            return hit
        job = self._in_flight.get(key)  # another request may have started it meanwhile
        if job is not None:
            return job
        try:
            self.pool.reserve()
        except RuntimeError as exc:  # PoolSaturatedError, PoolClosedError
            raise QueueFullError(str(exc)) from None
        job = Job(id=secrets.token_urlsafe(16), key=key, request=request, timings=timings)
        self.jobs[job.id] = job
        self._in_flight[key] = job
        job.task = asyncio.get_running_loop().create_task(self._run(job))
        return job

    async def wait(self, job: Job, budget_s: float) -> None:
        """Wait up to ``budget_s`` for ``job``; if it is still running, mark
        it announced (kept for polling after it ends)."""
        if job.task is not None and not job.task.done():
            await asyncio.wait({job.task}, timeout=budget_s)
        if job.state == "pending":
            job.announced = True

    def get_job(self, job_id: str) -> Job | None:
        self._expire()
        return self.jobs.get(job_id)

    # -- job execution -------------------------------------------------------------

    async def _run(self, job: Job) -> None:
        request = job.request
        try:
            outcome = await self.pool.run(request)
        except asyncio.CancelledError:
            self._finish(job, "error", None, "service-worker-crashed")
            raise
        except Exception as exc:  # defensive: the pool itself failed
            log.error("solve failed in the pool: %s", type(exc).__name__)
            outcome = Outcome("crashed", error=type(exc).__name__)
        job.worker_ms = {"queue": outcome.queue_ms, "worker": outcome.run_ms}
        if outcome.kind == "ok" and outcome.doc is not None:
            doc = outcome.doc
            if doc["status"] != "timeout":
                await self._db(
                    self.store.put_cached, job.key, doc["engine_version"], render(doc, None)
                )
            self._finish(job, "done", doc, None)
        elif outcome.kind == "timeout":
            doc = await asyncio.to_thread(
                timeout_doc,
                request["latex"],
                request["task"],
                request["locale"],
                request["overrides"],
                self.settings.time_limit_s,
            )
            self._finish(job, "timeout", doc, None)
        else:
            key = ERROR_KEYS.get(outcome.error or "", "service-engine-error")
            self._finish(job, "error", None, key)
        status: str
        if job.doc is not None:
            status = job.doc["status"]
            problem_hash = job.doc["problem"]["hash"]
            if status in UNSOLVED_STATUSES:
                await self._log_unsolved(request, cast(Mapping[str, object], job.doc))
        else:
            status, problem_hash = "error", self._raw_hash(request)
            await self._log_unsolved(request, None)
        log.info(
            "solve hash=%s task=%s status=%s cache=miss queue_ms=%.1f worker_ms=%.1f",
            problem_hash,
            request["task"],
            status,
            outcome.queue_ms,
            outcome.run_ms,
        )

    def _finish(
        self, job: Job, state: JobState, doc: SolutionDoc | None, error_key: str | None
    ) -> None:
        job.state, job.doc, job.error_key = state, doc, error_key
        job.finished = time.monotonic()
        self._in_flight.pop(job.key, None)
        if not job.announced:
            # Nobody was given this job's id: the waiting request(s) hold it.
            self.jobs.pop(job.id, None)

    def _expire(self) -> None:
        """Drop finished jobs older than the TTL, and the oldest finished
        ones beyond ``jobs_retained``."""
        now = time.monotonic()
        finished = [(j.id, j.finished) for j in self.jobs.values() if j.finished is not None]
        excess = len(finished) - self.settings.jobs_retained
        for job_id, ended in finished:  # oldest first (dict order = creation order)
            if excess > 0 or now - ended > self.settings.job_ttl_s:
                self.jobs.pop(job_id, None)
                excess -= 1

    # -- logging and storage ----------------------------------------------------------

    @staticmethod
    def _raw_hash(request: EngineRequest) -> str:
        from incal.pipeline import problem_hash  # noqa: PLC0415 - cheap, already loaded

        return problem_hash(request["task"], None, request["latex"])

    async def _log_unsolved(self, request: EngineRequest, doc: Mapping[str, object] | None) -> None:
        if doc is None:
            problem_hash, status, version, family = (
                self._raw_hash(request),
                "error",
                engine_version(),
                None,
            )
            task = request["task"]
        else:
            problem = cast(Mapping[str, object], doc["problem"])
            problem_hash = str(problem["hash"])
            status = str(doc["status"])
            version = str(doc["engine_version"])
            family_value = problem.get("family")
            family = str(family_value) if family_value is not None else None
            task = str(problem.get("task") or request["task"])
        await self._db(
            self.store.log_unsolved,
            problem_hash=problem_hash,
            task=task,
            family=family,
            latex=request["latex"],
            status=status,
            engine_version=version,
        )

    async def _db[**P, R](self, fn: Callable[P, R], *args: P.args, **kwargs: P.kwargs) -> R | None:
        """Run a store call in a thread; a database error is logged, not
        raised (the solve itself succeeded)."""
        try:
            return await asyncio.to_thread(fn, *args, **kwargs)
        except sqlite3.Error as exc:
            log.warning("database error: %s", type(exc).__name__)
            return None

    # -- shutdown ------------------------------------------------------------------------

    async def close(self) -> None:
        tasks = [j.task for j in self._in_flight.values() if j.task is not None]
        for t in tasks:
            t.cancel()
        await asyncio.gather(*tasks, return_exceptions=True)
        await self.pool.close()
