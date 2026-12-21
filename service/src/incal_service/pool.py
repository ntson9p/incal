"""A small pool of warm solver processes with hard limits (ADR-0014).

Design
======

*N* long-lived worker processes ("slots"), each owning one duplex pipe. The
event loop never solves: a job takes an idle worker from an
:class:`asyncio.Queue`, and a pool thread sends the request and waits on
the pipe with ``poll(time_limit)``. When the limit passes, the thread kills
that one process (``SIGKILL``) and the pool starts a replacement in the
background; the job ends as ``timeout``. A worker that dies (crash, out of
memory) is detected the same way (EOF on its pipe) and replaced.

A worker is always killed with the processes it started (:func:`kill_tree`):
the answer engines (FriCAS, Giac, Maxima) run in sessions of their own, and
one killed in the middle of a request would otherwise go on computing, up
to its own CPU limit, after its worker is gone.

Why not the alternatives:

* ``concurrent.futures.ProcessPoolExecutor`` cannot stop one running task;
  killing one of its processes breaks the whole executor
  (``BrokenProcessPool``) and every other in-flight job with it.
* One process per job (forked from a warm ``forkserver``) kills just as
  easily, but pays a fork, a start-up and cache warming on every request
  and gives no place to keep engine caches warm between jobs. Long-lived
  workers answer a request with a single pipe round trip; recycling a
  worker after ``max_jobs_per_worker`` jobs bounds memory growth inside
  SymPy's caches (docs/02 §3) instead.

Start method: ``forkserver`` (default on POSIX) or ``spawn``, never
``fork`` (the API process has threads). With ``forkserver`` the server
preloads the engine and SymPy (:data:`PRELOAD`) once, so a new or
replacement worker costs a fork plus one tiny warm-up solve (~0.1 s)
instead of a fresh interpreter importing SymPy (~0.5 s).

Limits: wall clock per job (parent-side kill), address space per worker
(``RLIMIT_AS``, set by the worker itself; skipped where unsupported), and a
bounded queue: :meth:`WorkerPool.reserve` refuses work once
``size + queue_limit`` jobs are admitted (the API answers 503).
"""

from __future__ import annotations

import asyncio
import contextlib
import logging
import multiprocessing
import os
import signal
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
from multiprocessing.connection import Connection
from multiprocessing.context import ForkServerContext, SpawnContext
from multiprocessing.process import BaseProcess
from typing import Literal

from incal.present.schema import SolutionDoc
from incal_service.config import StartMethod
from incal_service.worker import EngineRequest, SolveFn, engine_solve, worker_main

log = logging.getLogger(__name__)

PRELOAD = ("incal.oracle", "incal_service.worker")
"""Modules the forkserver imports once: SymPy (behind ``incal.oracle``) and
the engine. The API process itself never imports SymPy."""

OutcomeKind = Literal["ok", "timeout", "error", "crashed"]


class PoolSaturatedError(RuntimeError):
    """Every worker is busy and the queue is full."""


class PoolClosedError(RuntimeError):
    """The pool is shutting down."""


class WorkerStartError(RuntimeError):
    """A worker did not become ready."""


@dataclass(frozen=True, slots=True)
class PoolConfig:
    """How many workers, and the limits each job runs under."""

    size: int
    queue_limit: int
    time_limit_s: float
    memory_limit_bytes: int | None
    max_jobs_per_worker: int | None
    start_method: StartMethod
    startup_timeout_s: float


@dataclass(frozen=True, slots=True)
class Outcome:
    """How one job ended. ``error`` is an exception class name or a short
    reason (never a traceback); timings are in milliseconds."""

    kind: OutcomeKind
    doc: SolutionDoc | None = None
    error: str | None = None
    retire: bool = False
    queue_ms: float = 0.0
    run_ms: float = 0.0


@dataclass(slots=True)
class PoolStats:
    """Counters for ``/v1/health``."""

    timeouts: int = 0
    crashes: int = 0
    recycled: int = 0
    replaced: int = 0


def child_pids(pid: int) -> list[int]:
    """Processes whose parent is ``pid``, from ``/proc`` (Linux; an empty
    list where there is no ``/proc``)."""
    found: list[int] = []
    try:
        entries = os.listdir("/proc")
    except OSError:
        return found
    for entry in entries:
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/stat", "rb") as f:
                stat = f.read()
        except OSError:
            continue
        # "pid (comm) state ppid ...": comm may hold spaces and parentheses
        fields = stat[stat.rfind(b")") + 2 :].split()
        if len(fields) > 1 and int(fields[1]) == pid:
            found.append(int(entry))
    return sorted(found)


def kill_tree(process: BaseProcess) -> None:
    """``SIGKILL`` a worker and every process it started.

    The worker is stopped first (``SIGSTOP``): it then starts no new process
    and reaps none, so the ids of its children cannot be reused while they
    are killed. A child that leads its own process group (an answer engine:
    ``start_new_session``) is killed with its group, so the engine's own
    helpers go too; any other child alone. Without ``/proc`` only the worker
    is killed."""
    pid = process.pid
    if pid is None or process.exitcode is not None:
        return
    stop = getattr(signal, "SIGSTOP", None)
    if stop is not None:
        with contextlib.suppress(OSError):
            os.kill(pid, stop)
        for child in child_pids(pid):
            with contextlib.suppress(OSError):
                if os.getpgid(child) == child:
                    os.killpg(child, signal.SIGKILL)
                else:
                    os.kill(child, signal.SIGKILL)
    with contextlib.suppress(Exception):
        process.kill()


class _Worker:
    """Parent-side handle of one worker process. Blocking methods run in
    the pool's threads, never on the event loop."""

    def __init__(self, process: BaseProcess, conn: Connection) -> None:
        self.process = process
        self.conn = conn
        self.pid = process.pid or 0
        self.jobs = 0

    def call(self, request: EngineRequest, time_limit_s: float) -> Outcome:
        """Run one job; kill the process if it overruns."""
        try:
            self.conn.send(request)
            if not self.conn.poll(time_limit_s):
                self.kill()
                return Outcome("timeout", error="timeout", retire=True)
            reply = self.conn.recv()
        except (EOFError, OSError):
            self.kill()
            return Outcome("crashed", error="WorkerDied", retire=True)
        except Exception as exc:  # e.g. an unpicklable reply
            self.kill()
            return Outcome("crashed", error=type(exc).__name__, retire=True)
        if reply[0] == "ok":
            return Outcome("ok", doc=reply[1])
        return Outcome("error", error=str(reply[1]), retire=bool(reply[2]))

    def kill(self) -> None:
        """Stop the process and those it started now (SIGKILL) and reap it."""
        with contextlib.suppress(Exception):
            if self.process.is_alive():
                kill_tree(self.process)
            self.process.join(5)
        with contextlib.suppress(Exception):
            self.conn.close()

    def stop(self, timeout_s: float = 1.0) -> None:
        """Ask an idle worker to exit; kill it if it does not."""
        with contextlib.suppress(Exception):
            self.conn.send(None)
        with contextlib.suppress(Exception):
            self.process.join(timeout_s)
        self.kill()

    def alive(self) -> bool:
        return self.process.is_alive()


def _context(method: StartMethod) -> ForkServerContext | SpawnContext:
    if method == "forkserver":
        ctx = multiprocessing.get_context("forkserver")
        # Global to this process and only read when the server first starts;
        # every pool asks for the same modules, so that is fine.
        ctx.set_forkserver_preload(list(PRELOAD))
        return ctx
    return multiprocessing.get_context("spawn")


class WorkerPool:
    """Warm worker processes, one job each at a time.

    Usage: ``await start()``; per job ``reserve()`` (synchronous, raises
    :class:`PoolSaturatedError`) then exactly one ``await run(request)``;
    ``await close()`` at shutdown.
    """

    def __init__(self, config: PoolConfig, solve_fn: SolveFn = engine_solve) -> None:
        self.config = config
        self.stats = PoolStats()
        self._solve_fn = solve_fn
        self._ctx = _context(config.start_method)
        # One thread per in-flight job plus room for replacements.
        self._threads = ThreadPoolExecutor(
            max_workers=2 * config.size + 2, thread_name_prefix="incal-pool"
        )
        self._idle: asyncio.Queue[_Worker] = asyncio.Queue()
        self._workers: dict[int, _Worker] = {}
        self._admitted = 0
        self._background: set[asyncio.Task[None]] = set()
        self._closed = False
        self.oracles: tuple[tuple[str, str], ...] = ()
        """``(name, version)`` of the answer engines, as the last worker to
        start reported them."""

    # -- state -------------------------------------------------------------

    @property
    def capacity(self) -> int:
        """Jobs admitted at most: one per worker plus the queue."""
        return self.config.size + self.config.queue_limit

    @property
    def in_flight(self) -> int:
        """Jobs admitted and not finished (running or waiting)."""
        return self._admitted

    @property
    def ready(self) -> int:
        """Live workers (idle or busy)."""
        return len(self._workers)

    @property
    def idle(self) -> int:
        return self._idle.qsize()

    def pids(self) -> tuple[int, ...]:
        """Process ids of the live workers, sorted."""
        return tuple(sorted(self._workers))

    # -- lifecycle ---------------------------------------------------------

    async def start(self) -> None:
        """Start every worker and wait until all are warm."""
        loop = asyncio.get_running_loop()
        results = await asyncio.gather(
            *(loop.run_in_executor(self._threads, self._spawn) for _ in range(self.config.size)),
            return_exceptions=True,
        )
        failures = [r for r in results if isinstance(r, BaseException)]
        for r in results:
            if isinstance(r, _Worker):
                self._workers[r.pid] = r
                self._idle.put_nowait(r)
        if failures:
            await self.close()
            raise WorkerStartError(f"{len(failures)} solver worker(s) failed to start")

    async def close(self) -> None:
        """Stop all workers; jobs still running end as ``crashed``."""
        if self._closed:
            return
        self._closed = True
        for task in list(self._background):
            task.cancel()
        idle: list[_Worker] = []
        while not self._idle.empty():
            idle.append(self._idle.get_nowait())
        busy = [w for w in self._workers.values() if w not in idle]
        self._workers.clear()

        def stop_all() -> None:
            for w in busy:
                w.kill()
            for w in idle:
                w.stop()

        loop = asyncio.get_running_loop()
        await loop.run_in_executor(self._threads, stop_all)
        await asyncio.to_thread(self._threads.shutdown, True, cancel_futures=True)

    # -- jobs --------------------------------------------------------------

    def reserve(self) -> None:
        """Admit one job or raise :class:`PoolSaturatedError`; each successful
        call must be followed by exactly one :meth:`run`."""
        if self._closed:
            raise PoolClosedError("the solver pool is shutting down")
        if self._admitted >= self.capacity:
            raise PoolSaturatedError("all solver workers are busy and the queue is full")
        self._admitted += 1

    async def run(self, request: EngineRequest) -> Outcome:
        """Run an admitted job on the next idle worker."""
        loop = asyncio.get_running_loop()
        queued = time.perf_counter()
        try:
            worker = await self._idle.get()
            started = time.perf_counter()
            try:
                outcome = await loop.run_in_executor(
                    self._threads, worker.call, request, self.config.time_limit_s
                )
            except asyncio.CancelledError:
                # The thread still owns the worker: killing the process makes
                # its poll return at once; the worker is then replaced.
                with contextlib.suppress(Exception):
                    kill_tree(worker.process)
                self._retire(worker, "cancelled")
                raise
            self._after(worker, outcome)
            return replace(
                outcome,
                queue_ms=round((started - queued) * 1000, 1),
                run_ms=round((time.perf_counter() - started) * 1000, 1),
            )
        finally:
            self._admitted -= 1

    def _after(self, worker: _Worker, outcome: Outcome) -> None:
        worker.jobs += 1
        limit = self.config.max_jobs_per_worker
        if outcome.kind == "timeout":
            self.stats.timeouts += 1
            self._retire(worker, "timeout")
        elif outcome.kind == "crashed" or outcome.retire or not worker.alive():
            self.stats.crashes += 1
            self._retire(worker, outcome.error or "crashed")
        elif limit and worker.jobs >= limit:
            self.stats.recycled += 1
            self._retire(worker, "recycled", graceful=True)
        elif self._closed:
            self._retire(worker, "closed", graceful=True)
        else:
            self._idle.put_nowait(worker)

    def _retire(self, worker: _Worker, reason: str, *, graceful: bool = False) -> None:
        """Take a worker out of service and start its replacement."""
        self._workers.pop(worker.pid, None)
        log.debug("retiring solver worker pid=%d reason=%s", worker.pid, reason)
        if self._closed:
            with contextlib.suppress(Exception):
                kill_tree(worker.process)
            return
        task = asyncio.get_running_loop().create_task(self._replace(worker, graceful))
        self._background.add(task)
        task.add_done_callback(self._background.discard)

    async def _replace(self, old: _Worker, graceful: bool) -> None:
        loop = asyncio.get_running_loop()
        await loop.run_in_executor(self._threads, old.stop if graceful else old.kill)
        delay = 0.5
        while not self._closed:
            try:
                new = await loop.run_in_executor(self._threads, self._spawn)
            except PoolClosedError:
                return
            except Exception as exc:
                log.error("solver worker failed to start (%s); retrying", type(exc).__name__)
                await asyncio.sleep(delay)
                delay = min(delay * 2, 30.0)
                continue
            if self._closed:  # close() ran while the thread was finishing
                with contextlib.suppress(Exception):
                    kill_tree(new.process)
                return
            self._workers[new.pid] = new
            self._idle.put_nowait(new)
            self.stats.replaced += 1
            return

    def _spawn(self) -> _Worker:
        """Start one worker and wait for its ``ready`` (blocking)."""
        parent, child = self._ctx.Pipe(duplex=True)
        process = self._ctx.Process(
            target=worker_main,
            args=(child, self._solve_fn, self.config.memory_limit_bytes),
            name="incal-solver",
            daemon=True,
        )
        process.start()
        child.close()
        worker = _Worker(process, parent)
        try:
            if not parent.poll(self.config.startup_timeout_s):
                raise WorkerStartError("timed out waiting for the worker")
            message = parent.recv()
        except (EOFError, OSError) as exc:
            worker.kill()
            raise WorkerStartError("the worker exited during start-up") from exc
        except WorkerStartError:
            worker.kill()
            raise
        if message[0] != "ready":
            worker.kill()
            raise WorkerStartError(f"warm-up failed: {message[1]}")
        self.oracles = tuple((str(name), str(version)) for name, version in message[2])
        if self._closed:  # close() ran while this worker was starting
            worker.kill()
            raise PoolClosedError("the solver pool is shutting down")
        return worker
