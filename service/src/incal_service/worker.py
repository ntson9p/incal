"""The solver worker process (child side of :mod:`incal_service.pool`).

The ``forkserver`` preloads this module and ``incal.oracle`` (SymPy), so
every worker forked from it starts with the engine imported. A worker then
caps its address space, runs one tiny solve to warm the engine's lazy
caches and reports ``ready``; after that it answers one request at a time
over its pipe until told to stop. Importing this module does *not* load
SymPy: the API process imports it for the request types.

Protocol (pickled tuples over a duplex :class:`multiprocessing.Pipe`):

* child → parent at start: ``("ready", pid)`` or ``("failed", error_name)``;
* parent → child: an :class:`EngineRequest`, or ``None`` to stop;
* child → parent: ``("ok", solution_doc)`` or
  ``("error", error_name, fatal)``. Only the exception's *class name*
  crosses the pipe, never a traceback or the input. ``fatal`` means the
  worker exits after replying (``MemoryError``: its heap is suspect).

Nothing here may talk to the network or call a model (CLAUDE.md).
"""

from __future__ import annotations

import inspect
import os
import signal
from collections.abc import Callable
from functools import cache
from multiprocessing.connection import Connection
from typing import Any, TypedDict

from incal.pipeline import solve
from incal.present.schema import SolutionDoc


class EngineRequest(TypedDict):
    """Exactly what is passed to the engine; also the cache key's content."""

    latex: str
    task: str
    locale: str
    overrides: dict[str, str]


SolveFn = Callable[[EngineRequest], SolutionDoc]
"""A picklable top-level function run inside the worker. Production uses
:func:`engine_solve`; tests inject fakes through ``create_app``."""

WARMUP_REQUEST = EngineRequest(latex=r"\frac{d}{dx}x^{2}", task="auto", locale="en", overrides={})
"""The tiny problem each worker solves before reporting ready."""


@cache
def engine_accepts(parameter: str) -> bool:
    """Whether ``incal.pipeline.solve`` takes the keyword ``parameter``."""
    try:
        return parameter in inspect.signature(solve).parameters
    except (TypeError, ValueError):  # pragma: no cover - builtins only
        return False


def engine_solve(request: EngineRequest) -> SolutionDoc:
    """Solve with the engine; timings are always measured (the service
    strips them unless the client asked)."""
    kwargs: dict[str, Any] = {}
    # TODO(engine): pass `overrides` unconditionally once incal.pipeline.solve
    # takes it (the API rejects non-empty overrides while it does not).
    if request["overrides"] and engine_accepts("overrides"):
        kwargs["overrides"] = dict(request["overrides"])
    return solve(request["latex"], request["task"], request["locale"], timings=True, **kwargs)


def limit_memory(limit_bytes: int | None) -> bool:
    """Cap this process's address space (``RLIMIT_AS``); False where the
    platform cannot (no ``resource`` module, or the call is refused)."""
    if not limit_bytes:
        return False
    try:
        import resource  # noqa: PLC0415 - POSIX only
    except ImportError:  # pragma: no cover - Windows
        return False
    try:
        _soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        soft = limit_bytes if hard == resource.RLIM_INFINITY else min(limit_bytes, hard)
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))
    except (ValueError, OSError):  # pragma: no cover - refused by the platform
        return False
    return True


def worker_main(conn: Connection, solve_fn: SolveFn, memory_limit: int | None) -> None:
    """Entry point of a worker process."""
    # Ctrl-C reaches the whole process group; the parent decides when its
    # workers stop, so a terminal interrupt must not kill a solve midway.
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    limit_memory(memory_limit)
    try:
        solve_fn(WARMUP_REQUEST)
    except Exception as exc:
        conn.send(("failed", type(exc).__name__))
        return
    conn.send(("ready", os.getpid()))
    while True:
        try:
            request = conn.recv()
        except (EOFError, OSError):
            return
        if request is None:
            return
        reply: tuple[str, Any] | tuple[str, str, bool]
        fatal = False
        try:
            reply = ("ok", solve_fn(request))
        except MemoryError:
            fatal = True
            reply = ("error", "MemoryError", fatal)
        except Exception as exc:
            reply = ("error", type(exc).__name__, fatal)
        try:
            conn.send(reply)
        except Exception:  # unpicklable result or broken pipe: let the parent see EOF
            return
        if fatal:
            return
