"""Test-only solve functions, injected with ``create_app(solve_fn=...)``.

They run *inside* the worker processes and wrap the real engine call, so
the service's plumbing (time limits, crashes, memory caps, logging) can be
exercised deterministically. Nothing here is reachable from production
configuration, and the engine is not modified.

Magic inputs (anything else goes to the real engine unchanged):

``SLEEP:<seconds>``  sleep, then solve :data:`REAL`
``STATUS:<status>``  solve :data:`REAL`, then report ``<status>``
``RAISE``            raise inside the worker (an engine bug)
``DIE``              exit the worker process abruptly (a crash)
``ALLOC:<MiB>``      allocate that much memory (hits ``RLIMIT_AS``)
"""

from __future__ import annotations

import os
import time

from incal.present.schema import SolutionDoc, SolutionStatus
from incal_service.worker import WARMUP_REQUEST, EngineRequest, engine_solve

REAL = r"\frac{d}{dx}x^{3}"
SECRET = "do-not-leak-this-detail"


def _real(request: EngineRequest) -> SolutionDoc:
    return engine_solve(
        EngineRequest(
            latex=REAL,
            task=request["task"],
            locale=request["locale"],
            overrides=request["overrides"],
        )
    )


def fake_solve(request: EngineRequest) -> SolutionDoc:
    latex = request["latex"]
    if latex.startswith("SLEEP:"):
        time.sleep(float(latex.split(":", 1)[1]))
        return _real(request)
    if latex.startswith("STATUS:"):
        doc = _real(request)
        doc["status"] = _status(latex.split(":", 1)[1])
        doc["problem"]["input"] = latex
        return doc
    if latex == "RAISE":
        raise RuntimeError(SECRET)
    if latex == "DIE":
        os._exit(3)
    if latex.startswith("ALLOC:"):
        block = bytearray(int(latex.split(":", 1)[1]) * 1024 * 1024)
        block[-1] = 1
        return _real(request)
    return engine_solve(request)


def broken_warmup(request: EngineRequest) -> SolutionDoc:
    """Fails the start-up solve: the pool must refuse to start."""
    if request == WARMUP_REQUEST:
        raise RuntimeError("engine broken")
    return engine_solve(request)


def _status(name: str) -> SolutionStatus:
    statuses: tuple[SolutionStatus, ...] = (
        "full_steps",
        "partial_steps",
        "answer_only",
        "unsolved",
        "invalid_input",
        "timeout",
    )
    for s in statuses:
        if s == name:
            return s
    raise ValueError(name)
