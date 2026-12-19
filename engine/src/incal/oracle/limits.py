"""Wall-clock limits for in-process oracle calls (docs/13 §3.3).

SymPy runs in the worker process, so a slow ``integrate`` (Risch, Meijer G)
cannot be killed like an engine subprocess. :func:`time_limit` interrupts it
with ``SIGALRM`` instead. Signals only reach the main thread; elsewhere (and
on platforms without ``setitimer``) the limit is not enforced and the
caller's own process limits (the service's worker pool) apply.

Limits nest: an inner limit never extends an outer one, and the outer timer
is restored when the inner block ends.
"""

from __future__ import annotations

import signal
import threading
import time
from collections.abc import Iterator
from contextlib import contextmanager
from types import FrameType

from incal.oracle.errors import OracleTimeoutError


def _enforceable() -> bool:
    return hasattr(signal, "setitimer") and threading.current_thread() is threading.main_thread()


@contextmanager
def time_limit(seconds: float) -> Iterator[None]:
    """Raise :class:`OracleTimeoutError` inside the block after ``seconds``."""
    if not _enforceable():
        yield
        return
    outer_delay, _ = signal.getitimer(signal.ITIMER_REAL)
    if outer_delay and outer_delay <= seconds:
        yield  # an outer limit ends sooner: it applies
        return

    def on_alarm(_signum: int, _frame: FrameType | None) -> None:
        raise OracleTimeoutError(f"no answer within {seconds:g} s")

    previous = signal.signal(signal.SIGALRM, on_alarm)
    start = time.monotonic()
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
        if outer_delay:
            remaining = outer_delay - (time.monotonic() - start)
            signal.setitimer(signal.ITIMER_REAL, max(remaining, 0.001))


__all__ = ["time_limit"]
