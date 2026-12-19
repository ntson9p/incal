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

import contextlib
import signal
import threading
import time
from collections.abc import Iterator
from contextlib import contextmanager
from types import FrameType

from incal.oracle.errors import OracleTimeoutError

REPEAT_SECONDS = 0.5
"""After the limit, the alarm fires again at this interval until the block
ends (in case code inside swallows it)."""

_BOUNDARY = frozenset({__file__, contextlib.__file__})
"""Where a repeated alarm is ignored: the code that is already handling the
first one (:func:`time_limit` turning it into :class:`OracleTimeoutError`,
``contextlib`` passing it into the block). Unwinding a deep SymPy stack can
take longer than :data:`REPEAT_SECONDS` on a loaded machine, and a repeat
raised there would escape as a bare ``_Alarm``. The next repeat comes
:data:`REPEAT_SECONDS` later, so a limit is never lost."""


class _Alarm(BaseException):
    """Raised by the alarm handler. A ``BaseException``, so that library
    code that catches ``Exception`` (or ``ValueError``, which
    :class:`OracleTimeoutError` derives from) cannot swallow it: SymPy's
    integrator catches ``ValueError`` in many places and would run on with
    no limit. :func:`time_limit` turns it into :class:`OracleTimeoutError`
    at its own boundary."""

    def __init__(self, token: object) -> None:
        super().__init__("time limit")
        self.token = token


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

    token = object()

    def on_alarm(_signum: int, frame: FrameType | None) -> None:
        if frame is not None and frame.f_code.co_filename in _BOUNDARY:
            return
        raise _Alarm(token)

    previous = signal.signal(signal.SIGALRM, on_alarm)
    start = time.monotonic()
    signal.setitimer(signal.ITIMER_REAL, seconds, REPEAT_SECONDS)
    try:
        yield
    except _Alarm as alarm:
        if alarm.token is not token:
            raise
        raise OracleTimeoutError(f"no answer within {seconds:g} s") from None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
        if outer_delay:
            remaining = outer_delay - (time.monotonic() - start)
            signal.setitimer(signal.ITIMER_REAL, max(remaining, 0.001), REPEAT_SECONDS)


__all__ = ["time_limit"]
