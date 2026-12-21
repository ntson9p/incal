"""Warm subprocess pools for the answer engines (docs/13 §3.3, ADR-0012).

Each engine (Giac, Maxima, FriCAS) runs as a separate program behind pipes:
GPL code is never linked into ``incal``, and crashes and hangs stay outside
the worker.

* **One problem per process at a time.** A :class:`ProcessPool` hands out
  started processes (default: one per engine) and starts replacements in
  the background, so a problem normally finds a warm process.
* **Framing.** Every request (and the start-up script) gets fresh random
  :class:`Markers`. The engine prints ``<<incal:NONCE:begin>>`` before its
  work and ``<<incal:NONCE:end>>`` after it; only the text between the two
  belongs to the request. Adapters print the markers *assembled at run
  time* (``"<<incal:" + "NONCE:end>>"``), so an engine that echoes its
  input never shows a complete marker, and banners, prompts, warnings or
  stale output of an earlier request can never be read as an answer.
  Payloads are emitted in short tagged lines (:meth:`Markers.line`) and
  joined by :func:`payload`, so no engine's line wrapping can split them.
* **Hard limits.** Processes start in a new session (their own process
  group) under ``/bin/sh -c 'ulimit -v …; ulimit -t …; exec …'``: a memory
  budget (default 2 GiB) and a CPU-time limit for the life of the process.
  The budget is an address-space limit, except for an engine that reserves
  its heap at start-up (FriCAS 1.3.12, built with GCL 2.7, reserves 6.5 GB
  and aborts under a smaller limit): its process group's resident memory is
  checked while it works, and the group is killed when it goes over. A
  request that passes its wall-clock deadline kills the whole process
  group. Engines run with a private, empty ``HOME`` (no user init files) in
  the C locale.
* **Recycling.** A process is replaced after ``max_problems`` problems and
  after any timeout, cancellation or error: Maxima's ``assume`` facts and
  FriCAS's workspace would otherwise leak into the next problem.

Only :mod:`subprocess`, :mod:`os` and :mod:`select` are used — no network.
"""

from __future__ import annotations

import contextlib
import os
import re
import secrets
import select
import shlex
import shutil
import signal
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable
from dataclasses import dataclass

DEFAULT_MEMORY_BYTES = 2 * 1024**3
"""Memory budget of an engine process: its address-space limit
(``RLIMIT_AS``), or the resident memory of its process group where
:attr:`ProcessSpec.address_limit` is false."""
MEMORY_CHECK_SECONDS = 0.2
"""How often the resident memory of such an engine is measured while it
works (also during start-up)."""
DEFAULT_CPU_SECONDS = 1200
"""CPU-time limit over the life of a process (``RLIMIT_CPU``); recycling
after ``max_problems`` keeps a healthy process far below it."""
DEFAULT_MAX_PROBLEMS = 25
DEFAULT_START_SECONDS = 30.0
OUTPUT_LIMIT = 16 * 1024 * 1024
"""More output than this for one request means the engine is misbehaving."""
CHUNK = 150
"""Payload characters per tagged line (well under every engine's line width)."""
_POLL = 0.05


class ProcessError(Exception):
    """A request could not be completed."""

    def __init__(self, message: str, output: str = "") -> None:
        super().__init__(message)
        self.output = output


class ProcessUnavailableError(ProcessError):
    """The engine is not installed, did not start, or the pool is closed."""


class ProcessTimeoutError(ProcessError):
    """The deadline passed (the process was killed)."""


class ProcessCancelledError(ProcessError):
    """The caller cancelled the request (the process was killed)."""


class ProcessDiedError(ProcessError):
    """The process exited, broke the protocol or produced too much output."""


class ProcessMemoryError(ProcessDiedError):
    """The process group went over its resident-memory budget (it was
    killed)."""


@dataclass(frozen=True)
class Markers:
    """The framing strings of one request."""

    nonce: str

    @staticmethod
    def fresh() -> Markers:
        """New random markers (never derived from the problem)."""
        return Markers(secrets.token_hex(8))

    @property
    def begin(self) -> str:
        """Printed by the engine before the request's work."""
        return f"<<incal:{self.nonce}:begin>>"

    @property
    def end(self) -> str:
        """Printed by the engine after the request's work."""
        return f"<<incal:{self.nonce}:end>>"

    @property
    def head(self) -> str:
        """The first half of every marker (scripts concatenate the halves)."""
        return "<<incal:"

    def tail(self, tag: str) -> str:
        """The second half of the marker ``tag`` (``begin``, ``end``)."""
        return f"{self.nonce}:{tag}>>"

    @property
    def prefix(self) -> str:
        """Start of a tagged payload line (``prefix + tag + ":" + text + suffix``)."""
        return f"<<incal:{self.nonce}:"

    @property
    def suffix(self) -> str:
        """End of a tagged payload line."""
        return f":{self.nonce}>>"

    def line(self, tag: str, text: str) -> str:
        """One tagged line, as the engine prints it."""
        return f"{self.prefix}{tag}:{text}{self.suffix}"


def tagged(markers: Markers, text: str) -> dict[str, str]:
    """All tagged lines in ``text``: ``{tag: content}`` (a later line with
    the same tag replaces an earlier one)."""
    pattern = re.compile(
        re.escape(markers.prefix) + r"([A-Za-z0-9_]+):(.*)" + re.escape(markers.suffix)
    )
    found: dict[str, str] = {}
    for line in text.splitlines():
        m = pattern.search(line)
        if m is not None:
            found[m.group(1)] = m.group(2)
    return found


def payload(markers: Markers, text: str, name: str) -> str | None:
    """Reassemble the payload ``name`` that the engine emitted as a
    ``{name}len`` line plus ``{name}{offset}`` chunks of :data:`CHUNK`
    characters. ``None`` if it is missing or incomplete."""
    lines = tagged(markers, text)
    length_text = lines.get(f"{name}len")
    if length_text is None or not length_text.strip().isdigit():
        return None
    length = int(length_text.strip())
    parts: list[str] = []
    for offset in range(0, length, CHUNK):
        chunk = lines.get(f"{name}{offset}")
        if chunk is None:
            return None
        parts.append(chunk)
    out = "".join(parts)
    return out if len(out) == length else None


@dataclass(frozen=True)
class ProcessSpec:
    """How to start one engine and keep it healthy."""

    name: str
    argv: tuple[str, ...]
    """The engine's command line; ``argv[0]`` is looked up on ``PATH``."""
    init: Callable[[Markers], str]
    """The start-up script; it must print the begin and end markers."""
    memory_bytes: int | None = DEFAULT_MEMORY_BYTES
    address_limit: bool = True
    """Enforce ``memory_bytes`` as an address-space limit. When false, the
    engine runs with the soft address-space limit raised to the hard one
    (a service worker's own cap is not passed on), and the resident memory
    of its process group is held to ``memory_bytes`` instead: FriCAS 1.3.12
    (GCL 2.7.1) reserves 6.5 GB of address space for 58 MB of resident
    memory, and aborts under a 4 GiB address-space limit."""
    cpu_seconds: int | None = DEFAULT_CPU_SECONDS
    max_problems: int = DEFAULT_MAX_PROBLEMS
    start_seconds: float = DEFAULT_START_SECONDS

    @property
    def watched(self) -> bool:
        """The budget is held on resident memory (checked while waiting)."""
        return self.memory_bytes is not None and not self.address_limit

    def executable(self) -> str | None:
        """The absolute path of the engine binary, or None if not installed."""
        return shutil.which(self.argv[0])


class EngineProcess:
    """One running engine process."""

    def __init__(self, spec: ProcessSpec) -> None:
        self.spec = spec
        self.problems = 0
        self.startup = ""
        """The start-up transcript (between the start-up markers)."""
        self.startup_markers = Markers("")
        """The markers of the start-up script (for its tagged lines)."""
        self._proc: subprocess.Popen[bytes] | None = None
        self._home: str | None = None
        self._buffer = bytearray()

    @property
    def alive(self) -> bool:
        """True while the process runs."""
        return self._proc is not None and self._proc.poll() is None

    @property
    def pid(self) -> int | None:
        """The process id (also its process group id)."""
        return None if self._proc is None else self._proc.pid

    def start(self, deadline: float) -> str:
        """Start the process and run the start-up script; returns its
        transcript."""
        exe = self.spec.executable()
        if exe is None:
            raise ProcessUnavailableError(f"{self.spec.argv[0]} is not installed")
        self._home = tempfile.mkdtemp(prefix=f"incal-{self.spec.name}-")
        limits = []
        if self.spec.memory_bytes is not None and self.spec.address_limit:
            limits.append(f"ulimit -v {max(1, self.spec.memory_bytes // 1024)}")
        elif not self.spec.address_limit:
            limits.append('{ ulimit -S -v "$(ulimit -H -v)" || true; }')
        if self.spec.cpu_seconds is not None:
            limits.append(f"ulimit -t {max(1, self.spec.cpu_seconds)}")
        shell = " && ".join([*limits, 'exec "$@"'])
        env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": self._home,
            "TMPDIR": self._home,
            "LANG": "C",
            "LC_ALL": "C",
        }
        argv = ["/bin/sh", "-c", shell, f"incal-{self.spec.name}", exe, *self.spec.argv[1:]]
        try:
            self._proc = subprocess.Popen(
                argv,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                cwd=self._home,
                env=env,
                start_new_session=True,
                close_fds=True,
            )
        except OSError as err:
            self.kill()
            raise ProcessUnavailableError(f"cannot start {shlex.join(argv[4:])}: {err}") from err
        assert self._proc.stdin is not None and self._proc.stdout is not None
        os.set_blocking(self._proc.stdin.fileno(), False)
        os.set_blocking(self._proc.stdout.fileno(), False)
        markers = Markers.fresh()
        try:
            self.startup = self._exchange(self.spec.init, deadline, None, markers)
            self.startup_markers = markers
        except ProcessError as err:
            self.kill()
            raise ProcessUnavailableError(
                f"{self.spec.name} did not start: {err}", err.output
            ) from err
        return self.startup

    def run(
        self,
        script: Callable[[Markers], str],
        deadline: float,
        cancel: threading.Event | None = None,
    ) -> tuple[Markers, str]:
        """Send one request; return its markers and transcript. On timeout,
        cancellation or a broken process the process is killed and a
        :class:`ProcessError` raised."""
        if not self.alive:
            raise ProcessDiedError(f"{self.spec.name} is not running")
        self.problems += 1
        markers = Markers.fresh()
        try:
            text = self._exchange(script, deadline, cancel, markers)
        except ProcessError:
            self.kill()
            raise
        return markers, text

    def _exchange(
        self,
        script: Callable[[Markers], str],
        deadline: float,
        cancel: threading.Event | None,
        markers: Markers,
    ) -> str:
        proc = self._proc
        assert proc is not None and proc.stdin is not None and proc.stdout is not None
        pending = script(markers).encode()
        self._drain(proc.stdout.fileno())
        self._buffer.clear()
        end = markers.end.encode()
        out_fd, in_fd = proc.stdout.fileno(), proc.stdin.fileno()
        check_at = time.monotonic()
        while end not in self._buffer:
            now = time.monotonic()
            if now >= deadline:
                raise ProcessTimeoutError("no answer before the deadline", self._text())
            if cancel is not None and cancel.is_set():
                raise ProcessCancelledError("cancelled", self._text())
            if self.spec.watched and now >= check_at:
                check_at = now + MEMORY_CHECK_SECONDS
                self._check_memory(proc.pid)
            writers = [in_fd] if pending else []
            try:
                readable, writable, _ = select.select(
                    [out_fd], writers, [], min(_POLL, deadline - now)
                )
                if writable:
                    pending = pending[os.write(in_fd, pending[:65536]) :]
                data = os.read(out_fd, 65536) if readable else None
            except BlockingIOError:
                continue
            except OSError as err:  # a broken pipe, or the pool was closed
                raise ProcessDiedError(f"the engine stopped ({err})", self._text()) from err
            if data == b"":
                raise ProcessDiedError("the engine exited", self._text())
            if data:
                self._buffer.extend(data)
                if len(self._buffer) > OUTPUT_LIMIT:
                    raise ProcessDiedError("too much output", self._text()[-2000:])
        text = self._text()
        begin = text.find(markers.begin)
        if begin < 0:
            raise ProcessDiedError("the engine skipped the begin marker", text)
        stop = text.find(markers.end, begin)
        return text[begin + len(markers.begin) : stop]

    def _text(self) -> str:
        return self._buffer.decode("utf-8", errors="replace")

    def _check_memory(self, group: int) -> None:
        budget = self.spec.memory_bytes
        assert budget is not None
        used = group_resident_bytes(group)
        if used > budget:
            raise ProcessMemoryError(
                f"the engine used {used // 2**20} MiB of memory"
                f" (its budget is {budget // 2**20} MiB)",
                self._text(),
            )

    def _drain(self, fd: int) -> None:
        """Discard output left over from an earlier request."""
        while True:
            readable, _, _ = select.select([fd], [], [], 0)
            if not readable:
                return
            try:
                data = os.read(fd, 65536)
            except BlockingIOError:
                return
            if not data:
                return

    def terminate(self) -> None:
        """Send SIGKILL to the whole process group (the thread that uses the
        process sees it exit and cleans up)."""
        proc = self._proc
        if proc is not None:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(proc.pid, signal.SIGKILL)

    def kill(self) -> None:
        """Kill the whole process group and remove the private home."""
        proc, self._proc = self._proc, None
        if proc is not None:
            with contextlib.suppress(ProcessLookupError, PermissionError):
                os.killpg(proc.pid, signal.SIGKILL)
            with contextlib.suppress(subprocess.TimeoutExpired):
                proc.wait(timeout=5)
            for stream in (proc.stdin, proc.stdout):
                if stream is not None:
                    with contextlib.suppress(OSError):
                        stream.close()
        if self._home is not None:
            shutil.rmtree(self._home, ignore_errors=True)
            self._home = None


def group_resident_bytes(group: int) -> int:
    """The resident memory of every process in a process group (from
    ``/proc``; 0 where it is not available)."""
    page = os.sysconf("SC_PAGE_SIZE")
    total = 0
    try:
        entries = os.listdir("/proc")
    except OSError:
        return 0
    for entry in entries:
        if not entry.isdigit():
            continue
        try:
            with open(f"/proc/{entry}/stat", "rb") as f:
                fields = f.read().rsplit(b")", 1)[1].split()
            if int(fields[2]) != group:  # state, ppid, pgrp, ...
                continue
            with open(f"/proc/{entry}/statm", "rb") as f:
                total += int(f.read().split()[1]) * page
        except (OSError, IndexError, ValueError):
            continue  # gone meanwhile, or not ours to read
    return total


class ProcessPool:
    """Started processes of one engine, handed out one problem at a time.

    Processes are always started in the background: a request that finds
    no idle process waits for one until its deadline, and a start that
    outlasts that deadline still completes for the next request (a cold
    FriCAS takes longer than a short budget)."""

    def __init__(self, spec: ProcessSpec, size: int = 1) -> None:
        if size < 1:
            raise ValueError("a pool has at least one process")
        self.spec = spec
        self.size = size
        self._idle: list[EngineProcess] = []
        self._live = 0
        """Processes started or starting (idle, busy or in start-up)."""
        self._closed = False
        self._cond = threading.Condition()
        self._all: list[EngineProcess] = []
        self._failures = 0
        self._last_failure = ProcessUnavailableError(f"{spec.name} did not start")

    def acquire(self, deadline: float, cancel: threading.Event | None = None) -> EngineProcess:
        """A started process for one problem (blocks until one is free, or
        raises when a start fails, the deadline passes or ``cancel`` is set)."""
        with self._cond:
            failures = self._failures
            while True:
                if self._closed:
                    raise ProcessUnavailableError("the pool is closed")
                while self._idle:
                    proc = self._idle.pop()
                    if proc.alive:
                        return proc
                    self._forget_locked(proc)  # it died while idle
                    proc.kill()
                if self._failures != failures:
                    raise self._last_failure
                if self._live < self.size:
                    self._spawn_locked()
                now = time.monotonic()
                if now >= deadline:
                    raise ProcessTimeoutError(f"no {self.spec.name} process was ready in time")
                if cancel is not None and cancel.is_set():
                    raise ProcessCancelledError("cancelled")
                self._cond.wait(min(_POLL, deadline - now))

    def _spawn_locked(self) -> None:
        """Start one process in a background thread (the lock is held)."""
        self._live += 1
        proc = EngineProcess(self.spec)
        self._all.append(proc)

        def run() -> None:
            try:
                proc.start(time.monotonic() + self.spec.start_seconds)
            except ProcessError as err:
                with self._cond:
                    self._forget_locked(proc)
                    self._failures += 1
                    self._last_failure = ProcessUnavailableError(str(err), err.output)
                    self._cond.notify_all()
                return
            with self._cond:
                if not self._closed:
                    self._idle.append(proc)
                    self._cond.notify_all()
                    return
                self._forget_locked(proc)
            proc.kill()

        threading.Thread(target=run, name=f"incal-{self.spec.name}-start", daemon=True).start()

    def _forget_locked(self, proc: EngineProcess) -> None:
        if proc in self._all:
            self._all.remove(proc)
            self._live -= 1

    def release(self, proc: EngineProcess, *, recycle: bool = False) -> None:
        """Return a process after a problem; kill it (and start a
        replacement in the background) when it must be recycled."""
        retire = recycle or not proc.alive or proc.problems >= self.spec.max_problems
        with self._cond:
            if not retire and not self._closed:
                self._idle.append(proc)
                self._cond.notify_all()
                return
            self._forget_locked(proc)
            self._cond.notify_all()
        proc.kill()
        self.warm()

    def warm(self) -> None:
        """Start processes in the background until the pool is full."""
        with self._cond:
            while not self._closed and self._live < self.size:
                self._spawn_locked()

    def close(self) -> None:
        """Kill every process of the pool; later requests are refused.
        Busy and starting processes are killed too (their threads see the
        exit and clean up)."""
        with self._cond:
            self._closed = True
            busy = [p for p in self._all if p not in self._idle]
            idle = list(self._idle)
            self._all.clear()
            self._idle.clear()
            self._live = 0
            self._cond.notify_all()
        for proc in busy:
            proc.terminate()
        for proc in idle:
            proc.kill()


__all__ = [
    "CHUNK",
    "DEFAULT_CPU_SECONDS",
    "DEFAULT_MAX_PROBLEMS",
    "DEFAULT_MEMORY_BYTES",
    "MEMORY_CHECK_SECONDS",
    "EngineProcess",
    "Markers",
    "ProcessCancelledError",
    "ProcessDiedError",
    "ProcessError",
    "ProcessMemoryError",
    "ProcessPool",
    "ProcessSpec",
    "ProcessTimeoutError",
    "ProcessUnavailableError",
    "group_resident_bytes",
    "payload",
    "tagged",
]
