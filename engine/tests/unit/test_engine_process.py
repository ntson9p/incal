"""The process layer of the oracle portfolio (docs/13 §3.3): framing,
hard limits, recycling and the pool, with ``/bin/sh`` standing in for an
engine (no CAS is needed), and :class:`ProcessEngine` on top of it.
"""

from __future__ import annotations

import os
import re
import resource
import shutil
import signal
import sys
import threading
import time
from collections.abc import Callable, Mapping
from pathlib import Path

import pytest

from incal.ir.build import sym
from incal.ir.nodes import Apply, Int, Mul, Sym
from incal.oracle.engine import Candidate, NoAnswer, Task, TaskId
from incal.oracle.engines import process
from incal.oracle.engines.base import Outcome, PrintError, ProcessEngine
from incal.oracle.engines.fricas import FricasEngine
from incal.oracle.engines.giac import GiacEngine
from incal.oracle.engines.maxima import DIALECT as MAXIMA
from incal.oracle.engines.maxima import MaximaEngine
from incal.oracle.engines.portfolio import STRAGGLER_SECONDS, Portfolio
from incal.oracle.engines.process import (
    EngineProcess,
    Markers,
    ProcessCancelledError,
    ProcessDiedError,
    ProcessMemoryError,
    ProcessPool,
    ProcessSpec,
    ProcessTimeoutError,
    ProcessUnavailableError,
    group_resident_bytes,
    payload,
    tagged,
)
from incal.oracle.engines.syntax import Dialect, Reader, ReadError

pytestmark = pytest.mark.skipif(shutil.which("sh") is None, reason="needs /bin/sh")

x = sym("x")


def echo(m: Markers, tag: str) -> str:
    """A shell line printing a marker in two halves (as the adapters do)."""
    return f"printf '%s%s\\n' '{m.head}' '{m.tail(tag)}'"


def emit(m: Markers, name: str, text: str) -> str:
    """Shell lines emitting a one-chunk payload."""
    return "\n".join(
        [
            f"printf '%s%s\\n' '{m.head}' '{m.nonce}:{name}len:{len(text)}{m.suffix}'",
            f"printf '%s%s\\n' '{m.head}' '{m.nonce}:{name}0:{text}{m.suffix}'",
        ]
    )


def sh(body: str | Callable[[Markers], str]) -> Callable[[Markers], str]:
    """A request script: begin marker, ``body``, end marker."""

    def script(m: Markers) -> str:
        inner = body(m) if callable(body) else body
        return "\n".join([echo(m, "begin"), inner, echo(m, "end"), ""])

    return script


def spec(**kw: object) -> ProcessSpec:
    defaults: dict[str, object] = {
        "name": "sh",
        "argv": ("sh",),
        "init": sh(lambda m: f"printf '%s%s\\n' '{m.head}' '{m.nonce}:version:sh 1{m.suffix}'"),
        "start_seconds": 10.0,
    }
    defaults.update(kw)
    return ProcessSpec(**defaults)  # type: ignore[arg-type]


def started(**kw: object) -> EngineProcess:
    proc = EngineProcess(spec(**kw))
    proc.start(time.monotonic() + 10)
    return proc


def soon(seconds: float = 10.0) -> float:
    return time.monotonic() + seconds


def gone(pid: int) -> bool:
    """The process no longer runs (it may stay a zombie if nobody reaps it)."""
    try:
        state = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
    except (FileNotFoundError, ProcessLookupError):
        return True
    return state in ("Z", "X")


def wait_until(check: Callable[[], bool], seconds: float = 5.0) -> bool:
    end = time.monotonic() + seconds
    while time.monotonic() < end:
        if check():
            return True
        time.sleep(0.02)
    return check()


# -- one process ------------------------------------------------------------------------------
def test_start_runs_the_init_script() -> None:
    proc = started()
    try:
        assert proc.alive and proc.pid is not None
        assert tagged(proc.startup_markers, proc.startup) == {"version": "sh 1"}
    finally:
        proc.kill()
    assert not proc.alive


def test_run_returns_the_text_between_the_markers() -> None:
    proc = started()
    try:
        markers, text = proc.run(sh(lambda m: emit(m, "a", "x+1") + "\necho hello"), soon())
        assert "hello" in text and payload(markers, text, "a") == "x+1"
        assert markers.begin not in text and markers.end not in text
        assert proc.problems == 1
        _, text = proc.run(sh("seq 1 20000"), soon())  # more than one pipe buffer
        assert text.split()[-1] == "20000"
    finally:
        proc.kill()


def test_stale_output_is_never_read_as_an_answer() -> None:
    proc = started()
    try:
        # output after the end marker belongs to no request
        proc.run(lambda m: sh("echo first")(m) + "sleep 0.1; echo stale\n", soon())
        _, text = proc.run(sh("echo second"), soon())
        assert "stale" not in text and "second" in text
    finally:
        proc.kill()


def test_a_request_past_its_deadline_kills_the_process_group() -> None:
    proc = started()
    start = time.monotonic()
    with pytest.raises(ProcessTimeoutError) as err:
        proc.run(sh('sleep 60 & echo "child=$!"; sleep 60'), time.monotonic() + 0.5)
    assert time.monotonic() - start < 5
    assert not proc.alive
    child = int(re.search(r"child=(\d+)", err.value.output).group(1))  # type: ignore[union-attr]
    assert wait_until(lambda: gone(child))  # the engine's own children die too


def test_cancel_kills_the_process() -> None:
    proc = started()
    cancel = threading.Event()
    threading.Timer(0.2, cancel.set).start()
    with pytest.raises(ProcessCancelledError):
        proc.run(sh("sleep 60"), soon(), cancel)
    assert not proc.alive


def test_an_exit_or_a_broken_protocol_is_a_died_error() -> None:
    proc = started()
    with pytest.raises(ProcessDiedError, match="exited"):
        proc.run(sh("exit 3"), soon())
    assert not proc.alive
    with pytest.raises(ProcessDiedError, match="not running"):
        proc.run(sh("echo"), soon())
    proc = started()
    with pytest.raises(ProcessDiedError, match="begin marker"):
        proc.run(lambda m: echo(m, "end") + "\n", soon())
    assert not proc.alive


def test_too_much_output_is_refused(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(process, "OUTPUT_LIMIT", 10_000)
    proc = started()
    with pytest.raises(ProcessDiedError, match="too much output"):
        proc.run(sh("seq 1 100000"), soon())
    assert not proc.alive


def test_limits_and_private_home() -> None:
    proc = started(memory_bytes=512 * 1024**2, cpu_seconds=77)
    try:
        _, text = proc.run(sh('ulimit -v; ulimit -t; echo "home=$HOME"; echo "lc=$LC_ALL"'), soon())
        lines = text.split()
        assert lines[:2] == [str(512 * 1024), "77"]
        home = lines[2].removeprefix("home=")
        assert os.path.isdir(home) and "incal-sh-" in home
        assert lines[3] == "lc=C"
    finally:
        proc.kill()
    assert not os.path.exists(home)


def test_a_resident_budget_in_place_of_an_address_space_limit() -> None:
    """An engine that reserves its heap at start-up (FriCAS 1.3.12, GCL 2.7)
    gets no address-space limit, not even one inherited from its caller (a
    service worker caps its own); its process group's resident memory is
    held to the budget instead, and the whole group is killed over it."""
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    cap = 64 * 1024**3  # far above what this process uses
    if hard != resource.RLIM_INFINITY:
        cap = min(cap, hard)
    resource.setrlimit(resource.RLIMIT_AS, (cap, hard))
    try:
        proc = started(memory_bytes=64 * 1024**2, address_limit=False)
    finally:
        resource.setrlimit(resource.RLIMIT_AS, (soft, hard))
    try:
        _, text = proc.run(sh("ulimit -S -v; ulimit -H -v"), soon())
        soft_kib, hard_kib = text.split()
        assert soft_kib == hard_kib
        hog = f'"{sys.executable}" -c "b = b\'x\' * (256 * 2**20); import time; time.sleep(60)"'
        start = time.monotonic()
        with pytest.raises(ProcessMemoryError, match="budget is 64 MiB") as err:
            proc.run(sh(f'{hog} & echo "child=$!"; wait'), soon(30))
        assert time.monotonic() - start < 15
        assert not proc.alive
        child = int(re.search(r"child=(\d+)", err.value.output).group(1))  # type: ignore[union-attr]
        assert wait_until(lambda: gone(child))  # the group went, not only the shell
    finally:
        proc.kill()


def test_group_resident_bytes() -> None:
    own = int(Path("/proc/self/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
    assert group_resident_bytes(os.getpgid(0)) >= own
    assert group_resident_bytes(-1) == 0  # no such group


def test_only_fricas_runs_without_an_address_space_limit() -> None:
    assert FricasEngine().spec.address_limit is False
    assert GiacEngine().spec.address_limit is True
    assert MaximaEngine().spec.address_limit is True
    assert FricasEngine().spec.watched and not GiacEngine().spec.watched


def test_not_installed_and_failed_start() -> None:
    with pytest.raises(ProcessUnavailableError, match="not installed"):
        EngineProcess(spec(argv=("incal-no-such-engine",))).start(soon())
    with pytest.raises(ProcessUnavailableError, match="did not start"):
        EngineProcess(spec(init=lambda m: "exit 1\n")).start(soon())
    assert spec(argv=("incal-no-such-engine",)).executable() is None


# -- the pool ------------------------------------------------------------------------------------
def test_pool_reuses_and_recycles() -> None:
    pool = ProcessPool(spec(max_problems=2))
    try:
        first = pool.acquire(soon())
        first.run(sh("echo"), soon())
        pid = first.pid
        pool.release(first)
        again = pool.acquire(soon())
        assert again.pid == pid  # warm: the same process
        again.run(sh("echo"), soon())
        pool.release(again)  # its second problem: retired
        assert wait_until(lambda: gone(pid))  # type: ignore[arg-type]
        fresh = pool.acquire(soon())
        assert fresh.pid != pid
        pool.release(fresh, recycle=True)  # after an error: retired at once
        assert wait_until(lambda: gone(fresh.pid))  # type: ignore[arg-type]
        assert pool.acquire(soon()).pid not in (pid, fresh.pid)
    finally:
        pool.close()


def test_pool_waits_for_a_free_process() -> None:
    pool = ProcessPool(spec())
    try:
        busy = pool.acquire(soon())
        with pytest.raises(ProcessTimeoutError):
            pool.acquire(time.monotonic() + 0.2)
        cancel = threading.Event()
        cancel.set()
        with pytest.raises(ProcessCancelledError):
            pool.acquire(soon(), cancel)
        threading.Timer(0.2, pool.release, (busy,)).start()
        assert pool.acquire(soon()) is busy
    finally:
        pool.close()


def test_pool_of_two() -> None:
    pool = ProcessPool(spec(), size=2)
    try:
        a, b = pool.acquire(soon()), pool.acquire(soon())
        assert a is not b and a.alive and b.alive
    finally:
        pool.close()
    with pytest.raises(ValueError, match="at least one"):
        ProcessPool(spec(), size=0)


def test_pool_warm_and_dead_idle_processes() -> None:
    pool = ProcessPool(spec())
    try:
        pool.warm()
        proc = pool.acquire(soon())
        pool.release(proc)
        assert proc.pid is not None
        os.killpg(proc.pid, signal.SIGKILL)  # it dies while idle
        assert wait_until(lambda: not proc.alive)
        other = pool.acquire(soon())
        assert other is not proc and other.alive
    finally:
        pool.close()


def test_pool_start_failure_and_close() -> None:
    broken = ProcessPool(spec(init=lambda m: "exit 1\n"))
    with pytest.raises(ProcessUnavailableError, match="did not start"):
        broken.acquire(soon())
    broken.close()
    missing = ProcessPool(spec(argv=("incal-no-such-engine",)))
    with pytest.raises(ProcessUnavailableError, match="not installed"):
        missing.acquire(soon())
    pool = ProcessPool(spec())
    proc = pool.acquire(soon())
    errors: list[BaseException] = []

    def work() -> None:
        try:
            proc.run(sh("sleep 60"), soon(30))
        except process.ProcessError as err:
            errors.append(err)

    t = threading.Thread(target=work)
    t.start()
    time.sleep(0.2)
    pool.close()  # a busy process is killed; its user sees the exit
    t.join(10)
    assert not t.is_alive()
    assert len(errors) == 1 and isinstance(errors[0], ProcessDiedError)
    pool.release(proc)
    with pytest.raises(ProcessUnavailableError, match="closed"):
        pool.acquire(soon())
    pool.warm()  # a closed pool starts nothing


# -- ProcessEngine on the shell ---------------------------------------------------------------
class ShellEngine(ProcessEngine):
    """A fake engine: it answers each task with a fixed shell body."""

    name = "shell"

    def __init__(self, reply: str = "", delay: float = 0.0, **kw: object) -> None:
        self.reply = reply
        self.delay = delay
        super().__init__(**kw)  # type: ignore[arg-type]

    def default_argv(self) -> tuple[str, ...]:
        return ("sh",)

    def init_script(self, markers: Markers) -> str:
        return sh(lambda m: emit(m, "version", "fake 1.0"))(markers)

    def read_version(self, startup: str, markers: Markers) -> str | None:
        return payload(markers, startup, "version")

    def dialect(self) -> Dialect:
        return MAXIMA

    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        if task.expr == Apply("f", (x,)):
            raise PrintError("f cannot be given to the engine")
        reply, delay = self.reply.replace("VAR", names[task.var]), self.delay
        return sh(lambda m: f"sleep {delay}\n" + (emit(m, "a", reply) if reply else ""))

    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        answer = payload(markers, text, "a")
        if answer is None:
            return Outcome(reason="error", detail="no answer", raw=text)
        try:
            return Outcome(answer=reader.read(answer), raw=answer)
        except ReadError as err:
            return Outcome(reason=err.reason, detail=err.detail, raw=answer)


class IndefiniteOnly(ShellEngine):
    def capabilities(self) -> frozenset[TaskId]:
        return frozenset({"integral.indefinite"})


TASK = Task("integral.indefinite", Int(2), x)


def test_process_engine_answers() -> None:
    e = ShellEngine("2*VAR")
    try:
        assert e.version() == "fake 1.0"
        assert e.capabilities() == frozenset({"integral.indefinite", "integral.definite", "limit"})
        out = e.solve(TASK, 5.0)
        assert isinstance(out, Candidate)
        assert out.engine == "shell" and out.raw == "2*incalr0" and out.seconds > 0
        assert out.answer.free_symbols() == (x,)
    finally:
        e.close()


def test_process_engine_no_answers() -> None:
    e = ShellEngine("")  # prints no payload: an error, and the process is recycled
    try:
        out = e.solve(TASK, 5.0)
        assert isinstance(out, NoAnswer) and out.reason == "error"
        e.reply = "integrate(VAR,VAR)"
        out = e.solve(TASK, 5.0)
        assert isinstance(out, NoAnswer) and out.reason == "unevaluated"
        out = e.solve(Task("integral.indefinite", Apply("f", (x,)), x), 5.0)
        assert isinstance(out, NoAnswer) and out.reason == "unsupported"
    finally:
        e.close()
    only = IndefiniteOnly("VAR")
    out = only.solve(Task("integral.definite", x, x, Int(0), Int(1)), 5.0)
    assert isinstance(out, NoAnswer) and out.reason == "unsupported"
    only.close()


def test_process_engine_timeout_and_cancel() -> None:
    e = ShellEngine("VAR", delay=30)
    try:
        assert e.version() == "fake 1.0"  # warm
        start = time.monotonic()
        out = e.solve(TASK, 0.5)
        assert isinstance(out, NoAnswer) and out.reason == "timeout"
        assert time.monotonic() - start < 5
        cancel = threading.Event()
        threading.Timer(0.3, cancel.set).start()
        out = e.solve_cancellable(TASK, 20.0, cancel)
        assert isinstance(out, NoAnswer) and out.reason == "timeout"
        assert "cancel" in out.detail
        e.reply, e.delay = "VAR", 0.0
        assert isinstance(e.solve(TASK, 10.0), Candidate)  # a fresh process answers
    finally:
        e.close()


class Crashing(ShellEngine):
    """Exits in the middle of a request."""

    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        return lambda m: echo(m, "begin") + "\nexit 9\n"


def test_process_engine_crash_and_missing_binary() -> None:
    e = Crashing("VAR")
    try:
        out = e.solve(TASK, 5.0)
        assert isinstance(out, NoAnswer) and out.reason == "error"
    finally:
        e.close()
    missing = ShellEngine("VAR", argv=("incal-no-such-engine",))
    assert missing.version() is None
    out = missing.solve(TASK, 1.0)
    assert isinstance(out, NoAnswer) and out.reason == "unavailable"
    broken = ShellEngine("VAR", argv=("false",))
    assert broken.version() is None  # did not start
    assert broken.version() is None  # not retried within a minute
    out = broken.solve(TASK, 2.0)
    assert isinstance(out, NoAnswer) and out.reason == "unavailable"
    broken.close()


# -- the portfolio with subprocess engines (threads) -------------------------------------------
class FakeFricas(ShellEngine):
    name = "fricas"


class FakeGiac(ShellEngine):
    name = "giac"


SQUARE = Task("integral.indefinite", Mul((Int(2), x)), x)


def test_portfolio_threads_stop_and_cancel() -> None:
    fricas, giac = FakeFricas("VAR^2"), FakeGiac("VAR^2", delay=30)
    portfolio = Portfolio([giac, fricas], seconds=10.0)
    try:
        portfolio.warm()
        assert wait_until(lambda: fricas.version() is not None and giac.version() is not None)
        start = time.monotonic()
        r = portfolio.run(SQUARE)
        assert time.monotonic() - start < 5  # giac is not waited for
        assert r.chosen is not None and r.chosen.engine == "fricas"
        assert [(n.engine, n.reason) for n in r.no_answers] == [("giac", "timeout")]
        assert r.versions == (("fricas", "fake 1.0"), ("giac", "fake 1.0"))
        giac.delay = 0.5
        r = portfolio.run(SQUARE, complete=True)  # waits for every engine
        assert [v.engine for v in r.verified] == ["fricas", "giac"] and r.complete
    finally:
        portfolio.close()


def test_portfolio_budget() -> None:
    slow = FakeFricas("VAR^2", delay=30)
    portfolio = Portfolio([slow], seconds=0.5)
    try:
        start = time.monotonic()
        r = portfolio.run(SQUARE)
        assert time.monotonic() - start < 0.5 + STRAGGLER_SECONDS + 2
        assert r.chosen is None and r.no_answers[0].reason == "timeout"
    finally:
        portfolio.close()
