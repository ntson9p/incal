"""Parent-side adapter for the rubi-integrate worker (Rubi provider spike).

Runs in the engine's venv and imports ``incal``. The integrand goes to the
worker as a JSON expression tree serialized from IR (:func:`to_json`); the
worker rebuilds it from a whitelist and answers in Mathematica InputForm,
which is read back with :mod:`incal.bench.mathematica` (our grammar and
normalization table: never ``sympify``).

The adapter follows the :class:`incal.oracle.engine.Engine` contract
(``solve(task, seconds) → Candidate | NoAnswer``). Symbols are renamed as
for the other engines (``incalr0`` …), except the integration variable, which
is always ``x``: the generated Rubi rules are written for ``Symbol('x')``.

The worker enforces the per-problem deadline itself (each problem runs in a
forked child that is killed at the deadline, see ``worker.py``); the adapter
kills and restarts the whole worker if it does not answer within the deadline
plus a grace period.
"""

from __future__ import annotations

import json
import os
import select
import subprocess
import time
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from incal.bench.mathematica import MathematicaError, names, read, to_ir
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.oracle.engine import Candidate, NoAnswer, Task
from incal.oracle.engines.base import engine_names

HERE = Path(__file__).resolve().parent
SCRATCH = Path(os.environ.get("RUBI_SPIKE_DIR", "/tmp/claude-0/s/933203307685/scratchpad/rubi"))
VENV_PYTHON = Path(
    os.environ.get("RUBI_VENV_PYTHON", str(SCRATCH / "rubi_integrate" / "venv" / "bin" / "python"))
)
WORKER = HERE / "worker.py"
GRACE_SECONDS = 10.0
START_SECONDS = 600.0


class Unsupported(Exception):
    """IR that the worker's whitelist does not take."""


_CONSTS = {ConstKind.E: "e", ConstKind.PI: "pi", ConstKind.I: "i"}


def to_json(e: Expr, names_: Mapping[Sym, str]) -> list[Any]:
    """IR → JSON tree ``[kind, *children]`` (the worker's whitelist)."""
    if isinstance(e, Int):
        return ["int", e.value]
    if isinstance(e, Rat):
        return ["rat", e.p, e.q]
    if isinstance(e, Dec):
        from fractions import Fraction  # noqa: PLC0415

        f = Fraction(e.text)
        return ["rat", f.numerator, f.denominator]
    if isinstance(e, Sym):
        return ["sym", names_[e]]
    if isinstance(e, Const):
        if e.kind not in _CONSTS:
            raise Unsupported(f"constant {e.kind.value}")
        return ["const", _CONSTS[e.kind]]
    if isinstance(e, Add):
        return ["add", *(to_json(t, names_) for t in e.terms)]
    if isinstance(e, Mul):
        return ["mul", *(to_json(f, names_) for f in e.factors)]
    if isinstance(e, Neg):
        return ["neg", to_json(e.arg, names_)]
    if isinstance(e, Frac):
        return ["frac", to_json(e.num, names_), to_json(e.den, names_)]
    if isinstance(e, Pow):
        return ["pow", to_json(e.base, names_), to_json(e.exp, names_)]
    if isinstance(e, Root):
        if e.index == Int(2):
            return ["sqrt", to_json(e.radicand, names_)]
        raise Unsupported("a root other than a square root (IR odd roots are real roots)")
    if isinstance(e, Apply):
        return ["fn", e.fn, *(to_json(a, names_) for a in e.args)]
    raise Unsupported(f"{type(e).__name__} node")


def rubi_names(task: Task) -> dict[Sym, str]:
    """Engine names: ``incal<domain><k>``; the integration variable is ``x``."""
    out = engine_names(task)
    out[task.var] = "x"
    return out


class RubiIntegrateEngine:
    """rubi-integrate behind a warm zygote process."""

    name = "rubi_integrate"

    def __init__(self, *, trace: bool = False, env: Mapping[str, str] | None = None) -> None:
        self.proc: subprocess.Popen[bytes] | None = None
        self.ready: dict[str, Any] | None = None
        self.starts: list[dict[str, Any]] = []
        """One record per worker start (cold-start time, memory)."""
        self.trace = trace
        self.env = dict(env or {})
        self._buf = b""
        self.last: dict[str, Any] = {}
        """The worker's last raw reply (rules, timings, …)."""

    # -- process management ----------------------------------------------------------------
    def start(self) -> dict[str, Any]:
        t0 = time.monotonic()
        env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "HOME": str(SCRATCH), **self.env}
        self.proc = subprocess.Popen(
            [str(VENV_PYTHON), "-I", str(WORKER)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            env=env,
            cwd=str(SCRATCH),
            start_new_session=True,
        )
        self._buf = b""
        line = self._readline(time.monotonic() + START_SECONDS)
        if line is None:
            self.kill()
            raise RuntimeError("rubi-integrate worker did not start")
        ready = json.loads(line)
        ready["start_wall_seconds"] = round(time.monotonic() - t0, 2)
        self.ready = ready
        self.starts.append(ready)
        return ready

    def kill(self) -> None:
        proc, self.proc = self.proc, None
        if proc is not None:
            try:
                os.killpg(proc.pid, 9)
            except ProcessLookupError:
                pass
            proc.wait()

    close = kill

    def _readline(self, deadline: float) -> bytes | None:
        proc = self.proc
        assert proc is not None and proc.stdout is not None
        fd = proc.stdout.fileno()
        while b"\n" not in self._buf:
            left = deadline - time.monotonic()
            if left <= 0:
                return None
            ready, _, _ = select.select([fd], [], [], left)
            if not ready:
                continue
            data = os.read(fd, 1 << 20)
            if not data:
                return None
            self._buf += data
        line, _, self._buf = self._buf.partition(b"\n")
        return line

    def version(self) -> str | None:
        return None if self.ready is None else self.ready["versions"]["rubi-integrate"]

    def capabilities(self) -> frozenset[str]:
        return frozenset({"integral.indefinite"})

    # -- one problem ------------------------------------------------------------------------
    def solve(self, task: Task, seconds: float) -> Candidate | NoAnswer:
        start = time.monotonic()
        self.last = {}

        def no(reason: Any, detail: str, raw: str = "") -> NoAnswer:
            return NoAnswer(self.name, reason, detail, time.monotonic() - start, raw)

        if task.id != "integral.indefinite":
            return no("unsupported", "antiderivatives only")
        names_ = rubi_names(task)
        try:
            tree = to_json(task.expr, names_)
        except Unsupported as err:
            return no("unsupported", str(err))
        if self.proc is None or self.proc.poll() is not None:
            self.start()
            start = time.monotonic()  # a cold start is not charged to the problem
        assert self.proc is not None and self.proc.stdin is not None
        request = {
            "id": "p",
            "expr": tree,
            "var": "x",
            "symbols": {n: s.domain.value for s, n in sorted(names_.items(), key=lambda kv: kv[1])},
            "seconds": seconds,
            "trace": self.trace,
        }
        try:
            self.proc.stdin.write((json.dumps(request) + "\n").encode())
            self.proc.stdin.flush()
        except OSError as err:
            self.kill()
            return no("error", f"worker pipe: {err}")
        line = self._readline(time.monotonic() + seconds + GRACE_SECONDS)
        if line is None:
            self.kill()
            return no("timeout", "the worker did not answer (killed and restarted)")
        reply = json.loads(line)
        self.last = reply
        status = reply.get("status")
        if status == "timeout":
            return no("timeout", reply.get("detail", ""))
        if status == "error":
            return no("error", reply.get("detail", ""))
        text = reply.get("answer", "")
        if status == "unevaluated":
            return no("unevaluated", ",".join(reply.get("marks", [])), text[:2000])
        symbols = {n: s for s, n in names_.items()}
        try:
            node = read(text)
            unknown = sorted(names(node) - set(symbols))
            if unknown:
                return no("unreadable", f"unknown names {unknown}", text[:2000])
            answer = to_ir(node, symbols)
        except MathematicaError as err:
            reason = "unevaluated" if str(err).startswith("unevaluated") else "unreadable"
            return no(reason, str(err)[:300], text[:2000])
        except RecursionError:
            return no("unreadable", "answer too deep to read", text[:2000])
        return Candidate(self.name, answer, seconds=time.monotonic() - start, raw=text)


__all__ = ["RubiIntegrateEngine", "Unsupported", "rubi_names", "to_json"]
