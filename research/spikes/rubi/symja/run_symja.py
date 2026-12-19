# SPDX-License-Identifier: AGPL-3.0-or-later
"""Rubi provider spike: drive the Symja sidecar over the Rubi-suite sample.

For every problem the sidecar gets the suite's own integrand and variable
(Mathematica text) and answers in Mathematica InputForm. The answer is read
by :mod:`incal.bench.mathematica` (never evaluated), mapped to incal's
symbols with the problem's rename map, verified against the integrand that
incal parses from the problem's LaTeX, exactly as the portfolio verifies an
engine (including its one ``ln u -> ln|u|`` repair), and graded with
:func:`incal.bench.parity.grade`.

Usage (from the repository root)::

    PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/run_symja.py \\
        --classpath "$BUILD/symja-sidecar-0.1.0.jar:$BUILD/lib/*" \\
        --out research/spikes/rubi/symja/results/symja_v1.jsonl --workers 2

Research code: not part of the engine.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import select
import signal
import subprocess
import sys
import time
import tomllib
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[4]
SAMPLE = ROOT / "engine/tests/corpora/rubi_sample_v1.toml"
SECONDS = 8.0
"""Per-problem limit inside the sidecar (as for the other engines)."""
WALL_FACTOR = 8.0
"""The sidecar's limit is CPU time of its worker thread; wall time is capped at
WALL_FACTOR times the limit (the sidecar's own constant)."""
WATCHDOG = 30.0
"""Seconds beyond the wall cap and the sidecar's grace period before the parent
kills the JVM."""
VERIFY_SECONDS = 60
JVM_OPTS = ["-Xss8m", "-Xmx1500m", "-XX:+UseSerialGC"]


@dataclass
class Record:
    id: str
    chapter: str
    source: str
    index: int
    status: str = "none"
    """Sidecar: ok / unevaluated / timeout / error / crash."""
    symja_ms: int | None = None
    """Wall milliseconds inside the sidecar."""
    cpu_ms: int | None = None
    """CPU milliseconds of the sidecar's worker thread (the limit applies to this)."""
    wall_s: float | None = None
    raw: str = ""
    read: str = ""
    """ok, or why the answer could not be read into IR."""
    verification: str = ""
    """PASSED / NUMERIC / FAILED / UNKNOWN (empty: nothing to verify)."""
    method: str = ""
    repairs: list[str] = field(default_factory=list)
    grade: str = ""
    leaf_count: int | None = None
    optimal_leaf_count: int | None = None
    verify_s: float | None = None
    restarted: bool = False
    detail: str = ""


class Sidecar:
    """One Symja JVM, restarted when it gets stuck."""

    def __init__(self, classpath: str, seconds: float, log: Any) -> None:
        self.classpath = classpath
        self.seconds = seconds
        self.log = log
        self.proc: subprocess.Popen[str] | None = None
        self.starts: list[dict[str, Any]] = []
        self.peak_rss_kb = 0

    def start(self) -> None:
        t0 = time.perf_counter()
        self.proc = subprocess.Popen(
            ["java", *JVM_OPTS, "-cp", self.classpath, "org.incal.spike.SymjaSidecar", str(self.seconds)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
        )
        self.buffer = b""
        line = self._readline(180.0)
        wall = time.perf_counter() - t0
        if not line.startswith("@@READY"):
            raise RuntimeError(f"sidecar did not start: {line!r}")
        info = dict(kv.split("=", 1) for kv in line.split()[1:])
        self.starts.append({"wall_s": round(wall, 3), **info})
        print(f"[sidecar] ready in {wall:.1f}s {line.strip()}", file=self.log, flush=True)

    def _readline(self, timeout: float) -> str:
        """One line of the sidecar's output, or "" after ``timeout`` seconds or at EOF.
        Reads the pipe unbuffered (select() cannot see data a buffered reader holds)."""
        assert self.proc is not None and self.proc.stdout is not None
        fd = self.proc.stdout.fileno()
        deadline = time.perf_counter() + timeout
        while b"\n" not in self.buffer:
            left = deadline - time.perf_counter()
            if left <= 0:
                return ""
            ready, _, _ = select.select([fd], [], [], left)
            if not ready:
                return ""
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                return ""
            self.buffer += chunk
        line, _, self.buffer = self.buffer.partition(b"\n")
        return line.decode("utf-8", "replace") + "\n"

    def _rss(self) -> None:
        if self.proc is None:
            return
        try:
            for line in Path(f"/proc/{self.proc.pid}/status").read_text().splitlines():
                if line.startswith("VmHWM:"):
                    self.peak_rss_kb = max(self.peak_rss_kb, int(line.split()[1]))
        except OSError:
            pass

    def stop(self) -> None:
        if self.proc is not None:
            self._rss()
            self.proc.kill()
            self.proc.wait()
            self.proc = None

    def ask(self, cmd: str, rid: str, integrand: str, variable: str) -> tuple[dict[str, Any], bool]:
        """Send one request; returns (fields, restarted)."""
        if self.proc is None or self.proc.poll() is not None:
            self.start()
        assert self.proc is not None and self.proc.stdin is not None
        fields: dict[str, Any] = {"steps": []}
        restarted = False
        deadline = time.perf_counter() + self.seconds * WALL_FACTOR + 10.0 + WATCHDOG
        try:
            self.proc.stdin.write(f"{cmd}\t{rid}\t{integrand}\t{variable}\n")
            self.proc.stdin.flush()
        except (BrokenPipeError, OSError):
            fields["status"] = "crash"
            self.stop()
            return fields, True
        begun = False
        while True:
            line = self._readline(max(0.1, deadline - time.perf_counter()))
            if not line:
                fields.setdefault("status", "crash")
                fields["detail"] = "no answer (watchdog) or JVM exited"
                self.stop()
                return fields, True
            line = line.rstrip("\n")
            if line.startswith("<<<BEGIN "):
                begun = True
                continue
            if line.startswith("END>>> "):
                break
            if not begun:
                continue
            key, _, value = line.partition("=")
            if key == "step":
                fields["steps"].append(value)
            else:
                fields[key] = value
        if fields.get("status") == "timeout":
            # a stuck worker thread makes the JVM exit: wait for that, then restart lazily
            line = self._readline(15.0)
            if line.startswith("@@RESTART"):
                self.stop()
                restarted = True
        self._rss()
        return fields, restarted


def load(path: Path) -> list[dict[str, Any]]:
    data = tomllib.loads(path.read_text("utf-8"))
    return list(data["problem"])


def evaluate(raw: dict[str, Any], index: int, sidecar: Sidecar) -> Record:
    from incal.bench.mathematica import MathematicaError, names, read, to_ir
    from incal.bench.parity import load_sample, optimal_ir, grade  # noqa: F401
    from incal.core.steps import VStatus
    from incal.ir.nodes import Integral, Sym
    from incal.oracle.engines.checks import abs_logs
    from incal.oracle.engines.portfolio import leaf_count
    from incal.parse import parse_latex
    from incal.verify import antiderivative

    rec = Record(
        id=raw["id"],
        chapter=raw["source"].split("/", 1)[0],
        source=raw["source"],
        index=index,
        optimal_leaf_count=raw.get("optimal_leaf_count"),
    )
    t0 = time.perf_counter()
    fields, rec.restarted = sidecar.ask("INT", rec.id, raw["integrand"], raw["variable"])
    rec.wall_s = round(time.perf_counter() - t0, 3)
    rec.status = str(fields.get("status", "crash"))
    rec.symja_ms = int(fields["millis"]) if "millis" in fields else None
    rec.cpu_ms = int(fields["cpu_millis"]) if "cpu_millis" in fields else None
    rec.raw = str(fields.get("result", ""))[:20000]
    if rec.status not in ("ok", "unevaluated"):
        rec.detail = str(fields.get("detail", ""))[:300]
    if rec.status != "ok":
        return rec

    goal = parse_latex(raw["latex"]).expr
    assert isinstance(goal, Integral)
    rename = dict(pair.split("=", 1) for pair in raw.get("rename", "").split())
    try:
        node = read(rec.raw)
        symbols = {n: Sym(rename.get(n, n)) for n in sorted(names(node))}
        answer = to_ir(node, symbols)
    except MathematicaError as err:
        rec.read = f"unreadable: {err}"[:300]
        return rec
    except RecursionError:
        rec.read = "unreadable: too deep"
        return rec
    extra = set(answer.free_symbols()) - set(goal.expr.free_symbols()) - {goal.var}
    if extra:
        rec.read = "unreadable: unknown symbols " + ",".join(sorted(s.name for s in extra))
        return rec
    rec.read = "ok"

    # verify exactly as the portfolio verifies an engine's antiderivative
    t1 = time.perf_counter()

    def alarm(signum: int, frame: object) -> None:
        raise TimeoutError

    old = signal.signal(signal.SIGALRM, alarm)
    signal.alarm(VERIFY_SECONDS)
    try:
        v = antiderivative(goal.expr, answer, goal.var)
        checked = answer
        if v.status is VStatus.FAILED and "not real" in v.method:
            repaired = abs_logs(answer, goal.var)
            if repaired != answer:
                w = antiderivative(goal.expr, repaired, goal.var)
                if w.status in (VStatus.PASSED, VStatus.NUMERIC):
                    v, checked = w, repaired
                    rec.repairs.append("ln-abs")
        rec.verification = v.status.name
        rec.method = v.method[:300]
        if v.status in (VStatus.PASSED, VStatus.NUMERIC):
            rec.grade = grade(checked, goal.expr, _optimal(raw))
            rec.leaf_count = leaf_count(checked)
    except TimeoutError:
        rec.verification = "UNKNOWN"
        rec.method = f"verification timed out after {VERIFY_SECONDS}s"
    except Exception as err:  # recorded, not hidden
        rec.verification = "UNKNOWN"
        rec.method = f"verification error: {type(err).__name__}: {err}"[:300]
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    rec.verify_s = round(time.perf_counter() - t1, 3)
    return rec


def _optimal(raw: dict[str, Any]) -> Any:
    from incal.bench.parity import SampleProblem, optimal_ir

    leaves = raw.get("optimal_leaf_count")
    p = SampleProblem(
        id=raw["id"],
        latex=raw["latex"],
        source=raw["source"],
        rubi_steps=int(raw.get("rubi_steps", 0)),
        optimal=raw.get("optimal", ""),
        rename=raw.get("rename", ""),
        optimal_leaf_count=None if leaves is None else int(leaves),
    )
    return optimal_ir(p)


def worker(args: tuple[str, list[tuple[int, dict[str, Any]]], str, float, str]) -> dict[str, Any]:
    classpath, items, out, seconds, logpath = args
    sys.setrecursionlimit(20000)
    with open(logpath, "a", encoding="utf-8") as log, open(out, "w", encoding="utf-8") as fh:
        sidecar = Sidecar(classpath, seconds, log)
        try:
            for index, raw in items:
                try:
                    rec = evaluate(raw, index, sidecar)
                except Exception as err:  # recorded, never hidden
                    rec = Record(raw["id"], raw["source"].split("/", 1)[0], raw["source"], index)
                    rec.status = "harness-error"
                    rec.detail = f"{type(err).__name__}: {err}"[:300]
                fh.write(json.dumps(asdict(rec), ensure_ascii=False) + "\n")
                fh.flush()
                print(
                    f"{index:5d} {rec.id:40s} {rec.status:12s} {rec.symja_ms!s:>6} "
                    f"{rec.read[:12]:12s} {rec.verification:8s} {rec.grade}",
                    file=log,
                    flush=True,
                )
        finally:
            sidecar.stop()
        return {"starts": sidecar.starts, "peak_rss_kb": sidecar.peak_rss_kb}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--classpath", required=True)
    ap.add_argument("--sample", type=Path, default=SAMPLE)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--workers", type=int, default=2)
    ap.add_argument("--every", type=int, default=1, help="take every n-th problem")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--seconds", type=float, default=SECONDS)
    a = ap.parse_args()

    problems = load(a.sample)
    chosen = [(i, p) for i, p in enumerate(problems) if i % a.every == a.offset]
    if a.limit:
        chosen = chosen[: a.limit]
    a.out.parent.mkdir(parents=True, exist_ok=True)
    parts = [chosen[w :: a.workers] for w in range(a.workers)]
    logpath = str(a.out.with_suffix(".log"))
    jobs = [
        (a.classpath, part, f"{a.out}.part{w}", a.seconds, logpath) for w, part in enumerate(parts)
    ]
    t0 = time.perf_counter()
    with mp.get_context("spawn").Pool(a.workers) as pool:
        stats = pool.map(worker, jobs)
    wall = time.perf_counter() - t0
    rows: list[dict[str, Any]] = []
    for w in range(a.workers):
        part = Path(f"{a.out}.part{w}")
        rows += [json.loads(line) for line in part.read_text("utf-8").splitlines() if line]
        part.unlink()
    rows.sort(key=lambda r: r["index"])
    with a.out.open("w", encoding="utf-8") as fh:
        for r in rows:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    meta = {
        "sample": str(a.sample.relative_to(ROOT)) if a.sample.is_relative_to(ROOT) else str(a.sample),
        "every": a.every,
        "offset": a.offset,
        "limit": a.limit,
        "problems": len(rows),
        "workers": a.workers,
        "seconds": a.seconds,
        "jvm_opts": JVM_OPTS,
        "wall_s": round(wall, 1),
        "workers_stats": stats,
        "loadavg_end": os.getloadavg(),
    }
    a.out.with_suffix(".meta.json").write_text(json.dumps(meta, indent=2) + "\n", "utf-8")
    print(json.dumps(meta, indent=2))


if __name__ == "__main__":
    sys.setrecursionlimit(20000)
    main()
