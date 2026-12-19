"""Corpus files and golden solutions (docs/12 §4).

A corpus is a TOML file::

    title = "Phase 0 derivatives"
    family = "derivative"          # default family of its problems

    [[problem]]
    id = "d001"
    latex = '\\frac{d}{dx}\\left(3x^2+5x-7\\right)'
    task = "auto"                   # optional
    expect_status = "full_steps"    # optional gate, checked by the runner

Golden files are approved Solution documents, one JSON file per problem
(``<golden dir>/<id>.json``), compared without volatile keys.
"""

from __future__ import annotations

import json
import math
import time
import tomllib
from collections.abc import Iterable, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import cast

from incal.pipeline import solve
from incal.present.schema import SolutionDoc, StepDoc
from incal.report import CorpusEntry


class CorpusError(ValueError):
    """A malformed corpus file."""


@dataclass(frozen=True)
class CorpusProblem:
    """One problem of a corpus."""

    id: str
    latex: str
    family: str
    task: str = "auto"
    expect_status: str | None = None


@dataclass(frozen=True)
class Corpus:
    """A loaded corpus file."""

    title: str
    problems: tuple[CorpusProblem, ...]


def load_corpus(path: Path) -> Corpus:
    """Read and check a corpus file."""
    data = tomllib.loads(path.read_text("utf-8"))
    title = str(data.get("title", path.stem))
    family = str(data.get("family", "general"))
    problems: list[CorpusProblem] = []
    seen: set[str] = set()
    for i, raw in enumerate(data.get("problem", []), start=1):
        if not isinstance(raw, dict) or "id" not in raw or "latex" not in raw:
            raise CorpusError(f"{path}: problem #{i} needs an id and a latex field")
        pid = str(raw["id"])
        if pid in seen:
            raise CorpusError(f"{path}: duplicate problem id {pid!r}")
        seen.add(pid)
        problems.append(
            CorpusProblem(
                id=pid,
                latex=str(raw["latex"]),
                family=str(raw.get("family", family)),
                task=str(raw.get("task", "auto")),
                expect_status=str(raw["expect_status"]) if "expect_status" in raw else None,
            )
        )
    return Corpus(title, tuple(problems))


def run_corpus(
    problems: Iterable[CorpusProblem],
    *,
    timings: bool = False,
    jobs: int = 1,
    complete: bool = False,
) -> list[CorpusEntry]:
    """Solve every problem; the entries are in file order. With ``jobs > 1``
    the problems are shared among that many worker processes (each problem
    is solved on its own, so the solutions are the same; the timings include
    whatever the processes cost each other). With ``complete`` the oracle
    portfolio waits for every engine (answers then do not depend on timing)."""
    items = [(p, timings, complete) for p in problems]
    if jobs <= 1:
        return [_solve_one(item) for item in items]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(_solve_one, items, chunksize=4))


def _solve_one(item: tuple[CorpusProblem, bool, bool]) -> CorpusEntry:
    p, timings, complete = item
    t0 = time.perf_counter()
    doc = solve(p.latex, p.task, timings=timings, complete=complete)
    elapsed = round((time.perf_counter() - t0) * 1000, 1) if timings else None
    return CorpusEntry(id=p.id, family=p.family, solution=doc, elapsed_ms=elapsed)


def fingerprint(entries: Sequence[CorpusEntry]) -> list[dict[str, object]]:
    """What the native solver decided, for determinism checks: the status,
    and for full step-by-step solutions the answer and the rule of every
    step. Other statuses are written as ``other``: an answer from an oracle
    can depend on how long the oracle was given."""
    out: list[dict[str, object]] = []
    for e in entries:
        doc = e["solution"]
        if doc["status"] != "full_steps":
            out.append({"id": e["id"], "status": "other"})
            continue
        answer = doc["answer"]
        out.append(
            {
                "id": e["id"],
                "status": doc["status"],
                "answer": None if answer is None else answer["latex"],
                "rules": _rules(doc["steps"]),
            }
        )
    return out


def _rules(steps: Sequence[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["rule_id"])
        out.extend(_rules(s["children"]))
    return out


def percentile(entries: Sequence[CorpusEntry], q: float) -> float:
    """The ``q``-th percentile (nearest rank) of the recorded times, in ms."""
    times = sorted(e["elapsed_ms"] or 0.0 for e in entries)
    if not times:
        return 0.0
    rank = max(1, math.ceil(q / 100 * len(times)))
    return times[rank - 1]


def has_failed_step(steps: Sequence[StepDoc]) -> bool:
    """True if any step in the tree failed verification."""
    return any(
        s["verification"]["status"] == "failed" or has_failed_step(s["children"]) for s in steps
    )


def problems_with_issues(
    problems: Sequence[CorpusProblem], entries: Sequence[CorpusEntry]
) -> list[str]:
    """Human-readable issues: failed verifications and unmet status gates."""
    issues: list[str] = []
    for p, e in zip(problems, entries, strict=True):
        doc = e["solution"]
        if has_failed_step(doc["steps"]) or doc["verification"]["status"] == "failed":
            issues.append(f"{p.id}: a verification failed")
        if p.expect_status is not None and doc["status"] != p.expect_status:
            issues.append(f"{p.id}: status {doc['status']}, expected {p.expect_status}")
    return issues


def dump_solution(doc: SolutionDoc) -> str:
    """The golden-file form: stable JSON without timings."""
    clean = {k: v for k, v in doc.items() if k not in ("timings_ms", "work_units")}
    return json.dumps(clean, indent=2, ensure_ascii=False) + "\n"


def load_golden(directory: Path) -> dict[str, SolutionDoc]:
    """Approved solutions by problem id."""
    if not directory.is_dir():
        return {}
    return {
        f.stem: cast(SolutionDoc, json.loads(f.read_text("utf-8")))
        for f in sorted(directory.glob("*.json"))
    }


def write_golden(directory: Path, entries: Iterable[CorpusEntry]) -> int:
    """Write (or overwrite) golden files; returns how many changed."""
    directory.mkdir(parents=True, exist_ok=True)
    changed = 0
    for e in entries:
        path = directory / f"{e['id']}.json"
        text = dump_solution(e["solution"])
        if not path.exists() or path.read_text("utf-8") != text:
            path.write_text(text, "utf-8")
            changed += 1
    return changed
