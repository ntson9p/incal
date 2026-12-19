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


def run_corpus(problems: Iterable[CorpusProblem], *, timings: bool = False) -> list[CorpusEntry]:
    """Solve every problem, in file order."""
    out: list[CorpusEntry] = []
    for p in problems:
        t0 = time.perf_counter()
        doc = solve(p.latex, p.task, timings=timings)
        elapsed = round((time.perf_counter() - t0) * 1000, 1) if timings else None
        out.append(CorpusEntry(id=p.id, family=p.family, solution=doc, elapsed_ms=elapsed))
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
    clean = {k: v for k, v in doc.items() if k != "timings_ms"}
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
