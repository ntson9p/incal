"""Comparing solutions with their approved (golden) versions.

The comparison is on a canonical JSON form of the Solution document with the
volatile keys removed, so that two runs that produce the same answer and the
same step tree compare equal whatever their timings or engine version string.
"""

from __future__ import annotations

import json
from collections.abc import Iterator, Mapping, Sequence
from typing import Final, Literal

from incal.present.schema import SolutionDoc, StepDoc

DiffState = Literal["new", "changed", "unchanged"]
StepMark = Literal["add", "mod", "del"]

VOLATILE_KEYS: Final[frozenset[str]] = frozenset({"timings_ms", "engine_version"})
"""Top-level Solution keys ignored when comparing with a golden file.

``timings_ms`` changes on every run; ``engine_version`` changes on every
release of the engine or rule base, which on its own does not change any
solution.
"""


def _canonical(value: object) -> str:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def _stable_items(doc: Mapping[str, object]) -> dict[str, object]:
    return {key: value for key, value in doc.items() if key not in VOLATILE_KEYS}


def solution_fingerprint(doc: SolutionDoc) -> str:
    """The canonical JSON of ``doc`` (sorted keys, compact) without volatile keys.

    Two documents are the same solution iff their fingerprints are equal.
    """
    return _canonical(_stable_items(doc))


def classify(solution: SolutionDoc, golden: SolutionDoc | None) -> DiffState:
    """``new`` without a golden; otherwise ``unchanged`` iff the fingerprints agree."""
    if golden is None:
        return "new"
    if solution_fingerprint(solution) == solution_fingerprint(golden):
        return "unchanged"
    return "changed"


def changed_fields(old: SolutionDoc, new: SolutionDoc) -> list[str]:
    """Top-level keys (sorted) whose values differ, volatile keys excluded."""
    a, b = _stable_items(old), _stable_items(new)
    return [
        key
        for key in sorted(a.keys() | b.keys())
        if _canonical(a.get(key)) != _canonical(b.get(key))
    ]


def iter_steps(steps: Sequence[StepDoc]) -> Iterator[StepDoc]:
    """All steps of a tree, depth-first in document order."""
    for step in steps:
        yield step
        yield from iter_steps(step["children"])


def _local_fingerprints(steps: Sequence[StepDoc]) -> dict[str, str]:
    """Step id → canonical JSON of the step without its children (first id wins)."""
    out: dict[str, str] = {}
    for step in iter_steps(steps):
        local = {key: value for key, value in step.items() if key != "children"}
        out.setdefault(step["id"], _canonical(local))
    return out


def step_marks(
    old_steps: Sequence[StepDoc], new_steps: Sequence[StepDoc]
) -> tuple[dict[str, StepMark], dict[str, StepMark]]:
    """Per-step differences, aligned by step id.

    Returns ``(old_marks, new_marks)``: in the old tree a step is ``del`` when
    its id is absent from the new tree and ``mod`` when its own content (not
    counting children) differs; in the new tree a step is ``add`` or ``mod``.
    Unmarked steps are identical apart from their children.
    """
    old_fp, new_fp = _local_fingerprints(old_steps), _local_fingerprints(new_steps)
    old_marks: dict[str, StepMark] = {
        sid: ("del" if sid not in new_fp else "mod")
        for sid, fp in old_fp.items()
        if new_fp.get(sid) != fp
    }
    new_marks: dict[str, StepMark] = {
        sid: ("add" if sid not in old_fp else "mod")
        for sid, fp in new_fp.items()
        if old_fp.get(sid) != fp
    }
    return old_marks, new_marks
