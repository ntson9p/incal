# SPDX-License-Identifier: AGPL-3.0-or-later
"""Summarize a ``trace_steps.py --every N --jsonl`` run as a Markdown table.

Usage::

    python research/spikes/rubi/symja/trace_summary.py results/trace_every30.jsonl \\
        results/symja-3.2.0_every3.jsonl

The second file (a ``run_symja.py`` result covering the same problems) is used
to compare the trace-mode answer with the normal-mode answer.
Research code: not part of the engine.
"""

from __future__ import annotations

import json
import statistics
import sys
from collections import Counter
from pathlib import Path
from typing import Any


def load(name: str) -> list[dict[str, Any]]:
    return [json.loads(line) for line in Path(name).read_text("utf-8").splitlines() if line]


def main() -> None:
    traces = load(sys.argv[1])
    normal = {r["id"]: r for r in load(sys.argv[2])} if len(sys.argv) > 2 else {}
    n = len(traces)
    status = Counter(t["status"] for t in traces)
    ok = [t for t in traces if t["status"] == "ok"]
    fired = [t for t in ok if t["rules_fired"] > 0]
    rows: list[tuple[str, str]] = [
        ("problems traced", f"{n}"),
        ("trace mode: answered / unevaluated / timeout",
         f"{status['ok']} / {status['unevaluated']} / {status['timeout']}"),
        ("answered with at least one Rubi rule", f"{len(fired)}"),
        ("answered without any Rubi rule (Symja's own methods)", f"{len(ok) - len(fired)}"),
    ]
    if normal:
        both = [t for t in traces if t["id"] in normal]
        same = sum(
            t["status"] == normal[t["id"]]["status"]
            and (t["status"] != "ok" or t["result"] == (normal[t["id"]].get("raw") or "")[:500])
            for t in both
        )
        rows.append(("same status and answer text as in normal mode", f"{same} / {len(both)}"))
    if fired:
        rules = [t["rules_fired"] for t in fired]
        core = [t["rules_without_plumbing"] for t in fired]
        suite = [(t["rules_without_plumbing"], t["rubi_steps_suite"]) for t in fired
                 if t.get("rubi_steps_suite")]
        rows += [
            ("rule applications per answered problem (median, max)",
             f"{statistics.median(rules):g}, {max(rules)}"),
            ("… without Rubi's plumbing rules (median)", f"{statistics.median(core):g}"),
            ("Rubi's own step count in the suite (median, same problems)",
             f"{statistics.median([s for _, s in suite]):g}" if suite else "–"),
        ]
    checkable = sum(t["steps_checkable"] for t in traces)
    verified = sum(t["steps_verified"] for t in traces)
    failed = sum(t["steps_failed"] for t in traces)
    total = sum(t["rules_fired"] for t in traces)
    rows += [
        ("rule applications in total", f"{total}"),
        ("… whose integral and result incal can read and check", f"{checkable}"),
        ("… verified (PASSED/NUMERIC, incl. ln-abs repair)", f"{verified}"),
        ("… FAILED", f"{failed}"),
        ("    – not real where the step's integrand is real",
         f"{sum(t.get('steps_failed_not_real', 0) for t in traces)}"),
        ("    – derivative differs",
         f"{failed - sum(t.get('steps_failed_not_real', 0) for t in traces)}"),
        ("… UNKNOWN", f"{checkable - verified - failed}"),
        ("problems with every checkable step verified",
         f"{sum(t['steps_checkable'] > 0 and t['steps_verified'] == t['steps_checkable'] for t in fired)}"
         f" / {sum(t['steps_checkable'] > 0 for t in fired)}"),
    ]
    print("| trace statistic | value |")
    print("|---|---:|")
    for k, v in rows:
        print(f"| {k} | {v} |")


if __name__ == "__main__":
    main()
