"""Summarize the JSONL results of ``run.py`` (Markdown tables on stdout).

python3 summarize.py results/*.jsonl
"""

from __future__ import annotations

import json
import statistics
import sys
import tomllib
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


def load(paths: list[str]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    rows, meta = [], []
    for path in paths:
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                (meta if "meta" in r else rows).append(r)
    order = {}
    rows.sort(key=lambda r: order.setdefault(r["id"], r["id"]))
    return rows, meta


def pct(a: int, b: int) -> str:
    return f"{a} ({100 * a / b:.1f}%)" if b else "–"


def quantile(xs: list[float], q: float) -> float:
    xs = sorted(xs)
    if not xs:
        return float("nan")
    k = min(len(xs) - 1, max(0, round(q * (len(xs) - 1))))
    return xs[k]


def failure_kind(r: dict[str, Any]) -> str:
    m = r.get("vmethod", "")
    if "not real" in m:
        return "not real"
    if "differ" in m:
        return "derivative differs"
    return m[:40]


SAMPLE = Path(__file__).resolve().parents[4] / "engine/tests/corpora/rubi_sample_v1.toml"


def main() -> None:
    rows, meta = load(sys.argv[1:])
    n = len(rows)
    real = {
        p["id"]: p.get("optimal_real") for p in tomllib.loads(SAMPLE.read_text("utf-8"))["problem"]
    }
    status = Counter(r["status"] for r in rows)
    answered = [r for r in rows if r["status"] == "answered"]
    ver = Counter(r.get("verification") for r in answered)
    verified = [r for r in answered if r.get("verification") in ("passed", "numeric")]
    failed = [r for r in answered if r.get("verification") == "failed"]
    unknown = [r for r in answered if r.get("verification") == "unknown"]
    graded = [r for r in rows if r.get("optimal_leaf_count") is not None]
    grades = Counter(r["grade"] for r in rows)
    grades_graded = Counter(r["grade"] for r in graded)

    print(f"## Totals ({n} problems)\n")
    print("| | count |\n|---|---|")
    print(f"| attempted | {n} |")
    print(f"| answered (an antiderivative read back into IR) | {pct(len(answered), n)} |")
    print(f"| verified (PASSED/NUMERIC) | {pct(len(verified), n)} |")
    print(
        f"| — of them after the ln u → ln\\|u\\| repair | {sum(1 for r in verified if r.get('repaired'))} |"
    )
    print(f"| wrong (FAILED) | {pct(len(failed), n)} |")
    fk = Counter(failure_kind(r) for r in failed)
    for k, v in fk.most_common():
        print(f"| — FAILED: {k} | {v} |")
    cc = Counter(r.get("complex_check") for r in failed)
    print(
        f"| — FAILED but right as a complex antiderivative (all symbols complex) | {cc.get('passed', 0) + cc.get('numeric', 0)} |"
    )
    nr = [r for r in failed if failure_kind(r) == "not real"]
    print(
        "| — FAILED (not real) where Rubi's own optimal answer is not real either "
        f"(`optimal_real = false`) | {sum(1 for r in nr if real.get(r['id']) is False)} |"
    )
    print(
        "| — FAILED (not real) where the optimal answer is real "
        f"| {sum(1 for r in nr if real.get(r['id']) is True)} |"
    )
    print(
        "| — FAILED (not real), optimal answer has no IR form "
        f"| {sum(1 for r in nr if real.get(r['id']) is None)} |"
    )
    print(f"| unverified (UNKNOWN) | {pct(len(unknown), n)} |")
    ccu = Counter(r.get("complex_check") for r in unknown)
    print(
        f"| — UNKNOWN, but the complex check passes | {ccu.get('passed', 0) + ccu.get('numeric', 0)} |"
    )
    for s, v in sorted(status.items()):
        if s != "answered":
            print(f"| no answer: {s} | {v} |")
    print()
    print("Verification statuses of answers:", dict(ver))
    print()
    print(f"Grades over all {n}: " + ", ".join(f"{g} {grades.get(g, 0)}" for g in "ABCVF"))
    print(
        f"Grades over the {len(graded)} with an optimal answer in IR: "
        + ", ".join(f"{g} {grades_graded.get(g, 0)}" for g in "ABCVF")
    )
    print()

    # times
    eng = [r["engine_seconds"] for r in rows if r["status"] not in ("unsupported",)]
    solved_t = [r["engine_seconds"] for r in verified]
    child = [r["solve_seconds"] for r in rows if r.get("solve_seconds") is not None]
    vt = [r["verify_seconds"] for r in answered if r.get("verify_seconds") is not None]
    print("## Time (seconds, wall clock, under contention)\n")
    print("| | n | median | p95 | max |\n|---|---|---|---|---|")
    for name, xs in (
        ("per problem (all, incl. 8 s timeouts)", eng),
        ("per verified problem", solved_t),
        ("rubi_integrate call in the child (answered or unevaluated)", child),
        ("verification in the parent", vt),
    ):
        if xs:
            print(
                f"| {name} | {len(xs)} | {statistics.median(xs):.2f} | {quantile(xs, 0.95):.2f} | {max(xs):.2f} |"
            )
    print()
    rss = [r["child_rss_mb"] for r in rows if r.get("child_rss_mb")]
    if rss:
        print(
            f"Child peak RSS (MB): median {statistics.median(rss):.0f}, p95 {quantile(rss, 0.95):.0f}, max {max(rss):.0f}"
        )
    starts = [m for m in meta if m.get("meta") == "start"]
    for m in starts:
        print(
            f"Worker start: import {m['import_seconds']} s, rule load {m['load_seconds']} s, "
            f"ready after {m['start_wall_seconds']} s, RSS {m['rss_mb']} MB, hashseed {m['hashseed']}"
        )
    restarts = sum(1 for r in rows if r.get("restarted"))
    print(f"Worker restarts during the run: {restarts}")
    print()

    # by chapter
    print("## By chapter\n")
    print(
        "| chapter | n | answered | verified | FAILED | UNKNOWN | timeout | grade A (of graded) |"
    )
    print("|---|---|---|---|---|---|---|---|")
    by: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in rows:
        by[r["stratum"]].append(r)
    for st in sorted(by):
        rs = by[st]
        a = sum(1 for r in rs if r["status"] == "answered")
        v = sum(1 for r in rs if r.get("verification") in ("passed", "numeric"))
        fl = sum(1 for r in rs if r.get("verification") == "failed")
        uk = sum(1 for r in rs if r.get("verification") == "unknown")
        to = sum(1 for r in rs if r["status"] == "timeout")
        g = [r for r in rs if r.get("optimal_leaf_count") is not None]
        ga = sum(1 for r in g if r["grade"] == "A")
        print(
            f"| {st} | {len(rs)} | {pct(a, len(rs))} | {pct(v, len(rs))} | {fl} | {uk} | {to} | {pct(ga, len(g))} |"
        )
    print()

    # no-answer details
    print("## No answer: details\n")
    det = Counter()
    for r in rows:
        if r["status"] not in ("answered",):
            d = r.get("detail", "")
            if r["status"] == "unreadable":
                d = d.split(":")[0] + ": " + d.split(":")[1][:50] if ":" in d else d
            det[(r["status"], d[:70])] += 1
    for (s, d), v in det.most_common(25):
        print(f"- {s}: {d} — {v}")
    print()

    # rules
    nrules = [len(r["rules"]) for r in verified if r.get("rules")]
    if nrules:
        print(
            f"Rules on the winning path (verified answers): median {statistics.median(nrules)}, "
            f"p95 {quantile(nrules, 0.95)}, max {max(nrules)}"
        )
        labels = sum(1 for r in verified for x in r["rules"] if isinstance(x, str))
        print(f"Non-rule labels in matched rules (e.g. DeactivateTrig): {labels}")
        rs = [r["rubi_steps"] for r in verified if r.get("rubi_steps")]
        print(f"Rubi's own step count (suite) for those problems: median {statistics.median(rs)}")
    print()
    print("## FAILED answers\n")
    for r in failed:
        print(
            f"- `{r['id']}` ({failure_kind(r)}; complex check: {r.get('complex_check')}): "
            f"{r.get('vmethod', '')[:160]}"
        )


if __name__ == "__main__":
    main()
