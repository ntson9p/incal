# SPDX-License-Identifier: AGPL-3.0-or-later
"""Summarize a Symja spike run (JSONL from run_symja.py) as Markdown tables.

Usage::

    python research/spikes/rubi/symja/summarize.py results/symja_v1.jsonl [more.jsonl ...]

Several files are concatenated (e.g. the three offsets of an every-3rd run).
Research code: not part of the engine.
"""

from __future__ import annotations

import json
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

OK = ("PASSED", "NUMERIC")


def pct(n: int, d: int) -> str:
    return f"{100 * n / d:.1f}%" if d else "–"


def quantile(xs: list[float], q: float) -> float:
    xs = sorted(xs)
    if not xs:
        return float("nan")
    k = min(len(xs) - 1, max(0, round(q * (len(xs) - 1))))
    return xs[k]


def summarize(rows: list[dict[str, Any]]) -> str:
    out: list[str] = []
    n = len(rows)
    status = Counter(r["status"] for r in rows)
    answered = [r for r in rows if r["status"] == "ok"]
    readable = [r for r in answered if r["read"] == "ok"]
    unreadable = [r for r in answered if r["read"] != "ok"]
    verified = [r for r in readable if r["verification"] in OK]
    failed = [r for r in readable if r["verification"] == "FAILED"]
    unknown = [r for r in readable if r["verification"] == "UNKNOWN"]
    grades = Counter(r["grade"] for r in verified)

    out.append("| metric | count | share of attempted |")
    out.append("|---|---:|---:|")
    out.append(f"| attempted | {n} | 100% |")
    out.append(f"| answered (no `Integrate` left) | {len(answered)} | {pct(len(answered), n)} |")
    out.append(f"| – answer read into IR | {len(readable)} | {pct(len(readable), n)} |")
    out.append(
        f"| – answer outside incal's IR (hypergeometric, elliptic, …) | {len(unreadable)} | "
        f"{pct(len(unreadable), n)} |"
    )
    out.append(f"| **verified** (PASSED/NUMERIC) | **{len(verified)}** | **{pct(len(verified), n)}** |")
    out.append(f"| wrong (FAILED) | {len(failed)} | {pct(len(failed), n)} |")
    out.append(f"| unverified (UNKNOWN) | {len(unknown)} | {pct(len(unknown), n)} |")
    for s in ("unevaluated", "timeout", "error", "crash", "harness-error"):
        if status.get(s):
            out.append(f"| not answered: {s} | {status[s]} | {pct(status[s], n)} |")
    for g in ("A", "B", "C", "V"):
        out.append(f"| grade {g} | {grades.get(g, 0)} | {pct(grades.get(g, 0), n)} |")
    graded = sum(grades.get(g, 0) for g in "ABC")
    out.append(
        f"| grade A among verified answers with an optimal IR form | {grades.get('A', 0)} / {graded} | "
        f"{pct(grades.get('A', 0), graded)} |"
    )
    out.append("")

    # per chapter
    by: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in rows:
        by[r["chapter"]].append(r)
    out.append("| chapter | attempted | answered | verified | wrong | unverified | verified rate |")
    out.append("|---|---:|---:|---:|---:|---:|---:|")
    for ch in sorted(by):
        rs = by[ch]
        a = sum(r["status"] == "ok" for r in rs)
        v = sum(r["status"] == "ok" and r["read"] == "ok" and r["verification"] in OK for r in rs)
        w = sum(r["verification"] == "FAILED" for r in rs)
        u = sum(r["verification"] == "UNKNOWN" for r in rs)
        out.append(f"| {ch} | {len(rs)} | {a} | {v} | {w} | {u} | {pct(v, len(rs))} |")
    out.append("")

    # timing
    def line(label: str, xs: list[float]) -> str:
        if not xs:
            return f"| {label} | – | – | – | – |"
        return (
            f"| {label} | {len(xs)} | {statistics.median(xs):.2f} | {quantile(xs, 0.95):.2f} | "
            f"{statistics.fmean(xs):.2f} |"
        )

    cpu_all = [r["cpu_ms"] / 1000 for r in rows if r.get("cpu_ms") is not None]
    wall_all = [r["symja_ms"] / 1000 for r in rows if r.get("symja_ms") is not None]
    cpu_ok = [r["cpu_ms"] / 1000 for r in answered if r.get("cpu_ms") is not None]
    wall_ok = [r["symja_ms"] / 1000 for r in answered if r.get("symja_ms") is not None]
    ver = [r["verify_s"] for r in rows if r.get("verify_s") is not None]
    out.append("| seconds per problem | n | median | p95 | mean |")
    out.append("|---|---:|---:|---:|---:|")
    out.append(line("Symja CPU (worker thread), all attempted", cpu_all))
    out.append(line("Symja wall (in the sidecar), all attempted", wall_all))
    out.append(line("Symja CPU, answered only", cpu_ok))
    out.append(line("Symja wall, answered only", wall_ok))
    out.append(line("incal verification (parent, wall)", ver))
    restarts = sum(bool(r.get("restarted")) for r in rows)
    out.append("")
    out.append(f"JVM restarts after a stuck timeout: {restarts}")
    out.append("")
    return "\n".join(out)


def kind(r: dict[str, Any]) -> str:
    """Why an answer failed: its derivative is not the integrand, or it is not real
    somewhere the integrand is (valid only for some signs of the parameters)."""
    return "not real" if "not real" in r["method"] else "derivative differs"


def wrong(rows: list[dict[str, Any]], sample: dict[str, dict[str, Any]]) -> str:
    failed = [r for r in rows if r["verification"] == "FAILED"]
    kinds = Counter(kind(r) for r in failed)
    not_real = [r for r in failed if kind(r) == "not real"]
    rubi_too = sum(sample.get(r["id"], {}).get("optimal_real") is False for r in not_real)
    out = [
        f"FAILED: {len(failed)} — derivative differs: {kinds.get('derivative differs', 0)}; "
        f"not real where the integrand is: {kinds.get('not real', 0)} "
        f"(Rubi's optimal answer is not real there either for {rubi_too} of these, "
        "by the sample's `optimal_real`)",
        "",
        "| id | kind | Rubi optimal real? | integrand (suite) | Symja's answer | verification |",
        "|---|---|---|---|---|---|",
    ]
    for r in sorted(failed, key=lambda r: (kind(r) != "derivative differs", r["index"])):
        p = sample.get(r["id"], {})
        raw = r["raw"] if len(r["raw"]) < 240 else r["raw"][:240] + " …"
        real = {True: "yes", False: "no"}.get(p.get("optimal_real"), "–")
        out.append(
            f"| {r['id']} | {kind(r)} | {real} | `{p.get('integrand', '?')}` | `{raw}` | {r['method']} |"
        )
    return "\n".join(out)


def main() -> None:
    import tomllib

    rows: list[dict[str, Any]] = []
    for name in sys.argv[1:]:
        rows += [json.loads(line) for line in Path(name).read_text("utf-8").splitlines() if line]
    rows.sort(key=lambda r: r["index"])
    root = Path(__file__).resolve().parents[4]
    data = tomllib.loads((root / "engine/tests/corpora/rubi_sample_v1.toml").read_text("utf-8"))
    sample = {p["id"]: p for p in data["problem"]}
    print(summarize(rows))
    print()
    print(wrong(rows, sample))


if __name__ == "__main__":
    main()
