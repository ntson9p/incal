# SPDX-License-Identifier: AGPL-3.0-or-later
"""Rubi rule applications from the Symja sidecar, as step lists.

The sidecar's TRACE command records every Integrate rule that fired (Symja's
rule number, the integral it rewrote, the instantiated right-hand side and
the evaluated result). This script renders them as nested step lists and
checks every step with incal's verifier: the step's result must be an
antiderivative of the step's integrand (both read with
:mod:`incal.bench.mathematica`, never evaluated).

Usage::

    PYTHONPATH=engine/src engine/.venv/bin/python research/spikes/rubi/symja/trace_steps.py \\
        --classpath "$BUILD/symja-sidecar-0.1.0.jar:$BUILD/lib/*" rubi-0-apostol-0040 ...

Arguments are sample ids or ``integrand@variable`` (Mathematica text). Set
``SYMJA_RUBI_SOURCES`` to show each fired rule's pattern from Symja's Java sources.
Research code: not part of the engine.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tomllib
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run_symja import SAMPLE, Sidecar  # noqa: E402

PLUMBING = ("deactivatetrig", "intsum", "expandintegrand", "activatetrig", "unintegrable")


def clean(text: str) -> str:
    """Drop Symja's context prefixes and the rule's condition for display."""
    text = text.replace("Rubi`", "").replace("§", "")
    depth = 0
    for i, ch in enumerate(text):  # cut at a top-level "/;"
        if ch in "[(":
            depth += 1
        elif ch in "])":
            depth -= 1
        elif ch == "/" and depth == 0 and text[i + 1 : i + 2] == ";":
            return text[:i]
    return text


def integrand_of(integral: str) -> tuple[str, str] | None:
    m = re.fullmatch(r"Integrate\[(.*),(\w+)\]", integral)
    return (m.group(1), m.group(2)) if m else None


def check(integral: str, result: str, rename: dict[str, str]) -> str:
    """incal's verdict on 'result is an antiderivative of the integral's integrand'."""
    from incal.bench.mathematica import MathematicaError, names, read, to_ir
    from incal.ir.nodes import Sym
    from incal.verify import antiderivative

    # Rubi's inert ("deactivated") trig functions are the ordinary ones for checking
    integral = re.sub(r"§(sin|cos|tan|cot|sec|csc)\[", lambda m: m.group(1).capitalize() + "[", integral)
    parts = integrand_of(integral)
    if parts is None or "Rubi`" in result or "§" in integral or "Integrate[" in result:
        return "not checkable (Rubi-internal form)"
    f_text, var = parts
    try:
        nf, nr = read(f_text), read(result)
        syms = {n: Sym(rename.get(n, n)) for n in sorted(names(nf) | names(nr) | {var})}
        f, r = to_ir(nf, syms), to_ir(nr, syms)
    except MathematicaError as err:
        return f"not readable ({err})"[:120]
    v = antiderivative(f, r, syms[var])
    if v.status.name == "FAILED" and "not real" in v.method:
        # the portfolio's one repair: ln u -> ln|u| (Rubi writes ln without |.|)
        from incal.oracle.engines.checks import abs_logs

        repaired = abs_logs(r, syms[var])
        if repaired != r:
            w = antiderivative(f, repaired, syms[var])
            if w.status.name in ("PASSED", "NUMERIC"):
                return f"{w.status.name} after ln u → ln|u| ({w.method})"[:160]
    return f"{v.status.name} ({v.method})"[:160]


SOURCES = os.environ.get("SYMJA_RUBI_SOURCES", "")
"""Directory with Symja 3.2.0's Rubi port (``org/matheclipse/core/integrate/rubi`` unpacked
from matheclipse-core-3.2.0-sources.jar), to show a fired rule's pattern; optional."""


def rule_lhs(rule: str) -> str:
    """The rule's left-hand side as written in Symja's Java port (if the sources are at hand)."""
    if not SOURCES or not Path(SOURCES).is_dir():
        return ""
    pat = re.compile(r"IIntegrate\(" + re.escape(rule) + r",(.*)")
    for f in sorted(Path(SOURCES).glob("IntRules*.java")):
        for line in f.read_text("utf-8").splitlines():
            m = pat.match(line.strip())
            if m:
                lhs = m.group(1).rstrip(",")
                return lhs if len(lhs) < 200 else lhs[:200] + "…"
    return ""


def render(label: str, fields: dict[str, Any], rename: dict[str, str]) -> str:
    out = [f"#### {label}", "", f"Symja's answer: `{fields.get('result', '')}`", ""]
    steps = fields.get("steps", [])
    if not steps:
        out.append("*No Rubi rule fired* (Symja answered outside its Rubi port).")
        return "\n".join(out) + "\n"
    shown = 0
    for line in steps:
        level, rule, integral, rhs, result = line.split("\t")
        indent = "  " * int(level)
        kind = " (plumbing)" if any(p in rhs.lower() for p in PLUMBING) else ""
        verdict = check(integral, result, rename)
        lhs = rule_lhs(rule)
        out.append(
            f"{indent}- **rule {rule}**{kind}: `{clean(integral)}` → `{clean(rhs)}`  \n"
            + (f"{indent}  pattern `{lhs}`  \n" if lhs else "")
            + f"{indent}  result `{clean(result)}`; incal: {verdict}"
        )
        shown += 1
    out.append("")
    out.append(f"{shown} rule applications.")
    return "\n".join(out) + "\n"


def stats(fields: dict[str, Any], rename: dict[str, str], p: dict[str, Any]) -> dict[str, Any]:
    """Per-problem trace statistics: does the answer come from Rubi rules, how many rules
    fired (with and without Rubi's plumbing rules), and how many steps incal verifies."""
    steps = [line.split("\t") for line in fields.get("steps", [])]
    plumbing = sum(any(k in rhs.lower() for k in PLUMBING) for _, _, _, rhs, _ in steps)
    verdicts = [check(integral, result, rename) for _, _, integral, _, result in steps]
    ok = sum(v.startswith(("PASSED", "NUMERIC")) for v in verdicts)
    failed = sum(v.startswith("FAILED") for v in verdicts)
    not_real = sum(v.startswith("FAILED") and "not real" in v for v in verdicts)
    checkable = sum(not v.startswith("not ") for v in verdicts)
    return {
        "id": p["id"],
        "status": fields.get("status"),
        "cpu_ms": int(fields.get("cpu_millis", 0) or 0),
        "rubi_steps_suite": p.get("rubi_steps"),
        "rules_fired": len(steps),
        "rules_without_plumbing": len(steps) - plumbing,
        "steps_checkable": checkable,
        "steps_verified": ok,
        "steps_failed": failed,
        "steps_failed_not_real": not_real,
        "steps": [
            {"level": int(lv), "rule": rule, "plumbing": any(k in rhs.lower() for k in PLUMBING),
             "verdict": v}
            for (lv, rule, _, rhs, _), v in zip(steps, verdicts, strict=True)
        ],
        "result": fields.get("result", "")[:500],
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--classpath", required=True)
    ap.add_argument("--seconds", type=float, default=30.0)
    ap.add_argument("--json", type=Path)
    ap.add_argument("--every", type=int, default=0, help="trace every n-th sample problem")
    ap.add_argument("--jsonl", type=Path, help="per-problem trace statistics (with --every)")
    ap.add_argument("items", nargs="*")
    a = ap.parse_args()
    sys.setrecursionlimit(20000)
    sample = {p["id"]: p for p in tomllib.loads(SAMPLE.read_text("utf-8"))["problem"]}
    sidecar = Sidecar(a.classpath, a.seconds, sys.stderr)
    records = []
    if a.every:
        ids = list(sample)[:: a.every]
        assert a.jsonl is not None
        with a.jsonl.open("w", encoding="utf-8") as fh:
            try:
                for item in ids:
                    p = sample[item]
                    rename = dict(kv.split("=", 1) for kv in p.get("rename", "").split())
                    fields, _ = sidecar.ask("TRACE", item, p["integrand"], p["variable"])
                    row = stats(fields, rename, p)
                    fh.write(json.dumps(row, ensure_ascii=False) + "\n")
                    fh.flush()
                    print(row["id"], row["status"], row["rules_fired"], row["rubi_steps_suite"],
                          file=sys.stderr, flush=True)
            finally:
                sidecar.stop()
        return
    try:
        for item in a.items:
            if item in sample:
                p = sample[item]
                integrand, var = p["integrand"], p["variable"]
                rename = dict(kv.split("=", 1) for kv in p.get("rename", "").split())
                label = f"{item} (Rubi: {p.get('rubi_steps')} steps; `{integrand}`)"
            else:
                integrand, var = item.rsplit("@", 1)
                rename = {}
                label = f"`{integrand}`"
            fields, _ = sidecar.ask("TRACE", item, integrand, var)
            records.append({"item": item, **fields})
            print(render(label, fields, rename))
    finally:
        sidecar.stop()
    if a.json:
        a.json.write_text(json.dumps(records, indent=1, ensure_ascii=False) + "\n", "utf-8")


if __name__ == "__main__":
    main()
