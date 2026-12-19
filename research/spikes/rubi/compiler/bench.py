"""Measure the compiled subset on the Rubi sample (same metrics as the other
candidates). ``python bench.py [--all] [--workers 2] [--out results.json]``.

Covered problems: the sample problems from the suite files of chapter
1.1.1 (the compiled sections). ``--all`` also runs every other sample
problem, to count how much of the whole sample the subset answers.
"""

from __future__ import annotations

import json
import signal
import statistics
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
SAMPLE = ROOT / "engine/tests/corpora/rubi_sample_v1.toml"
COVERED_PREFIX = "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/"


class _Timeout(Exception):
    pass


def _alarm(signum: int, frame: object) -> None:
    raise _Timeout


def run_one(args: tuple[str, str, str, str, int | None, bool]) -> dict[str, object]:
    pid, latex, source, optimal_text, optimal_leaves, covered = args
    sys.setrecursionlimit(20000)
    from incal.bench.parity import SampleProblem, grade, optimal_ir
    from incal.ir.nodes import Integral
    from incal.oracle.engines.portfolio import leaf_count
    from incal.parse import parse_latex
    from incal.present.latex import to_latex

    import solve

    rec: dict[str, object] = {"id": pid, "source": source, "covered": covered}
    t0 = time.perf_counter()
    limit = 30 if covered else 10
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(limit + 30)  # hard stop (verification included)
    try:
        goal = parse_latex(latex).expr
        assert isinstance(goal, Integral)
        o = solve.solve(goal, seconds=limit)
        rec.update(
            status=o.status,
            answer_status=o.answer_status,
            answer_status_cond=o.answer_status_cond,
            steps=o.steps_verified,
            detail=o.detail,
            rules=o.rules_used,
            missing=o.missing,
            solve_seconds=o.seconds,
        )
        if o.answer is not None:
            rec["answer"] = to_latex(o.answer)
            rec["leaf_count"] = leaf_count(o.answer)
            if o.answer_status in ("passed", "numeric"):
                p = SampleProblem(pid, latex, source, 0, optimal_text, _rename(pid), optimal_leaves)
                rec["grade"] = grade(o.answer, goal.expr, optimal_ir(p))
            assert o.derivation is not None
            rec["n_steps"] = len(o.derivation.steps)
            bad = [
                {"rule": st.rule_id, "why": st.verification.method[:200] if st.verification else ""}
                for st in o.derivation.steps
                if st.verification is not None and st.verification.status.value in ("failed", "unknown")
            ]
            rec["bad_steps"] = bad
    except _Timeout:
        rec["status"] = "time"
    except Exception as err:  # recorded, never hidden
        rec["status"] = "error"
        rec["detail"] = f"{type(err).__name__}: {err}"[:300]
    finally:
        signal.alarm(0)
    rec["seconds"] = round(time.perf_counter() - t0, 3)
    return rec


_RENAMES: dict[str, str] = {}


def _rename(pid: str) -> str:
    return _RENAMES.get(pid, "")


def main() -> None:
    import tomllib

    argv = sys.argv[1:]
    workers = int(argv[argv.index("--workers") + 1]) if "--workers" in argv else 2
    out = Path(argv[argv.index("--out") + 1]) if "--out" in argv else Path(__file__).with_name("results.json")
    only = argv[argv.index("--only") + 1] if "--only" in argv else None
    ids = set(Path(argv[argv.index("--ids") + 1]).read_text().split()) if "--ids" in argv else None
    data = tomllib.loads(SAMPLE.read_text("utf-8"))
    tasks = []
    for p in data["problem"]:
        covered = p["source"].startswith(COVERED_PREFIX)
        if not covered and "--all" not in argv:
            continue
        if only and only not in p["id"]:
            continue
        if ids is not None and p["id"] not in ids:
            continue
        _RENAMES[p["id"]] = p.get("rename", "")
        tasks.append((p["id"], p["latex"], p["source"], p["optimal"], p.get("optimal_leaf_count"), covered))
    t0 = time.time()
    rows = []
    with ProcessPoolExecutor(max_workers=workers, initializer=_init, initargs=(dict(_RENAMES),)) as ex:
        for rec in ex.map(run_one, tasks, chunksize=1):
            rows.append(rec)
            print(rec["id"], rec.get("status"), rec.get("answer_status", ""), rec.get("grade", ""), rec["seconds"], str(rec.get("detail", ""))[:80], flush=True)
    meta = {"workers": workers, "wall_seconds": round(time.time() - t0, 1), "problems": len(rows)}
    out.write_text(json.dumps({"meta": meta, "rows": rows}, indent=1))
    summarize(rows)


def _init(renames: dict[str, str]) -> None:
    _RENAMES.update(renames)


def summarize(rows: list[dict[str, object]]) -> None:
    for label, sel in (("covered (1.1.1)", [r for r in rows if r["covered"]]), ("rest of sample", [r for r in rows if not r["covered"]])):
        if not sel:
            continue
        answered = [r for r in sel if r.get("status") == "answered"]
        verified = [r for r in answered if r.get("answer_status") in ("passed", "numeric")]
        wrong = [r for r in answered if r.get("answer_status") == "failed"]
        unver = [r for r in answered if r.get("answer_status") == "unknown"]
        grades = Counter(r.get("grade") for r in verified)
        secs = sorted(float(r["seconds"]) for r in sel)  # type: ignore[arg-type]
        print(f"== {label}: {len(sel)} problems")
        print(f"answered {len(answered)}, verified {len(verified)}, wrong {len(wrong)}, unverified {len(unver)}")
        print("grades", dict(grades))
        print("status", dict(Counter(r.get("status") for r in sel)))
        if secs:
            print(f"median {statistics.median(secs):.2f}s p95 {secs[int(0.95 * (len(secs) - 1))]:.2f}s")


if __name__ == "__main__":
    main()
