"""Run rubi-integrate on the Rubi sample and write one JSON line per problem.

    PYTHONPATH=engine/src engine/.venv/bin/python \
        research/spikes/rubi/rubi_integrate/run.py --shard 0/2 --out results/shard0.jsonl

Every answer is verified exactly as the portfolio verifies an engine's
answer (``incal.verify.antiderivative``, then the ``ln u → ln|u|`` repair
when the answer is not real where the integrand is, verified again in full)
and graded with ``incal.bench.parity.grade``.
"""

from __future__ import annotations

import argparse
import json
import signal
import sys
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from adapter import RubiIntegrateEngine
from incal.bench.parity import grade, load_sample, optimal_ir
from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Domain, Integral, Sym
from incal.ir.subst import substitute
from incal.oracle.engine import Candidate, Task
from incal.oracle.engines.checks import abs_logs
from incal.oracle.engines.portfolio import leaf_count
from incal.parse import parse_latex
from incal.verify import antiderivative

SAMPLE = Path(__file__).resolve().parents[4] / "engine/tests/corpora/rubi_sample_v1.toml"
SECONDS = 8.0
VERIFY_SECONDS = 120


class VerifyTimeout(Exception):
    pass


def _alarm(signum: int, frame: Any) -> None:
    raise VerifyTimeout


def verify(goal: Integral, answer: Any) -> tuple[Verification, Any, bool]:
    """The portfolio's check of an antiderivative (portfolio._State._check)."""
    v = antiderivative(goal.expr, answer, goal.var)
    if v.status is VStatus.FAILED and "not real" in v.method:
        repaired = abs_logs(answer, goal.var)
        if repaired != answer:
            w = antiderivative(goal.expr, repaired, goal.var)
            if w.status in (VStatus.PASSED, VStatus.NUMERIC):
                return (
                    Verification(w.status, f"{w.method}; after ln u → ln|u| ({v.method})"),
                    repaired,
                    True,
                )
    return v, answer, False


def complex_check(goal: Integral, answer: Any) -> Verification:
    """Diagnostic for answers that fail: the same check with every symbol
    complex, so realness is not required (Mathematica's semantics, where
    ``ln u`` for ``u < 0`` is ``ln|u| + iπ``). Passing means "right up to a
    piecewise constant, but not real where the integrand is"."""
    syms = {*goal.expr.free_symbols(), *answer.free_symbols(), goal.var}
    mapping = {s: Sym(s.name, Domain.COMPLEX) for s in syms}
    return antiderivative(
        substitute(goal.expr, mapping), substitute(answer, mapping), mapping[goal.var]
    )


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shard", default="0/1", help="i/n: problems with index ≡ i (mod n)")
    ap.add_argument("--ids", default="", help="comma-separated problem ids (overrides --shard)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--seconds", type=float, default=SECONDS)
    ap.add_argument("--trace", action="store_true")
    ap.add_argument("--hashseed", default="", help="PYTHONHASHSEED for the worker")
    args = ap.parse_args()

    problems = load_sample(SAMPLE)
    if args.ids:
        wanted = args.ids.split(",")
        problems = [p for p in problems if p.id in wanted]
    else:
        i, n = (int(v) for v in args.shard.split("/"))
        problems = [p for k, p in enumerate(problems) if k % n == i]

    env = {"PYTHONHASHSEED": args.hashseed} if args.hashseed else {}
    engine = RubiIntegrateEngine(trace=args.trace, env=env)
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    signal.signal(signal.SIGALRM, _alarm)
    with out.open("w") as f:
        ready = engine.start()
        f.write(json.dumps({"meta": "start", **ready}) + "\n")
        f.flush()
        for k, p in enumerate(problems):
            goal = parse_latex(p.latex).expr
            assert isinstance(goal, Integral)
            restarts = len(engine.starts)
            t0 = time.monotonic()
            result = engine.solve(Task("integral.indefinite", goal.expr, goal.var), args.seconds)
            engine_seconds = time.monotonic() - t0
            last = engine.last
            row: dict[str, Any] = {
                "id": p.id,
                "stratum": p.stratum,
                "source": p.source,
                "rubi_steps": p.rubi_steps,
                "optimal_leaf_count": p.optimal_leaf_count,
                "engine_seconds": round(engine_seconds, 4),
                "solve_seconds": last.get("solve_seconds"),
                "wall": last.get("wall"),
                "cpu_seconds": last.get("cpu_seconds"),
                "child_cpu": last.get("child_cpu"),
                "child_rss_mb": last.get("child_rss_mb"),
                "rules": last.get("rules"),
                "heads": last.get("heads"),
                "answer_text": last.get("answer", "")[:4000],
                "restarted": len(engine.starts) > restarts,
            }
            if args.trace:
                row["trace"] = last.get("trace")
            if isinstance(result, Candidate):
                row["status"] = "answered"
                t1 = time.monotonic()
                signal.alarm(VERIFY_SECONDS)
                try:
                    v, answer, repaired = verify(goal, result.answer)
                except VerifyTimeout:
                    v, answer, repaired = (
                        Verification(VStatus.UNKNOWN, f"verification over {VERIFY_SECONDS} s"),
                        result.answer,
                        False,
                    )
                except Exception as err:  # recorded, not hidden
                    v, answer, repaired = (
                        Verification(VStatus.UNKNOWN, f"verifier crashed: {err!r}"[:300]),
                        result.answer,
                        False,
                    )
                finally:
                    signal.alarm(0)
                row["verify_seconds"] = round(time.monotonic() - t1, 3)
                row["verification"] = v.status.value
                row["vmethod"] = v.method[:300]
                row["repaired"] = repaired
                row["leaf_count"] = leaf_count(answer)
                if v.status in (VStatus.PASSED, VStatus.NUMERIC):
                    try:
                        row["grade"] = grade(answer, goal.expr, optimal_ir(p))
                    except Exception as err:
                        row["grade"] = "V"
                        row["detail"] = f"grading failed: {err!r}"[:200]
                else:
                    row["grade"] = "F"
                    signal.alarm(VERIFY_SECONDS)
                    try:
                        c = complex_check(goal, result.answer)
                        row["complex_check"] = c.status.value
                        row["complex_method"] = c.method[:200]
                    except Exception as err:
                        row["complex_check"] = f"error: {err!r}"[:200]
                    finally:
                        signal.alarm(0)
            else:
                row["status"] = result.reason
                row["detail"] = result.detail[:300]
                row["grade"] = "F"
            f.write(json.dumps(row, ensure_ascii=False) + "\n")
            f.flush()
            print(
                f"[{k + 1}/{len(problems)}] {p.id}: {row['status']} {row.get('verification', '')} "
                f"{row['grade']} {row['engine_seconds']:.2f}s",
                flush=True,
            )
        f.write(json.dumps({"meta": "end", "starts": engine.starts}) + "\n")
    engine.close()


if __name__ == "__main__":
    main()
