"""The Phase 0 corpus: every problem meets its status gate, no verification
fails, solutions match the approved golden files, and output is
deterministic across hash seeds (CLAUDE.md CI gates)."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from incal.corpus import (
    fingerprint,
    load_corpus,
    load_golden,
    problems_with_issues,
    run_corpus,
)
from incal.report import classify

ROOT = Path(__file__).parent
CORPUS = ROOT / "corpora" / "derivatives_phase0.toml"
GOLDEN = ROOT / "golden" / "derivatives_phase0"


def test_corpus_has_no_issues_and_matches_golden() -> None:
    corpus = load_corpus(CORPUS)
    entries = run_corpus(corpus.problems)
    assert problems_with_issues(corpus.problems, entries) == []
    golden = load_golden(GOLDEN)
    assert golden, "golden files missing: run `incal corpus run ... --update-golden`"
    changed = [
        e["id"] for e in entries if classify(e["solution"], golden.get(e["id"])) != "unchanged"
    ]
    assert changed == [], "solutions differ from golden files; review the HTML diff"


def _run_with_seed(seed: str, out: Path) -> bytes:
    env = {**os.environ, "PYTHONHASHSEED": seed}
    subprocess.run(
        [sys.executable, "-m", "incal.cli.main", "corpus", "run", str(CORPUS), "--json", str(out)],
        check=False,
        env=env,
        capture_output=True,
    )
    return out.read_bytes()


def test_output_is_byte_identical_across_hash_seeds(tmp_path: Path) -> None:
    a = _run_with_seed("0", tmp_path / "a.json")
    b = _run_with_seed("12345", tmp_path / "b.json")
    assert a == b


def test_worker_processes_give_the_same_solutions() -> None:
    problems = load_corpus(CORPUS).problems[:8]
    serial = fingerprint(run_corpus(problems))
    parallel = fingerprint(run_corpus(problems, jobs=2))
    assert parallel == serial
    assert [f["id"] for f in serial] == [p.id for p in problems]
    assert all(f["status"] == "full_steps" and f["rules"] for f in serial)
