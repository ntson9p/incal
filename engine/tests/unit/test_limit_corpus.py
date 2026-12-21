"""The limit corpus v1 (work package P3.1): every input parses to a
``Limit``, ids are unique and no two problems are the same limit.

The stored answers are re-verified by ``tools/limit_corpus_check.py
--check`` (it needs the answer engines); this test only checks the file.
"""

from __future__ import annotations

import tomllib
from pathlib import Path

from incal.corpus import load_corpus
from incal.ir.nodes import Limit
from incal.parse import parse_latex

CORPUS = Path(__file__).parent.parent / "corpora" / "limits_v1.toml"


def test_every_problem_parses_to_a_limit() -> None:
    corpus = load_corpus(CORPUS)  # also rejects duplicate ids
    assert len(corpus.problems) >= 400
    wrong = []
    for problem in corpus.problems:
        expr = parse_latex(problem.latex).expr
        if not isinstance(expr, Limit):
            wrong.append((problem.id, type(expr).__name__))
    assert wrong == []


def test_ids_are_unique_and_problems_distinct() -> None:
    raw = tomllib.loads(CORPUS.read_text("utf-8"))
    assert raw["family"] == "limit"
    ids = [p["id"] for p in raw["problem"]]
    assert len(ids) == len(set(ids))
    limits = [parse_latex(p["latex"]).expr for p in raw["problem"]]
    assert len(limits) == len(set(limits))


def test_every_problem_has_a_reference_answer_and_only_full_steps_gates() -> None:
    raw = tomllib.loads(CORPUS.read_text("utf-8"))
    missing = [p["id"] for p in raw["problem"] if "oracle_answer" not in p or "oracle" not in p]
    assert missing == []
    gates = {p.get("expect_status") for p in raw["problem"]}
    assert gates <= {None, "full_steps"}
    corpus = load_corpus(CORPUS)
    pairs = zip(corpus.problems, raw["problem"], strict=True)
    assert all(p.reference == r["oracle_answer"] for p, r in pairs)
    dne = [p for p in raw["problem"] if p["oracle_answer"] == r"\text{DNE}"]
    assert all(p.get("dne") in ("sides", "oscillation") for p in dne)
    assert all("left" in p and "right" in p for p in dne if p["dne"] == "sides")
