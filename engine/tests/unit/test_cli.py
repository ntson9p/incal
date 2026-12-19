from __future__ import annotations

import json
from pathlib import Path

import pytest

from incal.cli.main import main

CORPUS = r"""
title = "mini"
family = "derivative"

[[problem]]
id = "a"
latex = '\frac{d}{dx}x^2'
expect_status = "full_steps"

[[problem]]
id = "b"
latex = 'x^3'
task = "differentiate"
"""


def test_solve_text(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["solve", r"\frac{d}{dx}\left(3x^2+5x-7\right)"]) == 0
    out = capsys.readouterr().out
    assert "Answer:  6*x + 5" in out
    assert "Apply the sum rule" in out


def test_solve_json(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["solve", r"\frac{d}{dx}x^2", "--json"]) == 0
    doc = json.loads(capsys.readouterr().out)
    assert doc["answer"]["latex"] == "2x"


def test_solve_unsolved_exit_code(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["solve", "x^2+1"]) == 1
    assert "Status:  unsolved" in capsys.readouterr().out


def test_explain_writes_html(tmp_path: Path) -> None:
    out = tmp_path / "one.html"
    assert main(["explain", r"\frac{d}{dx}x^2", "--html", str(out)]) == 0
    html = out.read_text("utf-8")
    assert html.startswith("<!DOCTYPE html>") or html.lower().startswith("<!doctype html>")
    assert "diff.power" in html


def test_corpus_run_golden_cycle(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    corpus = tmp_path / "mini.toml"
    corpus.write_text(CORPUS, "utf-8")
    golden = tmp_path / "golden"
    report = tmp_path / "report.html"
    # first run: write the golden files
    assert main(["corpus", "run", str(corpus), "--golden", str(golden), "--update-golden"]) == 0
    assert sorted(p.name for p in golden.iterdir()) == ["a.json", "b.json"]
    # second run: unchanged
    args = ["corpus", "run", str(corpus), "--golden", str(golden), "--check-golden"]
    assert main([*args, "--html", str(report)]) == 0
    assert report.exists()
    # an edited golden file is reported
    doc = json.loads((golden / "a.json").read_text("utf-8"))
    doc["answer"]["latex"] = "3x"
    (golden / "a.json").write_text(json.dumps(doc), "utf-8")
    assert main(args) == 1
    assert "GOLDEN a" in capsys.readouterr().err


def test_corpus_status_gate(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    corpus = tmp_path / "gate.toml"
    corpus.write_text(
        '[[problem]]\nid = "z"\nlatex = \'x^2\'\nexpect_status = "full_steps"\n', "utf-8"
    )
    assert main(["corpus", "run", str(corpus)]) == 1
    assert "status unsolved, expected full_steps" in capsys.readouterr().err


def test_corpus_flags_need_golden(tmp_path: Path) -> None:
    corpus = tmp_path / "c.toml"
    corpus.write_text("", "utf-8")
    assert main(["corpus", "run", str(corpus), "--diff"]) == 2


def test_no_command_prints_help(capsys: pytest.CaptureFixture[str]) -> None:
    assert main([]) == 2
    assert "usage" in capsys.readouterr().out


def test_corpus_latency_budget(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    corpus = tmp_path / "t.toml"
    corpus.write_text("[[problem]]\nid = \"a\"\nlatex = '\\frac{d}{dx}x^2'\n", "utf-8")
    assert main(["corpus", "run", str(corpus), "--p95-ms", "60000"]) == 0
    assert "p95" in capsys.readouterr().out
    assert main(["corpus", "run", str(corpus), "--p95-ms", "0"]) == 1
    assert "LATENCY" in capsys.readouterr().err


def test_percentile_is_nearest_rank() -> None:
    from incal.corpus import percentile  # noqa: PLC0415
    from incal.report import CorpusEntry  # noqa: PLC0415

    def entry(ms: float) -> CorpusEntry:
        return CorpusEntry(id="p", family="f", solution=None, elapsed_ms=ms)  # type: ignore[typeddict-item]

    entries = [entry(float(ms)) for ms in range(1, 101)]
    assert percentile(entries, 95) == 95.0
    assert percentile(entries, 50) == 50.0
    assert percentile([], 95) == 0.0
