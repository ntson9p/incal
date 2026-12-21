r"""The runner's check of limit answers against the corpus reference
(``incal corpus run --check-answers``, :func:`incal.corpus.answer_issues`).

The problems and their references are rows of ``limits_v1.toml``, where the
references come from the answer engines. A wrong reference is put in on
purpose to see the check catch it.
"""

from __future__ import annotations

from pathlib import Path
from typing import cast

import pytest

from incal.cli.main import main
from incal.corpus import CorpusProblem, answer_issues, load_corpus, run_corpus
from incal.report import CorpusEntry

# (id, latex, reference) from limits_v1.toml: a value printed as in the
# reference, a value printed in another form (the engine writes \frac{1}{e}),
# and a limit that does not exist.
ROWS = (
    ("dir001", r"\lim_{x\to 2}\left(3x^2-5x+1\right)", "3"),
    ("ipow003", r"\lim_{x\to\infty}\left(1-\frac{1}{x}\right)^{x}", "e^{-1}"),
    ("side003", r"\lim_{x\to 0}\frac{|x|}{x}", r"\text{DNE}"),
)


def _toml(rows: tuple[tuple[str, str, str], ...], family: str = "limit") -> str:
    out = ['title = "answers"', f'family = "{family}"']
    for pid, latex, reference in rows:
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'"]
        out.append(f"oracle_answer = '{reference}'")
    return "\n".join(out) + "\n"


def _corpus(tmp_path: Path, rows: tuple[tuple[str, str, str], ...], family: str = "limit") -> Path:
    path = tmp_path / "answers.toml"
    path.write_text(_toml(rows, family), "utf-8")
    return path


def test_the_loader_reads_the_reference(tmp_path: Path) -> None:
    corpus = load_corpus(_corpus(tmp_path, ROWS))
    assert [p.reference for p in corpus.problems] == [r[2] for r in ROWS]


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    corpus = load_corpus(_corpus(tmp_path, ROWS))
    entries = run_corpus(corpus.problems)
    assert answer_issues(corpus.problems, entries) == (3, [])


@pytest.mark.parametrize(
    ("row", "wrong", "says"),
    [
        (ROWS[0], "4", "not shown equal"),
        (ROWS[1], "e", "not shown equal"),
        (ROWS[0], r"\text{DNE}", "the answer is 3"),
        (ROWS[2], "0", r"the answer is \text{does not exist}"),
    ],
)
def test_a_wrong_reference_is_caught(
    tmp_path: Path, row: tuple[str, str, str], wrong: str, says: str
) -> None:
    corpus = load_corpus(_corpus(tmp_path, ((row[0], row[1], wrong),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert issues[0].startswith(f"{row[0]}: ")
    assert says in issues[0]


def test_no_answer_is_an_issue() -> None:
    problem = CorpusProblem(id="p", latex=ROWS[0][1], family="limit", reference="3")
    entry = cast(CorpusEntry, {"id": "p", "family": "limit", "solution": {"answer": None}})
    assert answer_issues([problem], [entry]) == (1, ["p: no answer; the reference is 3"])


def test_other_families_and_problems_without_reference_are_skipped(tmp_path: Path) -> None:
    derivative = load_corpus(
        _corpus(tmp_path, (("d1", r"\frac{d}{dx}x^2", "3"),), family="derivative")
    )
    assert answer_issues(derivative.problems, run_corpus(derivative.problems)) == (0, [])
    bare = (CorpusProblem(id="q", latex=ROWS[0][1], family="limit"),)
    assert answer_issues(bare, run_corpus(bare)) == (0, [])


def test_the_cli_fails_on_a_wrong_reference(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    good = _corpus(tmp_path, ROWS)
    assert main(["corpus", "run", str(good), "--check-answers"]) == 0
    out = capsys.readouterr().out
    assert "answers checked against the references: 3, not shown equal: 0" in out
    bad = tmp_path / "bad.toml"
    bad.write_text(_toml(((ROWS[0][0], ROWS[0][1], "4"),)), "utf-8")
    assert main(["corpus", "run", str(bad), "--check-answers"]) == 1
    assert "ANSWER dir001:" in capsys.readouterr().err


def test_the_cli_fails_when_nothing_could_be_checked(tmp_path: Path) -> None:
    path = _corpus(tmp_path, (("d1", r"\frac{d}{dx}x^2", "3"),), family="derivative")
    assert main(["corpus", "run", str(path), "--check-answers"]) == 1
