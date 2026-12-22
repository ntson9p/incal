r"""The system corpus v1 (work package P4.7) and the runner's checks for it.

The file checks: every input routes as a system of equations, ids are
unique, no two problems are the same system, and every problem stores one
reference (SymPy's solutions, confirmed by incal's certificates or by
Giac), each solution its equations ``u = value`` in the unknowns' order,
with values in the free unknowns only. The stored solutions are re-verified
by ``tools/system_corpus_check.py --check`` (it needs Giac); the CI job
``equations`` checks every answer against them.

The answer checks (``incal corpus run --check-answers``,
:func:`incal.corpus.answer_issues`) use rows of ``systems_v1.toml`` with
their stored references. Wrong references (another value, a solution
missing or added, another line of solutions, none) are put in on purpose to
see the check catch them.
"""

from __future__ import annotations

import tomllib
from collections.abc import Sequence
from pathlib import Path
from typing import Any, cast

import pytest

from incal.cli.main import main
from incal.corpus import (
    CorpusProblem,
    answer_issues,
    answer_solutions,
    load_corpus,
    reference_solutions,
    run_corpus,
)
from incal.ir.build import num, system_answer
from incal.ir.nodes import Eq, Int, Sym
from incal.ir.normal import canonical_key
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.report import CorpusEntry
from incal.router import route
from incal.verify.systems import system_points

CORPUS = Path(__file__).parent.parent / "corpora" / "systems_v1.toml"
CONFIRMATIONS = {"certificate", "giac"}
X, Y, Z = Sym("x"), Sym("y"), Sym("z")


# -- the corpus file -----------------------------------------------------------------------
def _raw() -> list[dict[str, Any]]:
    data = tomllib.loads(CORPUS.read_text("utf-8"))
    assert data["family"] == "system"
    return cast(list[dict[str, Any]], data["problem"])


def _unknowns(latex: str) -> tuple[Sym, ...]:
    routed = route(parse_latex(latex).expr, "solve")
    assert routed.kind == "system" and routed.unknowns, latex
    return routed.unknowns


def test_every_problem_is_a_system_and_distinct() -> None:
    corpus = load_corpus(CORPUS)  # also rejects duplicate ids
    assert len(corpus.problems) >= 150
    keys: dict[str, str] = {}
    for problem in corpus.problems:
        routed = route(parse_latex(problem.latex).expr, "solve")
        assert routed.kind == "system", problem.id
        key = canonical_key(routed.goal)
        assert key not in keys, f"{problem.id} is the same system as {keys[key]}"
        keys[key] = problem.id


def test_every_problem_has_one_reference_and_only_full_steps_gates() -> None:
    for raw in _raw():
        pid = raw["id"]
        assert raw["oracle"] == "sympy", pid
        assert isinstance(raw["oracle_solutions"], list), pid
        confirmed = raw["confirmed_by"]
        assert confirmed, pid
        assert set(confirmed) <= CONFIRMATIONS, pid
        assert raw.get("expect_status", "full_steps") == "full_steps", pid
        assert raw.get("difficulty") in ("easy", "medium", "hard"), pid
        assert raw.get("category"), pid


def test_reference_solutions_are_points_in_the_unknowns_order() -> None:
    for problem in load_corpus(CORPUS).problems:
        unknowns = _unknowns(problem.latex)
        solutions = problem.solutions
        assert solutions is not None, problem.id
        statement = reference_solutions(solutions, unknowns)
        points = system_points(statement, unknowns)  # values in the free unknowns only
        assert points is not None, problem.id
        assert len(set(points)) == len(points), problem.id
        for solution in solutions:
            given = [parse_latex(e).expr for e in solution]
            assert all(isinstance(e, Eq) for e in given), problem.id
            order = [unknowns.index(cast(Sym, cast(Eq, e).lhs)) for e in given]
            assert order == sorted(order), problem.id


def test_the_loader_reads_the_reference_solutions() -> None:
    by_id = {p.id: p for p in load_corpus(CORPUS).problems}
    for raw in _raw():
        p = by_id[raw["id"]]
        assert p.family == "system"
        assert p.solutions == tuple(tuple(s) for s in raw["oracle_solutions"])


def test_oracle_solutions_must_be_a_list_of_lists(tmp_path: Path) -> None:
    path = tmp_path / "bad.toml"
    path.write_text(
        'family = "system"\n\n[[problem]]\nid = "p"\nlatex = \'x+y=1, x-y=1\'\n'
        "oracle_solutions = ['x = 1', 'y = 0']\n",
        "utf-8",
    )
    with pytest.raises(ValueError, match="oracle_solutions must be a list of lists"):
        load_corpus(path)


# -- reading answers and references ----------------------------------------------------------
@pytest.mark.parametrize(
    ("points", "unknowns"),
    [
        ([[Int(3), Int(2)]], (X, Y)),  # one solution
        ([[Int(3), Int(4)], [Int(4), Int(3)]], (X, Y)),  # two
        ([], (X, Y)),  # none
        ([[parse_latex("2 - y").expr, None]], (X, Y)),  # y is free
        ([[parse_latex(r"\frac{1}{2} - \frac{z}{2}").expr, Int(1), None]], (X, Y, Z)),
        ([[parse_latex(r"-2\sqrt{2}").expr, parse_latex(r"-\sqrt{2}").expr]], (X, Y)),
        ([[Int(2)], [num(-2)]], (X,)),  # one unknown
    ],
)
def test_an_answer_reads_back_as_it_was_written(
    points: list[list[Any]], unknowns: tuple[Sym, ...]
) -> None:
    answer = system_answer(points, unknowns)
    assert answer_solutions(to_latex(answer), unknowns) == answer


def test_an_answer_that_does_not_read_says_why() -> None:
    found = answer_solutions(r"x = 1 \text{ and } y = \frac{1}{", (X, Y))
    assert isinstance(found, str) and found.startswith("cannot read the answer")


def test_a_reference_must_give_distinct_unknowns() -> None:
    with pytest.raises(ValueError, match="distinct unknowns"):
        reference_solutions((("x = 1", "x = 2"),), (X, Y))
    with pytest.raises(ValueError, match="distinct unknowns"):
        reference_solutions((("z = 1",),), (X, Y))


# -- answers against the references ------------------------------------------------------------
Row = tuple[str, str, Sequence[Sequence[str]]]
"""(id, latex, reference solutions)."""

ROW_IDS = ("sub001", "lsp005", "lsp006", "ln3001", "lbg011", "nln007", "nln023", "one002", "oth006")
"""One solution, none, a free unknown, three unknowns, two free unknowns,
two solutions, none of a nonlinear system, one unknown, a system beyond
the first methods (``xy = 4``)."""


def _row(pid: str) -> Row:
    raw = next(r for r in _raw() if r["id"] == pid)
    return pid, raw["latex"], raw["oracle_solutions"]


def _toml(rows: Sequence[Row]) -> str:
    out = ['title = "answers"', 'family = "system"']
    for pid, latex, solutions in rows:
        written = ", ".join("[" + ", ".join(f"'{e}'" for e in s) + "]" for s in solutions)
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'"]
        out.append(f"oracle_solutions = [{written}]")
    return "\n".join(out) + "\n"


def _corpus(tmp_path: Path, rows: Sequence[Row]) -> Path:
    path = tmp_path / "answers.toml"
    path.write_text(_toml(rows), "utf-8")
    return path


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    rows = [_row(pid) for pid in ROW_IDS]
    corpus = load_corpus(_corpus(tmp_path, rows))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (len(rows), [])


@pytest.mark.parametrize(
    ("pid", "written"),
    [
        ("nln007", [["x = 3", "y = 1"], ["x = 1", "y = 3"]]),  # the solutions in another order
        ("sub001", [["y = 4", "x = 6"]]),  # the equations in another order
        ("lfm008", [["x = 4.5", "y = 5"]]),  # a decimal
        ("lsp006", [[r"y = \frac{x - 3}{2}"]]),  # the other unknown free
    ],
)
def test_a_reference_written_otherwise_passes(
    tmp_path: Path, pid: str, written: Sequence[Sequence[str]]
) -> None:
    _, latex, _ = _row(pid)
    corpus = load_corpus(_corpus(tmp_path, ((pid, latex, written),)))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (1, [])


@pytest.mark.parametrize(
    ("pid", "wrong"),
    [
        ("sub001", [["x = 6", "y = 5"]]),  # another value
        ("sub001", []),  # no solution
        ("sub001", [["x = 6"]]),  # y free: more solutions
        ("lsp006", [["x = 2y - 3"]]),  # another line of solutions
        ("lsp006", []),
        ("lsp006", [["x = 3", "y = 0"]]),  # one of the solutions only
        ("lsp005", [["x = 1 - y"]]),  # solutions where there are none
        ("nln007", [["x = 1", "y = 3"]]),  # a solution missing
        ("nln007", [["x = 1", "y = 3"], ["x = 3", "y = 2"]]),
        ("nln023", [["x = 0", "y = 1"]]),
        ("one002", [["x = 2"]]),
        ("oth006", [["x = 2", "y = 2"]]),
    ],
)
def test_a_wrong_reference_is_caught(
    tmp_path: Path, pid: str, wrong: Sequence[Sequence[str]]
) -> None:
    _, latex, _ = _row(pid)
    corpus = load_corpus(_corpus(tmp_path, ((pid, latex, wrong),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert issues[0].startswith(f"{pid}: ")
    assert "is not shown to have the solutions of the reference" in issues[0]


def test_no_answer_is_an_issue() -> None:
    problem = CorpusProblem(
        id="p", latex="x+y=1, x-y=1", family="system", solutions=(("x = 1", "y = 0"),)
    )
    entry = cast(CorpusEntry, {"id": "p", "family": "system", "solution": {"answer": None}})
    expected = r"p: no answer; the reference is (x = 1\text{ and }y = 0)"
    assert answer_issues([problem], [entry]) == (1, [expected])


def test_system_problems_without_a_reference_are_skipped() -> None:
    bare = (CorpusProblem(id="q", latex="x+y=1, x-y=1", family="system"),)
    assert answer_issues(bare, run_corpus(bare)) == (0, [])


def test_the_cli_checks_system_answers(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    good = _corpus(tmp_path, [_row(pid) for pid in ROW_IDS[:4]])
    assert main(["corpus", "run", str(good), "--check-answers", "--no-unknown-steps"]) == 0
    out = capsys.readouterr().out
    assert "answers checked against the references: 4, not shown equal: 0" in out
    bad = tmp_path / "bad.toml"
    bad.write_text(_toml((("sub001", "x+y=10, x-y=2", [["x = 6", "y = 5"]]),)), "utf-8")
    assert main(["corpus", "run", str(bad), "--check-answers"]) == 1
    assert "ANSWER sub001:" in capsys.readouterr().err
