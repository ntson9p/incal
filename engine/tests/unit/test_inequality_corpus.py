r"""The inequality corpus v1 (work package P4.6) and the runner's checks for
it.

The file checks: every input routes as an inequality in one unknown, ids
are unique, no two problems are the same inequality, and every problem
stores one reference set (SymPy's, confirmed by incal's certificate or by
Giac; Giac is not asked about ``≠``), its pieces parsing to statements on
``x`` alone, apart and from left to right. The stored sets are re-verified
by ``tools/inequality_corpus_check.py --check`` (it needs Giac); the CI job
``equations`` checks every answer against them.

The answer checks (``incal corpus run --check-answers``,
:func:`incal.corpus.answer_issues`) use rows of ``inequalities_v1.toml``
with their stored references. Wrong references (other ends, other
pieces) are put in on purpose to see the check catch them.
"""

from __future__ import annotations

import tomllib
from collections.abc import Sequence
from itertools import pairwise
from pathlib import Path
from typing import Any, cast

import pytest

from incal.cli.main import main
from incal.corpus import CorpusProblem, answer_issues, load_corpus, run_corpus
from incal.ir.nodes import Expr, Ne, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.report import CorpusEntry
from incal.router import route
from incal.solvers.inequality import sets
from incal.solvers.inequality.forms import statement_set

CORPUS = Path(__file__).parent.parent / "corpora" / "inequalities_v1.toml"
CONFIRMATIONS = {"certificate", "giac"}
X = Sym("x")


# -- the corpus file -----------------------------------------------------------------------
def _raw() -> list[dict[str, Any]]:
    data = tomllib.loads(CORPUS.read_text("utf-8"))
    assert data["family"] == "inequality"
    return cast(list[dict[str, Any]], data["problem"])


def _goal(latex: str) -> Expr:
    routed = route(parse_latex(latex).expr, "solve")
    assert routed.kind == "inequality" and routed.variable is not None, latex
    return substitute(routed.goal, {routed.variable: X})


def test_every_problem_is_an_inequality_in_one_unknown_and_distinct() -> None:
    corpus = load_corpus(CORPUS)  # also rejects duplicate ids
    assert len(corpus.problems) >= 150
    keys: dict[str, str] = {}
    for problem in corpus.problems:
        key = canonical_key(_goal(problem.latex))
        assert key not in keys, f"{problem.id} is the same inequality as {keys[key]}"
        keys[key] = problem.id


def test_every_problem_has_one_reference_set_and_only_full_steps_gates() -> None:
    for raw in _raw():
        pid = raw["id"]
        assert raw["oracle"] == "sympy", pid
        assert ("oracle_set" in raw) != ("oracle_all_real" in raw), pid
        if "oracle_all_real" in raw:
            assert raw["oracle_all_real"] is True, pid
        confirmed = raw["confirmed_by"]
        assert confirmed, pid
        assert set(confirmed) <= CONFIRMATIONS, pid
        if any(isinstance(n, Ne) for _, n in _goal(raw["latex"]).walk()):
            assert "giac" not in confirmed, pid  # Giac answers [] for ≠
        assert raw.get("expect_status", "full_steps") == "full_steps", pid
        assert raw.get("difficulty") in ("easy", "medium", "hard"), pid
        assert raw.get("category"), pid


def test_reference_pieces_parse_and_go_from_left_to_right() -> None:
    for problem in load_corpus(CORPUS).problems:
        var = route(parse_latex(problem.latex).expr, "solve").variable
        assert var is not None
        found: list[sets.RealSet] = []
        for piece in problem.pieces or ():
            s = parse_latex(piece).expr
            assert set(s.free_symbols()) == {var}, problem.id
            read = statement_set(s, var)
            assert read, (problem.id, piece)  # a solved piece, not empty
            found.append(read)
        for left, right in pairwise(found):
            # a piece ends below the next one's start, or at it with the
            # number between them left out (x < 2 or x > 2)
            last, first = left[-1], right[0]
            order = sets.compare(last.hi, first.lo)
            apart = order == 0 and not (last.hi_closed or first.lo_closed)
            assert order < 0 or apart, problem.id


def test_the_loader_reads_the_reference_sets() -> None:
    by_id = {p.id: p for p in load_corpus(CORPUS).problems}
    for raw in _raw():
        p = by_id[raw["id"]]
        assert p.family == "inequality"
        assert p.all_real is (raw.get("oracle_all_real") is True)
        stored = raw.get("oracle_set")
        assert p.pieces == (None if stored is None else tuple(stored))


def test_oracle_set_must_be_a_list(tmp_path: Path) -> None:
    path = tmp_path / "bad.toml"
    path.write_text(
        "family = \"inequality\"\n\n[[problem]]\nid = \"p\"\nlatex = 'x<1'\noracle_set = 'x < 1'\n",
        "utf-8",
    )
    with pytest.raises(ValueError, match="oracle_set must be a list"):
        load_corpus(path)


# -- answers against the references ------------------------------------------------------------
Row = tuple[str, str, Sequence[str] | None]
"""(id, latex, reference pieces); ``None`` for every real number."""

ROW_IDS = ("qdr001", "qdr005", "qdr013", "qdr014", "pol008", "rat010", "abs004", "exp006")
"""One interval, two pieces, no solution, every real number, a point and a
ray, an excluded number, an absolute value, an irrational end."""


def _row(pid: str) -> Row:
    raw = next(r for r in _raw() if r["id"] == pid)
    pieces = None if raw.get("oracle_all_real") else tuple(raw["oracle_set"])
    return pid, raw["latex"], pieces


def _toml(rows: Sequence[Row]) -> str:
    out = ['title = "answers"', 'family = "inequality"']
    for pid, latex, pieces in rows:
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'"]
        if pieces is None:
            out.append("oracle_all_real = true")
        else:
            out.append("oracle_set = [" + ", ".join(f"'{v}'" for v in pieces) + "]")
    return "\n".join(out) + "\n"


def _corpus(tmp_path: Path, rows: Sequence[Row]) -> Path:
    path = tmp_path / "answers.toml"
    path.write_text(_toml(rows), "utf-8")
    return path


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    rows = [_row(pid) for pid in ROW_IDS]
    corpus = load_corpus(_corpus(tmp_path, rows))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (len(rows), [])


def test_a_reference_written_otherwise_passes(tmp_path: Path) -> None:
    # the stored 2 < x < 3, as two inequalities that say the same
    rows: tuple[Row, ...] = (("qdr001", "x^2-5x+6<0", (r"3 > x > 2",)),)
    corpus = load_corpus(_corpus(tmp_path, rows))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (1, [])


@pytest.mark.parametrize(
    ("pid", "wrong"),
    [
        ("qdr001", (r"2 \le x < 3",)),  # an end that is not a solution
        ("qdr001", (r"2 < x < 4",)),  # another end
        ("qdr001", None),  # every real number
        ("qdr001", ()),  # no solution
        ("qdr005", (r"x \le -2",)),  # a piece missing
        ("qdr013", (r"x < 0",)),
        ("qdr014", ()),
        ("rat010", (r"x \ge 1",)),  # the excluded number kept
        ("exp006", (r"x < \ln 6",)),
    ],
)
def test_a_wrong_reference_is_caught(tmp_path: Path, pid: str, wrong: Sequence[str] | None) -> None:
    _, latex, _ = _row(pid)
    corpus = load_corpus(_corpus(tmp_path, ((pid, latex, wrong),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert issues[0].startswith(f"{pid}: ")
    assert "is not shown to have the solutions of the reference" in issues[0]


def test_no_answer_is_an_issue() -> None:
    problem = CorpusProblem(id="p", latex="x^2<4", family="inequality", pieces=("-2 < x < 2",))
    entry = cast(CorpusEntry, {"id": "p", "family": "inequality", "solution": {"answer": None}})
    assert answer_issues([problem], [entry]) == (1, ["p: no answer; the reference is -2 < x < 2"])


def test_inequality_problems_without_a_reference_are_skipped() -> None:
    bare = (CorpusProblem(id="q", latex="x^2<4", family="inequality"),)
    assert answer_issues(bare, run_corpus(bare)) == (0, [])


def test_the_cli_checks_inequality_answers(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    good = _corpus(tmp_path, [_row(pid) for pid in ROW_IDS[:4]])
    assert main(["corpus", "run", str(good), "--check-answers", "--no-unknown-steps"]) == 0
    out = capsys.readouterr().out
    assert "answers checked against the references: 4, not shown equal: 0" in out
    bad = tmp_path / "bad.toml"
    bad.write_text(_toml((("qdr001", "x^2-5x+6<0", (r"2 < x < 4",)),)), "utf-8")
    assert main(["corpus", "run", str(bad), "--check-answers"]) == 1
    assert "ANSWER qdr001:" in capsys.readouterr().err
