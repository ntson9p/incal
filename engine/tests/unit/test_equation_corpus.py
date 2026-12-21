r"""The equation corpora v1 (work packages P4.2 and P4.5) and the runner's
checks for them.

The file checks: every input routes as an equation in one unknown, ids are
unique, no two problems are the same equation, and every problem stores one
reference set, in increasing order and in a form that parses. The stored
sets are re-verified by ``tools/equation_corpus_check.py --check`` (it needs
Giac); the CI job ``equations`` checks every answer against them.

The answer checks (``incal corpus run --check-answers``,
:func:`incal.corpus.answer_issues`) use rows of ``equations_v1.toml``, whose
references come from SymPy and are confirmed by Giac or by incal's
certificates. Wrong references are put in on purpose to see the check catch
them. ``equations_trig_v1.toml`` stores families ``x = a + p k`` as well
(``oracle_families``); an answer must then be shown to have the same
solutions.
"""

from __future__ import annotations

import tomllib
from collections.abc import Sequence
from itertools import pairwise
from pathlib import Path
from typing import Any, cast

import mpmath
import pytest

from incal.cli.main import main
from incal.corpus import (
    OR_LATEX,
    CorpusProblem,
    answer_issues,
    load_corpus,
    run_corpus,
    unknown_step_issues,
)
from incal.ir.nodes import Eq, Expr, Int, Or, Sym
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.report import CorpusEntry
from incal.router import route
from incal.verify.evaluate import mp_value

CORPUS = Path(__file__).parent.parent / "corpora" / "equations_v1.toml"
TRIG = Path(__file__).parent.parent / "corpora" / "equations_trig_v1.toml"
CONFIRMATIONS = {"certificate", "giac"}


# -- the corpus file -----------------------------------------------------------------------
def _raw() -> list[dict[str, Any]]:
    data = tomllib.loads(CORPUS.read_text("utf-8"))
    assert data["family"] == "equation"
    return cast(list[dict[str, Any]], data["problem"])


def test_every_problem_is_an_equation_in_one_unknown_and_distinct() -> None:
    corpus = load_corpus(CORPUS)  # also rejects duplicate ids
    assert len(corpus.problems) >= 300
    keys: dict[str, str] = {}
    for problem in corpus.problems:
        routed = route(parse_latex(problem.latex).expr, "solve")
        assert isinstance(routed.goal, Eq), problem.id
        assert routed.variable is not None, problem.id
        key = canonical_key(substitute(routed.goal, {routed.variable: Sym("x")}))
        assert key not in keys, f"{problem.id} is the same equation as {keys[key]}"
        keys[key] = problem.id


def test_every_problem_has_one_reference_set_and_only_full_steps_gates() -> None:
    for raw in _raw():
        pid = raw["id"]
        assert raw["oracle"] == "sympy", pid
        assert ("oracle_values" in raw) != ("oracle_all_real" in raw), pid
        if "oracle_all_real" in raw:
            assert raw["oracle_all_real"] is True, pid
        confirmed = raw["confirmed_by"]
        assert confirmed, pid
        assert set(confirmed) <= CONFIRMATIONS, pid
        assert raw.get("expect_status", "full_steps") == "full_steps", pid
        assert raw.get("difficulty") in ("easy", "medium", "hard"), pid
        assert raw.get("category"), pid


def test_reference_values_parse_and_increase() -> None:
    for problem in load_corpus(CORPUS).problems:
        values = [parse_latex(v).expr for v in problem.values or ()]
        for v in values:
            assert not v.free_symbols(), problem.id
        numbers = [_number(v) for v in values]
        assert all(abs(mpmath.im(n)) < mpmath.mpf(10) ** -20 for n in numbers), problem.id
        reals = [mpmath.re(n) for n in numbers]
        assert all(a < b for a, b in pairwise(reals)), problem.id


def _number(e: Expr) -> Any:
    """The value of a constant expression at 30 digits."""
    with mpmath.workdps(30):
        v = mp_value(e, {})
    assert v is not None
    return v


def test_the_loader_reads_the_reference_sets() -> None:
    by_id = {p.id: p for p in load_corpus(CORPUS).problems}
    assert by_id["qfa001"].values == ("2", "3")
    assert by_id["qfa001"].all_real is False
    assert by_id["idc001"].values is None
    assert by_id["idc001"].all_real is True
    assert by_id["qno001"].values == ()


# -- the trigonometric corpus ----------------------------------------------------------------
def test_every_trigonometric_problem_is_an_equation_in_one_unknown_and_distinct() -> None:
    corpus = load_corpus(TRIG)
    assert len(corpus.problems) >= 90
    keys: dict[str, str] = {}
    for problem in corpus.problems:
        routed = route(parse_latex(problem.latex).expr, "solve")
        assert isinstance(routed.goal, Eq) and routed.variable is not None, problem.id
        key = canonical_key(substitute(routed.goal, {routed.variable: Sym("x")}))
        assert key not in keys, f"{problem.id} is the same equation as {keys[key]}"
        keys[key] = problem.id


def test_every_trigonometric_problem_has_values_and_families() -> None:
    data = tomllib.loads(TRIG.read_text("utf-8"))
    assert data["family"] == "equation"
    for raw in data["problem"]:
        pid = raw["id"]
        assert raw["oracle"] == "sympy", pid
        assert raw["oracle_values"] == [], pid  # no isolated solutions in this corpus
        assert "oracle_all_real" not in raw, pid
        assert raw["confirmed_by"] and set(raw["confirmed_by"]) <= CONFIRMATIONS, pid
        assert raw.get("expect_status", "full_steps") == "full_steps", pid
    for problem in load_corpus(TRIG).problems:
        for a, q in problem.families:
            start, period = parse_latex(a).expr, parse_latex(q).expr
            assert not start.free_symbols() and not period.free_symbols(), problem.id
            assert abs(_number(period)) > 0, problem.id


def test_the_loader_reads_the_families() -> None:
    by_id = {p.id: p for p in load_corpus(TRIG).problems}
    assert by_id["trg001"].values == ()
    assert by_id["trg001"].families == (
        (r"\frac{\pi}{6}", r"2\pi"),
        (r"\frac{5\pi}{6}", r"2\pi"),
    )
    assert by_id["trg034"].families == ()  # sin x = 2: no solution


def test_oracle_families_must_be_pairs(tmp_path: Path) -> None:
    path = tmp_path / "bad.toml"
    path.write_text(
        'family = "equation"\n\n[[problem]]\nid = "p"\nlatex = \'\\sin x=0\'\n'
        "oracle_values = []\noracle_families = [['0']]\n",
        "utf-8",
    )
    with pytest.raises(ValueError, match="oracle_families must be a list of pairs"):
        load_corpus(path)


def test_oracle_values_must_be_a_list(tmp_path: Path) -> None:
    path = tmp_path / "bad.toml"
    path.write_text(
        "family = \"equation\"\n\n[[problem]]\nid = \"p\"\nlatex = 'x=1'\noracle_values = '1'\n",
        "utf-8",
    )
    with pytest.raises(ValueError, match="oracle_values must be a list"):
        load_corpus(path)


# -- answers against the references ------------------------------------------------------------
Row = tuple[str, str, Sequence[str] | None]
"""(id, latex, reference values); ``None`` for every real number."""

# From equations_v1.toml: rational, irrational and logarithmic values, every
# real number, no solution, and an answer only from SymPy (a radical
# equation).
ROWS: tuple[Row, ...] = (
    ("qfa001", "x^2-5x+6=0", ("2", "3")),
    ("pow002", "x^2=7", (r"-\sqrt{7}", r"\sqrt{7}")),
    ("idc001", "2(x+1)=2x+2", None),
    ("qno001", "x^2+x+1=0", ()),
    ("exp001", "e^x=5", (r"\ln 5",)),
    ("rad004", r"\sqrt{x+1}=x-1", ("3",)),
)


def _toml(rows: Sequence[Row]) -> str:
    out = ['title = "answers"', 'family = "equation"']
    for pid, latex, values in rows:
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'"]
        if values is None:
            out.append("oracle_all_real = true")
        else:
            out.append("oracle_values = [" + ", ".join(f"'{v}'" for v in values) + "]")
    return "\n".join(out) + "\n"


def _corpus(tmp_path: Path, rows: Sequence[Row]) -> Path:
    path = tmp_path / "answers.toml"
    path.write_text(_toml(rows), "utf-8")
    return path


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    corpus = load_corpus(_corpus(tmp_path, ROWS))
    entries = run_corpus(corpus.problems)
    assert answer_issues(corpus.problems, entries) == (len(ROWS), [])


def test_values_match_in_any_order_and_form(tmp_path: Path) -> None:
    rows: tuple[Row, ...] = (("qfa001", "x^2-5x+6=0", ("3", r"\frac{4}{2}")),)
    corpus = load_corpus(_corpus(tmp_path, rows))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (1, [])


@pytest.mark.parametrize(
    ("row", "wrong", "says"),
    [
        (ROWS[0], ("2",), "has 2 solution(s); the reference {2} has 1"),
        (ROWS[0], ("2", "4"), "the solution 3 is not shown to be in the reference {2, 4}"),
        (ROWS[0], (), "has 2 solution(s); the reference {} has 0"),
        (ROWS[0], None, r"the reference is \mathbb{R}"),
        (ROWS[1], (r"-\sqrt{7}", r"\sqrt{8}"), "is not shown to be in the reference"),
        (ROWS[2], ("0",), r"the answer is x \in \mathbb{R}"),
        (ROWS[3], ("1",), "has 0 solution(s)"),
        (ROWS[4], (r"\ln 6",), "is not shown to be in the reference"),
    ],
)
def test_a_wrong_reference_is_caught(
    tmp_path: Path, row: Row, wrong: Sequence[str] | None, says: str
) -> None:
    corpus = load_corpus(_corpus(tmp_path, ((row[0], row[1], wrong),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert issues[0].startswith(f"{row[0]}: ")
    assert says in issues[0]


def test_an_answer_that_is_not_a_set_of_values_is_an_issue(tmp_path: Path) -> None:
    # SymPy's real solutions of sin x = 0 are families (x = 2πk or x = π + 2πk).
    corpus = load_corpus(_corpus(tmp_path, (("trig", r"\sin(x)=0", ("0",)),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert "is not a list of values of x" in issues[0]


FamilyRow = tuple[str, str, Sequence[tuple[str, str]]]
"""(id, latex, reference families)."""


def _family_corpus(tmp_path: Path, rows: Sequence[FamilyRow]) -> Path:
    out = ['title = "families"', 'family = "equation"']
    for pid, latex, families in rows:
        pairs = ", ".join(f"['{a}', '{q}']" for a, q in families)
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'"]
        out += ["oracle_values = []", f"oracle_families = [{pairs}]"]
    path = tmp_path / "families.toml"
    path.write_text("\n".join(out) + "\n", "utf-8")
    return path


def test_answers_with_the_families_of_their_references_pass(tmp_path: Path) -> None:
    rows: tuple[FamilyRow, ...] = (
        (
            "trg001",
            r"\sin x=\frac{1}{2}",
            ((r"\frac{\pi}{6}", r"2\pi"), (r"\frac{5\pi}{6}", r"2\pi")),
        ),
        # the same solutions written as other families
        (
            "trg073",
            r"\sin^2 x-\cos^2 x=0",
            ((r"\frac{\pi}{4}", r"\pi"), (r"\frac{3\pi}{4}", r"\pi")),
        ),
        ("trg005", r"\sin x=0", (("0", r"2\pi"), (r"\pi", r"2\pi"))),
        ("trg034", r"\sin x=2", ()),
    )
    corpus = load_corpus(_family_corpus(tmp_path, rows))
    assert answer_issues(corpus.problems, run_corpus(corpus.problems)) == (len(rows), [])


@pytest.mark.parametrize(
    ("latex", "wrong"),
    [
        (r"\sin x=\frac{1}{2}", ((r"\frac{\pi}{6}", r"2\pi"),)),  # a family missing
        (r"\sin x=\frac{1}{2}", ((r"\frac{\pi}{6}", r"\pi"),)),  # a wrong period
        (r"\tan x=-1", ((r"\frac{\pi}{4}", r"\pi"),)),  # a wrong angle
        (r"\sin x=2", ((r"\frac{\pi}{2}", r"2\pi"),)),  # no solution at all
    ],
)
def test_a_wrong_family_reference_is_caught(
    tmp_path: Path, latex: str, wrong: Sequence[tuple[str, str]]
) -> None:
    corpus = load_corpus(_family_corpus(tmp_path, (("p", latex, wrong),)))
    checked, issues = answer_issues(corpus.problems, run_corpus(corpus.problems))
    assert checked == 1
    assert len(issues) == 1
    assert "is not shown to have the solutions of the reference" in issues[0]


def test_no_answer_is_an_issue() -> None:
    problem = CorpusProblem(id="p", latex="x^2=4", family="equation", values=("-2", "2"))
    entry = cast(CorpusEntry, {"id": "p", "family": "equation", "solution": {"answer": None}})
    assert answer_issues([problem], [entry]) == (1, ["p: no answer; the reference is {-2, 2}"])


def test_equation_problems_without_a_reference_are_skipped() -> None:
    bare = (CorpusProblem(id="q", latex="x^2=4", family="equation"),)
    assert answer_issues(bare, run_corpus(bare)) == (0, [])


def test_the_solutions_are_split_where_the_answer_says_or() -> None:
    x = Sym("x")
    printed = to_latex(Or((Eq(x, Int(1)), Eq(x, Int(2)))))
    assert printed.count(OR_LATEX) == 1


def test_the_cli_checks_equation_answers(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    good = _corpus(tmp_path, ROWS[:4])
    assert main(["corpus", "run", str(good), "--check-answers", "--no-unknown-steps"]) == 0
    out = capsys.readouterr().out
    assert "answers checked against the references: 4, not shown equal: 0" in out
    bad = tmp_path / "bad.toml"
    bad.write_text(_toml((("qfa001", "x^2-5x+6=0", ("2", "4")),)), "utf-8")
    assert main(["corpus", "run", str(bad), "--check-answers"]) == 1
    assert "ANSWER qfa001:" in capsys.readouterr().err


# -- the unknown-step gate ---------------------------------------------------------------------
def _step(status: str, children: Sequence[dict[str, Any]] = ()) -> dict[str, Any]:
    return {"verification": {"status": status}, "children": list(children)}


def _entry(pid: str, steps: Sequence[dict[str, Any]]) -> CorpusEntry:
    return cast(CorpusEntry, {"id": pid, "family": "equation", "solution": {"steps": steps}})


def test_a_step_that_could_not_be_checked_is_an_issue() -> None:
    problems = [CorpusProblem(id=i, latex="x=1", family="equation") for i in ("a", "b", "c")]
    entries = [
        _entry("a", [_step("passed"), _step("numeric", [_step("passed")])]),
        _entry("b", [_step("passed", [_step("passed", [_step("unknown")])])]),
        _entry("c", [_step("unknown")]),
    ]
    assert unknown_step_issues(problems, entries) == [
        "b: a step could not be checked",
        "c: a step could not be checked",
    ]
