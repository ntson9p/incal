r"""The numerical corpus v1 (work packages P4.8a, P4.8c) and the runner's
checks for it.

The file checks: every input routes (``solve``: one equation in ``x``; a
method task: its iteration inputs), ids are unique, every problem stores
its real roots (and, for a method with ``n`` iterations, the last value),
and each stored root is a root: SymPy evaluates the difference of the
sides there at 60 digits. ``tools/numeric_corpus_check.py --check``
recomputes the references (SymPy's ``real_roots``, mpmath's scan with
SymPy's ``nsolve``, SymPy's iterates); the CI job ``equations`` checks every
answer against them.

The answer checks (``incal corpus run --check-answers``,
:func:`incal.corpus.answer_issues`) use rows of ``numeric_v1.toml`` with
their stored references. Wrong references (a root moved, a root missing or
added, two roots too close to tell apart, another iterate) are put in on
purpose to see the check catch them.
"""

from __future__ import annotations

import tomllib
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any, cast

import pytest
import sympy

from incal.cli.main import main
from incal.corpus import CorpusProblem, answer_issues, load_corpus, run_corpus
from incal.ir.nodes import Eq
from incal.ir.normal import canonical_key
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.report import CorpusEntry
from incal.router import route

CORPUS = Path(__file__).parent.parent / "corpora" / "numeric_v1.toml"
METHODS = ("newton", "secant", "fixed_point", "bisection")


# -- the corpus file -----------------------------------------------------------------------
def _raw() -> list[dict[str, Any]]:
    data = tomllib.loads(CORPUS.read_text("utf-8"))
    assert data["family"] == "numeric"
    return cast(list[dict[str, Any]], data["problem"])


def _difference(latex: str, task: str) -> tuple[sympy.Expr, sympy.Symbol]:
    routed = route(parse_latex(latex).expr, task)
    goal = routed.goal
    assert isinstance(goal, Eq) and routed.variable is not None, latex
    return to_sympy(goal.lhs) - to_sympy(goal.rhs), to_sympy(routed.variable)


def test_every_problem_routes_and_is_distinct() -> None:
    corpus = load_corpus(CORPUS)  # also rejects duplicate ids
    assert len(corpus.problems) >= 70
    keys: dict[tuple[str, str], str] = {}
    for problem in corpus.problems:
        routed = route(parse_latex(problem.latex).expr, problem.task)
        if problem.task == "solve":
            assert routed.kind == "equation", problem.id
            key = (problem.task, canonical_key(routed.goal))
        else:
            assert problem.task in METHODS, problem.id
            assert routed.kind == "iteration" and routed.iteration is not None, problem.id
            key = (problem.task, problem.latex)
        assert key not in keys, f"{problem.id} is the same problem as {keys[key]}"
        keys[key] = problem.id


def test_every_problem_has_its_references_and_only_full_steps_gates() -> None:
    solve_count = method_count = 0
    for raw in _raw():
        pid, task = raw["id"], raw["task"]
        assert raw["expect_status"] == "full_steps", pid
        assert raw.get("category"), pid
        assert raw["oracle_roots"], pid  # every problem has a real root
        f, x = _difference(raw["latex"], task)
        polynomial = f.is_polynomial(x)
        assert raw.get("oracle_window", False) is not polynomial, pid
        inputs = route(parse_latex(raw["latex"]).expr, task).iteration
        counted = inputs is not None and inputs.count is not None
        assert ("oracle_iterate" in raw) is counted, pid
        solve_count += task == "solve"
        method_count += task != "solve"
    assert solve_count >= 25 and method_count >= 40


def test_every_stored_root_is_a_root() -> None:
    for raw in _raw():
        f, x = _difference(raw["latex"], raw["task"])
        roots = [Fraction(r) for r in raw["oracle_roots"]]
        assert roots == sorted(set(roots)), raw["id"]
        for r in roots:
            value = sympy.N(f.subs(x, sympy.Rational(r.numerator, r.denominator)), 60)
            assert abs(value) < sympy.Float("1e-30"), (raw["id"], r)
            if raw.get("oracle_window"):
                assert -20 <= r <= 20, raw["id"]


def test_the_loader_reads_the_references() -> None:
    by_id = {p.id: p for p in load_corpus(CORPUS).problems}
    for raw in _raw():
        p = by_id[raw["id"]]
        assert p.family == "numeric"
        assert p.roots == tuple(raw["oracle_roots"])
        assert p.window is raw.get("oracle_window", False)
        assert p.iterate == raw.get("oracle_iterate")


def test_oracle_roots_must_be_a_list(tmp_path: Path) -> None:
    path = tmp_path / "bad.toml"
    path.write_text(
        'family = "numeric"\n\n[[problem]]\nid = "p"\nlatex = \'x^5-x-1=0\'\n'
        "oracle_roots = '1.1673'\n",
        "utf-8",
    )
    with pytest.raises(ValueError, match="oracle_roots must be a list"):
        load_corpus(path)


# -- answers against the references ------------------------------------------------------------
Row = tuple[str, str, str, Sequence[str], str | None]
"""(id, latex, task, reference roots, reference iterate)."""

ROW_IDS = ("poly003", "poly007", "root007", "root010", "nwt001", "nwt011", "sec006", "bis006")
"""Three roots, a rational root among two others (``x = -1``), an exact root
``x = 0`` among others, ``2^x = x^2`` (``x = 2``, ``x = 4`` exact), a method's
root, and the ``n``-th value of Newton's, the secant and the bisection
method."""


def _row(pid: str) -> Row:
    raw = next(r for r in _raw() if r["id"] == pid)
    return pid, raw["latex"], raw["task"], raw["oracle_roots"], raw.get("oracle_iterate")


def _toml(rows: Sequence[Row]) -> str:
    out = ['title = "answers"', 'family = "numeric"']
    for pid, latex, task, roots, iterate in rows:
        out += ["", "[[problem]]", f'id = "{pid}"', f"latex = '{latex}'", f'task = "{task}"']
        out.append("oracle_roots = [" + ", ".join(f"'{r}'" for r in roots) + "]")
        if iterate is not None:
            out.append(f"oracle_iterate = '{iterate}'")
    return "\n".join(out) + "\n"


def _issues(tmp_path: Path, rows: Sequence[Row]) -> tuple[int, list[str]]:
    path = tmp_path / "answers.toml"
    path.write_text(_toml(rows), "utf-8")
    corpus = load_corpus(path)
    return answer_issues(corpus.problems, run_corpus(corpus.problems))


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    rows = [_row(pid) for pid in ROW_IDS]
    assert _issues(tmp_path, rows) == (len(rows), [])


def _moved(roots: Sequence[str], index: int, by: str) -> list[str]:
    out = list(roots)
    out[index] = str(Fraction(out[index]) + Fraction(by))
    return out


@pytest.mark.parametrize(
    ("pid", "change", "says"),
    [
        # a root moved by more than half a unit of the last place shown (10^-4)
        ("poly003", lambda r, i: (_moved(r, 1, "0.0001"), i), "reference roots within"),
        # a root missing: the answer has a value near no root
        ("poly003", lambda r, i: (r[:2], i), "0 reference roots within"),
        # a root added: the answer misses it
        ("poly003", lambda r, i: ([*r, "3.5"], i), "misses the root"),
        # the exact root x = 0 moved by 10^-20
        ("root007", lambda r, i: (_moved(r, 1, "1e-20"), i), "reference roots within"),
        # two roots that the value shown cannot tell apart
        (
            "poly001",
            lambda r, i: ([r[0], str(Fraction(r[0]) + Fraction("1e-6"))], i),
            "2 reference",
        ),
        # a method's root moved
        ("nwt001", lambda r, i: (_moved(r, 0, "1e-5"), i), "reference roots within"),
        # another n-th value
        ("nwt011", lambda r, i: (r, "2.09455149"), "is not the value"),
        ("bis006", lambda r, i: (r, "2.125"), "is not the value"),
    ],
)
def test_a_wrong_reference_is_caught(tmp_path: Path, pid: str, change: Any, says: str) -> None:
    _, latex, task, roots, iterate = _row(pid)
    roots, iterate = change(list(roots), iterate)
    checked, issues = _issues(tmp_path, ((pid, latex, task, roots, iterate),))
    assert checked == 1
    assert len(issues) == 1
    assert issues[0].startswith(f"{pid}: ")
    assert says in issues[0]


def test_no_answer_is_an_issue() -> None:
    problem = CorpusProblem(id="p", latex="x^5-x-1=0", family="numeric", roots=("1.1673",))
    entry = cast(CorpusEntry, {"id": "p", "family": "numeric", "solution": {"answer": None}})
    assert answer_issues([problem], [entry]) == (1, ["p: no answer"])


def test_a_method_answers_one_root() -> None:
    problem = CorpusProblem(
        id="p", latex="x^2-2=0", task="newton", family="numeric", roots=("-1.41421", "1.41421")
    )
    two = r"x \approx -1.41421 \text{ or } x \approx 1.41421"
    entry = cast(
        CorpusEntry, {"id": "p", "family": "numeric", "solution": {"answer": {"latex": two}}}
    )
    checked, issues = answer_issues([problem], [entry])
    assert checked == 1 and issues == [f"p: a method answers one root, not {two}"]


@pytest.mark.parametrize(("shift", "issues"), [(0, 0), (Fraction(1, 10**20), 1)])
def test_an_exact_irrational_root_is_compared_by_its_value(shift: Fraction, issues: int) -> None:
    # x^7 = 2 is answered exactly, x = \sqrt[7]{2}; the reference is SymPy's
    # value at 45 digits, moved by 10^-20 to see the check catch it
    root = Fraction(str(sympy.N(sympy.root(2, 7), 45))) + shift
    problem = CorpusProblem(
        id="p", latex="x^7-2=0", task="solve", family="numeric", roots=(_decimal(root),)
    )
    entries = run_corpus((problem,))
    assert entries[0]["solution"]["answer"]["latex"] == r"x = \sqrt[7]{2}"
    checked, found = answer_issues((problem,), entries)
    assert checked == 1 and len(found) == issues


def _decimal(q: Fraction) -> str:
    return f"{q.numerator * 10**50 // q.denominator}e-50"


def test_numeric_problems_without_a_reference_are_skipped() -> None:
    bare = (CorpusProblem(id="q", latex="x^5-x-1=0", task="solve", family="numeric"),)
    assert answer_issues(bare, run_corpus(bare)) == (0, [])


def test_the_cli_checks_numeric_answers(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    good = tmp_path / "good.toml"
    good.write_text(_toml([_row(pid) for pid in ROW_IDS[:4]]), "utf-8")
    assert main(["corpus", "run", str(good), "--check-answers", "--no-unknown-steps"]) == 0
    out = capsys.readouterr().out
    assert "answers checked against the references: 4, not shown equal: 0" in out
    pid, latex, task, roots, _ = _row("poly003")
    bad = tmp_path / "bad.toml"
    bad.write_text(_toml(((pid, latex, task, roots[:2], None),)), "utf-8")
    assert main(["corpus", "run", str(bad), "--check-answers"]) == 1
    assert "ANSWER poly003:" in capsys.readouterr().err
