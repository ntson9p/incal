r"""The corpora of ADR-0018 (work package P4.9g) and the runner's checks for
them: function analysis, optimization, applications of integrals and
identities.

The files check: every input routes to its solver, ids are unique and no
problem is there twice, every problem stores its reference
(``oracle_answer``; an application also ``oracle_value``), each reference
reads as the claims its task answers, and some references are checked
again here by SymPy at 60 digits: each x-intercept is a zero, each local
extremum a critical point with the value stored, each inflection point on
the curve, each maximum or minimum a value of the function, each exact
area, volume and arc length its stored value, each identity true or false
at seeded points as stored. ``tools/analysis_corpus_check.py --check``
recomputes every reference; the CI job ``analysis`` checks every answer
against them.

The answer checks (``incal corpus run --check-answers``,
:func:`incal.corpus.answer_issues`) run on rows of the corpora with their
stored references, and with wrong references put in on purpose to see the
check catch them.
"""

from __future__ import annotations

import random
import tomllib
from collections.abc import Sequence
from pathlib import Path
from typing import Any, cast

import pytest
import sympy

from incal.corpus import answer_issues, load_corpus, run_corpus
from incal.corpus_claims import STATEMENT, point, read_parts
from incal.ir.nodes import Claim, Domain, Eq, Sym
from incal.ir.subst import substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

CORPORA = Path(__file__).parent.parent / "corpora"
FILES = {
    "analysis_v1.toml": ("analysis", "analysis", 130),
    "optimization_v1.toml": ("optimization", "optimization", 30),
    "applications_v1.toml": ("application", "application", 30),
    "identities_v1.toml": ("identity", "identity", 35),
}
"""File: (family, the router's kind, at least this many problems)."""

PARTS = {
    "domain": [STATEMENT],
    "range": [STATEMENT],
    "critical_points": [STATEMENT],
    "intercepts": ["x_intercepts", "y_intercept"],
    "asymptotes": ["vertical_asymptotes", "horizontal_asymptotes", "slant_asymptotes"],
    "monotonicity": ["increasing", "decreasing"],
    "extrema": ["local_max", "local_min"],
    "concavity": ["concave_up", "concave_down"],
    "inflection_points": ["inflection_points"],
    "maximize": ["maximum"],
    "minimize": ["minimum"],
}
K = sympy.Symbol("k", integer=True)


def _raw(name: str) -> list[dict[str, Any]]:
    data = tomllib.loads((CORPORA / name).read_text("utf-8"))
    assert data["family"] == FILES[name][0]
    return cast("list[dict[str, Any]]", data["problem"])


def _all() -> list[tuple[str, dict[str, Any]]]:
    return [(name, raw) for name in FILES for raw in _raw(name)]


def _sym(text: str) -> sympy.Expr:
    """A piece of a stored reference in SymPy, its ``k`` an integer."""
    e = substitute(parse_latex(text).expr, {Sym("k"): Sym("k", Domain.INTEGER)})
    return to_sympy(e)


def _close(a: sympy.Expr, b: sympy.Expr) -> bool:
    return bool(abs(sympy.N(a - b, 60)) < sympy.Float("1e-30"))


# -- the corpus files ----------------------------------------------------------------------
@pytest.mark.parametrize("name", list(FILES))
def test_every_problem_routes_and_is_distinct(name: str) -> None:
    corpus = load_corpus(CORPORA / name)  # also rejects duplicate ids
    _, kind, least = FILES[name]
    assert len(corpus.problems) >= least
    seen: dict[tuple[str, str], str] = {}
    for p in corpus.problems:
        assert route(parse_latex(p.latex).expr, p.task).kind == kind, p.id
        key = (p.task, p.latex.replace(" ", ""))
        assert key not in seen, f"{p.id} is the same problem as {seen[key]}"
        seen[key] = p.id


@pytest.mark.parametrize("name", list(FILES))
def test_every_problem_has_its_reference_and_only_full_steps_gates(name: str) -> None:
    for raw in _raw(name):
        pid = raw["id"]
        assert raw["expect_status"] == "full_steps", pid
        assert raw.get("category"), pid
        if name == "applications_v1.toml":
            assert raw.get("oracle_value"), pid
            assert raw.get("oracle_answer") or pid == "arc005", pid  # sin x: no closed form
        else:
            assert raw.get("oracle_answer"), pid


def test_the_references_read_as_the_claims_of_their_tasks() -> None:
    for _, raw in _all():
        task, answer = raw["task"], raw.get("oracle_answer")
        if answer is None or task not in PARTS:
            continue
        kinds = [part.kind for part in read_parts(answer)]
        expected = list(PARTS[task])
        if task == "extrema" and raw["latex"].startswith("f(x,y)"):
            expected.append("saddle")
        assert kinds == expected, raw["id"]


def test_the_loader_reads_the_values() -> None:
    raws = {r["id"]: r for r in _raw("applications_v1.toml")}
    for p in load_corpus(CORPORA / "applications_v1.toml").problems:
        assert p.decimal == raws[p.id]["oracle_value"]
        assert p.reference == raws[p.id].get("oracle_answer")


# -- the references again, by SymPy ---------------------------------------------------------
def _function(raw: dict[str, Any]) -> tuple[sympy.Expr, tuple[sympy.Symbol, ...]]:
    fn = route(parse_latex(raw["latex"]).expr, raw["task"]).function
    assert fn is not None, raw["id"]
    return to_sympy(fn.body), tuple(cast("sympy.Symbol", to_sympy(v)) for v in fn.variables)


def _members(c: sympy.Expr) -> list[sympy.Expr]:
    return [c.subs(K, n) for n in (-1, 0, 2)] if c.has(K) else [c]


def test_intercepts_and_inflection_points_are_on_the_curve() -> None:
    for _, raw in _all():
        if raw["task"] not in ("intercepts", "inflection_points"):
            continue
        f, (x,) = _function(raw)
        for part in read_parts(raw["oracle_answer"]):
            for item in part.items:
                a, b = (to_sympy(c) for c in point(item))
                for v in _members(a.subs(sympy.Symbol("k"), K)):
                    assert _close(f.subs(x, v), b), (raw["id"], item)


def test_local_extrema_are_critical_points_with_their_values() -> None:
    for _, raw in _all():
        if raw["task"] != "extrema":
            continue
        f, xs = _function(raw)
        for part in read_parts(raw["oracle_answer"]):
            if part.kind == "saddle":
                continue
            for item in part.items:
                *at, value = (to_sympy(c) for c in point(item))
                env = dict(zip(xs, at, strict=True))
                assert _close(f.subs(env), value), (raw["id"], item)
                for v in xs:
                    assert _close(sympy.diff(f, v).subs(env), 0), (raw["id"], item)


def test_maxima_and_minima_are_values_of_the_function() -> None:
    for _, raw in _all():
        if raw["task"] not in ("maximize", "minimize"):
            continue
        f, xs = _function(raw)
        for part in read_parts(raw["oracle_answer"]):
            for item in part.items:
                *at, value = (to_sympy(c) for c in point(item))
                for env in (
                    ({xs[0]: m} for m in _members(at[0].subs(sympy.Symbol("k"), K)))
                    if len(xs) == 1
                    else [dict(zip(xs, at, strict=True))]
                ):
                    assert _close(f.subs(env), value), (raw["id"], item)


def test_exact_applications_are_their_values() -> None:
    for raw in _raw("applications_v1.toml"):
        answer = raw.get("oracle_answer")
        if answer is None:
            continue
        e = parse_latex(answer).expr
        assert isinstance(e, Eq), raw["id"]
        assert _close(to_sympy(e.rhs), sympy.Float(raw["oracle_value"], 45)), raw["id"]


def test_identities_are_as_stored_at_seeded_points() -> None:
    for raw in _raw("identities_v1.toml"):
        routed = route(parse_latex(raw["latex"]).expr, raw["task"])
        goal = routed.goal
        assert isinstance(goal, Claim) and routed.variable is not None, raw["id"]
        lhs, rhs = (to_sympy(s) for s in goal.items)
        x = to_sympy(routed.variable)  # SymPy may evaluate L - R to 0 by itself
        rng = random.Random(raw["id"])
        values = []
        for _ in range(12):
            v = sympy.N((lhs - rhs).subs(x, sympy.Rational(rng.randint(-2999, 2999), 1000)), 60)
            if v.is_real and v.is_finite:
                values.append(abs(v))
        true = "\\not\\equiv" not in raw["oracle_answer"]
        assert len(values) >= 6, raw["id"]
        assert all(v < 1e-30 for v in values) is true, raw["id"]


# -- answers against the references ------------------------------------------------------------
ROWS = (
    ("analysis_v1.toml", "dom005"),  # tan x: the points left out, a family
    ("analysis_v1.toml", "dom014"),  # 1/ln x: an interval and a point left out
    ("analysis_v1.toml", "icp006"),  # sin x: a family of intercepts
    ("analysis_v1.toml", "mono009"),  # x^2/(x-1): two intervals each way
    ("analysis_v1.toml", "ext011"),  # two variables: a minimum and a saddle point
    ("analysis_v1.toml", "conc002"),  # x^4: joined across 0
    ("optimization_v1.toml", "max016"),  # xy on a circle: two points
    ("applications_v1.toml", "arc005"),  # sin x: a decimal
    ("applications_v1.toml", "vol003"),  # about y = -1
    ("identities_v1.toml", "id029"),  # a counterexample
)


def _row(name: str, pid: str) -> dict[str, Any]:
    return next(r for r in _raw(name) if r["id"] == pid)


def _issues(tmp_path: Path, name: str, rows: Sequence[dict[str, Any]]) -> tuple[int, list[str]]:
    out = ['title = "answers"', f'family = "{FILES[name][0]}"']
    for raw in rows:
        out += ["", "[[problem]]", f'id = "{raw["id"]}"', f"latex = '{raw['latex']}'"]
        out.append(f'task = "{raw["task"]}"')
        for key in ("oracle_answer", "oracle_value"):
            if raw.get(key) is not None:
                out.append(f"{key} = '{raw[key]}'")
    path = tmp_path / name
    path.write_text("\n".join(out) + "\n", "utf-8")
    corpus = load_corpus(path)
    return answer_issues(corpus.problems, run_corpus(corpus.problems))


def test_answers_equal_to_their_references_pass(tmp_path: Path) -> None:
    for name in FILES:
        rows = [_row(n, pid) for n, pid in ROWS if n == name]
        assert _issues(tmp_path, name, rows) == (len(rows), [])


@pytest.mark.parametrize(
    ("name", "pid", "old", "new"),
    [
        # another family of points left out, another point left out
        ("analysis_v1.toml", "dom005", "\\frac{\\pi}{2}", "\\frac{\\pi}{3}"),
        ("analysis_v1.toml", "dom014", "\\left(1, \\infty\\right)", "\\left(2, \\infty\\right)"),
        # a family with another step
        ("analysis_v1.toml", "icp006", "2\\pi k + \\pi", "4\\pi k + \\pi"),
        # an interval closed at an end, the same intervals the other way
        ("analysis_v1.toml", "mono009", "\\left(2, \\infty\\right)", "\\left[2, \\infty\\right)"),
        ("analysis_v1.toml", "mono009", "increasing", "decreasing"),
        # a saddle point taken for a minimum
        ("analysis_v1.toml", "ext011", "f(1, 1) = -1", "f(0, 0) = 0"),
        # the intervals of x^4 kept apart
        (
            "analysis_v1.toml",
            "conc002",
            "\\left(-\\infty, \\infty\\right)",
            "\\left(-\\infty, 0\\right),\\ \\left(0, \\infty\\right)",
        ),
        # one of the two points of the maximum
        ("optimization_v1.toml", "max016", "f(-2, -2) = 4,\\ ", ""),
        # a value off by 10^-4, a volume about another axis
        ("applications_v1.toml", "arc005", "3.8201977", "3.8202977"),
        ("applications_v1.toml", "vol003", "\\frac{7\\pi}{15}", "\\frac{2\\pi}{15}"),
        # an identity taken for true
        ("identities_v1.toml", "id029", "\\not\\equiv", "\\equiv"),
    ],
)
def test_a_wrong_reference_is_caught(
    tmp_path: Path, name: str, pid: str, old: str, new: str
) -> None:
    raw = dict(_row(name, pid))
    key = "oracle_value" if name == "applications_v1.toml" and pid == "arc005" else "oracle_answer"
    assert old in raw[key], (pid, raw[key])
    raw[key] = raw[key].replace(old, new, 1)
    if key == "oracle_answer" and raw.get("oracle_value") and name == "applications_v1.toml":
        raw["oracle_value"] = None  # the exact reference alone
    checked, issues = _issues(tmp_path, name, [raw])
    assert checked == 1
    assert len(issues) == 1 and issues[0].startswith(f"{pid}: "), issues
