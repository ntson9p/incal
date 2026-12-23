"""End to end: LaTeX → steps → verified → Solution document."""

from __future__ import annotations

import json
import shutil
from collections.abc import Iterator

import pytest

from incal import engine_version, pipeline
from incal.algebra.simplify import simplify
from incal.core.steps import Derivation
from incal.core.strategy import attempt, first, first_rule, repeat, seq, somewhere
from incal.ir.nodes import Int, Integral
from incal.pipeline import problem_hash, solve
from incal.present.schema import SCHEMA_ID, StepDoc
from incal.solvers.derivative import rules, solver


def _all_steps(steps: list[StepDoc]) -> list[StepDoc]:
    out: list[StepDoc] = []
    for s in steps:
        out.append(s)
        out.extend(_all_steps(s["children"]))
    return out


def test_full_steps_document() -> None:
    doc = solve(r"\frac{d}{dx}\left(3x^2+5x-7\right)")
    assert doc["schema"] == SCHEMA_ID
    assert doc["engine_version"] == engine_version()
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == "6x + 5"
    assert doc["problem"]["task"] == "differentiate"
    assert doc["problem"]["text"] == "d/dx(3*x^2 + 5*x - 7)"
    assert doc["verification"]["status"] in ("passed", "numeric")
    steps = _all_steps(doc["steps"])
    assert steps[0]["rule_id"] == "diff.sum"
    assert steps[0]["title"] == "Apply the sum rule"
    assert all(s["verification"]["status"] != "failed" for s in steps)
    assert [s["id"] for s in doc["steps"][0]["children"]][:2] == ["s1.1", "s1.2"]
    assert "timings_ms" not in doc
    json.dumps(doc)  # serializable


def test_explanations_carry_math() -> None:
    doc = solve(r"\frac{d}{dx}x^5")
    power = next(s for s in _all_steps(doc["steps"]) if s["rule_id"] == "diff.power")
    assert power["explanation_key"] == "diff-power"
    assert r"\(n = 5\)" in power["explanation"]
    assert r"\frac{d}{dx}(x^{n}) = nx^{n - 1}" in power["explanation"]


def test_highlights_mark_the_changed_part() -> None:
    doc = solve(r"\frac{d}{dx}\left(3x^2+5x-7\right)")
    sub = doc["steps"][0]["children"][1]  # d/dx(3x^2) = 6x
    inner = sub["children"][1]  # power rule inside 3·d/dx(x^2)
    assert inner["rule_id"] == "diff.power"
    assert r"\htmlClass{hl-1}" in inner["before"]


def test_alt_form_from_oracle() -> None:
    doc = solve(r"\frac{d}{dx}\left(e^{x}\sin x\right)")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"e^{x}(\sin x + \cos x)"
    assert [a["latex"] for a in doc["answer"]["alt_forms"]] == [r"e^{x}\sin x + e^{x}\cos x"]


def test_negative_powers_are_written_as_fractions() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^{-3}\right)")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == r"-\frac{3}{x^{4}}"
    assert doc["answer"]["alt_forms"] == []


@pytest.fixture
def no_sine_rule(monkeypatch: pytest.MonkeyPatch) -> None:
    """The derivative solver without the rule for sin x, to exercise the
    statuses for problems the rules cannot finish."""
    local = tuple(r for r in rules.LOCAL_RULES if r.id != "diff.sin")
    restricted = seq(
        repeat(somewhere(first(first_rule(*local), first_rule(*rules.GOAL_RULES)))),
        attempt(simplify),
    )
    monkeypatch.setattr(solver, "differentiate", restricted)


@pytest.mark.usefixtures("no_sine_rule")
def test_partial_steps_close_the_gap() -> None:
    doc = solve(r"\frac{d}{dx}\left(3\sin x\right)")
    assert doc["status"] == "partial_steps"
    gap = doc["steps"][-1]
    assert gap["kind"] == "gap" and gap["rule_id"] == "core.gap"
    assert gap["verification"]["status"] != "failed"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"3\cos x"


@pytest.mark.usefixtures("no_sine_rule")
def test_a_gap_inside_a_part_keeps_the_other_steps() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^2+\sin x\right)")
    assert doc["status"] == "partial_steps"
    steps = _all_steps(doc["steps"])
    assert steps[0]["rule_id"] == "diff.sum"
    assert "diff.power" in [s["rule_id"] for s in steps]
    gaps = [s for s in steps if s["kind"] == "gap"]
    assert len(gaps) == 1 and gaps[0]["verification"]["status"] != "failed"
    assert doc["answer"] is not None and doc["answer"]["latex"] == r"2x + \cos x"


@pytest.mark.usefixtures("no_sine_rule")
def test_answer_only_when_no_rule_applies() -> None:
    doc = solve(r"\frac{d}{dx}\sin x")
    assert doc["status"] == "answer_only"
    assert doc["steps"] == []
    assert doc["answer"] is not None
    assert doc["verification"]["status"] in ("passed", "numeric")


def test_without_oracle_steps_still_verify() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^3-4x^2\right)", use_oracle=False)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "3x^{2} - 8x"


@pytest.mark.usefixtures("no_sine_rule")
def test_without_oracle_an_unfinished_problem_is_unsolved() -> None:
    doc = solve(r"\frac{d}{dx}\left(3\sin x\right)", use_oracle=False)
    assert doc["status"] == "unsolved"


def test_task_differentiate_wraps_the_expression() -> None:
    doc = solve("x^3+2x", task="differentiate")
    assert doc["status"] == "full_steps"
    assert doc["problem"]["latex"] == r"\frac{d}{dx}(x^{3} + 2x)"


def test_invalid_input() -> None:
    doc = solve(r"\frac{d}{dx}\left(x^2+")
    assert doc["status"] == "invalid_input"
    assert doc["answer"] is None
    assert doc["error"]
    assert doc["problem"]["hash"] == problem_hash("auto", None, r"\frac{d}{dx}\left(x^2+")


def test_unsupported_task() -> None:
    doc = solve("x^2+1")
    assert doc["status"] == "unsolved"
    assert "derivative" in doc["error"]
    doc2 = solve("x^2+1", task="limit")
    assert doc2["status"] == "unsolved"


def test_timings_on_request() -> None:
    doc = solve(r"\frac{d}{dx}x", timings=True)
    assert set(doc["timings_ms"]) >= {"parse", "steps", "oracle", "verify"}


@pytest.mark.parametrize("latex", [r"\frac{d}{dx}\left(3x^2+5x-7\right)", r"\frac{d}{dx}\sqrt{x}"])
def test_same_input_same_document(latex: str) -> None:
    assert json.dumps(solve(latex)) == json.dumps(solve(latex))


ENGINES = ("FriCAS", "Giac", "Maxima", "SymPy")


@pytest.fixture
def no_integral_rules(monkeypatch: pytest.MonkeyPatch) -> None:
    """The integral rules give up at once, so the oracle portfolio closes
    the integral."""
    from incal import pipeline  # noqa: PLC0415

    monkeypatch.setattr(pipeline, "integrate_partial", lambda goal, _ctx: Derivation.identity(goal))


@pytest.mark.usefixtures("no_integral_rules")
def test_an_integral_gap_is_closed_by_the_portfolio() -> None:
    doc = solve(r"\int x e^{x}\,dx", complete=True)
    assert doc["status"] == "partial_steps"
    gap = doc["steps"][0]
    assert gap["rule_id"] == "core.gap" and gap["verification"]["status"] != "failed"
    engine = next(e for e in ENGINES if gap["explanation"].startswith(e))
    assert f"gap closed by {engine}" in doc["verification"]["method"]
    assert doc["answer"] is not None
    # the engine's answer is checked by differentiating it (L1, docs/13 §3.7)
    (check,) = gap["children"]
    assert check["kind"] == "check" and check["rule_id"] == "core.check"
    assert check["children"][0]["rule_id"].startswith("diff.")
    assert check["children"][-1]["after"] == "xe^{x}"
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in _all_steps([check]))


@pytest.mark.usefixtures("no_integral_rules")
def test_an_answer_for_some_parameters_states_its_conditions(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from incal.ir.nodes import Gt, Int  # noqa: PLC0415
    from incal.oracle import answers  # noqa: PLC0415
    from incal.parse import parse_latex  # noqa: PLC0415

    # FriCAS's arctan case of ∫dx/(a + b x²) (recorded): real where ab > 0
    atan = parse_latex(r"\frac{\arctan\left(\frac{x\sqrt{ab}}{a}\right)}{\sqrt{ab}}").expr
    where = (Gt(parse_latex("ab").expr, Int(0)),)

    def antiderivative(expr: object, var: object, *, complete: bool = False) -> object:
        return answers.OracleAnswer(atan, "FriCAS", ("FriCAS",), conditions=where)

    monkeypatch.setattr(answers, "antiderivative", antiderivative)
    doc = solve(r"\int \frac{1}{a+bx^2}\,dx")
    assert doc["status"] == "partial_steps"
    assert doc["steps"][0]["rule_id"] == "core.gap"
    assert doc["steps"][0]["verification"]["status"] in ("passed", "numeric")
    assert [c["text"] for c in doc["conditions"]] == ["a*b > 0"]
    (check,) = doc["steps"][0]["children"]  # verified where ab > 0, adds no condition
    assert check["kind"] == "check"
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in _all_steps([check]))
    # without the condition the same answer is not real everywhere: not shown
    unconditional = answers.OracleAnswer(atan, "FriCAS")
    monkeypatch.setattr(answers, "antiderivative", lambda e, v, *, complete=False: unconditional)
    assert solve(r"\int \frac{1}{a+bx^2}\,dx")["status"] == "unsolved"


def test_an_answer_shown_alone_comes_with_its_check(monkeypatch: pytest.MonkeyPatch) -> None:
    """Steps that fail are not shown; the engine's antiderivative is, as a
    gap step with its check derivation under it."""
    from incal import pipeline  # noqa: PLC0415
    from incal.core.steps import Level, Msg, Step, StepKind  # noqa: PLC0415
    from incal.oracle import answers  # noqa: PLC0415
    from incal.parse import parse_latex  # noqa: PLC0415

    def wrong(goal: object, _ctx: object) -> Derivation:
        assert isinstance(goal, Integral)
        bad = parse_latex("x^2 e^x").expr  # not an antiderivative of x e^x
        title = Msg.of("simplify.title")
        step = Step("test.wrong", StepKind.REWRITE, Level.MAJOR, title, goal, bad)
        return Derivation(goal, bad, (step,))

    fricas = parse_latex("(x-1)e^x").expr  # FriCAS's answer (recorded)
    monkeypatch.setattr(pipeline, "integrate_partial", wrong)
    found = answers.OracleAnswer(fricas, "FriCAS")
    monkeypatch.setattr(answers, "antiderivative", lambda e, v, *, complete=False: found)
    doc = solve(r"\int x e^{x}\,dx")
    assert doc["status"] == "answer_only"
    gap, constant = doc["steps"]
    assert gap["rule_id"] == "core.gap" and constant["rule_id"] == "int.constant_of_integration"
    (check,) = gap["children"]
    assert check["kind"] == "check" and check["children"][-1]["after"] == "xe^{x}"
    steps = _all_steps(doc["steps"])
    assert all(s["verification"]["status"] in ("passed", "numeric") for s in steps)


def test_portfolio_answer_names_its_engine() -> None:
    from incal.ir.nodes import Sym  # noqa: PLC0415
    from incal.oracle import answers  # noqa: PLC0415
    from incal.parse import parse_latex  # noqa: PLC0415

    x = Sym("x")
    found = answers.antiderivative(parse_latex(r"x\cos x").expr, x, complete=True)
    assert found is not None
    assert found.engine in ENGINES and found.engine in found.engines
    assert not found.divergent
    assert answers.display_name("giac") == "Giac" and answers.display_name("new") == "new"


# -- limits (Phase 3) ------------------------------------------------------------------------------
# Values from SymPy 1.14 (``sympy.limit``), 2026-12-20.
@pytest.mark.parametrize(
    ("latex", "value", "rule"),
    [
        (r"\lim_{x\to 2}(x^2+1)", "5", "lim.substitute"),
        (r"\lim_{x\to\infty}\frac{1}{x}", "0", None),
        (r"\lim_{x\to 0^{+}} x\ln x", "0", None),
    ],
)
def test_a_limit_the_rules_finish_has_full_steps(latex: str, value: str, rule: str | None) -> None:
    doc = solve(latex)
    assert doc["problem"]["task"] == "limit"
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == value
    assert "SymPy agrees" in doc["verification"]["method"]
    if rule is not None:
        assert doc["steps"][0]["rule_id"] == rule


@pytest.fixture
def no_limit_rules(monkeypatch: pytest.MonkeyPatch) -> None:
    """The pipeline without the limit solver: every limit goes to the oracle."""
    monkeypatch.setattr(pipeline, "solve_limit", lambda goal, ctx: None)


@pytest.mark.usefixtures("no_limit_rules")
def test_a_limit_without_steps_is_the_oracles_value_checked_numerically() -> None:
    doc = solve(r"\lim_{x\to 0}\frac{\sin x}{x}")
    assert doc["status"] == "answer_only"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "1"
    assert doc["verification"]["status"] == "numeric"
    assert doc["verification"]["method"].startswith("SymPy answer")


@pytest.mark.usefixtures("no_limit_rules")
def test_a_wrong_limit_value_is_not_shown(monkeypatch: pytest.MonkeyPatch) -> None:
    """The pipeline checks the oracles' value itself before showing it."""
    from incal.oracle import answers  # noqa: PLC0415

    wrong = answers.LimitVerdict(answers.OracleAnswer(Int(2), "SymPy", ("SymPy",)))
    monkeypatch.setattr(answers, "limit_verdict", lambda *args, **kwargs: wrong)
    doc = solve(r"\lim_{x\to 0}\frac{\sin x}{x}")
    assert doc["status"] == "unsolved" and doc["answer"] is None


@pytest.fixture
def sympy_only(monkeypatch: pytest.MonkeyPatch) -> Iterator[None]:
    """The oracle portfolio with SymPy as its only engine."""
    from incal.oracle.engines import portfolio  # noqa: PLC0415
    from incal.oracle.engines.sympy_engine import SympyEngine  # noqa: PLC0415

    portfolio.close()
    monkeypatch.setattr(portfolio, "default_engines", lambda: (SympyEngine(),))
    yield
    portfolio.close()


def broken_sympy(monkeypatch: pytest.MonkeyPatch, how: str) -> None:
    """SymPy's limits fail (``"fails"``) or answer a wrong value (``"wrong"``)."""
    from incal.oracle import OracleError  # noqa: PLC0415
    from incal.oracle.engines import sympy_engine  # noqa: PLC0415

    def limit(*_args: object) -> Int:
        if how == "wrong":
            return Int(2)
        raise OracleError("SymPy answers with cases")

    monkeypatch.setattr(sympy_engine, "limit", limit)


@pytest.mark.usefixtures("no_limit_rules", "sympy_only")
@pytest.mark.parametrize("how", ["fails", "wrong"])
def test_without_sympy_a_limit_has_no_answer(monkeypatch: pytest.MonkeyPatch, how: str) -> None:
    broken_sympy(monkeypatch, how)
    doc = solve(r"\lim_{x\to 0}\frac{\sin x}{x}", complete=True)
    assert doc["status"] == "unsolved" and doc["answer"] is None


SUBPROCESS_ENGINES = {"fricas": "FriCAS", "giac": "Giac", "maxima": "Maxima"}


def installed_engines() -> list[str]:
    """Display names of the installed subprocess engines (skips without one)."""
    found = [shown for name, shown in SUBPROCESS_ENGINES.items() if shutil.which(name)]
    if not found:
        pytest.skip("no subprocess engine is installed")
    return found


@pytest.mark.usefixtures("no_limit_rules")
@pytest.mark.parametrize("how", ["fails", "wrong"])
def test_an_engine_answers_a_limit_when_sympy_cannot(
    monkeypatch: pytest.MonkeyPatch, how: str
) -> None:
    installed = installed_engines()
    broken_sympy(monkeypatch, how)
    doc = solve(r"\lim_{x\to 0}\frac{\sin x}{x}", complete=True)
    assert doc["status"] == "answer_only"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "1"
    assert doc["verification"]["status"] == "numeric"
    method = doc["verification"]["method"]
    assert any(method.startswith(f"{engine} answer; ") for engine in installed), method


def test_limit_steps_are_compared_with_an_engine_when_sympy_fails(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    installed = installed_engines()
    broken_sympy(monkeypatch, "fails")
    doc = solve(r"\lim_{x\to 2}(x^2+1)", complete=True)
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "5"
    method = doc["verification"]["method"]
    assert any(f"{engine} agrees" in method for engine in installed), method


@pytest.mark.usefixtures("no_limit_rules")
def test_a_limit_value_confirmed_by_engines_names_them() -> None:
    # ln(-ln x)/ln x → 0 too slowly for the numeric check; SymPy, Giac,
    # Maxima and FriCAS all answer 0
    installed = installed_engines()
    doc = solve(r"\lim_{x\to 0^{+}}\frac{\ln(-\ln x)}{\ln x}", complete=True)
    assert doc["status"] == "answer_only"
    assert doc["answer"] is not None and doc["answer"]["latex"] == "0"
    assert doc["verification"]["status"] == "unknown"
    confirmed = ", ".join(sorted(installed, key=["Giac", "Maxima", "FriCAS"].index))
    assert doc["verification"]["method"].startswith(f"SymPy, confirmed by {confirmed} answer")
