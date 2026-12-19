"""Special-function antiderivatives (:mod:`incal.solvers.integral.special`).

Expected antiderivatives come from oracles, never from the test: the
special-functions problems of the integral corpus carry the answer SymPy or
Giac gave (accepted only after incal's verifier passed it), the other cases
are integrated by SymPy at test time. Answers are compared up to a constant
on the integrand's whole real domain, and every step is verified on its own
(CLAUDE.md)."""

from __future__ import annotations

import tomllib
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import Apply, Expr, Integral, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.solvers.integral import integrate
from incal.solvers.integral.special import SPECIAL_KINDS
from incal.verify import antiderivative, equivalent_up_to_constant, verify_derivation, worst_status

Reference = Callable[[Expr, Sym], list[Expr]]
"""The ``reference`` fixture (tests/conftest.py): antiderivatives from the oracles."""

x = Sym("x")

CORPUS = Path(__file__).parent.parent / "corpora" / "integrals_v1.toml"


def _corpus() -> list[dict[str, Any]]:
    with CORPUS.open("rb") as f:
        problems: list[dict[str, Any]] = tomllib.load(f)["problem"]
    return [p for p in problems if p.get("category") == "special-functions"]


SPECIAL = _corpus()

SOLVED = [
    # the entries with a linear argument
    r"\frac{\cos(2x-1)}{2x-1}",
    r"\frac{\sin(2x+1)}{2x+1}",
    r"\frac{\cosh(x+2)}{x+2}",
    r"\frac{e^{x-1}}{x-1}",
    r"\frac{1}{\ln(2x+1)}",
    r"e^{-(2x+1)^2}",
    # a scaled argument: the substitution u = 3x
    r"\frac{\sinh(3x)}{x}",
    r"\frac{e^x}{2x}",
    # the exponent as a square
    r"e^{-3x^2}",
    r"e^{x^2+x}",
    r"3e^{-2x^2+x}",
    # integration by parts down to a special function
    r"x^4 e^{-x^2}",
    r"\frac{e^x}{x^3}",
    r"\frac{\cos x}{x^2}",
    # u = \ln x, x = e^u
    r"\frac{x^2}{\ln x}",
    r"\sin(\ln x)",
]


def _walk(d: Derivation) -> list[Step]:
    return [s for top in d.steps for s in top.walk()]


def _solved(f: Expr) -> Derivation:
    d = integrate(Integral(f, x), Context(variable=x))
    assert d is not None
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) != VStatus.FAILED
    assert antiderivative(f, d.result, x).status != VStatus.FAILED
    return d


@pytest.mark.parametrize("problem", SPECIAL, ids=[p["id"] for p in SPECIAL])
def test_corpus_problem_solved_with_verified_steps(problem: dict[str, Any]) -> None:
    goal = parse_latex(problem["latex"]).expr
    assert isinstance(goal, Integral)
    d = _solved(goal.expr)
    expected = parse_latex(problem["oracle_answer"]).expr
    assert antiderivative(goal.expr, expected, goal.var).status != VStatus.FAILED
    same = equivalent_up_to_constant(d.result, expected, goal.var)
    assert same.status != VStatus.FAILED, same.method


@pytest.mark.parametrize("problem", SPECIAL, ids=[p["id"] for p in SPECIAL])
def test_corpus_problem_full_steps(problem: dict[str, Any]) -> None:
    doc = solve(problem["latex"])
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] in ("passed", "numeric")


@pytest.mark.parametrize("integrand", SOLVED)
def test_solved_like_the_oracle(integrand: str, reference: Reference) -> None:
    f = parse_latex(integrand).expr
    d = _solved(f)
    answers = reference(f, x)
    if not answers:
        pytest.skip("no reference oracle answered")
    expected = next(e for e in answers if _is_antiderivative(f, e))
    same = equivalent_up_to_constant(d.result, expected, x)
    assert same.status != VStatus.FAILED, same.method


def _is_antiderivative(f: Expr, e: Expr) -> bool:
    return antiderivative(f, e, x).status != VStatus.FAILED


def test_cosine_integrals_are_real_for_negative_x() -> None:
    # Ci(u) and Chi(u) are not real for u < 0 (mpmath, SymPy and Maxima agree),
    # where cos u / u is: the entry uses Ci(|u|), which the verifier accepts.
    for name, integrand in (("Ci", r"\frac{\cos x}{x}"), ("Chi", r"\frac{\cosh x}{x}")):
        f = parse_latex(integrand).expr
        assert antiderivative(f, Apply(name, (x,)), x).status == VStatus.FAILED
        d = _solved(f)
        assert d.result == Apply(name, (Apply("abs", (x,)),))


def test_steps_state_the_definition() -> None:
    d = _solved(parse_latex(r"e^{-x^2}").expr)
    (step,) = d.steps
    assert step.rule_id == "int.special"
    assert step.explanation is not None
    params = dict(step.explanation.params)
    assert "definition" in params


def test_every_message_exists() -> None:
    bundle = load_bundle("en")
    keys = {f"int-special-{k}" for k in SPECIAL_KINDS}
    integrands = [*SOLVED, *(p["latex"] for p in SPECIAL)]
    for text in integrands:
        e = parse_latex(text).expr
        f = e.expr if isinstance(e, Integral) else e
        d = integrate(Integral(f, x), Context(variable=x))
        assert d is not None
        for step in _walk(d):
            keys.add(step.title.key.removesuffix(".title"))
            if step.explanation is not None:
                keys.add(step.explanation.key)
    missing = sorted(k for k in keys if not bundle.has(k) or not bundle.has(f"{k}.title"))
    assert missing == []
