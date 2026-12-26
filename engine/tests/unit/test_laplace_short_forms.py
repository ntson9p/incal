r"""Like terms and like bounds in Laplace transforms: ``\frac{1}{s-2a}``, not
``\frac{1}{s-a-a}``, and ``s > |a|``, not ``s > a`` and ``s > -a``.

What is right about the values is checked with integrals (mpmath) in this file; the forms
are what tables of transforms print."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import mpmath
import pytest

from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

A = 0.7

SIN, COS, SINH, COSH, E = mpmath.sin, mpmath.cos, mpmath.sinh, mpmath.cosh, mpmath.exp


def number(latex: str, s: float) -> Any:
    found: Any = to_sympy(parse_latex(latex).expr)
    put = {x: {"s": s, "a": A}[x.name] for x in found.free_symbols}
    return mpmath.mpf(str(found.subs(put).evalf(25)))


@pytest.mark.parametrize(
    ("latex", "function", "terms"),
    [
        (r"\sin^2(at)", lambda t: SIN(A * t) ** 2, 2),
        (r"\cos^2(at)", lambda t: COS(A * t) ** 2, 2),
        (r"\sinh^2(at)", lambda t: SINH(A * t) ** 2, 3),
        (r"\cosh^2(at)", lambda t: COSH(A * t) ** 2, 3),
        (r"\sinh(at)\cosh(at)", lambda t: SINH(A * t) * COSH(A * t), 2),
        (r"(e^{at}+e^{-at})^2", lambda t: (2 * COSH(A * t)) ** 2, 3),
        (r"\sin^2 t+\cos^2 t", lambda _: 1, 1),
        (r"\cosh^2 t-\sinh^2 t", lambda _: 1, 1),
        (r"\cos^2(at)-\sin^2(at)", lambda t: COS(2 * A * t), 1),
        (r"(t+1)^2-(t-1)^2", lambda t: 4 * t, 1),
        (r"(1+e^t)^2-2e^t", lambda t: 1 + E(2 * t), 2),
        (r"e^{at}e^{-at}", lambda _: 1, 1),
        (r"(1-e^{at})^3", lambda t: (1 - E(A * t)) ** 3, 4),
    ],
)
def test_like_terms_are_added_up(latex: str, function: Callable[[Any], Any], terms: int) -> None:
    doc = solve(rf"\mathcal{{L}}\{{{latex}\}}")
    assert doc["status"] == "full_steps"
    assert doc["answer"] is not None
    printed = doc["answer"]["latex"]
    parsed: Any = parse_latex(printed).expr
    assert len(getattr(parsed, "terms", (parsed,))) == terms, printed
    for s in (3.2, 5.1):
        wanted = mpmath.quad(lambda t, s=s: E(-s * t) * function(t), [0, 2, 10, mpmath.inf])
        assert abs(number(printed, s) - wanted) <= 1e-10 * abs(wanted), printed


@pytest.mark.parametrize(
    ("latex", "region"),
    [
        (r"\mathcal{L}\{\cosh(at)\}", [r"s > \left|a\right|"]),
        (r"\mathcal{L}\{\sinh^2(at)\}", [r"s > 2\left|a\right|"]),
        (r"\mathcal{L}\{1+\cosh(at)\}", [r"s > \left|a\right|"]),
        (r"\mathcal{L}\{\sinh(at)\},\ a>0", ["s > a"]),
        (r"\mathcal{L}\{\sinh(at)\},\ a<0", ["s > -a"]),
        (r"\mathcal{L}\{3-e^{at}\}", ["s > 0", "s > a"]),
        (r"\mathcal{L}\{3-e^{at}\},\ a>0", ["s > a"]),
        (r"\mathcal{L}\{3-e^{at}\},\ a<0", ["s > 0"]),
        (r"\mathcal{L}\{e^{at}-e^{bt}\}", ["s > a", "s > b"]),
        (r"\mathcal{L}\{e^{at}-e^{bt}\},\ a>b", ["s > a"]),
        (r"\mathcal{L}\{(1-e^{at})^3\}", ["s > 0", "s > 3a"]),
        (r"\mathcal{L}\{e^{2t}+e^{3t}+1\}", ["s > 3"]),
    ],
)
def test_only_bounds_that_can_be_the_largest_are_shown(latex: str, region: list[str]) -> None:
    assert [c["latex"] for c in solve(latex)["conditions"]] == region


@pytest.mark.parametrize(
    ("latex", "answer", "start"),
    [
        (r"\mathcal{L}\{st\}", r"\frac{s}{p^{2}}", r"\mathcal{L}\{st\}(p)"),
        (
            r"\mathcal{L}^{-1}\{\frac{t}{s^2}\}",
            "tx",
            r"\mathcal{L}^{-1}\left\{\frac{t}{s^{2}}\right\}(x)",
        ),
    ],
)
def test_another_letter_for_the_result_is_stated(latex: str, answer: str, start: str) -> None:
    doc = solve(latex)
    assert doc["answer"] is not None and doc["answer"]["latex"] == answer
    assert doc["steps"][0]["before"] == start
    assert "assume-transform-letter" in [a["id"] for a in doc["assumptions"]]


def test_the_usual_letter_needs_no_words() -> None:
    for latex in (r"\mathcal{L}\{x^2\}", r"\mathcal{L}\{t^2\}(p)", r"\mathcal{L}^{-1}\{\frac1p\}"):
        assert solve(latex)["assumptions"] == []


@pytest.mark.parametrize(
    ("latex", "task", "rule", "after"),
    [
        (
            r"\mathcal{L}\{t\sinh^2 t\}",
            "auto",
            "laplace.expand-hyperbolic",
            r"\mathcal{L}\left\{\frac{te^{2t}}{4} - \frac{t}{2} + \frac{te^{-2t}}{4}\right\}",
        ),
        (
            r"\begin{cases}x''+10x-4y=0\\y''-4x+4y=0\end{cases},"
            r" x(0)=0, x'(0)=1, y(0)=0, y'(0)=-1",
            "laplace",
            "laplace.ode-eliminate",
            r"(s^{4} + 14s^{2} + 24)X(s) = s^{2}",
        ),
    ],
)
def test_numbers_in_steps_are_added_up(latex: str, task: str, rule: str, after: str) -> None:
    def all_steps(steps: list[Any]) -> list[Any]:
        return [x for s in steps for x in (s, *all_steps(s["children"]))]

    found = [s["after"] for s in all_steps(solve(latex, task)["steps"]) if s["rule_id"] == rule]
    assert after in found
