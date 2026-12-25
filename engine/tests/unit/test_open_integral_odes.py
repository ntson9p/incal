r"""Answers with an integral that has no closed form (ADR-0020 §4): ``y' + y\cos x = \sqrt x``
has the solutions ``y = e^{-\sin x}\left(C + \int_0^x \sqrt{t}\,e^{\sin t}\,dt\right)``.

The formulas under test are the ones that every textbook has for a linear equation; the numbers
are worked out from them with the quadrature of mpmath."""

from __future__ import annotations

import re
from collections.abc import Callable
from typing import Any

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Expr, Or, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router.odes import ode_problem
from incal.verify.intervals import derivative
from incal.verify.ode_solutions import complete
from incal.verify.odes import Ode, branches, fits, solves, worst

GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def verdicts(source: str, *parts: str, given: tuple[str, ...] = ()) -> tuple[VStatus, VStatus]:
    """Whether every part solves the equation, whether they are all solutions."""
    problem = ode_problem(expr(source), "solve")
    assert problem.ode is not None
    ode: Ode = problem.ode
    y: dict[Expr, Expr] = {Sym("y"): ode.functions[0]}
    whole = tuple(substitute(expr(p), y) for p in parts)
    found = branches(ode, whole[0] if len(whole) == 1 else Or(whole))
    conditions = tuple(expr(c) for c in given)
    right = worst([v for b in found for v in (solves(ode, b, conditions), fits(ode, b))])
    return right.status, complete(ode, found, conditions).status


# -- the check of an answer ------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "parts", "given"),
    [
        (
            r"y'+y\cos x=\sqrt{x}",
            [r"y=e^{-\sin x}\left(C+\int_0^x \sqrt{t}e^{\sin t}\,dt\right)"],
            (),
        ),
        (r"y'=x^x", [r"y=C+\int_1^x t^t\,dt"], ("x>0",)),
        (r"y'=x^xy^2", [r"y=-\frac{1}{C+\int_1^x t^t\,dt}", r"y=0"], ("x>0",)),
        (r"y'=\frac{1}{x}", [r"y=C+\int_{-1}^x \frac{1}{t}\,dt"], ("x<0",)),
        (
            r"y''+y=e^{x^2}",
            [
                r"y=C_1\cos x+C_2\sin x+\sin(x)\int_0^x e^{t^2}\cos t\,dt"
                r"-\cos(x)\int_0^x e^{t^2}\sin t\,dt"
            ],
            (),
        ),
        (r"y'=\sqrt{1+x^3},\ y(0)=1", [r"y=1+\int_0^x \sqrt{1+t^3}\,dt"], ("x>-1",)),
        (r"y'=\sqrt{1+x^3},\ y(0)=1", [r"y=1+\int_0^x \sqrt{1+s^3}\,ds"], ("x>-1",)),
    ],
)
def test_right_answers_are_accepted(source: str, parts: list[str], given: tuple[str, ...]) -> None:
    right, whole = verdicts(source, *parts, given=given)
    assert right in GOOD
    assert whole in GOOD


@pytest.mark.parametrize(
    ("source", "part", "given"),
    [
        # another sign in front of the exponent
        (
            r"y'+y\cos x=\sqrt{x}",
            r"y=e^{\sin x}\left(C+\int_0^x \sqrt{t}e^{\sin t}\,dt\right)",
            (),
        ),
        # another function inside the integral
        (
            r"y'+y\cos x=\sqrt{x}",
            r"y=e^{-\sin x}\left(C+\int_0^x te^{\sin t}\,dt\right)",
            (),
        ),
        # a factor that is missing, a constant at another place
        (r"y'=2x^x", r"y=C+\int_1^x t^t\,dt", ("x>0",)),
        (r"y'+y\cos x=\sqrt{x}", r"y=C+e^{-\sin x}\int_0^x \sqrt{t}e^{\sin t}\,dt", ()),
        # 1/t has no integral over 0
        (r"y'=\frac{1}{x}", r"y=C+\int_{-1}^x \frac{1}{t}\,dt", ()),
        (r"y'=\frac{1}{x}", r"y=C+\int_{0}^x \frac{1}{t}\,dt", ("x>0",)),
        # the value at 0 is 0
        (r"y'=\sqrt{1+x^3},\ y(0)=1", r"y=\int_0^x \sqrt{1+t^3}\,dt", ("x>-1",)),
        (r"y'=\sqrt{1+x^3},\ y(0)=1", r"y=1+\int_1^x \sqrt{1+t^3}\,dt", ("x>-1",)),
    ],
)
def test_wrong_answers_are_refused(source: str, part: str, given: tuple[str, ...]) -> None:
    assert verdicts(source, part, given=given)[0] is VStatus.FAILED


def test_an_answer_without_its_constant_is_not_complete() -> None:
    right, whole = verdicts(r"y'=x^x", r"y=\int_1^x t^t\,dt", given=("x>0",))
    assert right in GOOD
    assert whole is VStatus.FAILED


@pytest.mark.parametrize(
    ("source", "rate"),
    [
        (r"\int_0^x e^{t^2}\,dt", r"e^{x^2}"),
        (r"\int_x^1 e^{t^2}\,dt", r"-e^{x^2}"),
        (r"\int_x^{x^2} \sin(t^3)\,dt", r"2x\sin(x^6)-\sin(x^3)"),
    ],
)
def test_the_derivative_of_an_integral(source: str, rate: str) -> None:
    from incal.verify.check import equivalent  # noqa: PLC0415

    x = Sym("x")
    assert equivalent(derivative(expr(source), x), expr(rate)).status in GOOD


# -- the answers of the solver ---------------------------------------------------------------------
def integral(f: Callable[[Any], Any], a: Any, b: Any) -> Any:
    return mpmath.quad(f, [a, b])


SOLVED: list[tuple[str, str, Callable[[Any], Any]]] = [
    (
        r"y'+y\cos x=\sqrt{x},\ y(0)=1",
        r"y = e^{-\sin x}\left(\int_{0}^{x} \sqrt{t}e^{\sin t}\,dt + 1\right)",
        lambda x: (
            mpmath.exp(-mpmath.sin(x))
            * (1 + integral(lambda t: mpmath.sqrt(t) * mpmath.exp(mpmath.sin(t)), 0, x))
        ),
    ),
    (
        r"y'=\sqrt{1+x^3},\ y(0)=1",
        r"y = \int_{0}^{x} \sqrt{1 + t^{3}}\,dt + 1",
        lambda x: 1 + integral(lambda t: mpmath.sqrt(1 + t**3), 0, x),
    ),
    (
        r"y'=x^xy,\ y(1)=2",
        r"y = 2e^{\int_{1}^{x} t^{t}\,dt}",
        lambda x: 2 * mpmath.exp(integral(lambda t: t**t, 1, x)),
    ),
    (
        r"y''-y=\frac{e^x}{x^2+1},\ y(0)=1,\ y'(0)=0",
        r"y = \frac{e^{x}}{2} + \frac{e^{-x}}{2} + \frac{e^{x}\arctan x}{2}"
        r" - \frac{e^{-x}\int_{0}^{x} \frac{e^{2t}}{t^{2} + 1}\,dt}{2}",
        lambda x: (
            mpmath.cosh(x)
            + integral(lambda t: mpmath.sinh(x - t) * mpmath.exp(t) / (t**2 + 1), 0, x)
        ),
    ),
]


@pytest.mark.parametrize(("source", "answer", "f"), SOLVED, ids=[s[0] for s in SOLVED])
def test_answers_with_decimal_values(source: str, answer: str, f: Callable[[Any], Any]) -> None:
    found = solve(source)
    assert found["status"] == "full_steps"
    assert found["answer"] is not None
    assert found["answer"]["latex"] == answer
    assert found["answer"]["note_key"] == "ode-open-integral"
    values = [v["latex"] for v in found["answer"]["values"]]
    assert len(values) >= 2
    for v in values:
        read = re.fullmatch(r"y\(([\d.]+)\) \\approx ([\d.]+)", v)
        assert read is not None
        place, value = read.groups()
        gap = abs(f(mpmath.mpf(place)) - mpmath.mpf(value))
        assert gap <= mpmath.mpf(10) ** -len(value.split(".")[1]) / 2 * (1 + mpmath.mpf(10) ** -9)


@pytest.mark.parametrize(
    ("source", "answer", "conditions"),
    [
        (
            r"y''=\sec x",
            r"y = \int_{0}^{x} \ln \left|\sec t + \tan t\right|\,dt + C_{1}x + C_{2}",
            [r"-\frac{\pi}{2} < x < \frac{\pi}{2}"],
        ),
        (r"y'=x^x", r"y = \int_{1}^{x} t^{t}\,dt + C", ["x > 0"]),
        (r"y''+\cos xy'=0", r"y = C_{1}\int_{0}^{x} e^{-\sin t}\,dt + C_{2}", []),
    ],
)
def test_answers_without_values(source: str, answer: str, conditions: list[str]) -> None:
    found = solve(source)
    assert found["answer"] is not None
    assert found["answer"]["latex"] == answer
    assert "values" not in found["answer"]
    assert [c["latex"] for c in found["conditions"]] == conditions


def test_an_integral_with_a_closed_form_does_not_stay() -> None:
    for source in (r"y'+2xy=1", r"y'=\frac{\sin x}{x}", r"y''+y=\sec x"):
        answer = solve(source)["answer"]
        assert answer is not None
        assert r"\int" not in answer["latex"]


def test_a_system() -> None:
    found = solve(r"x'=y,\ y'=-x+e^{t^2},\ x(0)=1,\ y(0)=0")
    assert found["answer"] is not None
    assert found["answer"]["note_key"] == "ode-open-integrals"
    values = {v["latex"] for v in found["answer"]["values"]}

    def x(t: Any) -> Any:
        return mpmath.cos(t) + integral(lambda s: mpmath.sin(t - s) * mpmath.exp(s**2), 0, t)

    assert rf"x(1) \approx {mpmath.nstr(x(1), 5)}" in values
