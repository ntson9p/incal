r"""How a question for a Mellin transform can be written, and what is refused with a reason
(work package P5.16). Also the integrals of the definitions, which are transforms only when
the task says so."""

from __future__ import annotations

from typing import Any

import pytest

from incal.ir.nodes import Integral, Transform
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route


def goal(problem: str, task: str = "auto") -> Transform:
    found = route(parse_latex(problem, task=task).expr, task).goal
    assert isinstance(found, Transform)
    return found


@pytest.mark.parametrize(
    ("problem", "task", "kind", "inside"),
    [
        (r"\mathcal{M}\{e^{-x}\}", "auto", "mellin", "e^{-x}"),
        (r"\mathcal{M}\left\{e^{-x}\right\}", "auto", "mellin", "e^{-x}"),
        (r"\mathcal{M}[e^{-x}]", "auto", "mellin", "e^{-x}"),
        (r"\mathcal{M}[e^{-x}](s)", "auto", "mellin", "e^{-x}"),
        (r"\mathscr{M}\{e^{-x}\}", "auto", "mellin", "e^{-x}"),
        (r"F(s)=\mathcal{M}\{e^{-x}\}", "auto", "mellin", "e^{-x}"),
        (r"\mathcal{M}\{f(x)\}, f(x)=e^{-x}", "auto", "mellin", "e^{-x}"),
        (r"e^{-x}", "mellin", "mellin", "e^{-x}"),
        (r"f(x)=e^{-x}", "mellin", "mellin", "e^{-x}"),
        (r"e^{-t}", "mellin", "mellin", "e^{-t}"),
        (r"\mathcal{M}^{-1}\{\Gamma(s)\}", "auto", "inverse_mellin", r"\Gamma(s)"),
        (r"\mathcal{M}^{-1}\{F(s)\}, F(s)=\Gamma(s)", "auto", "inverse_mellin", r"\Gamma(s)"),
        (r"\Gamma(s)", "inverse_mellin", "inverse_mellin", r"\Gamma(s)"),
        (r"F(s)=\Gamma(s)", "inverse_mellin", "inverse_mellin", r"\Gamma(s)"),
        # the integral of the definition
        (r"\int_0^\infty x^{s-1}e^{-x}\,dx", "mellin", "mellin", "e^{-x}"),
        (r"\int_0^\infty t^{s-1}e^{-t}\,dt", "mellin", "mellin", "e^{-t}"),
        (r"\int_0^\infty \frac{x^{s-1}}{1+x}\,dx", "mellin", "mellin", r"\frac{1}{1 + x}"),
        (r"\int_0^\infty e^{-st}t\,dt", "laplace", "laplace", "t"),
        (r"\int_0^\infty e^{-st}\cos(2t)\,dt", "laplace", "laplace", r"\cos(2t)"),
    ],
)
def test_ways_to_ask(problem: str, task: str, kind: str, inside: str) -> None:
    found = goal(problem, task)
    assert found.kind == kind
    assert to_latex(found.expr) == inside


@pytest.mark.parametrize(
    ("problem", "task", "place"),
    [
        (r"\int_0^\infty x^{s}e^{-x}\,dx", "mellin", "s + 1"),
        (r"\int_0^\infty x^{s+1}e^{-x}\,dx", "mellin", "s + 2"),
        (r"\int_0^\infty e^{-(s+3)t}t\,dt", "laplace", "s + 3"),
    ],
)
def test_the_transform_at_another_place(problem: str, task: str, place: str) -> None:
    """``x^s`` in the integral is ``x^{(s+1)-1}``."""
    document: Any = solve(problem, task)
    assert document["status"] == "full_steps"
    plain: Any = solve(problem.replace(r"\int_0^\infty x^{s}", r"\int_0^\infty x^{s-1}"), task)
    assert plain["status"] == "full_steps"
    inside = f"({place})"
    assert inside in document["answer"]["latex"] or place in document["answer"]["latex"]


@pytest.mark.parametrize(
    "problem",
    [
        r"\int_0^\infty x^{s-1}e^{-x}\,dx",
        r"\int_0^\infty e^{-st}t\,dt",
        r"\int_0^\infty e^{-x}\,dx",
    ],
)
def test_an_integral_stays_an_integral(problem: str) -> None:
    """Without the task the question is the integral."""
    assert isinstance(route(parse_latex(problem).expr, "auto").goal, Integral)


@pytest.mark.parametrize(
    ("strip", "conditions", "answer"),
    [
        ("s>0", ["s > 0"], "e^{-x}"),
        (r"\operatorname{Re}(s)>0", ["s > 0"], "e^{-x}"),
        ("-1<s<0", ["-1 < s < 0"], "e^{-x} - 1"),
        ("-2<s<-1", ["-2 < s < -1"], "e^{-x} - 1 + x"),
    ],
)
def test_the_strip_after_the_transform(strip: str, conditions: list[str], answer: str) -> None:
    document: Any = solve(rf"\mathcal{{M}}^{{-1}}\{{\Gamma(s)\}}, {strip}")
    assert document["answer"]["latex"] == answer
    assert [c["latex"] for c in document["conditions"]] == conditions


@pytest.mark.parametrize(
    "written",
    [
        r"\Re(s)>0",
        r"\operatorname{Re} s>0",
        r"\mathrm{Re}(s)>0",
        r"\text{Re}(s)>0",
        r"\mathfrak{R}(s)>0",
        r"\Re\left(s\right)>0",
        r"\operatorname{Re}\{s\}>0",
        r"0<\operatorname{Re}(s)",
    ],
)
def test_a_strip_with_the_real_part(written: str) -> None:
    found = parse_latex(r"\mathcal{M}^{-1}\{\Gamma(s)\}, " + written).expr
    plain = "0<s" if written.startswith("0") else "s>0"
    assert found == parse_latex(r"\mathcal{M}^{-1}\{\Gamma(s)\}, " + plain).expr


@pytest.mark.parametrize(
    "problem",
    [
        r"\operatorname{Re}(x)>0",  # not for a transform
        r"\mathcal{M}^{-1}\{\Gamma(s)\}, \operatorname{Re}(s+1)>0",
        r"\mathcal{M}\{\operatorname{Re}(x)\}",
    ],
)
def test_other_real_parts_are_refused(problem: str) -> None:
    with pytest.raises(ParseError):
        parse_latex(problem)


def test_a_note_says_which_strip_was_taken() -> None:
    document: Any = solve(r"\mathcal{M}^{-1}\{\Gamma(s)\}")
    assert "gives no strip" in document["answer"]["note"]
    document = solve(r"\mathcal{M}^{-1}\{\Gamma(s)\}, s>0")
    assert document["answer"].get("note") is None


REFUSED = [
    (r"\mathcal{M}\{x^2\}", "exists for no"),
    (r"\mathcal{M}\{5\}", "exists for no"),
    (r"\mathcal{M}\{\frac{1}{(1-x)^2}\}", "has a pole at"),
    (r"\mathcal{M}\{\frac{1}{\cosh x}\}", "do not find a formula"),
    (r"\mathcal{M}^{-1}\{\Gamma(s)\}, s>-1", "has no value at"),
    (r"\mathcal{M}^{-1}\{\Gamma(s)\}, s\ne0", "We can read a strip like"),
    (r"\mathcal{M}^{-1}\{s^2\}", "do not find a formula"),
]


@pytest.mark.parametrize(("problem", "reason"), REFUSED)
def test_refusals_say_why(problem: str, reason: str) -> None:
    document: Any = solve(problem)
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert reason in document["error"], document["error"]


@pytest.mark.parametrize(
    ("problem", "task"),
    [
        (r"\mathcal{M}\{\mathcal{M}\{e^{-x}\}\}", "auto"),
        (r"2f(x)=e^{-x}", "mellin"),
    ],
)
def test_no_transform_to_find(problem: str, task: str) -> None:
    with pytest.raises(RouteError):
        goal(problem, task)
