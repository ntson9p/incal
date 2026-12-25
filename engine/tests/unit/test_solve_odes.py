r"""Differential equations of the first order: what the answers look like (package P5.10).

The forms are decisions about the product (ADR-0020): ``y = \dots`` when that is simple,
solutions such as ``y = 0`` in the answer, where a solution with a starting value holds.
That the formulas are right is checked with SymPy here and with solutions that were
followed by numbers in ``test_first_order_odes.py``."""

from __future__ import annotations

from collections.abc import Iterator
from typing import Any

import pytest
import sympy

from incal.ir.nodes import And, Expr, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import SolutionDoc
from incal.router import route

GOOD = {"passed", "numeric"}
ONE = "ode-one-constant"
ANY = "ode-any-constant"
SEVERAL = "ode-several-solutions"
EDGE = "ode-start-at-edge"

GENERAL = [
    # y = … where it is simple, else a relation
    (r"y'=0", r"y = C"),
    (r"y'=y", r"y = Ce^{x}"),
    (r"y'=2xy", r"y = Ce^{x^{2}}"),
    (r"y'=\frac{x}{y}", r"y = \pm \sqrt{x^{2} + C}"),
    (r"y'=\frac{x^2+1}{3y^2+1}", r"y^{3} + y = \frac{x^{3}}{3} + x + C"),
    (r"xy'+y=\sin x", r"y = \frac{C - \cos x}{x}"),
    (r"y'=\frac{x+y}{x}", r"y = x(\ln \left|x\right| + C)"),
    (r"y'=(x+y)^2", r"y = \tan(x + C) - x"),
    (r"y'=\frac{1}{x+y}", r"x = Ce^{y} - y - 1"),
    # letters; the constant solutions need a/b < 0, where this form does not hold
    (r"y'=a+by^2", r"y = \sqrt{\frac{a}{b}}\tan\left(bx\sqrt{\frac{a}{b}} + C\right)"),
    # y = a is the solution with C = 0
    (r"y'=a^2-y^2", r"y = \frac{a(1 + Ce^{-2ax})}{1 - Ce^{-2ax}} \text{ or } y = -a"),
    # the solutions that a division has lost
    (r"y'=y^2", r"y = -\frac{1}{x + C} \text{ or } y = 0"),
    (r"y'+y=y^2", r"y = \frac{1}{1 + Ce^{x}} \text{ or } y = 0"),
    (r"(y')^2=4y", r"y = (x + C)^{2} \text{ or } y = 0"),
    (r"y=xy'-(y')^2", r"y = Cx - C^{2} \text{ or } y = \frac{x^{2}}{4}"),
    # where the factor of y' is not 0
    (r"(1-x^2)y'-xy=1", r"y = \frac{\arcsin x + C}{\sqrt{1 - x^{2}}}"),
]

STARTING: list[tuple[str, str, list[str], str | None]] = [
    (
        r"(1-x^2)y'-xy=1,\ y(0)=0",
        r"y = \frac{\arcsin x}{\sqrt{1 - x^{2}}}",
        ["-1 < x < 1"],
        None,
    ),
    (r"yy'=\frac{1}{4\sqrt{x}},\ y(1)=1", r"y = \sqrt[4]{x}", ["x > 0"], None),
    # the largest interval on which the solution holds
    (r"y'=2xy,\ y(0)=3", r"y = 3e^{x^{2}}", [], None),
    (r"y'=y^2,\ y(0)=1", r"y = \frac{1}{1 - x}", ["x < 1"], None),
    (r"y'=\frac{y}{x},\ y(-1)=2", r"y = -2x", ["x < 0"], None),
    (r"y'=1+y^2,\ y(0)=0", r"y = \tan x", [r"-\frac{\pi}{2} < x < \frac{\pi}{2}"], None),
    (
        r"\frac{du}{dt}=\frac{2t+\sec^2 t}{2u},\ u(0)=-5",
        r"u = -\sqrt{t^{2} + \tan t + 25}",
        [r"-\frac{\pi}{2} < t < \frac{\pi}{2}", r"t^{2} + \tan t + 25 > 0"],
        None,
    ),
    # without bars where the sign is known
    (r"y'=\frac{1}{x},\ y(-1)=0", r"y = \ln(-x)", ["x < 0"], None),
    # the solution y = 0 has the value
    (r"y'=y^2,\ y(0)=0", r"y = 0", [], None),
    # several solutions
    (
        r"y'=\sqrt{y},\ y(0)=0",
        r"y = \frac{x^{2}}{4} \text{ or } y = 0",
        [r"x \ge 0"],
        SEVERAL,
    ),
    (r"y'=3y^{2/3},\ y(0)=0", r"y = x^{3} \text{ or } y = 0", [r"x \ge 0"], SEVERAL),
    (
        r"y'=y\sqrt{y-1},\ y(0)=1",
        r"y = \sec^{2}\left(\frac{x}{2}\right) \text{ or } y = 1",
        [r"\tan\left(\frac{x}{2}\right) \ge 0"],  # not \frac{x}{2} + 0
        SEVERAL,
    ),
    # one condition says it: x > -2 follows from x >= -1
    (
        r"y'=\frac{1}{x+2}\sqrt{y+1},\ y(-1)=-1",
        r"y = \frac{\ln^{2}(x + 2)}{4} - 1 \text{ or } y = -1",
        [r"x \ge -1"],
        SEVERAL,
    ),
    (
        r"y=xy'-(y')^2,\ y(2)=1",
        r"y = x - 1 \text{ or } y = \frac{x^{2}}{4}",
        [],
        SEVERAL,
    ),
    (r"y'=\frac{y}{x},\ y(0)=0", r"y = Cx", [], ANY),
    (r"xy'=2y,\ y(0)=0", r"y = Cx^{2}", [], ANY),
    # the equation has no value at the start
    (r"y'=\frac{1}{2\sqrt{x}},\ y(0)=1", r"y = \sqrt{x} + 1", ["x > 0"], EDGE),
    # a function that has no value at 0
    (
        r"y'=\frac{e^x}{x},\ y(1)=0",
        r"y = \operatorname{Ei}(x) - \operatorname{Ei}(1)",
        ["x > 0"],
        None,
    ),
    # letters
    (r"y'=ky,\ y(0)=y_0", r"y = y_{0}e^{kx}", [], None),
    (r"y'=\frac{y}{x},\ y(x_0)=y_0", r"y = \frac{xy_{0}}{x_{0}}", [r"x_{0} \neq 0"], None),
    (r"\frac{dT}{dt}=-k(T-20),\ T(0)=100", r"T = 20 + 80e^{-kt}", [], None),
    # a second value gives a letter, or is only checked
    (r"xy'=ky,\ y(1)=2,\ y(2)=8", r"y = 2x^{2}", [r"k = 2"], None),
    (r"y'=2x,\ y(0)=1,\ y(1)=2", r"y = x^{2} + 1", [], None),
]


def _answer(document: SolutionDoc) -> tuple[str, str | None]:
    answer = document["answer"]
    assert answer is not None
    return answer["latex"], answer.get("note_key")


def _verified(steps: list[Any]) -> bool:
    return all(
        s["verification"]["status"] in GOOD and _verified(s.get("children") or []) for s in steps
    )


def _parts(latex: str) -> Iterator[tuple[Expr, Expr]]:
    for part in latex.split(r" \text{ or } "):
        for sign in ("", "-") if r"\pm" in part else ("",):
            left, right = part.replace(r"\pm", sign).split(" = ")
            yield parse_latex(left).expr, parse_latex(right).expr


def _check_with_sympy(equation: str, answer: str, where: list[Any]) -> None:
    """Every part solves the equation: the difference of its sides is 0 at some places."""
    ode = route(parse_latex(equation).expr, "auto").ode
    assert ode is not None
    (eq,) = ode.equations
    x, y = to_sympy(ode.x), to_sympy(Sym(ode.names[0]))
    f = to_sympy(ode.function(ode.names[0]))
    p = sympy.Symbol("p")
    gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).subs(sympy.Derivative(f, x), p).subs(f, y)
    fixed = {c.lhs: c.rhs for c in where if isinstance(c, sympy.Eq)}
    for left, right in _parts(answer):
        a, b = to_sympy(left), to_sympy(right)
        slope = -sympy.diff(a - b, x) / sympy.diff(a - b, y)
        made = gap.subs(p, slope).subs(a, b)
        own = made.free_symbols.union(*(c.free_symbols for c in where))
        letters = sorted(own - {x} - set(fixed), key=str)
        tried = 0
        for k in range(-9, 10):
            numbers = {s: sympy.Rational(14 + 6 * i + k, 10) for i, s in enumerate(letters)}
            place = {**numbers, **fixed, x: sympy.Rational(2 * k + 1, 13)}
            if all(c.subs(place) == sympy.true for c in where):
                v = made.subs(place).evalf(30)
                if v.is_real:
                    tried += 1
                    assert abs(v) < sympy.Float("1e-20"), (left, right, place)
        assert tried > 2, (left, right)


def _relations(where: list[str]) -> list[Any]:
    out = []
    for c in where:
        e = parse_latex(c).expr
        out += [to_sympy(i) for i in (e.items if isinstance(e, And) else (e,))]
    return out


@pytest.mark.parametrize(("equation", "answer"), GENERAL)
def test_general_solutions(equation: str, answer: str) -> None:
    document = solve(equation)
    assert document["status"] == "full_steps"
    assert _answer(document) == (answer, ONE)
    assert _verified(document["steps"])
    _check_with_sympy(equation, answer, _relations([c["latex"] for c in document["conditions"]]))


@pytest.mark.parametrize(("equation", "answer", "where", "note"), STARTING)
def test_starting_values(equation: str, answer: str, where: list[str], note: str | None) -> None:
    document = solve(equation)
    assert document["status"] == "full_steps"
    assert _answer(document) == (answer, note)
    assert [c["latex"] for c in document["conditions"]] == where
    assert _verified(document["steps"])
    _check_with_sympy(equation, answer, _relations(where))


def test_a_constant_that_has_to_be_above_a_place() -> None:
    r"""``y = \frac{(x + C)^2}{4}`` solves ``y' = \sqrt y`` only where ``x + C`` is not negative."""
    document = solve(r"y'=\sqrt{y}")
    assert _answer(document) == (r"y = \frac{(x + C)^{2}}{4} \text{ or } y = 0", ONE)
    assert [c["latex"] for c in document["conditions"]] == ["x > -C"]


@pytest.mark.parametrize(
    "equation",
    [r"y'=\frac{y}{x},\ y(0)=1", r"xy'=2y,\ y(0)=1", r"y'=2y,\ y(0)=1,\ y(1)=3"],
)
def test_no_solution(equation: str) -> None:
    document = solve(equation)
    assert document["status"] == "full_steps"
    assert _answer(document) == (r"y \in \varnothing", None)
    assert _verified(document["steps"])


NO_FORMULA = "We do not find a formula for the solutions"
NOT_USED = "But we do not find the one with"


@pytest.mark.parametrize(
    ("equation", "reason"),
    [
        # a series needs a place where every factor has a value, also with all values given
        (r"y'=\sqrt{y}+x,\ y(0)=0", NO_FORMULA),
        (r"y=xy'+\ln y',\ y(1)=1", NOT_USED),
        # e^a is never -1: no value for the letter may be given
        (r"y'=ay,\ y(0)=1,\ y(1)=-1", NOT_USED),
        (r"y'=ay+b,\ y(0)=1,\ y(1)=2", NOT_USED),
        (r"y'=\frac{1}{x},\ y(0)=1", "does not say which solution starts there"),
        (r"y'=\frac{1}{x},\ y(-1)=0,\ y(1)=0", "the other value is given outside of this interval"),
        # numbers such as \sqrt{-1} may not come into an answer
        (r"y'=\sqrt{y},\ y(0)=-1", r"a part of the equation has no value: \(\sqrt{-1}\)"),
        (r"y'=\ln y,\ y(0)=-1", r"a part of the equation has no value: \(\ln(-1)\)"),
        (r"y'=xy^{3/2},\ y(1)=-1", "a part of the equation has no value"),
        (r"y'=\sqrt{-1-y^2}", NO_FORMULA),
    ],
)
def test_refusals_say_why(equation: str, reason: str) -> None:
    document = solve(equation)
    assert document["status"] == "unsolved"
    assert document["answer"] is None
    assert reason in str(document["error"])


def test_the_method_is_the_simplest_one() -> None:
    def rules(equation: str) -> list[str]:
        return [s["rule_id"] for s in solve(equation)["steps"]]

    assert rules(r"y'=x^2")[0] == "ode.integrate"
    assert "ode.separate" in rules(r"y'=xy")
    assert rules(r"xy'+y=\sin x")[0] == "ode.product-rule"
    assert "ode.factor-of-integration" in rules(r"y'+2y=e^x")
    assert "ode.exact-test" in rules(r"(2x+y)dx+(x+2y)dy=0")
    assert "ode.clairaut" in rules(r"y=xy'+(y')^2")
    assert "ode.substitute" in rules(r"y'+y=xy^3")


def test_steps_do_not_depend_on_the_order_of_the_problems() -> None:
    equations = [r"y'+y=y^2", r"y'=y^2,\ y(0)=1", r"(y')^2-(x+y)y'+xy=0"]
    first = [solve(e, complete=True) for e in equations]
    again = [solve(e, complete=True) for e in reversed(equations)]
    assert first == again[::-1]
