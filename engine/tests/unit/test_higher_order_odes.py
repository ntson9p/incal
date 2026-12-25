r"""Differential equations of the second and higher order, of a textbook's kind (work
package P5.11).

The references are solutions that were followed by numbers, without the engine
(``tools/higher_ode_references.py``, stored in ``tests/data/higher_order_odes.toml``).
Everything is read from the printed answer: for each of these solutions some constants put
a part of the answer through all its places, which are two more than there can be
constants, and a contradiction between given values is said.

Every second equation of the list is in ``test_higher_order_odes_more.py``: CI splits the
tests by files, and one file for all of them took too long."""

from __future__ import annotations

import random
import tomllib
from collections.abc import Iterator, Sequence
from pathlib import Path
from typing import Any

import mpmath
import pytest
import sympy
from test_first_order_odes import NEAR, Answer, statuses

from incal.ir.nodes import Apply, Expr, Sym
from incal.ir.subst import free_letters
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route

DATA = Path(__file__).parent.parent / "data" / "higher_order_odes.toml"
ROWS = tomllib.loads(DATA.read_text())["ode"]
GUESSES = (8, 80)
"""A few for every part first: only the right part has the solution, and it can be the last one."""
CLOSE = mpmath.mpf(10) ** -7

type Part = tuple[Expr, Expr]
type Places = list[tuple[mpmath.mpf, mpmath.mpf]]


class Family(Answer):
    """The printed answer, whose parts can have several constants."""

    def __init__(self, row: dict[str, Any], document: dict[str, Any]) -> None:
        super().__init__(row, document)
        call = Apply(self.y.name, (self.x,))  # f(t) = ... for an equation with f(t)
        self.parts = [(self.y if left == call else left, right) for left, right in self.parts]

    def constants_of(self, part: Part) -> list[Sym]:
        own = free_letters(part[0]) | free_letters(part[1])
        return sorted(own - {self.x, self.y} - {*self.numbers}, key=lambda s: s.name)

    def has(self, places: Places) -> bool:
        """Some part goes through all the places."""
        return any(self.goes_through(p, places, n) for n in GUESSES for p in self.parts)

    def goes_through(self, part: Part, places: Places, guesses: int = GUESSES[-1]) -> bool:
        """Some constants put the part through all the places."""
        constants = self.constants_of(part)
        assert len(constants) <= len(places) - 2
        # the first places can be given ones, y(0) = 1, which say nothing about a constant
        first = places[len(places) - len(constants) :]
        for found in self.found(part, constants, first, guesses):
            own = dict(zip(constants, found, strict=True))
            if all(self.is_near(part, {**own, self.x: x, self.y: y}) for x, y in places):
                return True
        return False

    def is_near(self, part: Part, env: dict[Sym, mpmath.mpf]) -> bool:
        gap = self.gap(part, env)
        if gap is None or abs(gap) > CLOSE or not self.holds(env):
            return False
        beside = self.gap(part, {**env, self.y: env[self.y] + mpmath.mpf(10) ** -3})
        return beside is None or abs(beside) > 10 * abs(gap)

    def found(
        self, part: Part, constants: list[Sym], places: Places, guesses: int
    ) -> Iterator[Sequence[mpmath.mpf]]:
        """Constants with which the part goes through as many places as there are constants."""

        def gaps(*values: mpmath.mpf) -> list[mpmath.mpf]:
            out = []
            for x, y in places:
                env = {**dict(zip(constants, values, strict=True)), self.x: x, self.y: y}
                a, b = (self.value(e, env) for e in part)
                if a is None or b is None:
                    raise ZeroDivisionError
                out.append(a - b)
            return out

        if not constants:
            yield ()
            return
        try:  # a formula that is linear in its constants
            many = range(len(constants))
            base = gaps(*[mpmath.mpf(0) for _ in many])
            rows = [gaps(*[mpmath.mpf(i == j) for j in many]) for i in many]
            m = mpmath.matrix([[rows[j][i] - base[i] for j in many] for i in many])
            yield list(mpmath.lu_solve(m, mpmath.matrix([-b for b in base])))
        except (TypeError, ZeroDivisionError):  # mpmath finds no pivot: no value, or not linear
            pass
        rng = random.Random(20261224)
        single = len(constants) == 1
        for _ in range(guesses):
            wide = rng.choice((1, 4, 12, 40))
            guess = [mpmath.mpf(rng.uniform(-wide, wide)) for _ in constants]
            if rng.random() < 0.5:  # y = \ln(C_1e^{2x} + C_2e^{-2x}) with 0.01 and 40
                guess = [v / wide * mpmath.exp(rng.uniform(-4, 4)) for v in guess]
            f, start = (lambda v: gaps(v)[0], guess[0]) if single else (gaps, guess)
            try:
                near = mpmath.findroot(f, start, tol=mpmath.mpf(10) ** -16, maxsteps=30)
            except (TypeError, ValueError, ZeroDivisionError, OverflowError):
                continue
            yield [near] if single else list(near)


def has_the_solutions(row: dict[str, Any]) -> None:
    document = solve(row["equation"])
    assert document["status"] == row.get("status", "full_steps")
    assert document["verification"]["status"] in {"passed", "numeric"}
    assert statuses(document["steps"]) <= {"passed", "numeric"}
    if row.get("solutions") == "none":
        assert document["answer"]["latex"].endswith(r"\in \varnothing")
        return
    with mpmath.workdps(30):
        answer = Family(row, document)
        checked, wanted = 0, 2 if len(row["runs"]) > 2 else 1
        for run in row["runs"]:
            numbers = [mpmath.mpf(v) for v in run]
            places = list(zip(numbers[::2], numbers[1::2], strict=True))
            if not all(answer.holds({answer.x: x}) for x, _ in places):
                wanted = 1  # the answer says that it is for x > 0
                continue
            assert answer.has(places), run
            checked += 1
        assert checked >= wanted


@pytest.mark.parametrize("row", ROWS[::2], ids=[r["equation"] for r in ROWS[::2]])
def test_the_answer_has_the_solutions_found_by_numbers(row: dict[str, Any]) -> None:
    has_the_solutions(row)


ENDS = [r for r in ROWS if "ends" in r]


@pytest.mark.parametrize("row", ENDS, ids=[r["equation"] for r in ENDS])
def test_the_answer_holds_up_to_the_ends_found_by_numbers(row: dict[str, Any]) -> None:
    answer = Family(row, solve(row["equation"]))
    if any(left != answer.y for left, _ in answer.parts):
        assert not answer.where  # a relation says nothing about an interval
        return
    start = mpmath.mpf(row["runs"][0][0])
    for end, side in zip(map(mpmath.mpf, row["ends"]), (-1, 1), strict=True):
        near = mpmath.mpf(10) ** -3
        far = start + 5 * side if mpmath.isinf(end) else end - side * near
        assert answer.holds({answer.x: far}), row["ends"]
        if mpmath.isfinite(end):
            assert not answer.holds({answer.x: end + side * near}), row["ends"]


FORMS: list[tuple[str, str, list[str]]] = [
    (
        r"4xy''+2y'+y=0",
        r"y = C_{1}\cos\left(\sqrt{x}\right) + C_{2}\sin\left(\sqrt{x}\right)",
        ["x > 0"],
    ),
    (r"y''-4xy'+(4x^2-1)y=0", r"y = e^{x^{2}}(C_{1}\cos x + C_{2}\sin x)", []),
    (r"xy''+2y'+xy=0", r"y = \frac{C_{1}\cos x + C_{2}\sin x}{x}", []),
    (
        r"(1-x^2)y''-xy'+4y=0",
        r"y = C_{1}(1 - 2x^{2}) + C_{2}x\sqrt{1 - x^{2}}",
        ["-1 < x < 1"],
    ),
    (r"2x(1-x)y''+(1-2x)y'+2y=0", r"y = C_{1}(2x - 1) + C_{2}\sqrt{x}\sqrt{1 - x}", ["0 < x < 1"]),
    (
        r"(1-x^2)y''-xy'+n^2y=0",
        r"y = C_{1}\cos(n\arcsin x) + C_{2}\sin(n\arcsin x)",
        ["-1 < x < 1", r"n \neq 0"],
    ),
    (r"xy''-(2x-1)y'+(x-1)y=0", r"y = e^{x}(C_{1} + C_{2}\ln \left|x\right|)", []),
    (r"y''=x", r"y = \frac{x^{3}}{6} + C_{1}x + C_{2}", []),
    (r"y''-3y'+2y=0", r"y = C_{1}e^{x} + C_{2}e^{2x}", []),
    (r"y''+4y=0", r"y = C_{1}\cos(2x) + C_{2}\sin(2x)", []),
    (
        r"y''+ky=0",
        r"y = C_{1}\cos\left(\sqrt{k}x\right) + C_{2}\sin\left(\sqrt{k}x\right)",
        ["k > 0"],
    ),
    (
        r"my''+ky=0",
        r"y = C_{1}\cos\left(x\sqrt{\frac{k}{m}}\right) + "
        r"C_{2}\sin\left(x\sqrt{\frac{k}{m}}\right)",
        [r"\frac{k}{m} > 0"],
    ),
    (r"y''-a^2y=0", r"y = C_{1}e^{ax} + C_{2}e^{-ax}", [r"a \neq 0"]),
    (
        r"y''+2by'+cy=0,\ c>b^2",
        r"y = e^{-bx}\left(C_{1}\cos\left(x\sqrt{c - b^{2}}\right) + "
        r"C_{2}\sin\left(x\sqrt{c - b^{2}}\right)\right)",
        [],
    ),
    # a root of a root: \sqrt{\frac{3 - \sqrt{5}}{2}} is \frac{\sqrt{5} - 1}{2}
    (
        r"y^{(4)}+3y''+y=0",
        r"y = C_{1}\cos\left(\frac{\left(\sqrt{5} - 1\right)x}{2}\right) + "
        r"C_{2}\sin\left(\frac{\left(\sqrt{5} - 1\right)x}{2}\right) + "
        r"C_{3}\cos\left(\frac{\left(1 + \sqrt{5}\right)x}{2}\right) + "
        r"C_{4}\sin\left(\frac{\left(1 + \sqrt{5}\right)x}{2}\right)",
        [],
    ),
    # resonance: 2\omega and not \omega + \omega
    (
        r"y''+\omega^2y=F\cos(\omega x)",
        r"y = C_{1}\cos(\omega x) + C_{2}\sin(\omega x) + \frac{Fx\sin(\omega x)}{2\omega}",
        [r"\omega \neq 0"],
    ),
    (
        r"my''+cy'+ky=0,\ m>0,\ c^2<4km",
        r"y = e^{-\frac{cx}{2m}}\left(C_{1}\cos\left(\frac{x\sqrt{4km - c^{2}}}{2m}\right) + "
        r"C_{2}\sin\left(\frac{x\sqrt{4km - c^{2}}}{2m}\right)\right)",
        [],
    ),
    # letters and given values; what the question says is not said again
    (r"y''+ay=0,\ a>0,\ y(0)=1,\ y'(0)=0", r"y = \cos\left(\sqrt{a}x\right)", []),
    (
        r"y''+2\gamma y'+\omega^2y=0,\ \omega>\gamma,\ \gamma>0,\ y(0)=1,\ y'(0)=0",
        r"y = e^{-\gamma x}\left(\cos\left(x\sqrt{\omega^{2} - \gamma^{2}}\right) + "
        r"\frac{\gamma\sin\left(x\sqrt{\omega^{2} - \gamma^{2}}\right)}"
        r"{\sqrt{\omega^{2} - \gamma^{2}}}\right)",
        [],
    ),
    (
        r"y''+\omega_0^2y=0,\ y(0)=0,\ y'(0)=1",
        r"y = \frac{\sin(\omega_{0}x)}{\omega_{0}}",
        [r"\omega_{0} \neq 0"],
    ),
    (r"x^2y''-2xy'+2y=0", r"y = C_{1}x + C_{2}x^{2}", []),
    (r"yy''=(y')^2", r"y = C_{2}e^{C_{1}x}", []),
    # between the places at which the factor of y'' is 0
    (r"(1-x^2)y''=xy'", r"y = C_{1}\arcsin x + C_{2}", ["-1 < x < 1"]),
    # given values
    (r"y''-3y'+2y=0,\ y(0)=1,\ y'(0)=0", r"y = 2e^{x} - e^{2x}", []),
    (r"y''=6y^2,\ y(0)=1,\ y'(0)=2", r"y = \frac{1}{(x - 1)^{2}}", ["x < 1"]),
    (r"y''+y=0,\ y(0)=0,\ y(\pi)=0", r"y = C_{2}\sin x", []),
    # where the factor of y'' is 0 there can be many solutions, or none
    (r"x^2y''-2xy'+2y=0,\ y(0)=0,\ y'(0)=1", r"y = C_{2}x^{2} + x", []),
    (r"x^2y''-2xy'+2y=0,\ y(-1)=0,\ y(2)=4", r"y = \frac{2x^{2}}{3} + \frac{2x}{3}", []),
]


@pytest.mark.parametrize(("equation", "answer", "where"), FORMS, ids=[f[0] for f in FORMS])
def test_the_form_of_the_answer(equation: str, answer: str, where: list[str]) -> None:
    r"""The forms are decisions about the product (ADR-0020 §4). SymPy puts them into the
    equation and compares both sides, and the given values, at some places."""
    document = solve(equation)
    assert document["status"] == "full_steps"
    assert document["answer"] is not None
    assert document["answer"]["latex"] == answer
    assert [c["latex"] for c in document["conditions"]] == where
    ode = route(parse_latex(equation).expr, "auto").ode
    assert ode is not None
    x, f = to_sympy(ode.x), to_sympy(ode.function("y"))
    formula = to_sympy(parse_latex(answer.removeprefix("y = ")).expr)
    (eq,) = ode.equations
    gap = (to_sympy(eq.lhs) - to_sympy(eq.rhs)).subs(f, formula).doit()
    numbers = {"C_1": "7/5", "C_2": "-3/7", "k": "11/4", "m": "4/3", "a": "5/7"}
    numbers |= {"C_3": "5/3", "C_4": "-8/9", "n": "7/4"}
    numbers |= {"b": "3/4", "c": "9/5", "omega": "8/3", "gamma": "1/2", "omega_0": "5/2", "F": "3"}
    put = {s: sympy.Rational(numbers[s.name]) for s in gap.free_symbols - {x}}
    for k in range(-4, 5):
        place = {**put, x: sympy.Rational(2 * k + 1, 13)}
        assert abs(gap.subs(place).evalf(30)) < sympy.Float("1e-20"), place
    for g in ode.given:
        value = sympy.diff(formula, x, g.order).subs(x, to_sympy(g.at)) - to_sympy(g.value)
        assert value.equals(0)


def test_values_where_the_factor_of_the_highest_derivative_is_0() -> None:
    document = solve(r"x^2y''-2xy'+2y=0,\ y(0)=1,\ y'(0)=1")
    assert document["answer"] is not None
    assert document["answer"]["latex"] == r"y \in \varnothing"
    document = solve(r"y''+\frac{1}{x}y'=0,\ y(0)=1")
    assert document["status"] == "unsolved"
    assert document["error_key"] == "ode-start-singular"


def test_the_list_is_long_enough() -> None:
    assert len(ROWS) >= 150
    assert sum(r.get("solutions") == "none" for r in ROWS) >= 3
    assert NEAR < CLOSE
