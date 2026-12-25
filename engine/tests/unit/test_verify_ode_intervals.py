r"""Where the solution of a starting value problem holds (ADR-0020 §5).

The ends of the intervals were found by numbers without the engine: ``ends`` in
``tests/data/first_order_odes.toml``. The other intervals are wrong on purpose."""

from __future__ import annotations

from collections.abc import Callable

import pytest

from incal.core.steps import Verification, VStatus
from incal.ir.nodes import Expr, Int, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.router.odes import ode_problem
from incal.verify import ode_intervals
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_intervals import (
    from_edge,
    largest_interval,
    needed,
    on_one_interval,
    one_side,
    only_one,
    slope_from,
)
from incal.verify.odes import Branch, Ode, branches, jet, sides, solves

GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def read(equation: str, formula: str) -> tuple[Ode, Branch]:
    ode = ode_problem(expr(equation), "solve").ode
    assert ode is not None
    said = substitute(expr(formula), {Sym(ode.names[0]): ode.function(ode.names[0])})
    (branch,) = branches(ode, said)
    return ode, branch


def largest(equation: str, formula: str, where: str) -> VStatus:
    ode, branch = read(equation, formula)
    at = ode.given[0].at
    return largest_interval(needed(ode, branch), ode.x, at, expr(where)).status


# -- the largest interval --------------------------------------------------------------------------
LARGEST = [
    (r"y'=y^2,\ y(0)=1", r"y=\frac{1}{1-x}", "x<1", ["x<2", "x>1", "x<0.9", "0<x<1", "x<1.0001"]),
    (r"y'=\frac{y}{x},\ y(-1)=2", "y=-2x", "x<0", ["x>0", "x<-0.1", "x<0.1", "x<1", "-9<x<0"]),
    (
        r"y'=1+y^2,\ y(0)=0",
        r"y=\tan x",
        r"-\frac{\pi}{2}<x<\frac{\pi}{2}",
        [r"0<x<\frac{\pi}{2}", r"-\pi<x<\pi", r"x<\frac{\pi}{2}", r"-1.57<x<1.57"],
    ),
    (
        r"y'=\frac{1}{\sqrt{x^2-1}},\ y(2)=0",
        r"y=\ln(x+\sqrt{x^2-1})-\ln(2+\sqrt{3})",
        "x>1",
        ["x>0", "x>1.1", "x>0.99", "1<x<9"],
    ),
    (
        r"y'=\frac{y^2}{x},\ y(1)=1",
        r"y=\frac{1}{1-\ln x}",
        "0<x<e",
        ["x>0", "0<x<3", "0<x<2.7", "-1<x<e", "x<e"],
    ),
    # the slope of the formula has no value at 0, but the one of the equation has
    (r"y'=x\sqrt[3]{x},\ y(1)=\frac{3}{7}", r"y=\frac{3}{7}x^2\sqrt[3]{x}", "x>-9", []),
]


@pytest.mark.parametrize(("equation", "formula", "where", "wrong"), LARGEST[:-1])
def test_only_the_largest_interval_is_accepted(
    equation: str, formula: str, where: str, wrong: list[str]
) -> None:
    assert largest(equation, formula, where) in GOOD
    for other in wrong:
        assert largest(equation, formula, other) is VStatus.FAILED, other


def test_an_end_at_which_nothing_ends_is_refused() -> None:
    equation, formula, where, _ = LARGEST[-1]
    assert largest(equation, formula, where) is VStatus.FAILED


# -- given places ----------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("equation", "formula", "where", "right"),
    [
        (r"y'=y^2,\ y(0)=1", r"y=\frac{1}{1-x}", ["x<1"], True),
        (r"y'=y^2,\ y(0)=1", r"y=\frac{1}{1-x}", [], False),
        (r"y'=y^2,\ y(0)=1", r"y=\frac{1}{1-x}", ["x>1"], False),
        (r"y'=y^2,\ y(0)=1", r"y=\frac{1}{1-x}", ["x<1.001"], False),
        (r"y'=2x,\ y(0)=1", "y=x^2+1", [], True),
        # two places with an end between them
        (r"y'=\frac{1}{x},\ y(-1)=0,\ y(1)=0", r"y=\ln|x|", [], False),
        # a condition that is no interval
        (
            r"y'=\frac{2x+1}{2y},\ y(0)=1",
            r"y=\sqrt{x^2+x+1}",
            ["x^2+x+1>0"],
            True,
        ),
        (r"y'=\frac{2x+3}{2y},\ y(0)=1", r"y=\sqrt{x^2+3x+1}", ["x^2+3x+1>0", "x>-1"], True),
        (r"y'=\frac{2x+3}{2y},\ y(0)=1", r"y=\sqrt{x^2+3x+1}", ["x^2+3x+1.1>0", "x>-1"], False),
        (r"y'=\frac{2x+3}{2y},\ y(0)=1", r"y=\sqrt{x^2+3x+1}", ["x^2+3x+2>0"], False),
    ],
)
def test_the_formula_has_values_on_the_whole_interval(
    equation: str, formula: str, where: list[str], right: bool
) -> None:
    ode, branch = read(equation, formula)
    found = on_one_interval(ode, branch, [expr(c) for c in where])
    assert (found.status in GOOD) is right, found


def test_letters_are_not_claimed_to_be_on_an_interval() -> None:
    ode, branch = read(r"y'=\frac{y}{x-a},\ y(0)=1,\ y(1)=2", r"y=\frac{a-x}{a}")
    # for a = 1/2 the place 0 is on one side of a and 1 on the other
    assert on_one_interval(ode, branch, []).status not in GOOD


# -- one side, and an equation without a value -----------------------------------------------------
def _is_right(
    check: Callable[[Ode, Branch, Expr, Expr], Verification],
    equation: str,
    formula: str,
    where: str,
) -> bool:
    ode, branch = read(equation, formula)
    try:
        return check(ode, branch, ode.given[0].at, expr(where)).status in GOOD
    except UnsupportedError:
        return False


def test_a_solution_that_holds_on_one_side() -> None:
    r"""``y = \frac{x^2}{4}`` solves ``y' = \sqrt y`` for ``x \ge 0`` only."""
    case = (r"y'=\sqrt{y},\ y(0)=0", r"y=\frac{x^2}{4}")
    assert _is_right(one_side, *case, r"x \ge 0")
    for wrong in (r"x \le 0", "x>0", r"x \ge 1", r"x \ge -1"):
        assert not _is_right(one_side, *case, wrong), wrong


def test_both_sides_when_the_formula_holds_there() -> None:
    assert not _is_right(one_side, r"y'=2x,\ y(0)=0", "y=x^2", r"x \ge 0")


def test_an_equation_without_a_value_at_the_start() -> None:
    case = (r"y'=\frac{1}{2\sqrt{x}},\ y(0)=1", r"y=\sqrt{x}+1")
    assert _is_right(from_edge, *case, "x>0")
    for wrong in ("x<0", "x>1", "0<x<1", "x>-1"):
        assert not _is_right(from_edge, *case, wrong), wrong
    # the equation has a value there
    assert not _is_right(from_edge, r"y'=2x,\ y(0)=1", "y=x^2+1", "x>0")


# -- the only solution -----------------------------------------------------------------------------
def test_one_solution_between_two_places() -> None:
    ode, branch = read(r"y'=y^2,\ y(0)=1,\ y(\frac{1}{2})=2", r"y=\frac{1}{1-x}")
    assert only_one(ode, branch).status in GOOD
    ode, branch = read(r"y'=2x,\ y(0)=1,\ y(1)=2", "y=x^2+1")
    assert only_one(ode, branch).status is VStatus.PASSED


def test_a_place_where_solutions_can_meet() -> None:
    r"""The slope ``3y^{2/3}`` does not change smoothly at ``y = 0``."""
    ode, branch = read(r"y'=3\sqrt[3]{y^2},\ y(-1)=-1,\ y(1)=1", "y=x^3")
    assert only_one(ode, branch).status not in GOOD


def test_the_slope_of_an_equation() -> None:
    ode, _ = read("xy'+2y=x", "y=x")
    ((lhs, rhs),) = sides(ode)
    p = jet("y", 1)
    slope = slope_from(lhs, rhs, p)
    assert slope is not None
    assert slope.free_of(p)
    ode, _ = read("(y')^2=y", "y=x")
    ((lhs, rhs),) = sides(ode)
    assert slope_from(lhs, rhs, p) is None


# -- conditions with a constant --------------------------------------------------------------------
def test_places_next_to_the_end_of_a_condition_are_tried() -> None:
    r"""``y = \frac{(x + C)^2}{4}`` solves ``y' = \sqrt y`` for ``x > -C``, not a little below."""
    ode, branch = read(r"y'=\sqrt{y}", r"y=\frac{(x+C)^2}{4}")
    assert solves(ode, branch, (expr("x>-C"),)).status in GOOD
    for wrong in ("x>-C-1", r"x>-C-\frac{1}{10}", r"x>-C-\frac{1}{1000}"):
        assert solves(ode, branch, (expr(wrong),)).status is VStatus.FAILED, wrong


def test_a_number_that_is_written_with_x_is_not_searched_for_zeros(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    r"""The slope of ``y'' + y = x`` is found as a quotient of differences, whose denominator
    is ``1 + 0 - x - (0 - x) = 1``. Each place looked like the lowest one of a dip, and the
    check of ``y(0) = 0,\ y(\frac{\pi}{2}) = 1`` took 20 seconds."""
    dips = []
    least = ode_intervals._least
    monkeypatch.setattr(ode_intervals, "_least", lambda *a: dips.append(a) or least(*a))
    x = Sym("x")
    places = (Int(0), parse_latex(r"\frac{\pi}{2}").expr)
    one = expr(r"\frac{x}{1+0-x-(0-x)}")
    assert ode_intervals.has_values_between([one], x, places)
    assert not dips
    dip = expr(r"\frac{x}{(x-1)^2}")
    assert not ode_intervals.has_values_between([dip], x, places)
    assert dips
