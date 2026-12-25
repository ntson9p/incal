r"""A check at random places sees both signs of ``t``: ``|t| = t`` never passes, whatever the
random places are."""

from __future__ import annotations

import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import And, Eq, Expr, Sym
from incal.parse import parse_latex
from incal.router.odes import ode_problem
from incal.verify.both_sides import BothSides, insides
from incal.verify.check import antiderivative, equivalent
from incal.verify.ode_solutions import complete
from incal.verify.ode_systems import family_of, solves_all
from incal.verify.odes import Ode, branches, solves

NUMBERS = range(2, 102)
"""Another number gives other random places."""


def read(latex: str) -> Expr:
    return parse_latex(latex).expr


@pytest.mark.parametrize(
    ("claim", "said"),
    [
        (r"%d|t|", r"%dt"),
        (r"\frac{%d|t|}{t}", r"%d"),
        (r"\sqrt{%dt^2}", r"\sqrt{%d}t"),
        (r"%d\ln(t^2)", r"2\cdot%d\ln t"),
        (r"\arctan\frac{1}{%dt}", r"\frac{\pi}{2}-\arctan(%dt)"),
        (r"\frac{%d\cos(\ln|t|)}{\sqrt{|t|}}", r"\frac{%d\sqrt{|t|}\cos(\ln|t|)}{t}"),
    ],
)
def test_a_wrong_sign_on_one_side_is_always_found(claim: str, said: str) -> None:
    for n in NUMBERS:
        found = equivalent(read(claim % n), read(said % n))
        assert found.status is VStatus.FAILED, n


def test_a_right_equation_still_passes() -> None:
    for n in NUMBERS:
        a, b = read(rf"\frac{{{n}t}}{{\sqrt{{|t|}}}}"), read(rf"\frac{{{n}\sqrt{{|t|}}t}}{{|t|}}")
        assert equivalent(a, b).status in {VStatus.PASSED, VStatus.NUMERIC}, n


def test_an_antiderivative_without_bars_is_refused() -> None:
    t = Sym("t")
    for n in NUMBERS:
        f = read(rf"\frac{{{n}}}{{t}}")
        assert antiderivative(f, read(rf"{n}\ln t"), t).status is VStatus.FAILED, n
        assert antiderivative(f, read(rf"{n}\ln|t|"), t).status is VStatus.NUMERIC, n


def test_one_side_is_enough_where_the_conditions_say_so() -> None:
    where = (read("t>0"),)
    assert equivalent(read("|t|"), read("t"), None, where).status is VStatus.PASSED
    assert equivalent(read("|t|e^t"), read("te^t"), None, where).status is VStatus.NUMERIC


def test_what_can_have_two_signs() -> None:
    t, a = Sym("t"), Sym("a")
    e = read(r"|t-1|+\sqrt{(t+2)^2}+\sqrt{t}+a|a|+(t-5)^2")
    assert insides([e], [t, a]) == (read("t-1"), read("t+2"), a)
    assert insides([e], [a]) == (a,)


def test_the_search_ends() -> None:
    """``1 + t^2`` has one sign only."""
    t = Sym("t")
    both = BothSides([read("1+t^2")])
    looked = 0
    while not both.is_enough():
        looked += both.is_new({t: looked % 7 - 3})
        both.add({t: looked % 7 - 3})
    assert looked == 1


def problem(latex: str) -> Ode:
    found = ode_problem(read(latex), "solve").ode
    assert found is not None
    return found


def answer(ode: Ode, *formulas: str) -> tuple[Expr, ...]:
    return tuple(Eq(f, read(e)) for f, e in zip(ode.functions, formulas, strict=True))


def test_a_solution_for_one_side_only_is_refused() -> None:
    for n in NUMBERS:
        ode = problem(rf"{n}xy'={n}|x|")
        (wrong,), (right,) = (branches(ode, *answer(ode, e)) for e in ("x+C", "|x|+C"))
        assert solves(ode, wrong).status is VStatus.FAILED, n
        assert solves(ode, right).status is VStatus.NUMERIC, n


def test_solutions_that_are_missing_on_one_side_are_found() -> None:
    r"""``C\sqrt x`` has no values for ``x < 0``, where the equation has solutions."""
    for n in NUMBERS:
        ode = problem(rf"{2 * n}xy'={n}y")
        wrong, right = (
            complete(ode, branches(ode, *answer(ode, rf"C\sqrt{{{x}}}"))) for x in ("x", "|x|")
        )
        assert wrong.status is VStatus.FAILED, n
        assert right.status is VStatus.PASSED, n


def test_functions_for_one_side_only_are_refused() -> None:
    for n in NUMBERS:
        ode = problem(rf"{n}tx'={n}|t|,\ y'=x")
        wrong, right = (
            family_of(ode, And(answer(ode, f"{t}+C_1", rf"\frac{{t{t}}}{{2}}+C_1t+C_2")))
            for t in ("t", "|t|")
        )
        assert solves_all(wrong).status is VStatus.FAILED, n
        assert solves_all(right).status is not VStatus.FAILED, n
