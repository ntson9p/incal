r"""Wrong steps and wrong answers of Z transforms: the verifier must refuse every one.

The solutions of these problems are found, and every step in them is changed on purpose: a
factor or a term more, and each number in it by one. The problems are chosen so that every
rule of ``incal.solvers.z`` occurs."""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from typing import Any

import pytest
from test_wrong_laplace_steps import GOOD, numbers_changed

from incal.core.steps import Verification
from incal.ir.build import add, mul, num, power
from incal.ir.nodes import Eq, Expr, Int
from incal.ir.subst import free_letters
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.verify.z_recurrences import RecurrenceChecker
from incal.verify.z_transforms import Checker

HOLDS = Checker.holds
OF_RECURRENCES = RecurrenceChecker.holds

PROBLEMS = [
    # the table and the rules
    r"@z_transform:3\cdot2^n-n",
    r"@z_transform:n^2\cdot3^n",
    r"@z_transform:2^{n+1}\cos\frac{n\pi}{3}",
    r"@z_transform:\sin(2n+1)",
    r"@z_transform:n\cos\frac{n\pi}{2}",
    r"@z_transform:\frac{2^n}{n!}",
    r"@z_transform:\frac{1}{n+1}",
    r"@z_transform:\binom{n}{2}2^n",
    r"@z_transform:e^{-anT}\sin(bnT)",
    r"@z_transform:\sum_{k=0}^{n}2^k",
    # steps, impulses and pieces
    r"@z_transform:3\delta[n]+2\delta[n-1]",
    r"@z_transform:2^nu[n-3]",
    r"@z_transform:a^n(u[n]-u[n-5])",
    r"@z_transform:\begin{cases}n&n<3\\2^n&n\ge3\end{cases}",
    # two sides
    r"@z_transform:\left(\frac12\right)^{|n|}",
    r"@z_transform:-3^nu[-n-1]",
    r"@z_transform:u[n+2]-u[n-3]",
    # sequences without a formula
    r"@z_transform:x[n+2]-3x[n+1]",
    r"@z_transform:2^nx[n]",
    r"@z_transform:n^2x[n]",
    r"@z_transform:x[n-3]",
    r"@z_transform:\sum_{k=0}^{n}x[k]",
    # the inverse
    r"@inverse_z_transform:\frac{z}{(z-1)(z-2)}",
    r"@inverse_z_transform:\frac{z^2}{(z-3)^2}",
    r"@inverse_z_transform:\frac{z}{z^2-2z+2}",
    r"@inverse_z_transform:\frac{z+1}{z^2+4}",  # 1/(z^2+4) is 0 at n = 1: u[n-1] is right too
    r"@inverse_z_transform:\frac{z^2+3}{z^4}",
    r"@inverse_z_transform:e^{3/z}",
    r"@inverse_z_transform:\ln\frac{z}{z-2}",
    r"@inverse_z_transform:\frac{z}{(z-a)(z-b)}",
    r"@inverse_z_transform:\frac{zX(z)}{z-2}",
    r"@inverse_z_transform:-zX'(z)",
    r"@inverse_z_transform:\frac{z}{(z-1)(z-2)},1<|z|<2",
]

RECURRENCES = [
    r"y[n+2]-3y[n+1]+2y[n]=0, y[0]=1, y[1]=3",
    r"y[n]-\frac12y[n-1]=u[n], y[-1]=2",
    r"y[n]-\frac12y[n-1]=\delta[n-1]",
    r"y[n]-\frac12y[n-1]=x[n]",
    r"y[n+1]-3y[n]=n, y[0]=1",
    r"y[n]+y[n-2]=u[n]",
]

type Checked = list[tuple[Any, Checker, Expr, Expr]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> Checked:
    """What the pipeline has checked and found correct."""
    seen: Checked = []

    def noted(way: Any) -> Any:
        def holds(self: Checker, a: Expr, b: Expr) -> Verification:
            found: Verification = way(self, a, b)
            if found.status in GOOD and a != b:
                seen.append((way, self, a, b))
            return found

        return holds

    monkeypatch.setattr(Checker, "holds", noted(HOLDS))
    monkeypatch.setattr(RecurrenceChecker, "holds", noted(OF_RECURRENCES))
    return seen


def changed(c: Checker, e: Expr) -> Iterator[Expr]:
    """Other values, one after the other"""
    if isinstance(e, Eq):
        yield from (Eq(e.lhs, x) for x in changed(c, e.rhs))
        return
    if e != Int(0):
        yield mul(num(Fraction(3, 2)), e)
    letters = free_letters(e)
    if c.z in letters:
        yield add(e, power(c.z, Int(-4)))
    elif c.n in letters:
        yield add(e, mul(num(Fraction(1, 4)), power(num(Fraction(1, 3)), c.n)))
    yield from numbers_changed(e)


def wrong_ones(checked: Checked) -> list[str]:
    accepted = []
    for way, checker, a, b in checked:
        for wrong in changed(checker, b):
            if way(checker, a, wrong).status in GOOD:
                accepted.append(f"{to_text(a)}  ->  {to_text(wrong)}")
    return accepted


@pytest.mark.parametrize("problem", PROBLEMS)
def test_changed_steps_are_refused(problem: str, checked: Checked) -> None:
    task, _, latex = problem[1:].partition(":")
    doc = solve(latex, task)
    assert doc["status"] == "full_steps"
    assert checked
    assert not wrong_ones(checked)


@pytest.mark.parametrize("problem", RECURRENCES)
def test_changed_steps_of_recurrences_are_refused(problem: str, checked: Checked) -> None:
    doc = solve(problem, "z_transform")
    assert doc["status"] == "full_steps"
    assert checked
    assert not wrong_ones(checked)


ANSWERS = [
    ("2^n", r"\frac{z}{z-2}", True),
    ("2^n", r"\frac{1}{1-2z^{-1}}", True),
    ("2^n", r"\frac{1}{z-2}", False),  # the sum from n = 1 on, or another definition
    ("2^n", r"\frac{2z}{z-2}", False),
    ("n", r"\frac{z}{(z-1)^2}", True),
    ("n", r"\frac{z^{-1}}{(1-z^{-1})^2}", True),
    ("n", r"\frac{z}{(1-z)^2}", True),
    ("n", r"\frac{1}{(z-1)^2}", False),
    ("u[n-1]", r"\frac{1}{z-1}", True),
    ("u[n-1]", r"\frac{z}{z-1}", False),
    (r"\delta[n-2]", "z^{-2}", True),
    (r"\delta[n-2]", "z^2", False),
]


@pytest.mark.parametrize(("problem", "answer", "right"), ANSWERS)
def test_answers_in_another_form(problem: str, answer: str, *, right: bool) -> None:
    goal = parse_latex(rf"\mathcal{{Z}}\{{{problem}\}}").expr
    checker = Checker("z_transform", goal.var, goal.target, ())  # type: ignore[attr-defined]
    value = parse_latex(answer, task="inverse_z_transform").expr
    found = checker.holds(goal, value)
    assert (found.status in GOOD) == right, found


REGIONS = [
    ("2^n", "|z|>2", True),
    ("2^n", "|z|>3", False),  # too small
    ("2^n", "|z|>1", False),  # too large
    (r"\frac{1}{n!}", r"z\ne0", True),
    (r"\frac{1}{n!}", "|z|>1", False),
    ("a^n", "|z|>|a|", True),
    ("a^n", "|z|>a", False),
    ("u[n]-u[n-4]", r"z\ne0", True),
    ("u[n]-u[n-4]", "|z|>1", False),
]


@pytest.mark.parametrize(("problem", "region", "right"), REGIONS)
def test_the_region_is_the_largest_one(problem: str, region: str, *, right: bool) -> None:
    goal = parse_latex(rf"\mathcal{{Z}}\{{{problem}\}}").expr
    checker = Checker("z_transform", goal.var, goal.target, ())  # type: ignore[attr-defined]
    value = checked_value(problem)
    found = checker.answer(goal, value, (parse_latex(region).expr,))  # type: ignore[arg-type]
    assert (found.status in GOOD) == right, found


def checked_value(problem: str) -> Expr:
    document: Any = solve(problem, "z_transform")
    return parse_latex(document["answer"]["latex"], task="inverse_z_transform").expr
