r"""Wrong steps and wrong answers of Mellin transforms: the verifier must refuse every one.

The solutions of these problems are found, and every step in them is changed on purpose: a
factor or a term more, and each number in it by one. The problems are chosen so that every
rule of ``incal.solvers.mellin`` occurs."""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from typing import Any

import pytest
from test_wrong_laplace_steps import GOOD, numbers_changed

from incal.core.steps import Verification
from incal.ir.build import E, add, mul, num, power
from incal.ir.nodes import Eq, Expr, Int, Neg, Rat
from incal.ir.subst import free_letters
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.verify.mellin import Checker

HOLDS = Checker.holds

PROBLEMS = [
    # the table and the rules
    r"@mellin:x^3e^{-2x}",
    r"@mellin:e^{-x^2}",
    r"@mellin:e^{-1/x}",
    r"@mellin:e^{-x}-1",
    r"@mellin:e^{-x}\ln x",
    r"@mellin:\frac{1}{2x+3}",
    r"@mellin:\frac{1}{(1+x)^a}",
    r"@mellin:\frac{1}{(x+1)(x+2)}",
    r"@mellin:\frac{1}{x^2+2x+2}",
    r"@mellin:\frac{1}{1-x}",
    r"@mellin:\ln(1+x)",
    r"@mellin:\frac{\ln x}{1+x}",
    r"@mellin:\arctan(3x)",
    r"@mellin:\sin(ax)",
    r"@mellin:e^{-2x}\cos(3x)",
    r"@mellin:\frac{1}{e^{2x}-1}",
    r"@mellin:\tanh x",
    r"@mellin:xJ_0(2x)",
    # steps, impulses and pieces
    r"@mellin:u(x-1)-u(x-2)",
    r"@mellin:(1-x)^2u(1-x)",
    r"@mellin:\cos(\ln x)u(1-x)",
    r"@mellin:x^2\delta(x-2)",
    # functions without a formula
    r"@mellin:\frac{f(2x)}{x}",
    r"@mellin:x^2f''(x)",
    r"@mellin:\int_0^xf(t)\,dt",
    # the inverse
    r"@inverse_mellin:3^{-s}\Gamma(s)",
    r"@inverse_mellin:\Gamma(s), -1<s<0",
    r"@inverse_mellin:s\Gamma(s)",
    r"@inverse_mellin:\Gamma(s)\Gamma(3-s)",
    r"@inverse_mellin:\Gamma(s)\cos\frac{\pi s}{3}",
    r"@inverse_mellin:\frac{\pi}{\sin(\pi s)}, 1<s<2",
    r"@inverse_mellin:\Gamma(s)\zeta(s), 0<s<1",
    r"@inverse_mellin:\frac{1}{s(s+1)}",
    r"@inverse_mellin:\frac{1}{(s+1)^3}",
    r"@inverse_mellin:\frac{s}{s^2+4}",
    r"@inverse_mellin:\frac{2}{1-s^2}, -1<s<1",
    r"@inverse_mellin:\frac{s}{s+1}",
    r"@inverse_mellin:2^{-s}F(s+2)",
    r"@inverse_mellin:sF(s)",
]

type Checked = list[tuple[Checker, Expr, Expr]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> Checked:
    """What the pipeline has checked and found correct."""
    seen: Checked = []

    def noted(self: Checker, a: Expr, b: Expr) -> Verification:
        found: Verification = HOLDS(self, a, b)
        if found.status in GOOD and a != b:
            seen.append((self, a, b))
        return found

    monkeypatch.setattr(Checker, "holds", noted)
    return seen


def changed(c: Checker, e: Expr) -> Iterator[Expr]:
    """Other values, one after the other"""
    if isinstance(e, Eq):
        yield from (Eq(e.lhs, x) for x in changed(c, e.rhs))
        return
    if e != Int(0):
        yield mul(num(Fraction(3, 2)), e)
    letters = free_letters(e)
    if c.s in letters:
        yield add(e, power(add(c.s, Int(7)), Int(-1)))
    elif c.x in letters:
        yield add(e, mul(num(Fraction(1, 4)), power(E, Neg(c.x))))
    yield from numbers_changed(e)


def wrong_ones(checked: Checked) -> list[str]:
    accepted = []
    for checker, a, b in checked:
        for wrong in changed(checker, b):
            if HOLDS(checker, a, wrong).status in GOOD:
                accepted.append(f"{to_text(a)}  ->  {to_text(wrong)}")
    return accepted


@pytest.mark.parametrize("problem", PROBLEMS)
def test_changed_steps_are_refused(problem: str, checked: Checked) -> None:
    task, _, latex = problem[1:].partition(":")
    doc = solve(latex, task)
    assert doc["status"] == "full_steps"
    assert checked
    assert not wrong_ones(checked)


ANSWERS = [
    ("e^{-x}", r"\Gamma(s)", True),
    ("e^{-x}", r"\frac{\Gamma(s+1)}{s}", True),
    ("e^{-x}", r"\Gamma(s+1)", False),
    ("e^{-x}", r"\Gamma(1-s)", False),
    (r"\frac{1}{1+x}", r"\frac{\pi}{\sin(\pi s)}", True),
    (r"\frac{1}{1+x}", r"\Gamma(s)\Gamma(1-s)", True),
    (r"\frac{1}{1+x}", r"-\frac{\pi}{\sin(\pi s)}", False),
    (r"\frac{1}{1+x}", r"\frac{\pi}{\sin(2\pi s)}", False),
    ("u(1-x)", r"\frac1s", True),
    ("u(x-1)", r"-\frac1s", True),
    ("u(x-1)", r"\frac1s", False),
    (r"\delta(x-2)", "2^{s-1}", True),
    (r"\delta(x-2)", "2^s", False),
    ("J_0(x)", r"\frac{2^{s-1}\Gamma(s/2)}{\Gamma(1-s/2)}", True),
    ("J_0(x)", r"\frac{2^s\Gamma(s/2)}{\Gamma(1-s/2)}", False),
    ("J_1(x)", r"\frac{2^{s-1}\Gamma(s/2)}{\Gamma(1-s/2)}", False),
]


@pytest.mark.parametrize(("problem", "answer", "right"), ANSWERS)
def test_answers_in_another_form(problem: str, answer: str, *, right: bool) -> None:
    goal = parse_latex(rf"\mathcal{{M}}\{{{problem}\}}").expr
    checker = Checker("mellin", goal.var, goal.target, ())  # type: ignore[attr-defined]
    value = parse_latex(answer, task="inverse_mellin").expr
    found = checker.holds(goal, value)
    assert (found.status in GOOD) == right, found


STRIPS = [
    ("e^{-x}", ["s>0"], True),
    ("e^{-x}", ["s>1"], False),  # too small
    ("e^{-x}", ["s>-1"], False),  # too large
    ("e^{-x}-1", ["s>-1", "s<0"], True),
    ("e^{-x}-1", ["s>0"], False),
    (r"\frac{1}{1+x}", ["s>0", "s<1"], True),
    (r"\frac{1}{1+x}", ["s>0", "s<2"], False),
    (r"\frac{1}{1+x}", ["s>0"], False),
    ("u(2-x)-u(1-x)", [], True),
    ("u(2-x)-u(1-x)", ["s>0"], False),
    ("J_1(x)", ["s>-1", r"s<\frac32"], True),
    ("J_1(x)", ["s>-1", "s<1"], False),
    ("J_1(x)", ["s>0", r"s<\frac32"], False),
]


@pytest.mark.parametrize(("problem", "strip", "right"), STRIPS)
def test_the_strip_is_the_largest_one(problem: str, strip: list[str], *, right: bool) -> None:
    document: Any = solve(problem, "mellin")
    goal = parse_latex(rf"\mathcal{{M}}\{{{problem}\}}").expr
    checker = Checker("mellin", goal.var, goal.target, ())  # type: ignore[attr-defined]
    value = parse_latex(document["answer"]["latex"], task="inverse_mellin").expr
    found = checker.answer(goal, value, tuple(parse_latex(c).expr for c in strip))  # type: ignore[arg-type]
    assert (found.status in GOOD) == right, found


INVERSE = [
    (r"\Gamma(s)", "s>0", "e^{-x}", True),
    (r"\Gamma(s)", "-1<s<0", "e^{-x}", False),  # the function of another strip
    (r"\Gamma(s)", "-1<s<0", "e^{-x}-1", True),
    (r"\frac1s", "s>0", "u(1-x)", True),
    (r"\frac1s", "s<0", "u(1-x)", False),
    (r"\frac1s", "s<0", "-u(x-1)", True),
    (r"\frac{\pi}{\sin(\pi s)}", "0<s<1", r"\frac{1}{1+x}", True),
    (r"\frac{\pi}{\sin(\pi s)}", "1<s<2", r"\frac{1}{1+x}", False),
    (r"\frac{\Gamma(s)}{\Gamma(1-s)}", r"0<s<\frac34", r"J_0(2\sqrt x)", True),
    (r"\frac{\Gamma(s)}{\Gamma(1-s)}", r"0<s<\frac34", r"J_0(\sqrt x)", False),
]


@pytest.mark.parametrize(("problem", "strip", "answer", "right"), INVERSE)
def test_a_function_belongs_to_its_strip(
    problem: str, strip: str, answer: str, *, right: bool
) -> None:
    goal = parse_latex(rf"\mathcal{{M}}^{{-1}}\{{{problem}\}}").expr
    low, high = {
        "s>0": (Int(0), None),
        "s<0": (None, Int(0)),
        "-1<s<0": (Int(-1), Int(0)),
        "0<s<1": (Int(0), Int(1)),
        "1<s<2": (Int(1), Int(2)),
        r"0<s<\frac34": (Int(0), Rat(3, 4)),
    }[strip]
    checker = Checker("inverse_mellin", goal.target, goal.var, (), {}, (low, high))  # type: ignore[attr-defined]
    value = parse_latex(answer, task="mellin").expr
    found = checker.answer(goal, value, ())  # type: ignore[arg-type]
    assert (found.status in GOOD) == right, found
