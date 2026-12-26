r"""Wrong steps and wrong answers of Laplace transforms: the verifier must refuse every one.

The solutions of these problems are found, and every step in them is changed on purpose: a
factor or a term more, and each number in it by one. The problems are chosen so that every
rule of ``incal.solvers.laplace`` occurs."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from fractions import Fraction

import pytest

from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, num, power
from incal.ir.nodes import And, Const, ConstKind, Eq, Expr, Int, Neg, Pow
from incal.ir.subst import free_letters
from incal.pipeline import solve
from incal.present.text import to_text
from incal.verify.transforms import Checker

HOLDS = Checker.holds
GOOD = (VStatus.PASSED, VStatus.NUMERIC)

PROBLEMS = [
    (r"\mathcal{L}\{3t^2-5\sin 2t+4e^{-t}\}", ""),
    (r"\mathcal{L}\{e^{2t}(\cos 3t+t)\}", ""),
    (r"\mathcal{L}\{t^2\sin 3t\}", ""),
    (r"\mathcal{L}\{\sin^2 t+\sqrt{t}\}", ""),
    (r"\mathcal{L}\{\frac{1-\cos t}{t}\}", ""),
    (r"\mathcal{L}\{e^{-t}J_1(2t)\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{1}{\sqrt{s^2+2s+5}}\}", ""),
    (r"\mathcal{L}\{t^2u(t-1)+\delta(t-2)\}", ""),
    (r"\mathcal{L}\{\begin{cases}t&0\le t<2\\3&t\ge 2\end{cases}\}", ""),
    (r"\mathcal{L}\{\int_0^t \tau e^{-(t-\tau)}\,d\tau\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{3}{s^4}-\frac{2s+1}{s^2+9}\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{s+3}{s^2+2s+5}\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{5s^2-1}{(s-1)^2(s^2+4)}\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{e^{-2s}}{s(s+1)}+\frac{s}{s+1}\}", ""),
    (r"\mathcal{L}^{-1}\{\ln\frac{s+1}{s+2}+\frac{1}{\sqrt{s}}+2\}", ""),
    (r"\mathcal{L}^{-1}\{\arctan\frac{1}{s}\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{1}{(s^2+1)^2}\}", ""),  # a row of the table, one step
    (r"\mathcal{L}^{-1}\{\frac{s+2}{(s^2+2s+5)^2}\}", ""),
    (r"\mathcal{L}^{-1}\{\frac{1}{(s^2+4)(s^2+\pi^2)}\}", ""),
    ("y''+3y'+2y=e^{-3t}, y(0)=1, y'(0)=-2", "laplace"),
    ("y''+4y=u(t-1)-u(t-3), y(0)=0, y'(0)=1", "auto"),
    (r"y''+2y'+5y=3\delta(t-\pi)", "auto"),
    ("y'+2y=3, y(1)=4", "laplace"),
    ("y''-y=t, y(0)=1, y(1)=2", "laplace"),
    (r"x'=2x-y+u(t-1),\ y'=x+4,\ x(0)=1,\ y(0)=-1", "auto"),
    (r"y(t)=t+3\int_0^t y(\tau)\sin(t-\tau)\,d\tau", "auto"),
    (r"y'(t)=1-\int_0^t y(\tau)e^{-2(t-\tau)}\,d\tau, y(0)=1", "auto"),
]

type Checked = list[tuple[Checker, Expr, Expr]]


@pytest.fixture
def checked(monkeypatch: pytest.MonkeyPatch) -> Checked:
    """What the pipeline has checked and found correct."""
    seen: Checked = []

    def holds(self: Checker, a: Expr, b: Expr) -> Verification:
        found = HOLDS(self, a, b)
        if found.status in GOOD and a != b:
            seen.append((self, a, b))
        return found

    monkeypatch.setattr(Checker, "holds", holds)
    return seen


def changed(c: Checker, e: Expr) -> Iterator[Expr]:
    """Other values, one after the other."""
    if isinstance(e, And):
        for i, x in enumerate(e.items):
            for y in changed(c, x):
                yield replace(e, items=(*e.items[:i], y, *e.items[i + 1 :]))
        return
    if isinstance(e, Eq):
        for y in changed(c, e.rhs):
            yield replace(e, rhs=y)
        return
    yield mul(num(Fraction(3, 2)), e)
    in_s = c.s in free_letters(e)
    term = power(add(c.s, Int(3)), Int(-1)) if in_s else Pow(Const(ConstKind.E), Neg(c.t))
    yield add(e, mul(num(Fraction(1, 4)), term))
    yield from numbers_changed(e)


def numbers_changed(e: Expr) -> Iterator[Expr]:
    """``3t^2`` and ``2t^3`` for ``2t^2``"""
    if isinstance(e, Int):
        yield Int(e.value + 1)
        return
    children = e.children()
    for i, x in enumerate(children):
        for y in numbers_changed(x):
            yield e.rebuild((*children[:i], y, *children[i + 1 :]))


@pytest.mark.parametrize(("problem", "task"), PROBLEMS)
def test_changed_steps_are_refused(problem: str, task: str, checked: Checked) -> None:
    doc = solve(problem, task or "auto")
    assert doc["status"] == "full_steps"
    assert checked
    accepted = []
    for checker, a, b in checked:
        for wrong in changed(checker, b):
            if HOLDS(replace(checker, _values={}), a, wrong).status in GOOD:
                accepted.append(f"{to_text(a)}  ->  {to_text(wrong)}")
    assert not accepted
