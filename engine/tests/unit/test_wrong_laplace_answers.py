r"""Wrong solutions of differential and integral equations: the check that does not use
transforms must refuse every one (``incal.verify.ode_pieces``, ``incal.verify.ode_areas``)."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import pytest
from test_wrong_laplace_steps import GOOD, numbers_changed

from incal import pipeline_ode_laplace
from incal.core.steps import Verification
from incal.ir.build import add, mul, num
from incal.ir.nodes import Apply, Const, ConstKind, Expr, Int, Neg, Pow
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.text import to_text
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_areas import solves_with_areas
from incal.verify.ode_pieces import changes_of, solves_in_pieces
from incal.verify.odes import Ode

EQUATIONS = [
    "y''+4y=u(t-1)-u(t-3), y(0)=0, y'(0)=1",
    r"y''+2y'+5y=3\delta(t-\pi), y(0)=1, y'(0)=0",
    r"y''+y=\delta(t)+\delta(t-2), y(0)=0, y'(0)=0",
    r"y'+2y=\begin{cases}t&0\le t<1\\3&t\ge 1\end{cases}, y(0)=2",
    "y''-3y'+2y=u(t-2)",
    r"y''+\omega^2y=\delta(t-a), y(0)=0, y'(0)=0",
    r"x'=2x-y+u(t-1),\ y'=x+\delta(t-2),\ x(0)=1,\ y(0)=-1",
    "@y''-y=t, y(0)=1, y(1)=2",
    "@y'+y=|t-2|, y(0)=1",
    r"y(t)=t+3\int_0^t y(\tau)\sin(t-\tau)\,d\tau",
    r"y'(t)=1-\int_0^t y(\tau)e^{-2(t-\tau)}\,d\tau, y(0)=1",
    r"\int_0^t \frac{y(\tau)}{\sqrt{t-\tau}}\,d\tau=t",
    r"2i'+3i+\int_0^t i(\tau)\,d\tau=u(t-1),\ i(0)=0",
]
WAYS = ("solves_in_pieces", "solves_with_areas")

type Values = dict[str, tuple[Expr, ...]] | None
type Call = tuple[Callable[..., Verification], Ode, dict[str, Expr], Values, tuple[Expr, ...]]


@pytest.fixture
def calls(monkeypatch: pytest.MonkeyPatch) -> list[Call]:
    """The answers that the pipeline has checked and found right."""
    seen: list[Call] = []
    originals = {"solves_in_pieces": solves_in_pieces, "solves_with_areas": solves_with_areas}

    def watched(name: str) -> Callable[..., Verification]:
        def check(ode: Ode, f: Any, first: Any, conditions: Any = ()) -> Verification:
            found = originals[name](ode, f, first, conditions)
            if found.status in GOOD:
                seen.append((originals[name], ode, dict(f), first, conditions))
            return found

        return check

    for name in WAYS:
        monkeypatch.setattr(pipeline_ode_laplace, name, watched(name))
    return seen


def refused(call: Call, formulas: dict[str, Expr], first: Values) -> bool:
    check, ode, _, _, conditions = call
    try:
        return check(ode, formulas, first, conditions).status not in GOOD
    except UnsupportedError:
        return True


@pytest.mark.parametrize("problem", EQUATIONS)
def test_changed_answers_are_refused(problem: str, calls: list[Call]) -> None:
    doc = solve(problem.lstrip("@"), "laplace" if problem.startswith("@") else "auto")
    assert doc["status"] == "full_steps"
    assert calls
    accepted = []
    for call in calls:
        _, ode, formulas, first, _ = call
        wave = Pow(Const(ConstKind.E), Neg(ode.x))
        for name, f in formulas.items():
            wrong = [add(f, mul(num(3), wave)), *numbers_changed(f)]
            wrong.append(add(f, Apply("step", (add(ode.x, num(-5)),))))
            for g in wrong:
                if not refused(call, {**formulas, name: g}, first):
                    accepted.append(to_text(g))
        for name, values in (first or {}).items():
            for i, v in enumerate(values):
                other = (*values[:i], add(v, Int(1)), *values[i + 1 :])
                if not refused(call, formulas, {**(first or {}), name: other}):
                    accepted.append(f"{name}: value {i}")
    assert not accepted


@pytest.mark.parametrize("problem", ["y''+4y=u(t-1), y(0)=0, y'(0)=1", r"y'+y=\delta(t-2), y(0)=1"])
def test_another_equation_is_not_solved(problem: str, calls: list[Call]) -> None:
    solve(problem)
    for call in calls:
        _, ode, formulas, first, _ = call
        for old, new in ((Int(1), Int(3)), (Int(2), Int(5))):
            eqs = tuple(substitute(eq, {old: new}) for eq in ode.equations)
            if eqs == ode.equations:
                continue
            other = Ode(**{**vars(ode), "equations": eqs})
            assert call[0](other, formulas, first).status not in GOOD


@pytest.mark.parametrize(
    ("right", "some", "early", "impulse"),
    [
        (r"\sin t", False, False, False),
        ("u(t-1)", True, False, False),
        ("u(t)", True, True, False),
        ("u(t+1)", True, True, False),
        (r"\delta(t)", True, True, True),
        (r"\delta(t-2)", True, False, False),
        (r"\delta(t+2)", True, True, False),
        ("|t-1|", True, False, False),
        ("|t|", True, True, False),
        ("u(t-a)", True, False, False),
        (r"\begin{cases}1&0\le t<2\\0&t\ge 2\end{cases}", True, True, False),
    ],
)
def test_where_the_right_side_changes(right: str, some: bool, early: bool, impulse: bool) -> None:
    e = parse_latex(rf"\mathcal{{L}}\{{{right}\}}").expr.children()[0]
    t = next(iter(parse_latex(r"\mathcal{L}\{t\}").expr.children()))
    found = changes_of([e], t)  # type: ignore[arg-type]
    assert (found.some, found.early, found.impulse) == (some, early, impulse)
