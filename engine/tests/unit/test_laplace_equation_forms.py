r"""How equations for the Laplace transform are read (ADR-0021 §3, §6 and §7): unknown functions
under an integral, right sides that are defined after the equation, and when the Laplace
transform is the method."""

from __future__ import annotations

import pytest

from incal.ir.nodes import Apply, Int, Integral, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import RouteError, route
from incal.verify.odes import Ode


def ode(latex: str, task: str = "auto") -> Ode:
    problem = route(parse_latex(latex, task=task).expr, task)
    assert problem.ode is not None
    return problem.ode


# -- integral equations -----------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "names", "x", "orders"),
    [
        (r"y(t)=t+\int_0^t y(\tau)\sin(t-\tau)\,d\tau", ("y",), "t", (0,)),
        (r"y=t+\int_0^t y(t-\tau)e^{\tau}\,d\tau", ("y",), "t", (0,)),
        (r"f(t)=\cos t+\int_0^t e^{-\tau}f(t-\tau)\,d\tau", ("f",), "t", (0,)),
        (r"y(x)=1+\int_0^x y(t)\,dt", ("y",), "x", (0,)),
        (r"y'(t)+\int_0^t y(v)\,dv=1,\ y(0)=0", ("y",), "t", (1,)),
        (r"\int_0^t \frac{y(\tau)}{\sqrt{t-\tau}}\,d\tau=t", ("y",), "t", (0,)),
        (r"\phi(t)=1+\int_0^t (t-\tau)\phi(\tau)\,d\tau", ("phi",), "t", (0,)),
        (r"L\frac{di}{dt}+Ri+\frac{1}{C}\int_0^t i(\tau)\,d\tau=E", ("i",), "t", (1,)),
    ],
)
def test_an_unknown_function_under_an_integral(
    latex: str, names: tuple[str, ...], x: str, orders: tuple[int, ...]
) -> None:
    found = ode(latex)
    assert (found.names, found.x, found.orders) == (names, Sym(x), orders)
    inside = [n for eq in found.equations for _, n in eq.walk() if isinstance(n, Integral)]
    assert len(inside) == 1
    assert any(isinstance(n, Apply) and n.fn == names[0] for _, n in inside[0].walk())


@pytest.mark.parametrize(
    "latex",
    [
        r"\int_0^t y(\tau)\,d\tau",  # no equation
        r"\int_0^1 y(x+1)\,dx=3",  # a number at the end: y is a letter
        r"y=\int_0^t k(t-1)\,d\tau",
        r"\int y(x)\,dx=1",
    ],
)
def test_where_a_letter_is_no_function(latex: str) -> None:
    e = parse_latex(latex).expr
    assert not any(isinstance(n, Apply) and not n.is_known for _, n in e.walk())


# -- definitions and the unit step function -------------------------------------------------
def test_a_right_side_that_is_defined_later() -> None:
    later = ode(r"y'+y=f(t),\ y(0)=5,\ f(t)=\begin{cases}0&0\le t<\pi\\3\cos t&t\ge\pi\end{cases}")
    at_once = ode(r"y'+y=\begin{cases}0&0\le t<\pi\\3\cos t&t\ge\pi\end{cases},\ y(0)=5")
    assert later.equations == at_once.equations
    assert [(g.order, g.at, g.value) for g in later.given] == [(0, Int(0), Int(5))]


def test_a_right_side_without_a_definition_is_an_input() -> None:
    found = ode(r"y''+y=f(t),\ y(0)=0,\ y'(0)=0", "laplace")
    assert any(isinstance(n, Apply) and n.fn == "f" for _, n in found.equations[0].walk())
    doc = solve(r"y''+y=f(t),\ y(0)=0,\ y'(0)=0", "laplace")
    assert doc["status"] == "full_steps"
    assert r"\int_{0}^{t}" in doc["answer"]["latex"]


@pytest.mark.parametrize(
    ("latex", "shown"),
    [
        ("y'+y=u(t-1),\\ y(0)=0", "u(t - 1)"),
        ("y'+y=H(t-1),\\ y(0)=0", "H(t - 1)"),
        (r"y'+y=\theta(t-1),\ y(0)=0", r"\theta(t - 1)"),
        (r"y'+y=\mathcal{U}(t-1),\ y(0)=0", r"\mathcal{U}(t - 1)"),
        ("y'+y=u_1(t),\\ y(0)=0", "u_{1}(t)"),
    ],
)
def test_the_answer_uses_the_name_in_the_question(latex: str, shown: str) -> None:
    doc = solve(latex)
    assert doc["status"] == "full_steps"
    assert shown in doc["answer"]["latex"]


# -- when the Laplace transform is the method ---------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "task", "by_laplace"),
    [
        ("y''+y=u(t-1),\\ y(0)=0,\\ y'(0)=0", "auto", True),
        (r"y''+y=\delta(t-1),\ y(0)=0,\ y'(0)=0", "auto", True),
        (r"y'+y=\begin{cases}1&0\le t<1\\0&t\ge 1\end{cases},\ y(0)=0", "auto", True),
        (r"y(t)=1+\int_0^t y(\tau)\,d\tau", "auto", True),
        ("y''+y=1,\\ y(0)=0,\\ y'(0)=0", "auto", False),
        ("y''+y=1,\\ y(0)=0,\\ y'(0)=0", "laplace", True),
        (r"x'=y,\ y'=-x+1,\ x(0)=0,\ y(0)=0", "auto", False),
        (r"x'=y,\ y'=-x+1,\ x(0)=0,\ y(0)=0", "laplace", True),
    ],
)
def test_when_the_laplace_transform_is_used(latex: str, task: str, *, by_laplace: bool) -> None:
    doc = solve(latex, task)
    assert doc["status"] == "full_steps"
    rules = {s["rule_id"] for s in doc["steps"]}
    assert any(r.startswith("laplace.") for r in rules) is by_laplace


def test_values_at_another_place_move_the_start() -> None:
    doc = solve("y''+y=t,\\ y(2)=1,\\ y'(2)=0", "laplace")
    assert doc["status"] == "full_steps"
    assert r"\tau" in doc["steps"][0]["explanation"]


# -- where the answer holds ------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "after_zero", "impulse"),
    [
        ("y'+y=u(t-1),\\ y(0)=0", False, False),
        ("y'+y=u(t),\\ y(0)=0", True, False),
        ("y'+y=u(t+1),\\ y(0)=0", True, False),
        (r"y'+y=\delta(t),\ y(0)=0", True, True),
        (r"y'+y=\begin{cases}1&0\le t<1\\0&t\ge 1\end{cases},\ y(0)=0", True, False),
    ],
)
def test_an_answer_for_later_times_only_says_so(
    latex: str, *, after_zero: bool, impulse: bool
) -> None:
    note = solve(latex)["answer"]["note"] or ""
    assert (r"\(t \ge 0\)" in note) is after_zero
    assert ("just before" in note) is impulse


def test_a_product_of_two_unknown_functions_is_no_linear_equation() -> None:
    with pytest.raises(RouteError):
        route(parse_latex(r"y(t)z(t)=1+\int_0^t y(\tau)\,d\tau,\ q").expr)
    assert to_latex(ode(r"y(t)=1+\int_0^t y(\tau)\,d\tau").equations[0].lhs) == "y"
