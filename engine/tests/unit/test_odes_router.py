r"""What the router reads from differential equations (ADR-0020 §2, P5.9), and
the answers that name what is not supported."""

from __future__ import annotations

import pytest

from incal.ir.nodes import Int, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.router import RouteError, route
from incal.verify.odes import Ode


def ode(latex: str, task: str = "auto") -> Ode:
    problem = route(parse_latex(latex).expr, task)
    assert problem.kind == "ode"
    assert problem.ode is not None
    return problem.ode


def refused(latex: str, task: str = "auto") -> str:
    with pytest.raises(RouteError) as caught:
        route(parse_latex(latex).expr, task)
    return caught.value.key


# -- what is read ----------------------------------------------------------------------------------
@pytest.mark.parametrize("task", ["auto", "solve"])
def test_an_equation_with_its_values(task: str) -> None:
    found = ode(r"y''+4y=\sin x,\ y(0)=1,\ y'(0)=0,\ x>0,\ y", task)
    assert (found.names, found.x, found.orders) == (("y",), Sym("x"), (2,))
    assert [(g.name, g.order, g.at, g.value) for g in found.given] == [
        ("y", 0, Int(0), Int(1)),
        ("y", 1, Int(0), Int(0)),
    ]
    assert [to_latex(c) for c in found.conditions] == ["x > 0"]
    assert to_latex(found.derivative("y", 2)) == "y''"
    assert to_latex(found.derivative("y", 0)) == "y"


def test_one_condition_for_several_letters() -> None:
    """``k, M > 0`` says ``k > 0`` and ``M > 0``."""
    short, long = (
        route(parse_latex(rf"y'=ky(M-y),\ {c},\ y(0)=1").expr, "auto").ode
        for c in ("k, M>0", r"k>0,\ M>0")
    )
    assert short is not None
    assert long is not None
    assert short.conditions == long.conditions
    assert len(short.conditions) == 2
    with pytest.raises(RouteError) as error:
        route(parse_latex(r"y'=ky,\ k").expr, "auto")
    assert error.value.key == "route-ode-form"


def test_the_order_of_the_items_does_not_matter() -> None:
    first = ode("y'=ky,y(0)=y_0,k>0")
    assert ode("k>0,y_0=y(0),y'=ky") == first
    assert ode(r"\begin{cases}y'=ky\\y(0)=y_0\\k>0\end{cases}") == first
    assert ode(r"y'=ky,\left.y\right|_{x=0}=y_0,k>0") == first


@pytest.mark.parametrize(
    ("latex", "names", "variable", "orders"),
    [
        (r"\frac{dP}{dt}=kP(1-\frac{P}{M})", ("P",), "t", (1,)),
        (r"L\frac{dI}{dt}+RI=E", ("I",), "t", (1,)),
        (r"\ddot{\theta}+\frac{g}{L}\sin\theta=0", ("theta",), "t", (2,)),
        ("f''(x)=f(x)", ("f",), "x", (2,)),
        (r"\frac{d}{dx}(x\frac{dy}{dx})=0", ("y",), "x", (2,)),
        (r"\frac{d}{dx}(e^{2x}y)=e^x,y(0)=1", ("y",), "x", (1,)),
        ("x'=x+2y,y'=3x+2y", ("x", "y"), "t", (1, 1)),
        ("x''=y,y'=x", ("x", "y"), "t", (2, 1)),
        ("y=xy'+(y')^2", ("y",), "x", (1,)),
        (r"x\,dy=y\,dx", ("y",), "x", (1,)),
        ("y'=z", ("y",), "x", (1,)),  # z is a number
    ],
)
def test_functions_variable_and_orders(
    latex: str, names: tuple[str, ...], variable: str, orders: tuple[int, ...]
) -> None:
    found = ode(latex)
    assert (found.names, found.x.name, found.orders) == (names, variable, orders)


def test_derivatives_are_written_as_in_the_input() -> None:
    assert to_latex(ode(r"\frac{dy}{dx}=y").derivative("y")) == r"\frac{dy}{dx}"
    assert to_latex(ode(r"\dot{x}=x").derivative("x")) == r"\dot{x}"
    assert to_latex(ode("f'(x)=f(x)").derivative("f")) == "f'(x)"
    assert to_latex(ode("y'(t)=t").derivative("y")) == r"\frac{dy}{dt}"


def test_y_is_a_function_when_an_expression_with_it_is_differentiated() -> None:
    document = solve("(xy)'=x")
    assert [a["id"] for a in document["assumptions"]] == ["prime-variable", "assume-ode-function"]
    found = ode(r"\frac{d}{dx}(xy)=x,y(1)=2")
    assert to_latex(found.equations[0]) == r"\frac{d}{dx}(xy) = x"
    assert found.functions[0] in [n for _, n in found.equations[0].walk()]
    assert [(g.name, g.order, g.at, g.value) for g in found.given] == [("y", 0, Int(1), Int(2))]


# -- what is refused -------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "key"),
    [
        ("y'=y,y=x", "route-ode-form"),
        ("y'=y,k=2", "route-ode-form"),
        ("y'=y,y(0)=y(1)", "route-ode-form"),
        ("y'=y,y(x)=1", "route-ode-form"),
        ("y'=y,x", "route-ode-form"),
        (r"y'=\int_0^xt^2dt", "route-ode-calculus"),
        (r"y'=\sum_{n=0}^{\infty}x^n", "route-ode-calculus"),
        ("y'=iy", "route-ode-real"),
        ("y'+P(x)y=0", "route-ode-unknown"),
        ("y'(x)=y(x-1)", "route-ode-delay"),
        ("y'=y,y'=2y", "route-ode-count"),
        ("x'+y'=1", "route-ode-count"),
        ("x'=y,y'=z,z'=x", "route-ode-system"),
        ("y^{(11)}=y'", "route-ode-order"),
        (r"y'=y,y(\infty)=0", "route-ode-place"),
        ("y'=y,y''(0)=1", "route-ode-value-order"),
        ("y'=y,y(0)=1,y(0)=2", "route-ode-twice"),
    ],
)
def test_refusals_name_the_reason(latex: str, key: str) -> None:
    assert refused(latex) == key == refused(latex, "solve")
    document = solve(latex)
    assert document["status"] == "unsolved"
    assert document["error_key"] == key
    assert document["error"] == load_bundle("en").format(key, {})


@pytest.mark.parametrize(
    "latex", [r"\frac{dy}{dx},x^2+y^2=1", r"\frac{d}{dx}x^2=2x", "y'>y", "x^2+y^2=1,y'"]
)
def test_other_inputs_with_derivatives_are_no_differential_equations(latex: str) -> None:
    assert not refused(latex).startswith("route-ode")


def test_other_tasks_do_not_take_differential_equations() -> None:
    assert route(parse_latex("x^2+y^2=1").expr, "implicit_differentiate").kind == "implicit"
    with pytest.raises(RouteError):
        route(parse_latex("y'=y").expr, "integrate")


# -- without an answer -----------------------------------------------------------------------------
def test_the_answer_says_why_there_is_none() -> None:
    document = solve(r"y'=\sqrt{y}+x,y(0)=0")
    assert (document["status"], document["error_key"]) == ("unsolved", "ode-no-formula")
    assert document["problem"]["latex"] == r"y' = \sqrt{y} + x,\ y(0) = 0"
    assert solve("x'=xy,y'=-x")["error_key"] == "ode-system-nonlinear"
    assert solve(r"y'=y,y(0)=\frac{1}{0}")["error_key"] == "undefined-division"
