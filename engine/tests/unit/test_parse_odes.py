r"""Differential equations in the input (ADR-0020 §3, P5.9): derivatives with
dots and slashes, differentials, values such as ``y(0) = 1``, and the readings that
are stated as assumptions."""

from __future__ import annotations

import pytest

from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Derivative,
    Eq,
    Expr,
    Int,
    Mul,
    Neg,
    Pow,
    Sym,
    Tuple,
)
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.present.text import to_text

X, T = Sym("x"), Sym("t")
Y = Apply("y", (X,))


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def readings(latex: str) -> list[tuple[str, str]]:
    return [(a.id, a.chosen) for a in parse_latex(latex).assumptions]


# -- derivatives -----------------------------------------------------------------------------------
def test_the_same_derivative_in_many_notations() -> None:
    first = Eq(Derivative(Y, X), X)
    for latex in ("y'=x", r"\frac{dy}{dx}=x", "dy/dx=x", "y'(x)=x", r"dy=x\,dx"):
        assert expr(latex) == first, latex
    second = Eq(Derivative(Y, X, 2), X)
    for latex in ("y''=x", r"\frac{d^2y}{dx^2}=x", "d^2y/dx^2=x", "d^{2}y/dx^{2}=x", "y''(x)=x"):
        assert expr(latex) == second, latex
    assert expr("y^{(4)}+y''=x") == expr("y^{(4)}(x)+y''(x)=x")


def test_dots_are_derivatives_in_time() -> None:
    f = Apply("x", (T,))
    assert expr(r"\dot{x}=1") == Eq(Derivative(f, T), Int(1))
    assert expr(r"\ddot x=1") == Eq(Derivative(f, T, 2), Int(1))
    assert expr(r"\dddot{x}=1") == Eq(Derivative(f, T, 3), Int(1))
    assert expr(r"\dot{y}=1") == Eq(Derivative(Apply("y", (T,)), T), Int(1))
    with pytest.raises(ParseError) as caught:
        parse_latex(r"\dot{x+1}=0")
    assert caught.value.key == "parse-derivative-form"


@pytest.mark.parametrize(
    ("latex", "printed", "text"),
    [
        ("y'=2xy", "y' = 2xy", "y' = 2*x*y"),
        (r"\frac{dy}{dx}=2xy", r"\frac{dy}{dx} = 2xy", "dy/dx = 2*x*y"),
        (r"\ddot{x}+\omega^2x=0", r"\ddot{x} + \omega^{2}x = 0", "x'' + omega^2*x = 0"),
        ("y^{(4)}-y''=0", "y^{(4)} - y'' = 0", "y^(4) - y'' = 0"),
        ("(y')^2=y", "(y')^{2} = y", "y'^2 = y"),
        ("y'(1+y)=x", r"y' \cdot (1 + y) = x", "y'*(1 + y) = x"),
        ("yy'=x", "yy' = x", "y*y' = x"),
        ("y'(t)=t", r"\frac{dy}{dt} = t", "dy/dt = t"),
        ("y''=-y,y'(0)=1", r"y'' = -y,\ y'(0) = 1", "y'' = -y, y'(0) = 1"),
        (r"\dot{x}=x,\dot{x}(0)=1", r"\dot{x} = x,\ \dot{x}(0) = 1", "x' = x, x'(0) = 1"),
        (r"\frac{dy}{y}=x\,dx", r"\frac{1}{y}\frac{dy}{dx} = x", "1/y*dy/dx = x"),
        ("dx/x=x dy/y", r"\frac{1}{x} = \frac{x}{y}\frac{dy}{dx}", "1/x = x/y*dy/dx"),
        ("f'(x)=2f(x),f(0)=3", r"f'(x) = 2f(x),\ f(0) = 3", None),
    ],
)
def test_equations_are_printed_as_they_were_written(
    latex: str, printed: str, text: str | None
) -> None:
    e = expr(latex)
    assert to_latex(e) == printed
    assert expr(printed) == e
    if text is not None:
        assert to_text(e) == text


# -- M dx + N dy = 0 -------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "same"),
    [
        (r"x\,dy-y\,dx=0", r"x\frac{dy}{dx}-y=0"),
        ("(2xy+3)dx+(x^2-1)dy=0", r"(2xy+3)+(x^2-1)\frac{dy}{dx}=0"),
        (r"\sin x dx+y dy=0", r"\sin(x)+y\frac{dy}{dx}=0"),
        (r"y\sin x dx+\cos x dy=0", r"y\sin(x)+\cos(x)\frac{dy}{dx}=0"),
        (r"\frac{y\,dx-x\,dy}{y^2}=0", r"\frac{y-x\frac{dy}{dx}}{y^2}=0"),
        (r"\mathrm{d}y=y\,\mathrm{d}x", r"\frac{dy}{dx}=y"),
        (r"dr=r\,d\theta", r"\frac{dr}{d\theta}=r"),
        (r"dx=x\,dt", r"\frac{dx}{dt}=x"),
        ("dx=dy", r"1=\frac{dy}{dx}"),
    ],
)
def test_differentials_are_divided_by_the_one_of_the_variable(latex: str, same: str) -> None:
    assert expr(latex) == expr(same)
    assert ("differential-form", "equation") in readings(latex)


def test_a_system_in_differentials() -> None:
    e = expr(r"\begin{cases}dx=y\,dt\\dy=-x\,dt\end{cases}")
    assert e == expr(r"\begin{cases}\frac{dx}{dt}=y\\\frac{dy}{dt}=-x\end{cases}")


@pytest.mark.parametrize(
    "latex",
    [
        "cdx+ady=4",  # a term without a differential
        "dy=0",  # one letter only
        "dx+dy",  # no equation
        r"xdy+ydx=d(xy)",  # another d
        r"\frac{x}{dx}=dy",  # below the line
        "dx dy=1",  # two in one term
    ],
)
def test_other_products_with_d_stay_products(latex: str) -> None:
    assert not any(isinstance(n, Derivative) for _, n in expr(latex).walk())
    assert not readings(latex)


def test_the_product_reading_of_differentials_can_be_chosen() -> None:
    chosen = parse_latex(r"x\,dy=y\,dx", {"differential-form": "product"})
    d = Sym("d")
    assert chosen.expr == Eq(Mul((X, d, Sym("y"))), Mul((Sym("y"), d, X)))
    assert [(a.id, a.chosen) for a in chosen.assumptions] == [("differential-form", "product")]


# -- y^{(4)}, P(x), y(x - 1) -----------------------------------------------------------------------
def test_a_number_in_brackets_above_y() -> None:
    fourth = Eq(Derivative(Y, X, 4), Int(0))
    assert expr("y^{(4)}=0") == fourth
    assert readings("y^{(4)}=0") == [("derivative-order", "derivative")]
    chosen = parse_latex("y^{(4)}=0", {"derivative-order": "power"})
    assert chosen.expr == Eq(Pow(Sym("y"), Int(4)), Int(0))
    # with another derivative there is no doubt
    assert readings("y^{(4)}+y'=0") == []
    # a square, another letter or no equation: a power
    assert expr("y^{(2)}=4") == Eq(Pow(Sym("y"), Int(2)), Int(4))
    assert expr("x^{(4)}=16") == Eq(Pow(X, Int(4)), Int(16))
    assert expr("y^{(4)}") == Pow(Sym("y"), Int(4))


def test_unknown_functions_of_the_variable() -> None:
    e = expr("y'+P(x)y=Q(x)")
    assert Apply("P", (X,)) in [n for _, n in e.walk()]
    assert readings("y'+P(x)y=Q(x)") == [("fn-call", "call"), ("fn-call", "call")]
    chosen = parse_latex("y'=k(x)", {"fn-call": "product"}).expr
    assert chosen == Eq(Derivative(Y, X), Mul((Sym("k"), X)))
    assert expr("P(x)=2") == Eq(Mul((Sym("P"), X)), Int(2))  # no differential equation


def test_brackets_after_the_function() -> None:
    delay = Apply("y", (expr("x-1"),))
    assert expr("y'(x)=y(x-1)") == Eq(Derivative(Y, X), delay)
    product = Eq(Derivative(Y, X), Mul((Y, expr("x-1"))))
    assert expr("y'=y(x-1)") == product
    assert readings("y'=y(x-1)") == [("value-product", "product")]
    assert parse_latex("y'=y(x-1)", {"value-product": "call"}).expr == Eq(Derivative(Y, X), delay)
    logistic = Eq(Derivative(Y, X), Mul((Y, Add((Int(1), Neg(Y))))))
    assert expr("y'=y(1-y)") == logistic
    assert readings("y'=y(1-y)") == []


def test_the_function_after_a_function_name() -> None:
    """``\\cos x\\,y'`` is a product, as ``\\cos x\\,dx``: nobody means the cosine of ``xy'``."""
    slope, cosine = Derivative(Y, X), Apply("cos", (X,))
    assert expr(r"\cos x y'=1") == Eq(Mul((cosine, slope)), Int(1))
    assert expr(r"\cos x\frac{dy}{dx}=1") == Eq(Mul((cosine, slope)), Int(1))
    assert expr(r"y'=\cos xy") == Eq(slope, Apply("cos", (Mul((X, Y)),)))


# -- values ----------------------------------------------------------------------------------------
def test_values_next_to_an_equation() -> None:
    e = expr(r"y''+y=0,y(0)=1,y'(\pi)=2,y(x_0)=y_0")
    assert isinstance(e, Tuple)
    _, first, slope, letters = e.items
    assert first == Eq(Apply("y", (Int(0),)), Int(1))
    assert isinstance(slope, Eq) and isinstance(slope.lhs, At)
    assert slope.lhs.expr == Derivative(Y, X)
    assert letters == Eq(Apply("y", (Sym("x_0"),)), Sym("y_0"))
    assert expr(r"\begin{cases}y'=y\\y(0)=1\end{cases}").children()[1] == first
    assert expr("y'=y,1=y(0)").children()[1] == Eq(first.rhs, first.lhs)


def test_a_chain_of_values() -> None:
    e = expr("y'''=y,y(0)=y'(0)=y''(0)=1")
    assert e == expr("y'''=y,y(0)=1,y'(0)=1,y''(0)=1")


def test_a_value_alone_is_a_product() -> None:
    assert expr("y(0)=1") == Eq(Mul((Sym("y"), Int(0))), Int(1))


# -- several functions -----------------------------------------------------------------------------
def test_x_and_y_as_functions_of_time() -> None:
    e = expr("x'=y,y'=-x,x(0)=1,y(0)=0")
    assert e == expr(r"\frac{dx}{dt}=y,\frac{dy}{dt}=-x,x(0)=1,y(0)=0")
    assert expr("y'=z,z'=-y") == expr(r"\frac{dy}{dx}=z,\frac{dz}{dx}=-y")


def test_numbered_functions_have_the_variable_of_their_letter() -> None:
    """``x_1'`` is a derivative in ``t`` like ``x'``, ``y_1'`` one in ``x`` like ``y'``."""
    assert expr("x_1'=x_2,x_2'=-x_1") == expr(r"\frac{dx_1}{dt}=x_2,\frac{dx_2}{dt}=-x_1")
    assert expr("y_1'=y_2,y_2'=-y_1") == expr(r"\frac{dy_1}{dx}=y_2,\frac{dy_2}{dx}=-y_1")
    assert expr("y_1'=y_2,y_2'=t") == expr(r"\frac{dy_1}{dt}=y_2,\frac{dy_2}{dt}=t")


@pytest.mark.parametrize(
    ("latex", "printed"),
    [
        (r"x'=y,\ y'=-x", r"x' = y,\ y' = -x"),
        (r"x'(t)=y(t),\ y'(t)=-x(t)", r"x' = y,\ y' = -x"),
        (r"x_1'=x_2,\ x_2'=-x_1", r"x_{1}' = x_{2},\ x_{2}' = -x_{1}"),
        (r"\dot x=y,\ \dot y=-x", r"\dot{x} = y,\ \dot{y} = -x"),
    ],
)
def test_all_functions_of_a_system_keep_their_primes(latex: str, printed: str) -> None:
    assert to_latex(expr(latex)) == printed
