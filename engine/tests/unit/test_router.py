from __future__ import annotations

import pytest

from incal.ir.build import add, deriv, mul, power, sin, sym
from incal.ir.nodes import Apply, At, Derivative, Eq, Int, Limit, Meta, Tuple
from incal.router import RouteError, choose_variable, route

x, t, a, b, y = sym("x"), sym("t"), sym("a"), sym("b"), sym("y")
Y = Apply("y", (x,), Meta(hints=("dependent",)))


def test_derivative_is_differentiated() -> None:
    p = route(deriv(power(t, 2), t))
    assert p.task == "differentiate" and p.variable == t


def test_task_differentiate_wraps_expression() -> None:
    p = route(add(power(x, 2), a), "differentiate")
    assert p.goal == Derivative(add(power(x, 2), a), x)


def test_choose_variable() -> None:
    # docs/04 §4.1: x, else t, else the only free symbol
    assert choose_variable(mul(a, x)) == x
    assert choose_variable(power(t, 2)) == t
    assert choose_variable(mul(a, t)) == t
    assert choose_variable(power(a, 2)) == a
    assert choose_variable(Int(3)) == sym("x")
    with pytest.raises(RouteError) as err:
        choose_variable(mul(a, b))
    assert err.value.key == "route-ambiguous-variable"


def test_y_equals_f_is_dy_dx() -> None:
    p = route(Eq(y, power(x, 3)))
    assert p.kind == "derivative" and p.goal == Derivative(power(x, 3), x)
    assert p.answer_lhs == Derivative(Y, x)
    assert p.notes == ("assume-explicit-function",)
    assert route(Eq(y, power(x, 3)), "differentiate").notes == ()


def test_derivative_at_a_point() -> None:
    at = At(deriv(power(x, 3), x), x, Int(2))
    assert route(at).kind == "point"
    p = route(Tuple((power(x, 3), Eq(x, Int(2)))), "differentiate")
    assert p.kind == "point" and p.goal == at


def test_equation_with_y_on_both_sides_is_implicit() -> None:
    p = route(Eq(y, sin(add(x, y))), "differentiate")
    assert p.kind == "implicit" and p.implicit is not None
    assert p.implicit.y == Y and p.goal == Eq(Y, sin(add(x, Y)))


def test_implicit_task() -> None:
    eq = Eq(add(power(x, 2), power(y, 2)), Int(25))
    assert route(eq, "implicit_differentiate").kind == "implicit"
    with_dy = Tuple((Derivative(Y, x), Eq(add(power(x, 2), power(Y, 2)), Int(25))))
    assert route(with_dy, "implicit_differentiate").implicit is not None
    for bad, key in (
        (power(x, 2), "route-implicit-needs-equation"),
        (Eq(add(x, y, a), Int(1)), "route-implicit-variables"),
    ):
        with pytest.raises(RouteError) as err:
            route(bad, "implicit_differentiate")
        assert err.value.key == key


def test_tangent_and_normal_lines() -> None:
    p = route(Tuple((power(x, 2), Eq(x, Int(1)))), "tangent_line")
    assert p.kind == "line" and p.line is not None and not p.line.normal
    q = route(Tuple((Eq(y, power(x, 2)), Tuple((Int(1), Int(1))))), "normal_line")
    assert q.line is not None and q.line.normal and q.line.b == Int(1)
    for bad, key in (
        (power(x, 2), "route-line-needs-point"),
        (Tuple((power(x, 2), Tuple((Int(1), Int(5))))), "route-point-not-on-curve"),
        (Tuple((power(x, 2), Int(1))), "route-point-form"),
    ):
        with pytest.raises(RouteError) as err:
            route(bad, "tangent_line")
        assert err.value.key == key


def test_unknown_and_unsupported() -> None:
    with pytest.raises(RouteError) as err:
        route(x, "solve")  # equations come in Phase 4
    assert err.value.key == "route-unknown-task"
    with pytest.raises(RouteError) as err2:
        route(x)
    assert err2.value.key == "route-unsupported"


def test_limits() -> None:
    lim = Limit(sin(x), x, Int(0), "+")
    p = route(lim)
    assert (p.task, p.kind, p.variable, p.goal) == ("limit", "limit", x, lim)
    assert route(lim, "limit").goal == lim
    with pytest.raises(RouteError) as err:
        route(power(x, 2), "limit")
    assert err.value.key == "route-limit-form"
