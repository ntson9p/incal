from __future__ import annotations

import pytest

from incal.ir.build import add, deriv, mul, power, sym
from incal.ir.nodes import Derivative, Int
from incal.router import RouteError, choose_variable, route

x, t, a = sym("x"), sym("t"), sym("a")


def test_derivative_is_differentiated() -> None:
    p = route(deriv(power(t, 2), t))
    assert p.task == "differentiate" and p.variable == t


def test_task_differentiate_wraps_expression() -> None:
    p = route(add(power(x, 2), a), "differentiate")
    assert p.goal == Derivative(add(power(x, 2), a), x)


def test_choose_variable() -> None:
    assert choose_variable(mul(a, x)) == x
    assert choose_variable(power(t, 2)) == t
    assert choose_variable(Int(3)) == sym("x")
    with pytest.raises(RouteError) as err:
        choose_variable(mul(a, t))
    assert err.value.key == "route-ambiguous-variable"


def test_unknown_and_unsupported() -> None:
    with pytest.raises(RouteError) as err:
        route(x, "integrate")
    assert err.value.key == "route-unknown-task"
    with pytest.raises(RouteError) as err2:
        route(x)
    assert err2.value.key == "route-unsupported"
