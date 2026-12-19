from __future__ import annotations

import pytest

from incal.algebra.rules import cleanup as simplify
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import VStatus
from incal.ir.build import add, frac, mul, power, sym
from incal.ir.nodes import Expr, Int, Ne, Neg, Pow
from incal.present.latex import to_latex
from incal.verify import verify_derivation, worst_status

x = sym("x")
CTX = Context(variable=x)


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        (mul(Int(3), mul(Int(2), Pow(x, add(Int(2), Neg(Int(1)))))), "6x"),
        (add(mul(Int(6), x), Int(5), Neg(Int(0))), "6x + 5"),
        (mul(Int(1), x), "x"),
        (mul(Int(0), x), "0"),
        (Neg(Neg(x)), "x"),
        (Neg(Int(0)), "0"),
        (mul(Int(3), Neg(mul(Int(2), x))), "-6x"),
        (mul(frac(Int(1), Int(2)), mul(Int(2), x)), "x"),
        (frac(Int(6), Int(4)), "\\frac{3}{2}"),
        (frac(Int(6), Int(1)), "6"),
        (add(x, add(x, Int(1))), "x + x + 1"),
        (mul(x, Int(3)), "3x"),
        (mul(sym("a"), Int(2), x), "2ax"),
    ],
)
def test_simplify(expr: Expr, expected: str) -> None:
    d = best(simplify, expr, CTX)
    assert d is not None
    assert to_latex(d.result) == expected
    d = verify_derivation(d)
    assert worst_status(d.steps) == VStatus.PASSED


def test_pow_zero_adds_condition() -> None:
    d = best(simplify, power(x, 0), CTX)
    assert d is not None and d.result == Int(1)
    (step,) = d.steps  # a group of one step is shown as that step
    assert step.conditions_added == (Ne(x, Int(0)),)


def test_zero_to_the_zero_is_left_alone() -> None:
    assert next(iter(simplify.run(Pow(Int(0), Int(0)), CTX))).result == Pow(Int(0), Int(0))
