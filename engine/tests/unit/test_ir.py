from __future__ import annotations

from fractions import Fraction

import pytest

from incal.ir.build import PI, E, add, deriv, frac, mul, num, power, sin, sqrt, sub, sym
from incal.ir.nodes import (
    EMPTY_SET,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Derivative,
    Eq,
    FiniteSet,
    Frac,
    In,
    Int,
    Interval,
    Meta,
    Mul,
    Neg,
    Or,
    Pow,
    Rat,
    Union,
    WildSeq,
)
from incal.ir.normal import (
    canonical_key,
    flatten,
    is_numeric,
    is_rational_literal,
    numeric_fold,
    rational_value,
)

x, y = sym("x"), sym("y")


def test_add_and_mul_need_two_operands() -> None:
    with pytest.raises(ValueError):
        Add((x,))
    with pytest.raises(ValueError):
        Mul((x,))
    # a sequence wildcard may stand for all operands in a pattern
    assert Add((WildSeq("ts"),)).terms == (WildSeq("ts"),)


def test_rat_must_be_in_lowest_terms() -> None:
    with pytest.raises(ValueError):
        Rat(2, 4)
    with pytest.raises(ValueError):
        Rat(1, 1)
    assert Rat(1, 2) == Rat(1, 2)


def test_meta_does_not_affect_equality_or_hash() -> None:
    a = Pow(sin(x), Int(2), Meta(hints=("fn_power",)))
    b = Pow(sin(x), Int(2))
    assert a == b
    assert hash(a) == hash(b)
    assert a.hints() == ("fn_power",)


def test_paths_at_and_replace_at() -> None:
    e = add(mul(Int(3), power(x, 2)), x)
    assert e.at((0, 1, 0)) == x
    assert e.at(()) == e
    replaced = e.replace_at((0, 1, 1), Int(5))
    assert replaced == add(mul(Int(3), power(x, 5)), x)
    assert e == add(mul(Int(3), power(x, 2)), x)  # immutable


def test_walk_orders() -> None:
    e = add(x, Int(1))
    assert [p for p, _ in e.walk()] == [(), (0,), (1,)]
    assert [p for p, _ in e.walk("post")] == [(0,), (1,), ()]


def test_free_symbols_sorted_and_free_of() -> None:
    e = add(y, mul(Int(2), x))
    assert e.free_symbols() == (x, y)
    assert e.free_of(sym("z"))
    assert not e.free_of(x)
    assert e.contains(Int(2))


def test_derivative_order_and_variable() -> None:
    with pytest.raises(ValueError):
        Derivative(x, x, 0)
    d = deriv(power(x, 2), x)
    with pytest.raises(TypeError):
        d.rebuild((x, Int(1)))


def test_log_needs_base_and_argument() -> None:
    with pytest.raises(ValueError):
        Apply("log", (x,))


def test_num_is_readable() -> None:
    assert num(3) == Int(3)
    assert num(-3) == Neg(Int(3))
    assert num(Fraction(-1, 2)) == Neg(Frac(Int(1), Int(2)))


def test_rational_value() -> None:
    assert rational_value(add(Int(2), Neg(Int(1)))) == 1
    assert rational_value(frac(Int(3), Int(6))) == Fraction(1, 2)
    assert rational_value(power(Int(2), -2)) == Fraction(1, 4)
    assert rational_value(frac(Int(1), Int(0))) is None
    assert rational_value(power(Int(0), -1)) is None
    assert rational_value(add(x, Int(1))) is None
    assert rational_value(PI) is None


def test_numeric_fold_and_literals() -> None:
    assert numeric_fold(sub(Int(2), Int(1))) == Int(1)
    assert numeric_fold(Int(3)) is None
    assert numeric_fold(add(x, Int(1))) is None
    assert is_rational_literal(Neg(Frac(Int(1), Int(2))))
    assert not is_rational_literal(add(Int(1), Int(2)))
    assert is_numeric(mul(Int(2), PI))
    assert not is_numeric(mul(Int(2), x))


def test_canonical_key_ignores_order_and_nesting() -> None:
    a = add(x, mul(Int(2), y))
    b = add(mul(y, Int(2)), x)
    assert canonical_key(a) == canonical_key(b)
    assert canonical_key(add(x, add(y, Int(1)))) == canonical_key(add(Int(1), x, y))
    assert canonical_key(add(x, x)) != canonical_key(mul(Int(2), x))
    assert flatten(mul(Int(3), mul(Int(2), x))) == mul(Int(3), Int(2), x)


def test_constants_and_roots() -> None:
    assert sqrt(x).index == Int(2)
    assert E != PI


def test_statement_and_set_nodes() -> None:
    x = sym("x")
    a, b = Eq(x, Int(2)), Eq(x, Int(3))
    for cls in (And, Or, Union):
        with pytest.raises(ValueError, match="two items"):
            cls((a,))
    with pytest.raises(ValueError, match="infinite end"):
        Interval(Int(0), Const(ConstKind.INF), False, False)
    assert FiniteSet(()) == EMPTY_SET
    assert Interval(Int(0), Int(1), True, False) != Interval(Int(0), Int(1), False, True)
    # the order of the cases is kept (it is the order shown)
    assert Or((a, b)) != Or((b, a))
    assert canonical_key(Or((a, b))) != canonical_key(Or((b, a)))
    member = In(x, FiniteSet((Int(2), Int(3))))
    assert member.children() == (x, FiniteSet((Int(2), Int(3))))
    assert member.replace_at((1, 0), Int(5)) == In(x, FiniteSet((Int(5), Int(3))))
