from __future__ import annotations

from incal.ir.build import add, mul, power, sym
from incal.ir.match import first_match, get_expr, get_seq, match, var_wild
from incal.ir.nodes import Derivative, Expr, Int, Wild, WildSeq

x, y = sym("x"), sym("y")


def test_wild_binds_and_repeats_must_agree() -> None:
    a = Wild("a")
    b = first_match(add(a, a), add(x, x))
    assert b is not None and get_expr(b, "a") == x
    assert first_match(add(a, a), add(x, y)) is None


def test_ac_matching_finds_operand_anywhere() -> None:
    pattern = mul(Wild("c", lambda e, _b: isinstance(e, Int)), WildSeq("rest"))
    b = first_match(pattern, mul(x, Int(3), y))
    assert b is not None
    assert get_expr(b, "c") == Int(3)
    assert get_seq(b, "rest") == (x, y)  # written order kept


def test_matches_are_enumerated_deterministically() -> None:
    pattern = add(Wild("a"), WildSeq("rest"))
    found = [get_expr(b, "a") for b in match(pattern, add(x, y, Int(1)))]
    assert found == [x, y, Int(1)]


def test_without_seq_operand_counts_must_agree() -> None:
    assert first_match(add(Wild("a"), Wild("b")), add(x, y, Int(1))) is None


def test_guard_sees_candidate() -> None:
    def is_int(e: Expr, _b: object) -> bool:
        return isinstance(e, Int)

    assert first_match(power(x, Wild("n", is_int)), power(x, 2)) is not None
    assert first_match(power(x, Wild("n", is_int)), power(x, y)) is None


def test_var_wild_only_matches_symbols() -> None:
    pattern = Derivative(Wild("f"), var_wild("v"))
    b = first_match(pattern, Derivative(power(x, 2), x))
    assert b is not None and get_expr(b, "v") == x
    assert first_match(var_wild("v"), Int(1)) is None


def test_head_mismatch_fails() -> None:
    assert first_match(add(Wild("a"), Wild("b")), mul(x, y)) is None
    assert first_match(Derivative(Wild("f"), x, 2), Derivative(x, x, 1)) is None
