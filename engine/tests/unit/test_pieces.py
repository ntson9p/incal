r"""Equal functions on a set cut at the numbers where a function turns into
another formula (:mod:`incal.verify.pieces`, work package P5.6)."""

from __future__ import annotations

from itertools import pairwise

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import REALS, And, Expr, In, Ne, Sym
from incal.parse import parse_latex
from incal.verify.evaluate import mp_value
from incal.verify.pieces import is_cut_off, one_in_each, same_on, turning_numbers

X = Sym("x")
EVERYWHERE = In(X, REALS)
GOOD = {VStatus.PASSED, VStatus.NUMERIC}


def read(latex: str) -> Expr:
    return parse_latex(latex).expr


def region(latex: str) -> tuple[Expr, tuple[Expr, ...]]:
    """``x \\le 3, x \\neq 0``: the condition, and the numbers left out."""
    if latex == "all":
        return EVERYWHERE, ()
    parts = [read(p) for p in latex.split(", ")]
    holes = tuple(p.rhs for p in parts if isinstance(p, Ne))
    rest = [p for p in parts if not isinstance(p, Ne)]
    if not rest:
        return EVERYWHERE, holes
    return (rest[0] if len(rest) == 1 else And(tuple(rest))), holes


@pytest.mark.parametrize(
    ("f", "numbers"),
    [
        ("|x-3|", ["3"]),
        ("|x^2-1|", ["-1", "1"]),
        (r"|x|+|x-1|+|x-2|", ["0", "1", "2"]),
        (r"\sqrt{x-2}+\ln(5-x)", ["2", "5"]),
        (r"\arcsin(2x)", [r"-\frac12", r"\frac12"]),
        (r"\sqrt{x^2-2x+1}", ["1"]),
        (r"\operatorname{arccot} x", ["0"]),
        # poles are none: the formula is the same one on both sides
        (r"\frac{1}{x-1}+e^x", []),
        (r"\sqrt{2+\sin x}", []),
        (r"\left|\frac{x-1}{x+1}\right|", ["1"]),
    ],
)
def test_the_numbers_where_the_formula_changes(f: str, numbers: list[str]) -> None:
    found = turning_numbers(read(f), X, EVERYWHERE)
    assert found is not None
    values = sorted(float(mpmath.re(mp_value(v, {}))) for v in found)
    assert values == pytest.approx([float(mpmath.re(mp_value(read(v), {}))) for v in numbers])


@pytest.mark.parametrize("f", [r"|\sin x|", r"|x+\cos x|", r"\sqrt{\sin x}"])
def test_numbers_that_are_not_known(f: str) -> None:
    """All the multiples of π, or the zeros of another kind of function."""
    assert turning_numbers(read(f), X, EVERYWHERE) is None
    assert same_on(read(f), read("x"), X, EVERYWHERE).status is VStatus.UNKNOWN


@pytest.mark.parametrize(
    ("f", "g", "where", "is_right"),
    [
        ("|x-3|", "3-x", r"x \le 3", True),
        ("|x-3|", "3-x", r"x \le 4", False),
        ("|x-3|", "3-x", "all", False),
        ("|x-3|", "x-3", r"x > 3", True),
        # on a piece that is a thousandth long
        ("|x-3|", "3-x", r"x \le \frac{3001}{1000}", False),
        ("|x^2-1|", "x^2-1", r"x \ge 1", True),
        ("|x^2-1|", "x^2-1", "all", False),
        (r"\frac{|x-3|}{x}", r"\frac{3}{x}-1", r"x \le 3, x \neq 0", True),
        (r"\frac{|x-3|}{x}", r"\frac{3}{x}-1", r"x \neq 0", False),
        # at one number only
        (r"\frac{|x|}{x}", "1", "x > 0", True),
        (r"\operatorname{arccot} x", r"\arctan\frac1x", r"x \neq 0", True),
        (r"\operatorname{arccot} x", r"\frac{\pi}{2}-\arctan x", r"x \ge 0", True),
        (r"\operatorname{arccot} x", r"\frac{\pi}{2}-\arctan x", "all", False),
        (r"\operatorname{arccot} x", r"-\frac{\pi}{2}-\arctan x", r"x \le 0", False),
        (r"\operatorname{arccot} x", r"-\frac{\pi}{2}-\arctan x", r"x < 0", True),
    ],
)
def test_equal_on_a_set(f: str, g: str, where: str, *, is_right: bool) -> None:
    condition, holes = region(where)
    found = same_on(read(f), read(g), X, condition, holes)
    assert found.status in GOOD if is_right else found.status is VStatus.FAILED


@pytest.mark.parametrize(
    ("f", "where", "cuts"),
    [
        ("|x-3|", "all", ["3"]),
        ("|x-3|", r"x \le 3", []),
        ("|x^2-1|", r"x > 0", ["1"]),
        (r"\frac{1}{x}", "x > 0", []),
        ("|x-3|+|x|", "all", ["0", "3"]),
    ],
)
def test_a_number_in_every_piece(f: str, where: str, cuts: list[str]) -> None:
    condition, holes = region(where)
    found = one_in_each(read(f), X, condition, holes)
    assert found is not None
    values = [mpmath.re(mp_value(v, {})) for v in found]
    if not cuts:
        assert values == []
        return
    assert all(p < q for p, q in pairwise(values))
    marks = [mpmath.mpf(c) for c in cuts]
    pieces = {(sum(v > m for m in marks), v in marks) for v in values}
    inner = {(k, False) for k in range(len(marks) + 1)} | {(k, True) for k in range(len(marks))}
    assert pieces == inner


@pytest.mark.parametrize(
    ("f", "series", "where", "whole", "is_right"),
    [
        # the series converges on `whole`, and has the value of f on `where` only
        ("|x-1|e^x", "(1-x)e^x", r"x \le 1", "all", True),
        ("|x-1|e^x", "(1-x)e^x", r"x \le \frac12", "all", False),
        (r"\frac{1}{1+|x-1|}", r"\frac{1}{2-x}", r"-2 < x \le 1", "-2 < x < 2", True),
        (r"\frac{1}{1+|x-1|}", r"\frac{1}{2-x}", r"-1 < x \le 1", "-2 < x < 2", False),
    ],
)
def test_the_largest_part_on_which_a_series_has_the_value(
    f: str, series: str, where: str, whole: str, *, is_right: bool
) -> None:
    said, all_of_it = region(where)[0], region(whole)[0]
    assert is_cut_off(read(f), read(series), X, said, all_of_it) is is_right
