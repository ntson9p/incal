r"""The sign of an expression where conditions on its letters hold (``incal.verify.positive``).

A sign that is claimed has to be right wherever the conditions hold: SymPy works the
expression out, exactly, at random fractions that satisfy them."""

from __future__ import annotations

import random

import pytest
import sympy

from incal.ir.nodes import Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.verify.positive import never_real, sign_where

SIGNS = [
    (r"\omega^2-\gamma^2", [r"\omega>\gamma", r"\gamma>0"], 1),
    (r"\gamma^2-\omega^2", [r"\omega>\gamma", r"\gamma>0"], -1),
    (r"\omega^2-\gamma^2", [r"\omega>\gamma"], 0),  # omega = 1, gamma = -2
    (r"\omega^2-\gamma^2", [r"\gamma>0"], 0),
    (r"k", ["k>0"], 1),
    (r"-3k", ["k>0"], -1),
    (r"-k", ["k<-1"], 1),
    (r"k+1", ["k<-1"], -1),
    (r"k", ["k>-1"], 0),
    (r"mk", ["m>0", "k<0"], -1),
    (r"m-k", ["m>0", "k>0"], 0),
    (r"c-b^2", ["c>b^2"], 1),
    (r"c", ["c>b^2"], 1),
    (r"c-b^2-1", ["c>b^2"], 0),
    (r"4km-c^2", ["c^2<4km"], 1),
    (r"2c^2-8km", ["c^2<4km"], -1),
    (r"4km+c^2", ["c^2<km"], 0),  # it is positive, but that is not seen
    (r"a+b", ["a>1", "b>2"], 1),
    (r"ab-2", ["a>1", "b>2"], 1),
    (r"a^2+1", [], 1),
    (r"a^2", [], 0),
    (r"a", [r"a \ge 0"], 0),
    (r"a-c", ["a>b", "b>c"], 1),
    (r"0", ["a>0"], 0),
]


@pytest.mark.parametrize(("source", "where", "sign"), SIGNS)
def test_the_sign(source: str, where: list[str], sign: int) -> None:
    e = parse_latex(source).expr
    assert sign_where(e, [parse_latex(c).expr for c in where]) == sign


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (r"\sqrt{-C^2x^2-1}", True),
        (r"x+\frac{1}{\sqrt{-1-a^2}}", True),
        (r"\sqrt{1-C^2}", False),
        (r"\sqrt{-C^2}", False),  # C = 0
        (r"\sqrt{x^2+1}", False),
        (r"\sqrt[3]{-1-x^2}", False),  # a cube root is real
    ],
)
def test_roots_that_are_never_real(source: str, expected: bool) -> None:
    e = parse_latex(source).expr
    assert never_real(e) is expected
    value, rng = to_sympy(e), random.Random(3)
    real = {s: sympy.Symbol(s.name, real=True) for s in value.free_symbols}
    if expected:
        for _ in range(20):
            at = {s: sympy.Rational(rng.randint(-30, 30), 7) for s in real}
            assert value.subs(at).is_real is not True


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (r"\sqrt{-y^4}", True),  # 0 for y = 0 only
        (r"\sqrt{-C^2y^2-y^4}", True),
        (r"\sqrt{-y^3}", False),  # y = -1
        (r"\sqrt{C^2y^2-y^4}", False),
        (r"\sqrt{-C^2}", False),
    ],
)
def test_roots_that_are_never_real_without_0(source: str, expected: bool) -> None:
    e = parse_latex(source).expr
    assert never_real(e, Sym("y")) is expected
    assert not never_real(e)


def test_roots_that_are_never_real_where_a_letter_is_positive() -> None:
    root = parse_latex(r"\sqrt{-2ke^y - c^2}").expr
    assert not never_real(root)
    assert never_real(root, None, [parse_latex("k > 0").expr])
    assert not never_real(
        parse_latex(r"\sqrt{-2ke^y + c^2}").expr, None, [parse_latex("k > 0").expr]
    )


def test_a_claimed_sign_is_right_where_the_conditions_hold() -> None:
    rng = random.Random(20261225)
    sides = ["a", "b", "c", "0", "1", "-2", "a+b", "2a", "-b", "b^2", "3c-1", "ab"]
    terms = ["a", "b", "c", "a^2", "b^2", "ab", "bc", "1", "2c^2", "abc", "a^3"]
    claimed = compared = 0
    letters = sympy.symbols("a b c", real=True)
    for _ in range(1500):
        where = [
            f"{x}{rng.choice('<>')}{y}"
            for x, y in (rng.sample(sides, 2) for _ in range(rng.randint(1, 3)))
        ]
        source = "".join(rng.choice("+-") + t for t in rng.sample(terms, rng.randint(1, 3)))
        source = source.removeprefix("+")
        e, conditions = parse_latex(source).expr, [parse_latex(c).expr for c in where]
        sign = sign_where(e, conditions)
        if not sign:
            continue
        claimed += 1
        value, known = to_sympy(e), [to_sympy(c) for c in conditions]
        names = {s.name: s for v in (value, *known) for s in v.free_symbols}
        for _ in range(60):
            at = {
                s: sympy.Rational(rng.randint(-24, 24), rng.randint(1, 6))
                for s in (names.get(x.name, x) for x in letters)
            }
            if all(c.subs(at) == sympy.true for c in known):
                compared += 1
                assert sympy.sign(value.subs(at)) == sign, (source, where, at)
    assert claimed >= 100
    assert compared >= 1000
