r"""Certificates for steps that need a condition (ADR-0017 §3, work package
P4.3): a root raised to a power (``B \ge 0`` kept for an even root), an
absolute value split into its cases, and both sides multiplied by a
polynomial whose real zeros are excluded (a least common denominator);
and from P4.4, exponentials, logarithms and statements in terms of one
expression ``t(x)`` (a logarithm, a power, an absolute value).

Each pair is classified by the oracle: SymPy's real solution sets
(``solveset``, intersected for ``and``, united for ``or``) of the two
statements are the same for a right step and differ for a wrong one. The
certificate must pass every right step and no wrong one.
"""

from __future__ import annotations

import pytest
import sympy
from sympy.calculus.util import continuous_domain

from incal.core.steps import Verification, VStatus
from incal.ir.build import sym
from incal.ir.nodes import EMPTY_SET, And, Eq, Expr, Ge, Gt, In, Int, Le, Lt, Ne, Neg, Or
from incal.oracle import symbolic_equal, to_sympy
from incal.parse import parse_latex
from incal.verify import equivalent
from incal.verify.relations import same_solutions

x = sym("x")
X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, symbolic_equal, where)


def _e(latex: str) -> Expr:
    return parse_latex(latex).expr


def _eq(latex: str) -> Eq:
    e = _e(latex)
    assert isinstance(e, Eq)
    return e


def _domain(f: sympy.Expr) -> sympy.Set:
    """Where f is real. A real odd root reaches SymPy as |u|^(1/n)·sign(u);
    sign is real everywhere, so it is left out of the domain question."""
    return continuous_domain(f.replace(sympy.sign, lambda _: sympy.S.One), X, sympy.S.Reals)


def _sympy_set(s: Expr) -> sympy.Set:
    """The real solutions of a statement, by SymPy: a relation holds where both of its sides are
    real (SymPy's ``continuous_domain``), as ADR-0017 reads it."""
    relations = {Eq: sympy.Eq, Ne: sympy.Ne, Ge: sympy.Ge, Gt: sympy.Gt, Le: sympy.Le, Lt: sympy.Lt}
    if isinstance(s, And):
        return sympy.Intersection(*(_sympy_set(i) for i in s.items))
    if isinstance(s, Or):
        return sympy.Union(*(_sympy_set(i) for i in s.items))
    if isinstance(s, In) and s.set == EMPTY_SET:
        return sympy.S.EmptySet
    for kind, rel in relations.items():
        if isinstance(s, kind):
            lhs, rhs = to_sympy(s.lhs), to_sympy(s.rhs)
            domain = sympy.Intersection(_domain(lhs), _domain(rhs))
            return sympy.Intersection(sympy.solveset(rel(lhs, rhs), X, domain), domain)
    raise AssertionError(f"not a statement: {s}")


def _oracle_same(a: Expr, b: Expr) -> bool:
    difference = sympy.Union(
        sympy.Complement(_sympy_set(a), _sympy_set(b)),
        sympy.Complement(_sympy_set(b), _sympy_set(a)),
    )
    return bool(difference.is_empty)


def _status(a: Expr, b: Expr) -> VStatus:
    return same_solutions(a, b, x, _compare).status


SQUARE = _eq(r"\sqrt{x+1}=x-1")
SQUARED = _eq(r"x+1=(x-1)^2")
CUBE = _eq(r"\sqrt[3]{x-1}=x-1")
TWO_ROOTS = _eq(r"\sqrt{x+2}=\sqrt{2x-3}")
ABS = _eq(r"|3x-2|=x+2")
ABS_CASES = Or((_eq("3x-2=x+2"), Eq(_e("3x-2"), Neg(_e("x+2")))))
TWO_ABS = _eq(r"|x-1|=|x+3|")
FRACTIONS = _eq(r"\frac{1}{x}+\frac{1}{x^2}=2")

RIGHT: list[tuple[str, Expr, Expr]] = [
    ("square, with the condition", SQUARE, And((SQUARED, Ge(_e("x-1"), Int(0))))),
    ("square root of a number", _eq(r"\sqrt{x}=3"), _eq("x=9")),
    ("square root of a negative number", _eq(r"\sqrt{x}=-2"), In(x, EMPTY_SET)),
    (
        "fourth root, with the condition",
        _eq(r"\sqrt[4]{5x^2-4}=x"),
        And((_eq("5x^2-4=x^4"), Ge(x, Int(0)))),
    ),
    ("cube both sides", CUBE, _eq("x-1=(x-1)^3")),
    ("cube root of a number", _eq(r"\sqrt[3]{x}=-2"), _eq("x=-8")),
    ("two square roots", TWO_ROOTS, And((_eq("x+2=2x-3"), Ge(_e("x+2"), Int(0))))),
    ("absolute value, with the condition", ABS, And((ABS_CASES, Ge(_e("x+2"), Int(0))))),
    ("absolute value of a number", _eq("|x-1|=2"), Or((_eq("x-1=2"), _eq("x-1=-2")))),
    ("absolute value is zero", _eq("|2x+1|=0"), _eq("2x+1=0")),
    ("absolute value is negative", _eq("|x|=-1"), In(x, EMPTY_SET)),
    ("two absolute values", TWO_ABS, Or((_eq("x-1=x+3"), Eq(_e("x-1"), Neg(_e("x+3")))))),
    (
        "least common denominator",
        And((FRACTIONS, Ne(x, Int(0)))),
        And((_eq("x+1=2x^2"), Ne(x, Int(0)))),
    ),
    (
        "denominator with two roots",
        And((_eq(r"\frac{1}{x^2-1}=\frac{1}{3}"), Ne(x, Int(-1)), Ne(x, Int(1)))),
        And((_eq("3=x^2-1"), Ne(x, Int(-1)), Ne(x, Int(1)))),
    ),
    ("denominator without a real root", _eq(r"\frac{x}{x^2+1}=\frac{1}{2}"), _eq("2x=x^2+1")),
]

WRONG: list[tuple[str, Expr, Expr]] = [
    ("square without the condition", SQUARE, SQUARED),
    ("square with the wrong condition", SQUARE, And((SQUARED, Ge(_e("x+1"), Int(0))))),
    ("square with a wrong equation", SQUARE, And((_eq("x+1=(x+1)^2"), Ge(_e("x-1"), Int(0))))),
    ("square root of a negative number", _eq(r"\sqrt{x}=-2"), _eq("x=4")),
    ("cube with a wrong equation", CUBE, _eq("x-1=(x-1)^2")),
    ("fourth root without the condition", _eq(r"\sqrt[4]{5x^2-4}=x"), _eq("5x^2-4=x^4")),
    ("two square roots, no condition", _eq(r"\sqrt{x}=\sqrt{-x-2}"), _eq("x=-x-2")),
    (
        "absolute value, no condition",
        _eq("|x-1|=2x+1"),
        Or((_eq("x-1=2x+1"), Eq(_e("x-1"), Neg(_e("2x+1"))))),
    ),
    ("absolute value, one case", _eq("|x-1|=2"), _eq("x-1=2")),
    ("absolute value, wrong sign", _eq("|x-1|=2"), Or((_eq("x-1=2"), _eq("x+1=-2")))),
    ("two absolute values, wrong sign", TWO_ABS, Or((_eq("x-1=x+3"), _eq("x-1=x-3")))),
    ("denominator dropped", _eq(r"\frac{x^2+x}{x}=1"), _eq("x^2+x=x")),
    (
        "multiplied by a polynomial with a new root",
        And((_eq(r"\frac{1}{x}=1"), Ne(x, Int(0)))),
        And((_eq("x-2=x(x-2)"), Ne(x, Int(0)))),
    ),
]


LOGS = _eq(r"\ln x-\ln(x-2)=\ln 3")
LOG_DOMAIN = (Gt(x, Int(0)), Gt(_e("x-2"), Int(0)))
QUOTIENT = _eq(r"\ln\left(\frac{x}{x-2}\right)=\ln 3")
SUM = _eq(r"\ln x+\ln(x-1)=\ln 2")
TWICE = _eq(r"2\ln x=\ln 9")

RIGHT += [
    ("equal powers of 2", _eq("2^x=2^5"), _eq("x=5")),
    ("equal powers of e", _eq("e^{2x}=e^{x+3}"), _eq("2x=x+3")),
    ("a logarithm of both sides", _eq("2^x=3"), _eq(r"x=\log_2 3")),
    ("a natural logarithm of both sides", _eq("e^{x+1}=5"), _eq(r"x+1=\ln 5")),
    ("a power is never negative", _eq("e^x=-1"), In(x, EMPTY_SET)),
    ("the definition of ln", _eq(r"\ln x=2"), _eq("x=e^2")),
    ("the definition of a logarithm", _eq(r"\log_2(x^2-1)=3"), _eq("x^2-1=8")),
    ("a logarithm of a number", _eq(r"\ln(x^2)=\ln 9"), _eq("x^2=9")),
    (
        "equal logarithms, with the condition",
        _eq(r"\ln(x+3)=\ln(2x)"),
        And((_eq("x+3=2x"), Gt(_e("2x"), Int(0)))),
    ),
    ("the domain of logarithms", LOGS, And((LOGS, *LOG_DOMAIN))),
    ("a quotient under the domain", And((LOGS, *LOG_DOMAIN)), And((QUOTIENT, *LOG_DOMAIN))),
    (
        "equal logarithms under the domain",
        And((QUOTIENT, *LOG_DOMAIN)),
        And((_eq(r"\frac{x}{x-2}=3"), *LOG_DOMAIN)),
    ),
    (
        "a power under the domain",
        And((TWICE, Gt(x, Int(0)))),
        And((_eq(r"\ln(x^2)=\ln 9"), Gt(x, Int(0)))),
    ),
    (
        "a product under the domain",
        And((SUM, Gt(x, Int(0)), Gt(_e("x-1"), Int(0)))),
        And((_eq(r"\ln(x(x-1))=\ln 2"), Gt(x, Int(0)), Gt(_e("x-1"), Int(0)))),
    ),
]

WRONG += [
    ("a wrong exponent", _eq("2^x=32"), _eq("x=4")),
    ("a power that is negative", _eq("e^x=-1"), _eq("x=0")),
    ("a wrong definition", _eq(r"\ln x=2"), _eq("x=2e")),
    ("equal logarithms, no condition", _eq(r"\ln x=\ln(-x-2)"), _eq("x=-x-2")),
    ("a power rule without the domain", TWICE, _eq(r"\ln(x^2)=\ln 9")),
    ("a product rule without the domain", SUM, _eq(r"\ln(x(x-1))=\ln 2")),
]


# in terms of one expression t(x): the same solutions for t give the same ones for x
LOG_SQUARE = _eq(r"(\ln x)^2=4")
RIGHT += [
    ("square of a logarithm", LOG_SQUARE, Or((_eq(r"\ln x=2"), _eq(r"\ln x=-2")))),
    (
        "quadratic in a logarithm",
        _eq(r"\ln^2 x-3\ln x+2=0"),
        _eq(r"(\ln x-1)(\ln x-2)=0"),
    ),
    ("square of a logarithm is never negative", _eq(r"(\ln x)^2=-1"), In(x, EMPTY_SET)),
    ("square of an absolute value", _eq(r"|x|^2=4"), Or((_eq("|x|=2"), _eq("|x|=-2")))),
    ("square of a power", _eq(r"(2^x)^2=16"), Or((_eq("2^x=4"), _eq("2^x=-4")))),
]
WRONG += [
    ("square of a logarithm, one case", LOG_SQUARE, _eq(r"\ln x=2")),
    ("square of a logarithm, a wrong value", LOG_SQUARE, Or((_eq(r"\ln x=2"), _eq(r"\ln x=-4")))),
    ("square of a logarithm is not empty", _eq(r"(\ln x)^2=1"), In(x, EMPTY_SET)),
    ("a logarithm and its argument", _eq(r"(\ln x)^2=0"), _eq(r"x^2=0")),
]


@pytest.mark.parametrize(("name", "a", "b"), RIGHT, ids=[r[0] for r in RIGHT])
def test_right_steps_pass(name: str, a: Expr, b: Expr) -> None:
    assert _oracle_same(a, b), f"the oracle says {name} is not a right step"
    assert _status(a, b) in OK


@pytest.mark.parametrize(("name", "a", "b"), WRONG, ids=[r[0] for r in WRONG])
def test_wrong_steps_do_not_pass(name: str, a: Expr, b: Expr) -> None:
    assert not _oracle_same(a, b), f"the oracle says {name} is a right step"
    assert _status(a, b) not in OK


def test_a_condition_in_the_context_is_enough() -> None:
    # (√(x+1) = x − 1 and x − 1 ≥ 0) squared inside the "and"
    condition = Ge(_e("x-1"), Int(0))
    a, b = And((SQUARE, condition)), And((SQUARED, condition))
    assert _oracle_same(a, b)
    assert _status(a, b) in OK
