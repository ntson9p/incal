r"""Parts without a real value (incal.verify.real_values).

What is real is decided by SymPy here: at points for functions, exactly for
conditions on polynomials. ``0^0`` is the one difference: SymPy has 1, incal
leaves it undefined (ADR-0019, \sum_{k=0} k^k).
"""

from __future__ import annotations

import random
from fractions import Fraction
from typing import Any

import pytest
import sympy

from incal.algebra import poly
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Frac, Int, Mul, Pow, Root, Sym
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.verify.real_values import (
    is_zero,
    never_real,
    never_together,
    signs,
    undefined_at,
    undefined_between,
    undefined_part,
    zero_everywhere,
)
from incal.verify.signs import between_roots

X = Sym("x")
INFINITE = (sympy.nan, sympy.zoo, sympy.oo, -sympy.oo)
POINTS = [sympy.Rational(p, 7) for p in (-9000, -61, -23, -11, -5, -2, 1, 3, 6, 9, 16, 40, 8000)]


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def real(e: Expr, at: Any = None) -> bool:
    """SymPy: every part of ``e`` has a finite real value (at ``at``)."""
    if not all(real(c, at) for c in e.children()):
        return False
    v = to_sympy(e)
    v = v if at is None else v.subs({s: at for s in v.free_symbols})
    if v.has(*INFINITE):
        return False
    if isinstance(e, Pow) and e.exp == Int(0):
        return not real_zero(e.base, at)
    if isinstance(e, Frac) and real_zero(e.den, at):
        return False
    v = sympy.N(v, 30, maxn=200)
    return not v.has(*INFINITE) and abs(sympy.im(v)) < sympy.Float("1e-12") * (1 + abs(v))


def real_zero(e: Expr, at: Any) -> bool:
    v = to_sympy(e)
    v = v if at is None else v.subs({s: at for s in v.free_symbols})
    return abs(sympy.N(v, 30)) < 1e-9 and bool(sympy.simplify(v) == 0)


# -- numbers --------------------------------------------------------------------------------
NUMBERS = [
    (r"\frac{1}{0}", "division"),
    (r"\frac{2}{\sin\pi}", "division"),
    (r"0^{-1}", "division"),
    (r"0^{-\frac{1}{2}}", "division"),
    (r"\frac{1}{\sqrt{2}\sqrt{3}-\sqrt{6}}", "division"),
    (r"0^0", "zero-power"),
    (r"\ln(-1)", "log"),
    (r"\ln 0", "log"),
    (r"\ln(\ln\frac{1}{2})", "log"),
    (r"\ln(3-\pi)", "log"),
    (r"\log_{2}(-8)", "log"),
    (r"\log_{1} 5", "log-base"),
    (r"\log_{-2} 5", "log-base"),
    (r"\sqrt{-4}", "root"),
    (r"\sqrt[4]{-16}", "root"),
    (r"\sqrt{\sqrt{2}-\sqrt{3}}", "root"),
    (r"(-4)^{\frac{1}{2}}", "root"),
    (r"(-8)^{\frac{1}{3}}", "power"),
    (r"(-2)^{\pi}", "real-power"),
    (r"(-2)^{-\sqrt{2}}", "real-power"),
    (r"\arcsin 2", "arcsine"),
    (r"\arccos(-\frac{3}{2})", "arcsine"),
    (r"\tan\frac{\pi}{2}", "function"),
    (r"\cot 0", "function"),
    (r"\csc(2\pi)", "function"),
    (r"\sec\frac{3\pi}{2}", "function"),
    (r"\operatorname{arcosh} \frac{1}{2}", "function"),
    (r"\operatorname{artanh} 2", "function"),
    (r"\coth 0", "function"),
    (r"(-3)!", "factorial"),
]


@pytest.mark.parametrize(("latex", "reason"), NUMBERS)
def test_a_number_without_a_real_value(latex: str, reason: str) -> None:
    e = p(latex)
    found = undefined_part(e)
    assert found is not None
    assert found.reason == reason
    # also deep inside
    inside = undefined_part(Add((X, Mul((Int(2), Apply("cos", (e,)))))))
    assert inside is not None
    assert inside.part == found.part
    assert not real(e)


@pytest.mark.parametrize(
    "latex",
    [
        r"\frac{0}{3}",
        r"\frac{1}{\sin 3}",
        r"\frac{1}{e^{-100}}",
        r"\frac{1}{\sqrt{2}\sqrt{3}-\sqrt{5}}",
        r"0^{\frac{1}{2}}",
        r"0^{\pi}",
        r"3^0",
        r"\ln 2",
        r"\ln(e^{-100})",
        r"\ln(\pi-3)",
        r"\log_{\frac{1}{2}} 5",
        r"\sqrt{0}",
        r"\sqrt[3]{-8}",
        r"\sqrt[5]{-2}",
        r"(-2)^{-3}",
        r"(-8)^{2}",
        r"\sqrt{\sqrt{3}-\sqrt{2}}",
        r"\arcsin 1",
        r"\arccos(-1)",
        r"\tan\frac{\pi}{3}",
        r"\cot\frac{\pi}{2}",
        r"\operatorname{arcosh} 1",
        r"5!",
        r"0!",
    ],
)
def test_a_number_with_a_real_value(latex: str) -> None:
    e = p(latex)
    assert undefined_part(e) is None
    if r"\sqrt[" not in latex:  # SymPy's (-8)^{1/3} is the principal root
        assert real(e)


FUNCTIONS = (
    *("ln", "sin", "cos", "tan", "arcsin", "arccos", "arctan", "sec", "cot", "csc"),
    *("arcosh", "artanh", "sinh", "coth", "exp", "abs", "arcsec"),
)


def leaf(rng: random.Random, letter: bool) -> Expr:
    r = rng.random()
    if letter and r < 0.5:
        return X
    if r < 0.7:
        return num(rng.randint(-4, 4))
    if r < 0.85:
        return num(Fraction(rng.randint(-5, 5), rng.randint(2, 4)))
    return Const(rng.choice((ConstKind.PI, ConstKind.E)))


def tree(rng: random.Random, depth: int, letter: bool) -> Expr:
    if depth == 0:
        return leaf(rng, letter)

    def part() -> Expr:
        return tree(rng, rng.randint(0, depth - 1), letter)

    r = rng.random()
    if r < 0.2:
        return Add((part(), part()))
    if r < 0.4:
        return Mul((part(), part()))
    if r < 0.55:
        return Frac(part(), part())
    if r < 0.65:
        q = rng.choice((-2, -1, 0, 2, 3, Fraction(1, 2), Fraction(1, 3), Fraction(-1, 2)))
        return Pow(part(), num(q))
    if r < 0.75:
        return Root(part(), Int(rng.choice((2, 2, 3, 4))))
    return Apply(rng.choice(FUNCTIONS), (part(),))


@pytest.mark.parametrize("seed", range(4))
def test_random_numbers_as_sympy_has_them(seed: int) -> None:
    rng = random.Random(f"numbers {seed}")
    refused = 0
    for _ in range(100):
        e = tree(rng, rng.randint(1, 4), letter=False)
        found = undefined_part(e)
        refused += found is not None
        assert real(e) == (found is None), e
    assert 5 < refused < 60


@pytest.mark.parametrize("seed", range(3))
def test_a_refused_random_function_is_real_at_no_point(seed: int) -> None:
    rng = random.Random(f"functions {seed}")
    refused = 0
    for _ in range(300):
        e = tree(rng, rng.randint(1, 4), letter=True)
        found = undefined_part(e, functions=True)
        if found is None:
            continue
        refused += 1
        assert not any(real(found.part, at) for at in POINTS), e
    assert refused > 5


# -- functions ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "reason"),
    [
        (r"\ln(-1-x^2)", "log"),
        (r"\ln(-x^2)", "log"),
        (r"\ln(\sin x - 2)", "log"),
        (r"\ln(-e^x)", "log"),
        (r"\ln(-1-x^2-y^2)", "log"),
        (r"\ln(-\sqrt{x})", "log"),
        (r"\sqrt{-1-x^2}", "root"),
        (r"\sqrt{2x-x^2-3}", "root"),
        (r"\sqrt{-x^2}", "root"),
        (r"\sqrt{-(x-1)^2(x-2)^4}", "root"),
        (r"(-1-x^2)^{\frac{2}{3}}", "power"),
        (r"\arcsin(2+x^2)", "arcsine"),
        (r"\arccos(-3-e^x)", "arcsine"),
        (r"\operatorname{arcosh}(-x^2)", "function"),
        (r"\log_{-1-x^2} 3", "log-base"),
        (r"\frac{x}{x-x}", "division"),
        (r"\frac{1}{\sin^2 x+\cos^2 x-1}", "division"),
        (r"\frac{1}{(x+1)^2-x^2-2x-1}", "division"),
        (r"(x-x)^0", "zero-power"),
    ],
)
def test_a_function_that_is_real_nowhere(latex: str, reason: str) -> None:
    e = p(latex)
    found = undefined_part(e, functions=True)
    assert found is not None
    assert found.reason == reason
    # a division by 0 is refused in every problem; \ln(-1-x^2)=0 has an answer
    assert (undefined_part(e) is None) == (reason not in ("division", "zero-power"))
    if len(e.free_symbols()) == 1:
        assert not any(real(e, at) for at in POINTS)


@pytest.mark.parametrize(
    "latex",
    [
        r"\ln x",
        r"\ln(-x)",
        r"\ln(\sin x)",
        r"\ln(\sin x - 1 + a)",
        r"\ln(x^2-10^6)",
        r"\ln(1-10^6 x^2)",
        r"\ln(a)",
        r"\sqrt{-a}",
        r"\sqrt{-x^3}",
        r"\sqrt{-(x-1)^3(x-2)^4}",
        r"\sqrt{x^2-6x+9-10^{-9}}",
        r"\sqrt{\cos x - \frac{99}{100}}",
        r"\frac{1}{\sqrt{x^2}-x}",
        r"\frac{1}{|x|-x}",
        r"\frac{1}{\sin(\pi x)}",
        r"(-1)^n",
        r"(-2)^x",
        r"x^x",
        r"\arcsin(3x)",
        r"\sqrt[3]{-1-x^2}",
    ],
)
def test_a_function_that_is_real_somewhere(latex: str) -> None:
    assert undefined_part(p(latex), functions=True) is None


def test_a_function_that_is_real_at_one_point() -> None:
    e = p(r"\sqrt{-x^2}")
    assert undefined_part(e, functions=True) is not None
    assert undefined_part(e, functions=True, points=True) is None
    assert real(e, 0)
    never = p(r"\ln(-x^2)")
    assert undefined_part(never, functions=True, points=True) is not None


@pytest.mark.parametrize("latex", [r"i\ln(-1)", r"\sqrt{-4}+i", r"i\ln(-1-x^2)", r"(-8)^{1/3}i"])
def test_with_i_a_complex_value_will_do(latex: str) -> None:
    assert undefined_part(p(latex), functions=True) is None


@pytest.mark.parametrize("latex", [r"\frac{i}{0}", r"i\ln 0", r"i 0^0", r"\frac{i}{x-x}"])
def test_with_i_what_has_no_complex_value_either(latex: str) -> None:
    assert undefined_part(p(latex), functions=True) is not None


# -- signs and zeros ---------------------------------------------------------------------------
@pytest.mark.parametrize(
    "latex",
    [
        r"x^2+1",
        r"-x^2-x-1",
        r"x^2-2x+1",
        r"-(x-1)^2(x+2)^2",
        r"(x-1)^3",
        r"(x-1)^3(x+1)^3",
        r"(x-1)^2(x-2)",
        r"x^4+x^2",
        r"(x^2+1)^2(x-3)^4",
        r"-x^6",
        r"x^3-3x+7",
        r"(x-1)^3(x-2)^2(x+1)",
        r"-5",
    ],
)
def test_the_signs_of_a_polynomial(latex: str) -> None:
    e = p(latex)
    s = sympy.sympify(to_sympy(e))
    x = next(iter(s.free_symbols), sympy.Symbol("x", real=True))
    y = sympy.Symbol("y", real=True)
    s = s.subs(x, y)
    tests = {1: s > 0, 0: sympy.Eq(s, 0), -1: s < 0}
    expected = {
        sign
        for sign, t in tests.items()
        if t is not sympy.false and (t is sympy.true or t.as_set() is not sympy.S.EmptySet)
    }
    assert signs(e) == expected


def test_what_is_zero() -> None:
    assert is_zero(p(r"\cos\frac{\pi}{2}"), {})
    assert is_zero(p(r"\sqrt{2}\sqrt{3}-\sqrt{6}"), {})
    assert not is_zero(p(r"e^{-100}"), {})
    assert not is_zero(p(r"(1+e^{-100})-1"), {})  # 0 with 30 digits
    assert zero_everywhere(p(r"\sin(2x)-2\sin x\cos x"))
    assert not zero_everywhere(p(r"\sqrt{x^2}-x"))
    assert not zero_everywhere(p(r"\sin(\pi x)"))
    assert not zero_everywhere(p(r"10^{-40}x"))


@pytest.mark.parametrize(
    "latex", [r"(x-1)(x-2)", r"x^3-2x", r"(x-1)^2(x+3)", r"x^2+1", r"(x^2-2)(3x-4)(x-\frac{7}{5})"]
)
def test_a_number_between_every_two_roots(latex: str) -> None:
    s = sympy.Poly(to_sympy(p(latex)))
    ps: poly.Poly = tuple(Fraction(int(c.p), int(c.q)) for c in reversed(s.all_coeffs()))
    roots = sorted(set(sympy.real_roots(s)))
    places = between_roots(ps)
    assert len(places) == len(roots) + 1
    for i, t in enumerate(places):
        assert i == 0 or roots[i - 1] < sympy.Rational(t.numerator, t.denominator)
        assert i == len(roots) or sympy.Rational(t.numerator, t.denominator) < roots[i]


def test_an_answer_that_is_never_real() -> None:
    a, b = p(r"i|a|"), p(r"\frac{2(a-1)^{\frac{3}{2}}}{3a}+\frac{2i}{3a}")
    assert never_real(a)
    assert never_real(b)
    for e in (a, b):
        assert not any(real(e, at) for at in POINTS)
    assert never_real(p(r"2\ln 2+i\pi-1"))
    for latex in (r"\frac{1+i}{i}+i", r"i(a-\frac{1}{a})i", r"\sqrt{-a^2}", r"\ln 2"):
        assert not never_real(p(latex))


# -- conditions that exclude each other -----------------------------------------------------------
TOGETHER = [
    (r"\sqrt{x-2}+\sqrt{1-x}", [r"x-2", r"1-x"]),
    (r"\ln(x-1)\ln(1-x)", [r"x-1", r"1-x"]),
    (r"\frac{\sqrt{x^2-4}}{\arcsin x}", [r"x^2-4", r"1-x", r"1+x"]),
    (r"\sqrt{x}+\ln(x-3)", [r"x", r"x-3"]),
    (r"\sqrt{4-x^2}\sqrt{x^2-1}", [r"4-x^2", r"x^2-1"]),
    (r"\sqrt{x^2-1}+\ln(x+2)+\sqrt{-x}", [r"x^2-1", r"x+2", r"-x"]),
    (r"\sqrt{x^2-9}+\sqrt{x+2}+\sqrt{2-x}", [r"x^2-9", r"x+2", r"2-x"]),
    (r"\sqrt{x(x-3)}+\sqrt{x+1}+\sqrt{2-x}", [r"x(x-3)", r"x+1", r"2-x"]),
    (r"\sqrt{x(x-3)}+\sqrt{x-1}+\sqrt{2-x}", [r"x(x-3)", r"x-1", r"2-x"]),
    (
        r"\sqrt{x(x-3)}+\sqrt{(x-1)(x-5)}+\sqrt{(x+1)(x-2)(4-x)}",
        ["x(x-3)", "(x-1)(x-5)", "(x+1)(x-2)(4-x)"],
    ),
]


@pytest.mark.parametrize(("latex", "conditions"), TOGETHER)
def test_parts_that_are_never_real_together(latex: str, conditions: list[str]) -> None:
    y = sympy.Symbol("y", real=True)
    common: Any = sympy.S.Reals
    for c in conditions:
        s = to_sympy(p(c))
        common = common.intersect((s.subs({t: y for t in s.free_symbols}) > 0).as_set())
    assert (never_together(p(latex)) is not None) == (common is sympy.S.EmptySet)


def test_conditions_on_different_letters_are_left() -> None:
    assert never_together(p(r"\sqrt{x-2}+\sqrt{1-a}")) is None
    assert never_together(p(r"i\sqrt{x-2}+\sqrt{1-x}")) is None


# -- at a point, and between two -------------------------------------------------------------------
@pytest.mark.parametrize("latex", [r"\ln x", r"\frac{1}{x+1}", r"\sqrt{x}", r"\sqrt[3]{x}", r"x^2"])
@pytest.mark.parametrize("at", [-1, 0, 2])
def test_at_a_point(latex: str, at: int) -> None:
    e = p(latex)
    expected = real(e, at) or r"\sqrt[3]" in latex
    assert (undefined_at(e, {X: num(at)}) is None) == expected


@pytest.mark.parametrize(
    ("latex", "a", "b"),
    [
        (r"\ln x", "-2", "-1"),
        (r"\ln x", "-1", "3"),
        (r"\sqrt{x}", "1", "-1"),
        (r"\sqrt{\cos x}", "0", r"\pi"),
        (r"\sqrt{1-x^2}", "-1", r"\frac{5}{4}"),
        (r"\arcsin(x+2)", "0", "1"),
        (r"x^{\frac{1}{3}}", "-1", "8"),
        (r"\sqrt{-1-x}", "0", r"\infty"),
        (r"\sqrt{10-x}", "0", r"\infty"),
        (r"\ln x", r"-\infty", "0"),
        (r"\sqrt{x^2-1}", r"-\infty", r"\infty"),
    ],
)
def test_no_real_value_between(latex: str, a: str, b: str) -> None:
    e, low, high = p(latex), p(a), p(b)
    found = undefined_between(e, X, low, high)
    assert found is not None
    ends = sorted(max(-50, min(50, to_sympy(t))) for t in (low, high))
    places = [ends[0] + (ends[1] - ends[0]) * sympy.Rational(k, 101) for k in range(1, 101)]
    assert not all(real(e, at) for at in places)


@pytest.mark.parametrize(
    ("latex", "a", "b"),
    [
        (r"\ln x", "0", "1"),
        (r"\ln x", "2", "0"),
        (r"\sqrt{x}", "0", r"\infty"),
        (r"\sqrt{1-x^2}", "-1", "1"),
        (r"\frac{1}{\sqrt{1-x^2}}", "0", "1"),
        (r"\sqrt{\sin x}", "0", r"\pi"),
        (r"\sqrt{1-\cos x}", "0", r"2\pi"),
        (r"\sqrt[3]{x}", "-1", "8"),
        (r"\ln(x^2)", "-1", "1"),
        (r"\ln(-x)", "2", "2"),
        (r"\sqrt{a-x}", "0", "1"),
        (r"\sqrt{x}", "0", "a"),
        (r"i\sqrt{x}", "-1", "1"),
    ],
)
def test_real_or_not_decided_between(latex: str, a: str, b: str) -> None:
    assert undefined_between(p(latex), X, p(a), p(b)) is None
