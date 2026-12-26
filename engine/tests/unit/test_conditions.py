r"""Conditions after a comma: ``\int \frac{dx}{x^2 + a^2},\ a > 0`` (docs/04 §4.2).

The expected values are SymPy's and mpmath's: the letters become numbers that satisfy the
conditions, in the problem and in the answer. An integral is compared with a quadrature of the
problem, a limit with SymPy's limit, a derivative with SymPy's derivative."""

from __future__ import annotations

from typing import Any

import mpmath
import pytest
import sympy
from by_numbers import NEAR, change, numbers, problem, quadrature, statuses, with_numbers

from incal.algebra.terms import normalize
from incal.core.steps import VStatus
from incal.ir.nodes import Domain, Integral, Limit, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import route
from incal.verify.check import equivalent_up_to_constant
from incal.verify.given import one_by_one, signs, with_signs


def _solved(latex: str, *, steps: bool = True) -> dict[str, Any]:
    d = solve(latex)
    assert d["status"] == ("full_steps" if steps else "answer_only"), d["status"]
    assert set(statuses(d["steps"])) <= {"passed", "numeric"}
    return d


def _conditions(d: dict[str, Any]) -> list[str]:
    return [c["latex"] for c in d["conditions"]]


INTEGRALS = [
    (r"\int \frac{1}{x^2+a^2}dx,\ a>0", "a=2", (0, 1), []),
    (r"\int \frac{1}{x^2+a^2}dx,\ a<0", "a=-2", (0, 1), []),
    (r"\int \frac{1}{x^2+c}dx,\ c>0", "c=3", (0, 1), []),
    (r"\int \frac{1}{x^2+c}dx,\ c<0", "c=-3", (0, 1), []),
    (r"\int \frac{1}{x^2-c}dx,\ c<0", "c=-3", (0, 1), []),
    (r"\int \frac{1}{x^2+c}dx,\ c\le 0", "c=-1/2", (1, 2), [r"c \neq 0"]),
    (r"\int \frac{1}{x^2+c}dx,\ c>-1", "c=1/2", (1, 2), ["c > 0"]),
    (r"\int \frac{1}{x^2+bx+c}dx,\ b^2<4c", "b=1 c=1", (0, 1), []),
    (r"\int \frac{1}{x^2+bx+c}dx,\ b^2>4c", "b=5 c=1", (0, 1), []),
    (r"\int \frac{1}{ax^2+bx+c}dx,\ b^2<4ac", "a=-2 b=1 c=-1", (0, 1), [r"a \neq 0"]),
    (r"\int \frac{5}{ax^2+bx+c}dx,\ b^2>4ac", "a=-2 b=1 c=-1/20", (1, 2), [r"a \neq 0"]),
    (r"\int \frac{1}{y^2+2y+c}dy,\ c<1", "c=-1", (1, 2), []),
    (r"\int \frac{1}{\sqrt{c-x^2}}dx,\ c>0", "c=3", (0, 1), []),
    (r"\int \frac{1}{\sqrt{x^2+c}}dx,\ c<0", "c=-1/2", (1, 2), []),
    (r"\int \sqrt{a^2-x^2}dx,\ a<0", "a=-2", (0, 1), []),
    (r"\int \frac{1}{a^2-b^2x^2}dx,\ a,b>0", "a=3 b=2", (0, 1), []),
    (r"\int \frac{1}{\sqrt{x^2-a^2}}dx,\ x>a>0", "a=1/2", (1, 2), []),
    (r"\int \sqrt{x^2-1}dx,\ x>1", "", (2, 3), []),
    (r"\int |x|dx,\ x<0", "", (-3, -1), []),
    (r"\int \frac{1}{x}dx,\ x<0", "", (-3, -1), []),
    (r"\int x^n dx,\ n\ge 0", "n=3/2", (1, 2), []),
    (r"\int x^n dx,\ n\ge -1", "n=-1/2", (1, 2), [r"n \neq -1"]),
    (r"\int x^n dx,\ n\ne -1", "n=-5/2", (1, 2), []),
]


@pytest.mark.parametrize(("latex", "values", "ends", "stated"), INTEGRALS)
def test_antiderivatives(latex: str, values: str, ends: tuple[int, int], stated: list[str]) -> None:
    d = _solved(latex)
    assert _conditions(d) == stated
    goal = problem(latex)
    assert isinstance(goal, Integral)
    at = numbers(values)
    expected = quadrature(with_numbers(goal.expr, at), list(ends))
    assert abs(change(d["answer"]["latex"], at, ends) - expected) < NEAR


DEFINITE = [
    (r"\int_0^\infty e^{-ax}dx,\ a>0", ["a=2", "a=1/2"], [0, 10, 80]),
    (r"\int_0^\infty \frac{1}{x^2+a^2}dx,\ a<0", ["a=-2"], [0, 1, mpmath.inf]),
    (r"\int_1^\infty x^{-p}dx,\ p>1", ["p=3", "p=5/2"], [1, mpmath.inf]),
    (r"\int_0^1 x^{p}dx,\ p>-1", ["p=2", "p=1/2"], [0, 1]),
    (r"\int_0^a \sqrt{a^2-x^2}dx,\ a>0", ["a=1", "a=5/2"], [0, "a"]),
    (r"\int_a^b \frac{1}{x}dx,\ b>a>0", ["a=1 b=3"], ["a", "b"]),
    (r"\int_a^b x\,dx,\ a<b", ["a=-1 b=3"], ["a", "b"]),
]


@pytest.mark.parametrize(("latex", "values", "ends"), DEFINITE)
def test_definite_integrals(latex: str, values: list[str], ends: list[Any]) -> None:
    d = solve(latex)
    assert d["status"] in {"full_steps", "answer_only"}
    assert _conditions(d) == []
    goal = problem(latex)
    assert isinstance(goal, Integral)
    for chosen in values:
        at = numbers(chosen)
        named = {s: mpmath.mpf(v.p) / v.q for s, v in at.items()}
        value = with_numbers(parse_latex(d["answer"]["latex"]).expr, at)
        expected = quadrature(with_numbers(goal.expr, at), [named.get(e, e) for e in ends])
        assert abs(mpmath.mpf(value.evalf(25)) - expected) < NEAR


LIMITS = [
    (r"\lim_{x\to\infty} e^{-ax},\ a>0", ["a=2"], True),
    (r"\lim_{x\to\infty} e^{ax},\ a<0", ["a=-2"], True),
    (r"\lim_{x\to\infty} a^x,\ a>1", ["a=3", "a=11/10"], True),
    (r"\lim_{x\to\infty} a^x,\ 0<a<1", ["a=1/3", "a=9/10"], True),
    (r"\lim_{x\to-\infty} a^x,\ 0<a<1", ["a=1/3"], True),
    (r"\lim_{x\to-\infty} a^x,\ a>1", ["a=3"], True),
    (r"\lim_{x\to\infty} \frac{ax^2+1}{x},\ a<0", ["a=-1/9"], True),
    (r"\lim_{x\to\infty}(\sqrt{x^2+ax}-x),\ a>0", ["a=3"], True),
    (r"\lim_{x\to 0}\frac{\sqrt{x^2+a^2}-a}{x^2},\ a>0", ["a=3", "a=1/2"], True),
    (r"\lim_{x\to 0}\frac{\sqrt{x^2+a^2}-a}{x^2},\ a<0", ["a=-3"], True),
    (r"\lim_{h\to 0}\frac{|x+h|-|x|}{h},\ x<0", ["x=-3"], True),
    (r"\lim_{h\to 0}\frac{\sqrt{x+h}-\sqrt{x}}{h},\ x>0", ["x=3"], True),
    (r"\lim_{x\to a}\sqrt{x},\ a>0", ["a=3"], True),
    (r"\lim_{x\to\infty} x^{-p},\ p>0", ["p=1/2", "p=3"], False),
    (r"\lim_{x\to\infty} \frac{\ln x}{x^p},\ p>0", ["p=1/2"], False),
]


@pytest.mark.parametrize(("latex", "values", "steps"), LIMITS)
def test_limits(latex: str, values: list[str], steps: bool) -> None:
    d = _solved(latex, steps=steps)
    assert _conditions(d) == []
    goal = problem(latex)
    assert isinstance(goal, Limit)
    for chosen in values:
        at = numbers(chosen)
        f, point = with_numbers(goal.expr, at), with_numbers(goal.point, at)
        side = {"+": "+", "-": "-"}.get(goal.side or "", "+-")
        if not point.is_finite:
            side = "-" if point > 0 else "+"
        (x,) = f.free_symbols
        if point.is_infinite and point < 0:  # SymPy's limit of (1/3)^x for x to -oo is wrong: 0
            f, point = f.subs(x, -x), -point
        expected = sympy.limit(f, x, point, side)
        value = with_numbers(parse_latex(d["answer"]["latex"]).expr, at)
        assert value == expected or abs((value - expected).evalf(25)) < NEAR


def test_powers_of_a_number_between_minus_1_and_1() -> None:
    r"""``r^n \to 0``: the values are small for large ``n``, for ``r`` on both sides of 0."""
    for latex in (r"\lim_{n\to\infty} r^n,\ |r|<1", r"\lim_{n\to\infty} r^n,\ -1<r<1"):
        d = _solved(latex)
        assert d["answer"]["latex"] == "0"
        assert _conditions(d) == []
        assert all(abs(sympy.Rational(r, 10) ** 2000) < 1e-9 for r in (-9, -1, 0, 3, 9))
    d = _solved(r"\lim_{n\to\infty} r^n,\ |r|\le 1")
    assert sorted(_conditions(d)) == [r"r \neq -1", r"r \neq 1"]


@pytest.mark.parametrize(
    ("latex", "expected"),
    [
        (r"\frac{d}{dx}|x|,\ x<0", "-1"),
        (r"\frac{d}{dx}|x|,\ x>0", "1"),
        (r"\frac{d}{dx}\sqrt{x^2},\ x>0", "1"),
        (r"\frac{d}{dx}\ln(ax),\ x>0", r"\frac{1}{x}"),
        (r"\frac{d}{dx}x^a,\ a>0", "ax^{a-1}"),
    ],
)
def test_derivatives(latex: str, expected: str) -> None:
    d = _solved(latex)
    assert _conditions(d) == []
    got, wanted = (to_sympy(parse_latex(s).expr) for s in (d["answer"]["latex"], expected))
    sign = -1 if "x<0" in latex else 1
    f = problem(latex).children()[0]
    for v in (sympy.Rational(3, 7), sympy.Integer(4)):
        at = {
            s: sign * v if s.name == "x" else sympy.Rational(5, 3) for s in to_sympy(f).free_symbols
        }
        (x,) = (s for s in at if s.name == "x")
        slope = sympy.diff(to_sympy(f).subs({s: v for s, v in at.items() if s != x}), x).subs(
            x, at[x]
        )
        for side in (got, wanted):
            assert abs((side.subs(at) - slope).evalf(25)) < 1e-15


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to\infty} a^x,\ a>0",  # 0, 1 or ∞
        r"\lim_{x\to\infty} e^{ax},\ a\ne 0",
        r"\int_0^\infty e^{ax}dx,\ a>-1",
    ],
)
def test_conditions_that_do_not_decide(latex: str) -> None:
    """The answer is different for different letters that satisfy them."""
    d = solve(latex)
    assert d["status"] == "unsolved" or d["conditions"]


@pytest.mark.parametrize(
    ("latex", "task", "key"),
    [
        (r"\int x\,dx,\ a>0,\ a<0", "auto", "route-conditions-never"),
        (r"\int x\,dx,\ a\ge 0,\ a\le 0", "auto", "route-conditions-never"),
        (r"\int_0^1 x\,dx,\ x>0", "auto", "route-conditions-variable"),
        (r"\lim_{x\to 0} x,\ x>0", "auto", "route-conditions-variable"),
        (r"\int x^n dx,\ n=-1", "auto", "route-conditions-value"),
        (r"\int x\,dx,\ \int x^2\,dx", "auto", "route-conditions-form"),
        (r"\int x\,dx,\ x^2", "auto", "route-conditions-form"),
        (r"\int x\,dx,\ x^2,\ 5", "integrate", "route-conditions-form"),
        (r"\int x\,dx,\ a", "auto", "route-conditions-form"),
        (r"\int x\,dx=5", "auto", "route-solve-calculus"),
        (r"\int x\,dx>5", "auto", "route-solve-calculus"),
    ],
)
def test_refusals(latex: str, task: str, key: str) -> None:
    d = solve(latex, task)
    assert d["status"] == "unsolved"
    assert d["answer"] is None
    assert d["error_key"] == key
    assert d["steps"] == []


@pytest.mark.parametrize(
    ("latex", "answer"),
    [
        (r"I=\int x\,dx", r"I = \frac{x^{2}}{2} + C"),
        (r"F(x)=\int \cos x\,dx", r"F(x) = \sin x + C"),
        (r"A=\int_0^1 x^2\,dx", r"A = \frac{1}{3}"),
        (r"L=\lim_{x\to 0}\frac{\sin x}{x}", "L = 1"),
        (r"I=\int \frac{1}{x^2+a^2}dx,\ a>0", r"I = \frac{\arctan\left(\frac{x}{a}\right)}{a} + C"),
    ],
)
def test_a_name_for_the_problem(latex: str, answer: str) -> None:
    assert _solved(latex)["answer"]["latex"] == answer


def test_the_problem_shows_its_conditions() -> None:
    d = solve(r"\int \frac{1}{x^2+a^2}dx,\ a>0")
    assert "a > 0" in d["problem"]["latex"]
    assert "a > 0" not in _conditions(d)


@pytest.mark.parametrize(
    "latex",
    [
        r"\int \frac{1}{x^2+c}dx,\ c<0",
        r"\lim_{n\to\infty} r^n,\ |r|<1",
        r"\int_0^\infty e^{-ax}dx,\ a>0",
    ],
)
def test_the_same_every_time(latex: str) -> None:
    first, second = (solve(latex) for _ in range(2))
    for d in (first, second):
        d.pop("timing", None)
    assert first == second


CLAIMS = [
    # problem, answer without its constant, right where the conditions hold?
    (r"\int \frac{1}{x^2+c}dx,\ c>0", r"\frac{\arctan\frac{x}{\sqrt{c}}}{\sqrt{c}}", True),
    (r"\int \frac{1}{x^2+c}dx,\ c<0", r"\frac{\arctan\frac{x}{\sqrt{c}}}{\sqrt{c}}", False),
    (r"\int \frac{1}{x^2-c}dx,\ c<0", r"\frac{\arctan\frac{x}{\sqrt{c}}}{\sqrt{c}}", False),
    (r"\int \frac{1}{\sqrt{a^2-x^2}}dx,\ a>0", r"\arcsin\frac{x}{a}", True),
    (r"\int \frac{1}{\sqrt{a^2-x^2}}dx,\ a<0", r"\arcsin\frac{x}{a}", False),
    (r"\int \frac{1}{\sqrt{a^2-x^2}}dx,\ a<0", r"-\arcsin\frac{x}{a}", True),
    (r"\int \frac{1}{x}dx,\ x<0", r"\ln(-x)", True),
    (r"\int \frac{1}{x}dx,\ x<0", r"\ln x", False),
    (r"\int |x|dx,\ x<0", r"\frac{x^2}{2}", False),
    (r"\int |x|dx,\ x<0", r"-\frac{x^2}{2}", True),
    (r"\int \frac{1}{x^2+bx+c}dx,\ b^2>4c",
     r"\frac{2}{\sqrt{4c-b^2}}\arctan\frac{2x+b}{\sqrt{4c-b^2}}", False),
    (r"\int \frac{1}{x^2+bx+c}dx,\ b^2<4c",
     r"\frac{2}{\sqrt{4c-b^2}}\arctan\frac{2x+b}{\sqrt{4c-b^2}}", True),
]  # fmt: skip


@pytest.mark.parametrize(("latex", "claim", "right"), CLAIMS)
def test_the_check_uses_the_conditions(latex: str, claim: str, right: bool) -> None:
    """A formula for the other sign is refused, and the one for this sign is accepted."""
    asked = route(parse_latex(latex).expr, "auto")
    goal = asked.goal
    assert isinstance(goal, Integral)
    known = signs(one_by_one(parse_latex(latex).expr.children()[1:]))
    answer = with_signs(parse_latex(claim).expr, known)
    found = equivalent_up_to_constant(goal, answer, goal.var, conditions=asked.given)
    assert (found.status in {VStatus.PASSED, VStatus.NUMERIC}) is right


@pytest.mark.parametrize(
    ("latex", "task", "written_out"),
    [
        (r"x^2,\ x=3", "differentiate", r"\left.\frac{d}{dx}x^2\right|_{x=3}"),
        (r"y=x^2,\ x=1", "differentiate", r"\left.\frac{d}{dx}x^2\right|_{x=1}"),
        (r"x^2,\ x=3,\ a>0", "differentiate", r"\left.\frac{d}{dx}x^2\right|_{x=3}"),
        (r"\frac{d}{dx}x^3,\ x=3", "differentiate", r"\left.\frac{d}{dx}x^3\right|_{x=3}"),
        (r"\frac{d}{dx}x^3,\ x=3", "auto", r"\left.\frac{d}{dx}x^3\right|_{x=3}"),
        (r"\frac{d}{dx}x^3,\ x=a,\ a>0", "auto", r"\left.\frac{d}{dx}x^3\right|_{x=a}"),
        (r"\frac{d^2}{dx^2}\sin x,\ x=\frac{\pi}{2}", "auto",
         r"\left.\frac{d^2}{dx^2}\sin x\right|_{x=\frac{\pi}{2}}"),
        (r"\frac{d}{dx}|x|,\ x=-2,\ x<0", "auto", r"\left.\frac{d}{dx}|x|\right|_{x=-2}"),
    ],
)  # fmt: skip
def test_a_value_after_a_derivative_is_its_point(latex: str, task: str, written_out: str) -> None:
    found, expected = solve(latex, task), solve(written_out)
    assert found["status"] == expected["status"] == "full_steps"
    assert found["answer"]["latex"] == expected["answer"]["latex"]


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        (r"\frac{d}{dx}|x|,\ x=2,\ x<0", "route-conditions-never"),
        (r"\frac{d}{dx}(ax^2),\ a=3", "route-conditions-value"),
        (r"\frac{d}{dx}x^2,\ x=3,\ x=4", "route-conditions-value"),
        (r"\frac{d}{dx}x^2,\ x=x+1", "route-conditions-value"),
    ],
)
def test_other_values_after_a_derivative(latex: str, key: str) -> None:
    assert solve(latex)["error_key"] == key


ROOTS = [
    (r"\sqrt{ab}", r"\sqrt{ab}"),
    (r"\sqrt{b}\sqrt{a}", r"\sqrt{ab}"),
    (r"\frac{\sqrt{g}\sqrt{m}}{\sqrt{k}}", r"\sqrt{\frac{gm}{k}}"),
    (r"\frac{1}{\sqrt{a}\sqrt{b}}", r"\frac{1}{\sqrt{ab}}"),
    (r"\sqrt{2}\sqrt{a}", r"\sqrt{2a}"),
    (r"\sqrt{b}\sqrt{\pi}\sqrt{a}\sqrt{3}", r"\sqrt{3\pi ab}"),
    (r"\frac{\sqrt{\pi}}{\sqrt{a}}", r"\sqrt{\frac{\pi}{a}}"),
    (r"\frac{\sqrt{ab}}{\sqrt{a}}", r"\sqrt{b}"),
    (r"\sqrt{4ab}", r"2\sqrt{ab}"),
    (r"\frac{\sqrt{2}}{2\sqrt{a}}", r"\frac{\sqrt{2}}{2\sqrt{a}}"),
    (r"a\sqrt{b}", r"a\sqrt{b}"),
    (r"\sqrt{2}\sqrt{\pi}", r"\sqrt{2}\sqrt{\pi}"),
    (r"\sqrt{c}\sqrt{d}", r"\sqrt{c}\sqrt{d}"),  # their signs are not known
]


@pytest.mark.parametrize(("latex", "expected"), ROOTS)
def test_roots_of_positive_letters_are_one_root(latex: str, expected: str) -> None:
    known = {Sym(s): Sym(s, Domain.POSITIVE) for s in "abgkm"}
    given = with_signs(parse_latex(latex).expr, known)
    written = normalize(given)
    assert to_latex(written) == expected
    assert normalize(written) == written
    place = {to_sympy(s): sympy.Rational(i + 2, 7) for i, s in enumerate(known.values())}
    place |= {to_sympy(Sym(s)): sympy.Rational(5, 3) for s in "cd"}
    gap = to_sympy(given).subs(place) - to_sympy(written).subs(place)
    assert abs(gap.evalf(40)) < 1e-30
