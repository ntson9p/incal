r"""Generating functions (work package P5.7): the printed ``G(x)`` against the
power series summed term by term. The elements come from a second reading of the
recurrence as a Python function, and the printed function is evaluated by SymPy,
not by our evaluator."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import Any

import mpmath
import pytest
import sympy

from incal.ir.nodes import Expr
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

DIGITS = 40
SMALL = mpmath.mpf(10) ** -25
F = Fraction
POINTS = (F(1, 10), F(-1, 9))

Row = tuple[str, int, Sequence[Any], Callable[..., Any]]
"""The input, the first index, the first elements, and the next element from
the index of it and the elements before it (the last one first)."""

WITH_ELEMENTS: list[Row] = [
    (r"a_{n+1}=2a_n+1,a_0=1", 0, [1], lambda n, a: 2 * a + 1),
    (r"a_{n+2}=5a_{n+1}-6a_n,a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: 5 * a - 6 * b),
    (r"F_{n+2}=F_{n+1}+F_n,F_0=0,F_1=1", 0, [0, 1], lambda n, a, b: a + b),
    (r"F_n=F_{n-1}+F_{n-2},F_1=1,F_2=1", 1, [1, 1], lambda n, a, b: a + b),
    (r"L_n=L_{n-1}+L_{n-2},L_0=2,L_1=1", 0, [2, 1], lambda n, a, b: a + b),
    (r"a_{n+1}=2a_n+n,a_0=1", 0, [1], lambda n, a: 2 * a + n - 1),
    (r"a_{n+2}=4a_{n+1}-4a_n,a_0=1,a_1=5", 0, [1, 5], lambda n, a, b: 4 * a - 4 * b),
    (r"a_{n+2}=-a_n,a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: -b),
    (r"a_{n+2}=2a_{n+1}-2a_n,a_0=1,a_1=2", 0, [1, 2], lambda n, a, b: 2 * a - 2 * b),
    (
        r"a_{n+3}=6a_{n+2}-11a_{n+1}+6a_n,a_0=1,a_1=2,a_2=5",
        0,
        [1, 2, 5],
        lambda n, a, b, c: 6 * a - 11 * b + 6 * c,
    ),
    (r"a_{n+2}=2a_{n+1}-a_n,a_0=1,a_1=3", 0, [1, 3], lambda n, a, b: 2 * a - b),
    (r"a_{n+2}=a_n,a_0=1,a_1=0", 0, [1, 0], lambda n, a, b: b),
    (
        r"a_{n+2}=a_{n+1}+2a_n+3^n,a_0=0,a_1=1",
        0,
        [0, 1],
        lambda n, a, b: a + 2 * b + 3 ** (n - 2),
    ),
    (r"a_{n+1}=a_n+n^2,a_0=0", 0, [0], lambda n, a: a + (n - 1) ** 2),
    (r"a_{n+1}=3a_n+2^n,a_0=1", 0, [1], lambda n, a: 3 * a + 2 ** (n - 1)),
    (r"a_{n+1}=2a_n+2^n,a_0=1", 0, [1], lambda n, a: 2 * a + 2 ** (n - 1)),
    (r"2a_{n+1}=a_n+4,a_0=1", 0, [1], lambda n, a: F(a) / 2 + 2),
    (r"a_{n+1}+a_n=1,a_0=2", 0, [2], lambda n, a: 1 - a),
    (r"a_{n+1}=2a_n+3,a_1=1", 1, [1], lambda n, a: 2 * a + 3),
    (r"a_{n+2}=a_{n+1}+a_n+1,a_0=0,a_1=0", 0, [0, 0], lambda n, a, b: a + b + 1),
    (r"a_{n+2}=4a_{n+1}-a_n,a_0=1,a_1=2", 0, [1, 2], lambda n, a, b: 4 * a - b),
    (r"a_{n+2}+a_{n+1}+a_n=0,a_0=1,a_1=0", 0, [1, 0], lambda n, a, b: -a - b),
    (
        r"a_{n+4}=2a_{n+2}-a_n,a_0=0,a_1=1,a_2=0,a_3=1",
        0,
        [0, 1, 0, 1],
        lambda n, a, b, c, d: 2 * b - d,
    ),
    (r"T(n)=2T(n-1)+1,T(0)=0", 0, [0], lambda n, a: 2 * a + 1),
    (
        r"a_{n+1}=2a_n+\cos\frac{n\pi}{2},a_0=0",
        0,
        [0],
        lambda n, a: 2 * a + (1, 0, -1, 0)[n % 4 - 1],
    ),
    # the right side is another function
    (r"a_{n+1}=2a_n+\frac{1}{n+1},a_0=0", 0, [0], lambda n, a: 2 * a + F(1, n)),
    (r"a_{n+1}=a_n+\frac{1}{n!},a_0=0", 0, [0], lambda n, a: a + F(1, int(sympy.factorial(n - 1)))),
    (r"a_{n+1}=2a_n+\cos n,a_0=0", 0, [0], lambda n, a: 2 * a + mpmath.cos(n - 1)),
    # the formula first
    (r"a_{n+1}=\frac{n+1}{n+2}a_n,a_0=1", 0, [1], lambda n, a: F(n, n + 1) * a),
    (r"C_{n+1}=\frac{2(2n+1)}{n+2}C_n,C_0=1", 0, [1], lambda n, a: F(2 * (2 * n - 1), n + 1) * a),
    # partial sums
    (r"a_n=\sum_{k=0}^n 2^k", 0, [1], lambda n, a: a + 2**n),
    (r"S_n=\sum_{k=1}^{n} k^2", 0, [0], lambda n, a: a + n**2),
]

ONLY_THE_FUNCTION: list[tuple[str, int, Callable[[int], Any]]] = [
    (r"a_n=1", 0, lambda n: 1),
    (r"a_n=0", 0, lambda n: 0),
    (r"a_n=(-1)^n", 0, lambda n: (-1) ** n),
    (r"a_n=2^n+3^n", 0, lambda n: 2**n + 3**n),
    (r"a_n=n", 0, lambda n: n),
    (r"a_n=n^2", 0, lambda n: n**2),
    (r"a_n=n2^n+1", 0, lambda n: n * 2**n + 1),
    (r"a_n=\binom{n+3}{3}", 0, lambda n: sympy.binomial(n + 3, 3)),
    (r"a_n=\binom{5}{n}", 0, lambda n: sympy.binomial(5, n)),
    (r"a_n=\binom{5}{n}2^n", 0, lambda n: sympy.binomial(5, n) * 2**n),
    (r"a_n=\binom{2n}{n}", 0, lambda n: sympy.binomial(2 * n, n)),
    (r"a_n=\frac{1}{n+1}\binom{2n}{n}", 0, sympy.catalan),
    (r"a_n=\frac{1}{n!}", 0, lambda n: F(1, int(sympy.factorial(n)))),
    (r"a_n=\frac{1}{n}", 1, lambda n: F(1, n)),
    (r"a_n=\frac{1}{n+1}", 0, lambda n: F(1, n + 1)),
    (r"a_n=\frac{1}{n(n+1)}", 1, lambda n: F(1, n * (n + 1))),
    (r"a_n=\frac{2^n}{n}", 1, lambda n: F(2**n, n)),
    (r"a_n=\cos\frac{n\pi}{3}", 0, lambda n: mpmath.cos(n * mpmath.pi / 3)),
    (r"a_n=\cos n", 0, mpmath.cos),
    (r"a_n=\binom{2n+1}{n}", 0, lambda n: sympy.binomial(2 * n + 1, n)),
    (r"a_n=|n-3|", 0, lambda n: abs(n - 3)),
    (r"a_n=|5-2n|", 0, lambda n: abs(5 - 2 * n)),
    (r"a_n=2^n|n-2|", 0, lambda n: 2**n * abs(n - 2)),
    (r"a_n=|n+2|", 0, lambda n: n + 2),
    (r"a_n=\sum_{k=1}^n \frac{1}{k}", 0, lambda n: sum((F(1, k) for k in range(1, n + 1)), F(0))),
    (
        r"a_n=\sum_{k=0}^n \frac{1}{k!}",
        0,
        lambda n: sum((F(1, int(sympy.factorial(k))) for k in range(n + 1)), F(0)),
    ),
]

WITH_LETTERS: list[tuple[str, dict[str, Any], Callable[..., Any]]] = [
    (r"a_n=r^n", {"r": F(3, 2)}, lambda n, r: r**n),
    (r"a_n=nr^n", {"r": F(3, 2)}, lambda n, r: n * r**n),
    (r"a_n=\frac{r^n}{n!}", {"r": 3}, lambda n, r: F(r**n, int(sympy.factorial(n)))),
    (r"a_n=\binom{m}{n}", {"m": 7}, lambda n, m: sympy.binomial(m, n)),
    (r"a_n=\binom{m}{n}", {"m": F(5, 2)}, lambda n, m: sympy.binomial(sympy.Rational(5, 2), n)),
    (r"a_n=\sin(n\theta)", {"theta": F(2, 3)}, lambda n, theta: mpmath.sin(n * mpmath.mpf(2) / 3)),
    (
        r"a_n=3\cdot 2^n\cos(n\theta)",
        {"theta": F(2, 3)},
        lambda n, theta: 3 * 2**n * mpmath.cos(n * mpmath.mpf(2) / 3),
    ),
]

FIRST_ELEMENTS_MISSING: list[tuple[str, dict[str, Any], Sequence[Any], Callable[..., Any]]] = [
    (r"a_{n+1}=3a_n", {}, [F(5)], lambda n, a: 3 * a),
    (r"a_{n+2}=5a_{n+1}-6a_n", {}, [F(2), F(-3)], lambda n, a, b: 5 * a - 6 * b),
    (r"a_{n+3}=a_n", {}, [F(2), F(-3), F(1, 2)], lambda n, a, b, c: c),
    (r"a_{n+1}=ra_n+d", {"r": F(3, 2), "d": F(4)}, [F(7)], lambda n, a: F(3, 2) * a + 4),
    (
        r"a_{n+1}=ra_n+s^n",
        {"r": F(3, 2), "s": F(1, 2)},
        [F(7)],
        lambda n, a: F(3, 2) * a + F(1, 2) ** (n - 1),
    ),
]


def solution(latex: str, task: str = "generating_function") -> dict[str, Any]:
    """The solution document as plain data."""
    return dict(solve(latex, task))


def answers(latex: str) -> tuple[Expr, Expr | None, dict[str, Any]]:
    """The right sides of ``G(x) = …`` and ``a_n = …``."""
    doc = solution(latex)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["verification"]["status"] in ("passed", "numeric")
    parts = doc["answer"]["latex"].split(r",\ ")
    sides = [p.split(" = ", 1) for p in parts]
    assert sides[0][0] == "G(x)"
    found = [parse_latex(right).expr for _, right in sides]
    return found[0], found[1] if len(found) > 1 else None, doc


def number(e: Any, letters: dict[str, Any]) -> mpmath.mpf:
    """The value of an answer, by SymPy."""
    value = to_sympy(e) if isinstance(e, Expr) else sympy.S(e)
    new = {s: rational(letters[s.name]) for s in value.free_symbols}
    re, im = sympy.N(value.subs(new).doit(), DIGITS).as_real_imag()
    assert abs(im) < SMALL
    return mpmath.mpf(str(re))


def rational(v: Any) -> Any:
    return sympy.Rational(v.numerator, v.denominator) if isinstance(v, (int, Fraction)) else v


def real(v: Any) -> mpmath.mpf:
    if isinstance(v, (int, Fraction)):
        return mpmath.mpf(v.numerator) / v.denominator
    return mpmath.mpf(str(sympy.N(v, DIGITS))) if isinstance(v, sympy.Basic) else mpmath.mpf(v)


def sum_of(row: Sequence[Any], start: int, x: Fraction) -> mpmath.mpf:
    at = real(x)
    return mpmath.fsum(real(v) * at ** (start + i) for i, v in enumerate(row))


def elements(first: Sequence[Any], start: int, step: Callable[..., Any]) -> list[Any]:
    row = list(first)
    while len(row) < 140:
        row.append(step(start + len(row), *reversed(row[-len(first) :])))
    return row


@pytest.mark.parametrize(
    ("latex", "start", "first", "step"), WITH_ELEMENTS, ids=[r[0] for r in WITH_ELEMENTS]
)
def test_function_and_elements(
    latex: str, start: int, first: Sequence[Any], step: Callable[..., Any]
) -> None:
    function, formula, _ = answers(latex)
    with mpmath.workdps(DIGITS):
        row = elements(first, start, step)
        for x in POINTS:
            assert abs(number(function, {"x": x}) - sum_of(row, start, x)) < SMALL
        assert formula is not None
        for i, v in enumerate(row[:9]):
            assert abs(number(formula, {"n": start + i}) - real(v)) < SMALL


@pytest.mark.parametrize(
    ("latex", "start", "f"), ONLY_THE_FUNCTION, ids=[r[0] for r in ONLY_THE_FUNCTION]
)
def test_function_of_a_formula(latex: str, start: int, f: Callable[[int], Any]) -> None:
    function, formula, _ = answers(latex)
    assert formula is None
    with mpmath.workdps(DIGITS):
        row = [f(n) for n in range(start, start + 140)]
        for x in POINTS:
            assert abs(number(function, {"x": x}) - sum_of(row, start, x)) < SMALL


@pytest.mark.parametrize(
    ("latex", "letters", "f"), WITH_LETTERS, ids=[f"{r[0]}-{r[1]}" for r in WITH_LETTERS]
)
def test_letters(latex: str, letters: dict[str, Any], f: Callable[..., Any]) -> None:
    function, _, _ = answers(latex)
    with mpmath.workdps(DIGITS):
        row = [f(n, **letters) for n in range(140)]
        for x in POINTS:
            assert abs(number(function, {"x": x, **letters}) - sum_of(row, 0, x)) < SMALL


@pytest.mark.parametrize(
    ("latex", "letters", "first", "step"),
    FIRST_ELEMENTS_MISSING,
    ids=[r[0] for r in FIRST_ELEMENTS_MISSING],
)
def test_first_elements_stay_letters(
    latex: str, letters: dict[str, Any], first: Sequence[Any], step: Callable[..., Any]
) -> None:
    doc = solution(latex)
    assert doc["status"] == "full_steps"
    text = doc["answer"]["latex"]
    for i in range(len(first)):  # a letter for each first element, to put in numbers
        text = text.replace(f"a_{{{i}}}", "uvw"[i])
    given = {**letters, **dict(zip("uvw", first, strict=False))}
    function, formula = (parse_latex(p.split(" = ", 1)[1]).expr for p in text.split(r",\ "))
    with mpmath.workdps(DIGITS):
        row = elements(first, 0, step)
        for x in POINTS:
            assert abs(number(function, {"x": x, **given}) - sum_of(row, 0, x)) < SMALL
        for i, v in enumerate(row[:9]):
            assert abs(number(formula, {"n": i, **given}) - real(v)) < SMALL


@pytest.mark.parametrize("latex", [r[0] for r in WITH_ELEMENTS[:25]])
def test_the_interval_ends_at_the_nearest_zero(latex: str) -> None:
    """For a quotient of polynomials the radius is the size of the smallest
    zero of the denominator."""
    function, _, doc = answers(latex)
    below = sympy.fraction(sympy.cancel(to_sympy(function)))[1]
    # factor by factor: a power has many equal zeros
    zeros = [z for f, _ in sympy.factor_list(below)[1] for z in sympy.Poly(f).nroots(n=30)]
    nearest = min(abs(z) for z in zeros)
    (where, *_) = (c["latex"] for c in doc["conditions"])
    low, middle, high = where.split(" < ")
    assert middle == "x"
    for end, sign in ((low, -1), (high, 1)):
        value = sympy.N(to_sympy(parse_latex(end).expr), 30)
        assert abs(value - sign * nearest) < sympy.Float(10) ** -20


REFUSED: list[tuple[str, str]] = [
    (r"a_n=n!", "generating-diverges"),
    (r"a_n=n^n", "generating-diverges"),
    (r"a_{n+1}=a_n^2,a_0=2", "generating-diverges"),
    (r"a_n=\frac{1}{n^2}", "generating-no-function"),
    (r"a_n=\sqrt n", "generating-no-function"),
    (r"a_{n+1}=na_n+1,a_0=1", "generating-no-recurrence"),
    (r"a_{n+1}=a_n+b_n,b_{n+1}=a_n", "route-generating-form"),
    (r"T(n)=2T(n/2)+n", "route-generating-form"),
    (r"a_{n+1}=2a_n,a_{-1}=1", "generating-start"),
    (r"a_{n+1}=2a_n+1,a_0=1,a_1=5", "recurrence-contradiction"),
    (r"a_n=n^2,a_1=5", "generating-does-not-fit"),
    (r"a_n=\sum_{k=1}^n a_k", "route-recurrence-calculus"),
]


@pytest.mark.parametrize(("latex", "key"), REFUSED, ids=[r[0] for r in REFUSED])
def test_refusals_have_a_reason(latex: str, key: str) -> None:
    doc = solution(latex)
    assert doc["status"] == "unsolved"
    assert doc["answer"] is None
    assert doc["error_key"] == key


def rules(steps: list[dict[str, Any]]) -> list[str]:
    return [s["rule_id"] for s in steps]


@pytest.mark.parametrize(
    ("latex", "f"),
    [
        (
            r"a_n=\sum_{k=0}^n 2^k 3^{n-k}",
            lambda n: sum(2**k * 3 ** (n - k) for k in range(n + 1)),
        ),
        (r"a_n=\sum_{k=1}^n k^2", lambda n: sum(k * k for k in range(1, n + 1))),
        (r"a_n=\sum_{k=0}^n (n-k)k", lambda n: sum((n - k) * k for k in range(n + 1))),
    ],
)
def test_the_answer_for_a_sum_has_its_formula(latex: str, f: Callable[[int], Any]) -> None:
    function, formula, _ = answers(latex)
    assert formula is not None
    with mpmath.workdps(DIGITS):
        row = [f(n) for n in range(140)]
        for x in POINTS:
            assert abs(number(function, {"x": x}) - sum_of(row, 0, x)) < SMALL
        for n, v in enumerate(row[:9]):
            assert abs(number(formula, {"n": n}) - v) < SMALL


def test_the_steps_of_a_linear_recurrence() -> None:
    doc = solution(r"a_{n+2}=5a_{n+1}-6a_n,a_0=0,a_1=1")
    assert rules(doc["steps"]) == [
        "gen.define",
        "gen.add",
        "gen.with-g",
        "gen.collect",
        "gen.divide",
        "gen.fractions",
        "gen.expand",
        "gen.read",
    ]
    fractions = doc["steps"][5]
    assert rules(fractions["children"]) == [
        "gen.factor",
        "gen.form",
        "gen.clear",
        "gen.compare",
        "rec.solve",
    ]
    assert doc["answer"]["latex"] == (r"G(x) = \frac{x}{1 - 5x + 6x^{2}},\ a_{n} = 3^{n} - 2^{n}")


def test_every_fraction_of_the_denominator_has_a_letter() -> None:
    """Also when its number turns out to be 0."""
    doc = solution(r"a_{n+1}=2a_n+n,a_0=1")
    (fractions,) = (s for s in doc["steps"] if s["rule_id"] == "gen.fractions")
    (form,) = (s for s in fractions["children"] if s["rule_id"] == "gen.form")
    assert form["after"].endswith(r"\frac{A}{1 - 2x} + \frac{B}{1 - x} + \frac{D}{(1 - x)^{2}}")


def test_letters_that_are_in_use() -> None:
    """``G`` and ``x`` have other names when the sequence uses them."""
    one = solution(r"G_{n+1}=2G_n,G_0=1")
    assert one["answer"]["latex"].startswith(r"A(x) = \frac{1}{1 - 2x}")
    two = solution(r"x_{n+1}=2x_n,x_0=1")
    assert two["answer"]["latex"].startswith(r"G(z) = \frac{1}{1 - 2z}")


def test_values_at_numbers_that_are_left_out() -> None:
    doc = solution(r"a_n=\frac{1}{n+1}")
    assert doc["answer"]["latex"] == r"G(x) = -\frac{\ln(1 - x)}{x}"
    assert doc["answer"]["note_key"] == "answer-single-value"
    assert [c["latex"] for c in doc["conditions"]] == [r"-1 \le x < 1", r"x \neq 0"]


def test_no_formula_for_the_elements() -> None:
    doc = solution(r"a_{n+3}=a_{n+2}+a_{n+1}+a_n,a_0=0,a_1=0,a_2=1")
    assert doc["answer"]["latex"] == r"G(x) = \frac{x^{2}}{1 - x - x^{2} - x^{3}}"
    assert doc["answer"]["note_key"] == "generating-no-elements"


def test_auto_uses_the_characteristic_equation() -> None:
    doc = solution(r"a_{n+2}=5a_{n+1}-6a_n,a_0=0,a_1=1", "auto")
    assert not any(r.startswith("gen.") for r in rules(doc["steps"]))
