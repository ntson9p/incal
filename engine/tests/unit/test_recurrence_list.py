r"""Recurrences of a textbook's kind (work package P5.7): the printed formula
against the elements worked out one after the other. The recurrence is written
a second time as a Python function, so that a wrong reading of the LaTeX is
seen as well, and the formula is evaluated by SymPy, not by our evaluator."""

from __future__ import annotations

from collections.abc import Callable, Sequence
from fractions import Fraction
from typing import Any

import mpmath
import pytest
import sympy

from incal.ir.nodes import Apply, Eq, Expr, Int, Tuple
from incal.ir.subst import free_letters, substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve

DIGITS = 40
SMALL = mpmath.mpf(10) ** -25
F = Fraction
Row = tuple[str, int, Sequence[Any], Callable[..., Any]]
"""The input, the first index, the first elements, and the next element from
the index of it and the elements before it (the last one first)."""

FIRST_ORDER: list[Row] = [
    (r"a_{n+1}=2a_n+1,a_0=0", 0, [0], lambda n, a: 2 * a + 1),
    (r"a_{n+1}=3a_n,a_0=5", 0, [5], lambda n, a: 3 * a),
    (r"a_{n+1}=a_n+3,a_0=2", 0, [2], lambda n, a: a + 3),
    (r"a_{n}=a_{n-1}+3,a_1=2", 1, [2], lambda n, a: a + 3),
    (r"a_{n+1}=a_n+n,a_0=1", 0, [1], lambda n, a: a + n - 1),
    (r"a_{n+1}=a_n+2^n,a_0=1", 0, [1], lambda n, a: a + 2 ** (n - 1)),
    (r"a_{n}=a_{n-1}+\frac{1}{n},a_0=0", 0, [0], lambda n, a: a + F(1, n)),
    (r"a_{n}=a_{n-1}+\frac{1}{n(n-1)},a_1=1", 1, [1], lambda n, a: a + F(1, n * (n - 1))),
    (r"a_n=3a_{n-1}+2,a_1=1", 1, [1], lambda n, a: 3 * a + 2),
    (r"a_{n+1}=\frac{a_n}{2}+1,a_0=0", 0, [0], lambda n, a: F(a) / 2 + 1),
    (r"2a_{n+1}=a_n+3,a_0=1", 0, [1], lambda n, a: F(a + 3) / 2),
    (r"a_{n+1}=-a_n+1,a_0=0", 0, [0], lambda n, a: 1 - a),
    (r"a_{n+1}=2a_n+3^n,a_0=1", 0, [1], lambda n, a: 2 * a + 3 ** (n - 1)),
    (r"a_{n+1}=2a_n+2^n,a_0=1", 0, [1], lambda n, a: 2 * a + 2 ** (n - 1)),
    (r"a_{n+1}=2a_n+n^2,a_0=0", 0, [0], lambda n, a: 2 * a + (n - 1) ** 2),
    (r"a_{n+1}=3a_n+n2^n+1,a_0=0", 0, [0], lambda n, a: 3 * a + (n - 1) * 2 ** (n - 1) + 1),
    (r"a_{n+1}=(n+1)a_n,a_0=1", 0, [1], lambda n, a: n * a),
    (r"a_{n+1}=\frac{n}{n+1}a_n,a_1=1", 1, [1], lambda n, a: F(n - 1, n) * a),
    (r"na_{n+1}=(n+1)a_n+1,a_1=1", 1, [1], lambda n, a: F(n * a + 1) / (n - 1)),
    (r"a_{n+1}=(n+1)a_n+n!,a_0=1", 0, [1], lambda n, a: n * a + sympy.factorial(n - 1)),
    (r"a_{n+1}=(n+1)a_n+1,a_0=1", 0, [1], lambda n, a: n * a + 1),
    (r"a_n=na_{n-1}+n(n-1),a_1=0", 1, [0], lambda n, a: n * a + n * (n - 1)),
    (r"a_{n+1}=2^na_n,a_0=1", 0, [1], lambda n, a: 2 ** (n - 1) * a),
    (r"a_{n+1}=2a_n+\frac{1}{n+1},a_0=0", 0, [0], lambda n, a: 2 * a + F(1, n)),
    (r"(n+1)a_{n+1}-na_n=2,a_1=3", 1, [3], lambda n, a: F((n - 1) * a + 2) / n),
    (r"a_{n+1}=\frac{n+1}{n}a_n+n+1,a_1=1", 1, [1], lambda n, a: F(n * a) / (n - 1) + n),
    (r"a_{n+1}=a_n+n\cdot n!,a_0=1", 0, [1], lambda n, a: a + (n - 1) * sympy.factorial(n - 1)),
    (r"a_{n+1}-a_n=\sin n,a_0=0", 0, [0], lambda n, a: a + mpmath.sin(n - 1)),
    (r"a_{n+1}=\sqrt2a_n+1,a_0=0", 0, [0], lambda n, a: mpmath.sqrt(2) * a + 1),
    (r"a_{n+1}=a_n+0.5,a_0=0.1", 0, [F(1, 10)], lambda n, a: a + F(1, 2)),
    (r"a_{n+1}=e a_n,a_0=\pi", 0, [mpmath.pi], lambda n, a: mpmath.e * a),
    (r"a_{n-1}=2a_n,a_0=1", 0, [1], lambda n, a: F(a) / 2),
    (r"a_{n+1}=2a_n,a_{-3}=1", -3, [1], lambda n, a: 2 * a),
    (r"T(n)=T(n-1)+n,T(1)=1", 1, [1], lambda n, a: a + n),
    (r"T(n)=2T(n-1)+1,T(1)=1", 1, [1], lambda n, a: 2 * a + 1),
    (r"\frac{a_{n+1}}{a_n}=n+1,a_0=3", 0, [3], lambda n, a: n * a),
    (r"a_{n+1}=2a_n+1,\ n\ge 2,\ a_2=5", 2, [5], lambda n, a: 2 * a + 1),
]

HIGHER_ORDER: list[Row] = [
    (r"a_{n+2}-5a_{n+1}+6a_n=0,a_0=1,a_1=4", 0, [1, 4], lambda n, a, b: 5 * a - 6 * b),
    (r"F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1", 0, [0, 1], lambda n, a, b: a + b),
    (r"F_n=F_{n-1}+F_{n-2},F_1=F_2=1", 1, [1, 1], lambda n, a, b: a + b),
    (r"L_n=L_{n-1}+L_{n-2},L_0=2,L_1=1", 0, [2, 1], lambda n, a, b: a + b),
    (r"a_{n+2}=6a_{n+1}-9a_n,a_0=1,a_1=9", 0, [1, 9], lambda n, a, b: 6 * a - 9 * b),
    (r"a_{n+2}=2a_{n+1}-2a_n,a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: 2 * a - 2 * b),
    (r"a_{n+2}=-a_n,a_0=1,a_1=0", 0, [1, 0], lambda n, a, b: -b),
    (r"a_{n+2}=a_{n+1}-a_n,a_0=1,a_1=1", 0, [1, 1], lambda n, a, b: a - b),
    (r"a_{n+2}+4a_{n+1}+5a_n=0,a_0=1,a_1=0", 0, [1, 0], lambda n, a, b: -4 * a - 5 * b),
    (
        r"a_{n+2}-5a_{n+1}+6a_n=4n,a_0=1,a_1=1",
        0,
        [1, 1],
        lambda n, a, b: 5 * a - 6 * b + 4 * (n - 2),
    ),
    (r"a_{n+2}-3a_{n+1}+2a_n=1,a_0=0,a_1=0", 0, [0, 0], lambda n, a, b: 3 * a - 2 * b + 1),
    (r"a_{n+2}-2a_{n+1}+a_n=2,a_0=0,a_1=0", 0, [0, 0], lambda n, a, b: 2 * a - b + 2),
    (r"a_{n+2}=\frac{a_{n+1}+a_n}{2},a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: F(a + b) / 2),
    (
        r"a_{n+3}=6a_{n+2}-11a_{n+1}+6a_n,a_0=2,a_1=5,a_2=15",
        0,
        [2, 5, 15],
        lambda n, a, b, c: 6 * a - 11 * b + 6 * c,
    ),
    (r"a_n=2a_{n-1}+a_{n-2},a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: 2 * a + b),
    (r"a_{n+2}=4a_n,a_0=1,a_1=0", 0, [1, 0], lambda n, a, b: 4 * b),
    (r"a_{n+2}=a_{n+1}+a_n+1,a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: a + b + 1),
    (
        r"a_{n+2}=\sqrt2a_{n+1}-a_n,a_0=1,a_1=0",
        0,
        [1, 0],
        lambda n, a, b: mpmath.sqrt(2) * a - b,
    ),
    (
        r"a_{n+2}-4a_{n+1}+4a_n=2^n,a_0=0,a_1=1",
        0,
        [0, 1],
        lambda n, a, b: 4 * a - 4 * b + 2 ** (n - 2),
    ),
    (
        r"a_{n+2}+a_n=\sin\frac{n\pi}{2},a_0=0,a_1=1",
        0,
        [0, 1],
        lambda n, a, b: [0, 1, 0, -1][(n - 2) % 4] - b,
    ),
    (r"F_n=F_{n-1}+F_{n-2},F_0=0,F_5=5", 0, [0, 1], lambda n, a, b: a + b),
    (r"\frac{a_{n+2}}{a_{n+1}+a_n}=2,a_0=0,a_1=1", 0, [0, 1], lambda n, a, b: 2 * (a + b)),
]

NONLINEAR: list[Row] = [
    (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=1", 0, [1], lambda n, a: F(a) / (1 + a)),
    (r"a_{n+1}=\frac{2a_n}{a_n+3},a_0=1", 0, [1], lambda n, a: F(2 * a) / (a + 3)),
    (r"a_{n+1}=\frac{a_n}{1+na_n},a_1=1", 1, [1], lambda n, a: F(a) / (1 + (n - 1) * a)),
    (r"a_{n+1}=\frac{3a_n+1}{a_n+3},a_0=2", 0, [2], lambda n, a: F(3 * a + 1) / (a + 3)),
    (r"a_{n+1}=1+\frac{1}{a_n},a_0=1", 0, [1], lambda n, a: 1 + 1 / F(a)),
    (r"a_{n+1}=\frac{a_n+2}{a_n+1},a_0=1", 0, [1], lambda n, a: F(a + 2) / (a + 1)),
    (r"a_{n+1}=2-\frac{1}{a_n},a_0=2", 0, [2], lambda n, a: 2 - 1 / F(a)),
    (r"a_{n+1}=\frac{4a_n-1}{a_n+2},a_1=2", 1, [2], lambda n, a: F(4 * a - 1) / (a + 2)),
    (r"\frac{1}{a_{n+1}}=\frac{1}{a_n}+2,a_0=1", 0, [1], lambda n, a: 1 / (1 / F(a) + 2)),
    (r"a_{n+1}=a_n^2,a_0=3", 0, [3], lambda n, a: a**2),
    (r"a_{n+1}=2a_n^2,a_0=3", 0, [3], lambda n, a: 2 * a**2),
    (r"a_{n+1}=\sqrt{a_n},a_0=16", 0, [16], lambda n, a: mpmath.sqrt(a)),
    (r"a_{n+1}=3\sqrt{a_n},a_1=5", 1, [5], lambda n, a: 3 * mpmath.sqrt(a)),
    (r"a_{n+1}=2^na_n^2,a_0=1", 0, [1], lambda n, a: 2 ** (n - 1) * a**2),
    (r"a_{n+2}=a_{n+1}a_n,a_0=1,a_1=2", 0, [1, 2], lambda n, a, b: a * b),
    (r"a_{n+2}a_n=a_{n+1}^2,a_0=2,a_1=8", 0, [2, 8], lambda n, a, b: F(a**2) / b),
    (r"a_{n+1}=\sqrt{a_n^2+1},a_0=1", 0, [1], lambda n, a: mpmath.sqrt(a**2 + 1)),
    (r"a_{n+1}^2=a_n^2+1,a_0=1,a_n>0", 0, [1], lambda n, a: mpmath.sqrt(a**2 + 1)),
    (r"a_{n+1}=\sqrt{2a_n^2+1},a_0=0", 0, [0], lambda n, a: mpmath.sqrt(2 * a**2 + 1)),
    (r"a_{n+1}=a_n^2-2,a_0=3", 0, [3], lambda n, a: a**2 - 2),
    (r"a_{n+1}=2a_n^2-1,a_0=2", 0, [2], lambda n, a: 2 * a**2 - 1),
    (r"a_{n+1}=a_n^2+2a_n,a_0=1", 0, [1], lambda n, a: a**2 + 2 * a),
    (r"a_{n+1}=2a_n(1-a_n),a_0=\frac14", 0, [F(1, 4)], lambda n, a: 2 * a * (1 - a)),
    (r"a_{n+1}=4a_n(1-a_n),a_0=\frac14", 0, [F(1, 4)], lambda n, a: 4 * a * (1 - a)),
    (r"a_{n+1}=\frac12(a_n+\frac{2}{a_n}),a_0=1", 0, [1], lambda n, a: (F(a) + 2 / F(a)) / 2),
]

HALVING: list[tuple[str, int, int, Any, Callable[[int, Any], Any]]] = [
    (r"T(n)=2T(n/2)+n,T(1)=1", 2, 1, 1, lambda n, t: 2 * t + n),
    (r"T(n)=3T(n/2)+n,T(1)=1", 2, 1, 1, lambda n, t: 3 * t + n),
    (r"T(n)=T(n/2)+1,T(1)=1", 2, 1, 1, lambda n, t: t + 1),
    (r"T(n)=4T(\frac n2)+n^2,T(1)=1", 2, 1, 1, lambda n, t: 4 * t + n**2),
    (r"T(n)=2T(n/2)+n\log_2 n,T(1)=0", 2, 1, 0, lambda n, t: 2 * t + n * mpmath.log(n, 2)),
    (r"T(n)=7T(n/2)+n^2,T(1)=1", 2, 1, 1, lambda n, t: 7 * t + n**2),
    (r"T(n)=T(n/3)+n,T(1)=1", 3, 1, 1, lambda n, t: t + n),
    (r"T(n)=2T(n/2)+\sqrt n,T(1)=1", 2, 1, 1, lambda n, t: 2 * t + mpmath.sqrt(n)),
    (r"T(n)=2T(n/4)+\sqrt n,T(1)=1", 4, 1, 1, lambda n, t: 2 * t + mpmath.sqrt(n)),
    (r"T(n)=2T(n/2)+n,T(2)=2", 2, 2, 2, lambda n, t: 2 * t + n),
    (r"T(n)=2T(n/2)+\ln n,T(1)=0", 2, 1, 0, lambda n, t: 2 * t + mpmath.log(n)),
    (
        r"T(n)=2T(n/2)+\frac{n}{\log_2 n},T(2)=1",
        2,
        2,
        1,
        lambda n, t: 2 * t + n / mpmath.log(n, 2),
    ),
]

SEVERAL: list[tuple[str, int, tuple[Any, ...], Callable[..., tuple[Any, ...]]]] = [
    (
        r"a_{n+1}=a_n+2b_n,b_{n+1}=2a_n+b_n,a_0=1,b_0=0",
        0,
        (1, 0),
        lambda n, a, b: (a + 2 * b, 2 * a + b),
    ),
    (r"a_{n+1}=a_n+b_n,b_{n+1}=a_n,a_0=1,b_0=1", 0, (1, 1), lambda n, a, b: (a + b, a)),
    (r"a_{n+1}=a_n-b_n,b_{n+1}=a_n+b_n,a_0=1,b_0=0", 0, (1, 0), lambda n, a, b: (a - b, a + b)),
    (r"a_{n+1}=2a_n+b_n,b_{n+1}=2b_n,a_0=1,b_0=1", 0, (1, 1), lambda n, a, b: (2 * a + b, 2 * b)),
    (
        r"a_{n+1}=3a_n+b_n+1,b_{n+1}=a_n+3b_n,a_0=0,b_0=0",
        0,
        (0, 0),
        lambda n, a, b: (3 * a + b + 1, a + 3 * b),
    ),
    (
        r"\begin{cases}a_{n+1}=3a_n+2b_n\\b_{n+1}=a_n+2b_n\\a_1=1\\b_1=1\end{cases}",
        1,
        (1, 1),
        lambda n, a, b: (3 * a + 2 * b, a + 2 * b),
    ),
    (
        r"a_n=2a_{n-1}+3b_{n-1},b_n=a_{n-1}+2b_{n-1},a_0=1,b_0=0",
        0,
        (1, 0),
        lambda n, a, b: (2 * a + 3 * b, a + 2 * b),
    ),
    (
        r"a_{n+1}=a_n+b_n,b_{n+1}=b_n+c_n,c_{n+1}=c_n,a_0=0,b_0=0,c_0=1",
        0,
        (0, 0, 1),
        lambda n, a, b, c: (a + b, b + c, c),
    ),
]

GENERAL: list[tuple[str, int, Callable[..., Any]]] = [
    (r"a_{n+1}=2a_n+1", 0, lambda n, a: 2 * a + 1),
    (r"a_{n+1}=a_n+2n+1", 0, lambda n, a: a + 2 * (n - 1) + 1),
    (r"a_{n+1}=(n+1)a_n", 0, lambda n, a: n * a),
    (r"a_{n+1}=\frac{n+2}{n}a_n", 1, lambda n, a: F(n + 1, n - 1) * a),
    (r"a_{n+1}=2a_n+n!", 0, lambda n, a: 2 * a + sympy.factorial(n - 1)),
    (r"a_{n+2}=5a_{n+1}-6a_n", 0, lambda n, a, b: 5 * a - 6 * b),
    (r"a_{n+2}=2a_{n+1}-2a_n", 0, lambda n, a, b: 2 * a - 2 * b),
    (r"a_{n+2}+2a_{n+1}+5a_n=0", 0, lambda n, a, b: -2 * a - 5 * b),
    (r"a_{n+2}-4a_{n+1}+4a_n=2^n", 0, lambda n, a, b: 4 * a - 4 * b + 2 ** (n - 2)),
    (r"a_{n+3}=3a_{n+2}-3a_{n+1}+a_n", 0, lambda n, a, b, c: 3 * a - 3 * b + c),
    (r"a_{n+4}=a_n", 0, lambda n, a, b, c, d: d),
    (
        r"a_{n+1}+a_n=\cos\frac{n\pi}{2}",
        0,
        lambda n, a: [1, 0, -1, 0][(n - 1) % 4] - a,
    ),
]


def formulas_of(latex: str) -> tuple[dict[str, Expr], dict[str, Any]]:
    """The right side for each sequence in the printed answer."""
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc.get("error")
    assert doc["verification"]["status"] in ("passed", "numeric")
    said = parse_latex(doc["answer"]["latex"]).expr
    out: dict[str, Expr] = {}
    for eq in said.items if isinstance(said, Tuple) else (said,):
        assert isinstance(eq, Eq)
        # "T(n) = 2n - 1" on its own reads T(n) as a product
        out[eq.lhs.fn if isinstance(eq.lhs, Apply) else "T"] = eq.rhs
    return out, doc


def at(formula: Expr, n: int, **letters: Any) -> mpmath.mpf:
    """The value of the formula, by SymPy. ``n`` is put in first: a sum up to
    ``n`` has to be written out."""
    new = {s: Int(n) for s in formula.free_symbols() if s.name == "n"}
    value = to_sympy(substitute(formula, new)).doit()  # type: ignore[arg-type]
    names = {s.name: s for s in value.free_symbols}
    return value.subs({names[k]: v for k, v in letters.items() if k in names}).evalf(DIGITS)


def same(value: Any, known: Any) -> bool:
    with mpmath.workdps(DIGITS):
        known = sympy.sympify(known) if isinstance(known, int) else known
        if isinstance(known, Fraction):
            known = sympy.Rational(known.numerator, known.denominator)
        a, b = (complex_of(x) for x in (value, known))
        return bool(abs(a - b) <= SMALL * max(1, abs(b)))


def complex_of(x: Any) -> mpmath.mpc:
    if isinstance(x, (mpmath.mpf, mpmath.mpc)) or x is mpmath.pi or x is mpmath.e:
        return mpmath.mpc(+x)
    re, im = sympy.N(x, DIGITS).as_real_imag()
    return mpmath.mpc(str(re), str(im))


def elements(
    start: int, first: Sequence[Any], step: Callable[..., Any], count: int
) -> dict[int, Any]:
    row = list(first)
    with mpmath.workdps(DIGITS):
        while len(row) < count:
            row.append(step(start + len(row), *reversed(row[-len(first) :])))
    return {start + i: v for i, v in enumerate(row)}


@pytest.mark.parametrize(
    ("latex", "start", "first", "step"),
    [*FIRST_ORDER, *HIGHER_ORDER, *NONLINEAR],
    ids=[r[0] for r in (*FIRST_ORDER, *HIGHER_ORDER, *NONLINEAR)],
)
def test_the_formula_gives_the_elements(
    latex: str, start: int, first: Sequence[Any], step: Callable[..., Any]
) -> None:
    formulas, doc = formulas_of(latex)
    (formula,) = formulas.values()
    count = 6 if (latex, start, first, step) in NONLINEAR else 9
    for n, known in elements(start, first, step, count).items():
        assert same(at(formula, n), known), n
    stated = {c["latex"] for c in doc["conditions"]}
    assert (rf"n \ge {start}" in stated) == (start != 0)


R, B, C = F(7, 5), F(-2, 3), F(3, 4)
WITH_LETTERS: list[Row] = [
    (r"a_{n+1}=ra_n+b,a_0=c,r\ne 1", 0, [C], lambda n, a: R * a + B),
    (r"T(n)=rT(n-1)+1,T(0)=0,r>1", 0, [F(0)], lambda n, a: R * a + 1),
    (r"a_{n+1}=ra_n+b,a_0=0", 0, [F(0)], lambda n, a: R * a + B),
    (r"a_{n+1}=ra_n-c,a_1=0", 1, [F(0)], lambda n, a: R * a - C),
    (r"a_{n+1}=ra_n+b^n,a_0=1,r\ne b", 0, [F(1)], lambda n, a: R * a + B ** (n - 1)),
    (r"a_{n+1}=ra_n+c^n,a_0=1,r>c>0", 0, [F(1)], lambda n, a: R * a + C ** (n - 1)),
    (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=c,c>0", 0, [C], lambda n, a: a / (1 + a)),
]


@pytest.mark.parametrize(
    ("latex", "start", "first", "step"), WITH_LETTERS, ids=[r[0] for r in WITH_LETTERS]
)
def test_other_letters_with_conditions(
    latex: str, start: int, first: Sequence[Any], step: Callable[..., Any]
) -> None:
    formulas, _ = formulas_of(latex)
    (formula,) = formulas.values()
    numbers = {
        k: sympy.Rational(q.numerator, q.denominator) for k, q in zip("rbc", (R, B, C), strict=True)
    }
    for n, known in elements(start, first, step, 6).items():
        assert same(at(formula, n, **numbers), known), n


@pytest.mark.parametrize(
    ("latex", "base", "start", "first", "step"), HALVING, ids=[r[0] for r in HALVING]
)
def test_a_part_of_n(
    latex: str, base: int, start: int, first: Any, step: Callable[[int, Any], Any]
) -> None:
    formulas, doc = formulas_of(latex)
    formula = formulas["T"]
    assert doc["answer"]["note_key"] == "recurrence-powers-only"
    known, n = first, start
    with mpmath.workdps(DIGITS):
        for _ in range(6):
            assert same(at(formula, n), known), n
            n *= base
            known = step(n, known)


@pytest.mark.parametrize(("latex", "start", "first", "step"), SEVERAL, ids=[r[0] for r in SEVERAL])
def test_several_sequences(
    latex: str, start: int, first: tuple[Any, ...], step: Callable[..., tuple[Any, ...]]
) -> None:
    formulas, _ = formulas_of(latex)
    row = first
    for n in range(start, start + 8):
        for formula, known in zip(formulas.values(), row, strict=True):
            assert same(at(formula, n), known), n
        row = step(n + 1, *row)


@pytest.mark.parametrize(("latex", "start", "step"), GENERAL, ids=[r[0] for r in GENERAL])
def test_constants_fit_every_first_value(latex: str, start: int, step: Callable[..., Any]) -> None:
    """The constants can be chosen for any first elements, in one way, and then
    the formula gives the elements after them."""
    formulas, doc = formulas_of(latex)
    (formula,) = formulas.values()
    assert doc["answer"]["note_key"] in ("recurrence-one-constant", "recurrence-constants")
    names = sorted(s.name for s in free_letters(formula) if s.name != "n")
    size = step.__code__.co_argcount - 1
    assert len(names) == size
    for first in ([3, -2, 5, 7][:size], [F(1, 2), 4, -1, 2][:size]):
        letters = sympy.symbols(names)
        rows = []
        for i, v in enumerate(first):
            new = {s: Int(start + i) for s in formula.free_symbols() if s.name == "n"}
            e = to_sympy(substitute(formula, new)).doit()  # type: ignore[arg-type]
            e = e.subs({s: sympy.Symbol(s.name) for s in e.free_symbols})
            rows.append(e - sympy.Rational(F(v).numerator, F(v).denominator))
        (found,) = sympy.linsolve(rows, *letters)
        assert not found.free_symbols
        values = dict(zip(names, found, strict=True))
        for n, known in elements(start, first, step, size + 5).items():
            assert same(at(formula, n, **values), known), n
