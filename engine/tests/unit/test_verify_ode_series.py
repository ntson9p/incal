r"""The checks of answers that are series (``incal.verify.ode_series``): right ones are accepted,
wrong ones are not.

The first terms are those of functions that SymPy knows to solve the equation; every
coefficient is then changed by a small number. The full series are the ones of every
textbook (Bessel, Airy, Hermite), with one mistake at a time."""

from __future__ import annotations

import re

import pytest
import sympy

from incal.core.steps import VStatus
from incal.ir.build import add
from incal.ir.nodes import And, Apply, Eq, Expr
from incal.parse import parse_latex
from incal.router.odes import ode_problem
from incal.verify.intervals import UnsupportedError
from incal.verify.ode_series import complete_as_series, fits_as_series, solves_as_series
from incal.verify.odes import Ode

GOOD = (VStatus.PASSED, VStatus.NUMERIC)
ORDER = re.compile(r"(.*) \+ O\((.*)\)")
T = sympy.Symbol("x")


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def ode_of(latex: str) -> Ode:
    ode = ode_problem(expr(latex), "solve").ode
    assert ode is not None
    return ode


def claim(ode: Ode, *right: str) -> Expr:
    """``y = 1 + x + O(x^2)``, for each function of the equation"""
    out = []
    for f, latex in zip(ode.functions, right, strict=True):
        found = ORDER.fullmatch(latex)
        value = expr(found.group(1) if found else latex)
        if found:
            value = add(value, Apply("O", (expr(found.group(2)),)))
        out.append(Eq(f, value))
    return out[0] if len(out) == 1 else And(tuple(out))


def solves(equation: str, *right: str, conditions: tuple[str, ...] = ()) -> bool:
    ode = ode_of(equation)
    try:
        found = solves_as_series(ode, claim(ode, *right), tuple(map(expr, conditions)))
    except UnsupportedError:
        return False
    return found.status in GOOD


# -- first terms -----------------------------------------------------------------------------------
KNOWN = [
    (r"y'=1+y^2", [sympy.tan(T)], 0),
    (r"y'=1-y^2", [sympy.tanh(T)], 0),
    (r"y'=e^{-y}", [sympy.log(T)], 1),
    (r"y'=\cos y", [sympy.asin(sympy.tanh(T))], 0),
    (r"y''=2yy'", [sympy.tan(T)], 0),
    (r"y''+e^{-2y}=0", [sympy.log(1 + T)], 0),
    (r"y''+xy'+y=0", [sympy.exp(-(T**2) / 2)], 0),
    (r"y''+xy'+y=0", [sympy.exp(-(T**2) / 2) * sympy.exp(sympy.Rational(1, 2))], 1),
    (r"xy''+y'+xy=0", [sympy.besselj(0, T)], 0),
    (r"x^2y''+xy'+(x^2-1)y=0", [sympy.besselj(1, T)], 0),
    (r"x'=y,\ y'=-x", [sympy.sin(T), sympy.cos(T)], 0),
    (r"x'=xy,\ y'=x^2", [sympy.sec(T), sympy.tan(T)], 0),
]


def terms_of(f: sympy.Expr, at: int, end: int) -> dict[int, sympy.Rational]:
    rates = [sympy.simplify(sympy.diff(f, T, k).subs(T, at)) for k in range(end)]
    return {k: v / sympy.factorial(k) for k, v in enumerate(rates)}


def written(row: dict[int, sympy.Rational], ode: Ode, at: int, end: int) -> str:
    u = ode.x.name if not at else f"({ode.x.name} - {at})"
    parts = [f"({sympy.latex(c)}){u}^{{{k}}}" for k, c in row.items() if c]
    return " + ".join(parts) + f" + O({u}^{{{end}}})"


@pytest.mark.parametrize(("equation", "functions", "at"), KNOWN)
def test_a_wrong_coefficient_is_found(equation: str, functions: list[sympy.Expr], at: int) -> None:
    ode, end = ode_of(equation), 6
    rows = [terms_of(f, at, end) for f in functions]
    assert solves(equation, *(written(r, ode, at, end) for r in rows))
    for i, row in enumerate(rows):
        for k in range(end):
            for by in (sympy.Rational(1, 97), sympy.Rational(-1, 10**6)):
                new = [dict(r) for r in rows]
                new[i][k] = row[k] + by
                assert not solves(equation, *(written(r, ode, at, end) for r in new)), (i, k)


# -- all terms -------------------------------------------------------------------------------------
BESSEL = r"\sum_{k=0}^{\infty} \frac{(-1)^k x^{2k}}{4^k (k!)^2}"
AIRY = (
    r"\sum_{k=0}^{\infty} \frac{x^{3k}}{3^k k! \prod_{j=1}^{k} (3j-1)}",
    r"\sum_{k=0}^{\infty} \frac{x^{3k+1}}{3^k k! \prod_{j=1}^{k} (3j+1)}",
)


@pytest.mark.parametrize(
    ("equation", "where", "right", "wrong"),
    [
        (
            r"xy''+y'+xy=0",
            [],
            BESSEL,
            [
                r"\sum_{k=0}^{\infty} \frac{x^{2k}}{4^k (k!)^2}",
                r"\sum_{k=0}^{\infty} \frac{(-1)^k x^{2k}}{2^k (k!)^2}",
                r"\sum_{k=0}^{\infty} \frac{(-1)^k x^{2k}}{4^k k!(k+1)!}",
                r"\sum_{k=0}^{\infty} \frac{(-1)^k x^{2k+1}}{4^k (k!)^2}",
                r"\sum_{k=1}^{\infty} \frac{(-1)^k x^{2k}}{4^k (k!)^2}",
                r"\sum_{k=0}^{\infty} \frac{(-1)^k x^{3k}}{4^k (k!)^2}",
                BESSEL + "+x",
            ],
        ),
        (
            r"y''=xy",
            [],
            f"C_1{AIRY[0]} + C_2{AIRY[1]}",
            [
                f"C_1{AIRY[1]} + C_2x{AIRY[1]}",
                f"C_1{AIRY[0].replace('3j-1', '3j+1')} + C_2{AIRY[1]}",
                f"C_1{AIRY[0].replace('3j-1', '3j-2')} + C_2{AIRY[1]}",
                f"C_1{AIRY[0].replace('3^k', '2^k')} + C_2{AIRY[1]}",
                f"C_1{AIRY[0]} + C_2{AIRY[1]} + 1",
            ],
        ),
        (
            r"4xy''+2y'+y=0",
            ["x>0"],
            r"\sqrt{x}\sum_{k=0}^{\infty} \frac{(-1)^k x^k}{(2k+1)!}",
            [
                r"\sum_{k=0}^{\infty} \frac{(-1)^k x^k}{(2k+1)!}",
                r"\sqrt{x}\sum_{k=0}^{\infty} \frac{(-1)^k x^k}{(2k)!}",
                r"x^{\frac{1}{3}}\sum_{k=0}^{\infty} \frac{(-1)^k x^k}{(2k+1)!}",
            ],
        ),
        (
            r"x(1-x)y''+(1-3x)y'-y=0",
            ["0<x<1"],
            r"C_1\sum_{k=0}^{\infty} x^k + C_2\ln(x)\sum_{k=0}^{\infty} x^k",
            [
                r"C_1\sum_{k=0}^{\infty} x^k + C_2\ln(x)\sum_{k=1}^{\infty} x^k",
                r"C_1\sum_{k=0}^{\infty} x^k + C_2x\ln(x)\sum_{k=0}^{\infty} x^k",
                r"C_1\sum_{k=0}^{\infty} x^k + C_2(\ln x)^2\sum_{k=0}^{\infty} x^k",
            ],
        ),
    ],
)
def test_a_wrong_general_term_is_found(
    equation: str, where: list[str], right: str, wrong: list[str]
) -> None:
    assert solves(equation, right, conditions=tuple(where))
    for conditions in (where, [], ["x>0"]):
        assert [w for w in wrong if solves(equation, w, conditions=tuple(conditions))] == []


@pytest.mark.parametrize(
    ("where", "fine"),
    [("-1<x<1", True), ("0<x<1", False), ("-1<x<2", False), ("x>0", False), ("x<1", False)],
)
def test_the_answer_is_for_all_places_where_the_series_converges(where: str, fine: bool) -> None:
    # y = 1/(1 - x)
    right = r"\sum_{k=0}^{\infty} x^k"
    assert solves(r"(1-x)y''-2y'=0", right, conditions=(where,)) is fine


def test_a_series_that_converges_nowhere_is_no_answer() -> None:
    # it fits x^2y' = y - x term by term
    right = r"\sum_{k=0}^{\infty} k!x^{k+1}"
    assert not solves(r"x^2y'=y-x", right)


# -- the constants and the given values ------------------------------------------------------------
def complete(equation: str, *right: str) -> bool:
    ode = ode_of(equation)
    try:
        return complete_as_series(ode, claim(ode, *right)).status in GOOD
    except UnsupportedError:
        return False


@pytest.mark.parametrize(
    ("equation", "right", "fine"),
    [
        (r"y''=xy", f"C_1{AIRY[0]} + C_2{AIRY[1]}", True),
        (r"y''=xy", f"C_1{AIRY[0]}", False),
        (r"y''=xy", f"C_1{AIRY[0]} + 2C_2{AIRY[0]}", False),
        (r"y''=xy", f"C_1{AIRY[0]} + {AIRY[1]}", False),
        (r"y''=xy,\ y(0)=1", f"{AIRY[0]} + C{AIRY[1]}", True),
        (r"y''=xy,\ y(0)=1", f"{AIRY[0]}", False),
        (r"y''=xy,\ y(0)=1,\ y'(0)=0", f"{AIRY[0]}", True),
        (r"y'=x^2+y^2", "C + C^2x + C^3x^2 + O(x^3)", True),
        (r"y'=x^2+y^2", "C^2 + C^4x + C^6x^2 + O(x^3)", False),
        (r"y'=x^2+y^2", "1 + x + x^2 + O(x^3)", False),
        (r"y''=y^2+x,\ y(0)=1", r"1 + Cx + \frac{x^2}{2} + O(x^3)", True),
        (r"y''=y^2+x,\ y(0)=1", r"1 + C^2x + \frac{x^2}{2} + O(x^3)", False),
        (r"y''=y^2+x,\ y(0)=1", r"1 + x + \frac{x^2}{2} + O(x^3)", False),
        (r"y''=y^2+x", r"C_1 + C_2x + \frac{C_1^2x^2}{2} + O(x^3)", True),
        (r"y''=y^2+x", r"C_1 + C_1x + \frac{C_1^2x^2}{2} + O(x^3)", False),
    ],
)
def test_a_missing_solution_is_found(equation: str, right: str, fine: bool) -> None:
    assert complete(equation, right) is fine


@pytest.mark.parametrize(
    ("equation", "right", "fine"),
    [
        (r"y'=x^2+y^2,\ y(0)=1", ["1 + x + x^2 + O(x^3)"], True),
        (r"y'=x^2+y^2,\ y(0)=1", ["2 + 4x + 8x^2 + O(x^3)"], False),
        (r"y''=xy,\ y(0)=1,\ y'(0)=0", [AIRY[0]], True),
        (r"y''=xy,\ y(0)=0,\ y'(0)=0", [AIRY[0]], False),
        (r"y''=xy,\ y(0)=0,\ y'(0)=2", [f"2{AIRY[1]}"], True),
        (r"y''=xy,\ y(0)=0,\ y'(0)=2", [AIRY[1]], False),
        (r"x'=y,\ y'=-x,\ x(0)=0,\ y(0)=1", ["x + O(x^2)", "1 + O(x^2)"], True),
        (r"x'=y,\ y'=-x,\ x(0)=1,\ y(0)=1", ["x + O(x^2)", "1 + O(x^2)"], False),
    ],
)
def test_another_starting_value_is_found(equation: str, right: list[str], fine: bool) -> None:
    ode = ode_of(equation)
    own = [w.replace("x", ode.x.name) if len(right) > 1 else w for w in right]
    assert (fits_as_series(ode, claim(ode, *own)).status in GOOD) is fine
