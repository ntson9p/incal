r"""Numerical roots (ADR-0017 §7, P4.8a): Sturm isolation and exact
bisection for polynomials, interval arithmetic for other equations, the
window ``-20 \le x \le 20`` when the search cannot rule out solutions
beyond it, and the certificate that checks such answers.

Expected roots come from oracles, never from the engine: SymPy's
``real_roots`` (exact, isolated by SymPy) for polynomials, and for other
equations mpmath's ``findroot`` started from a fine grid of points, each
root kept once. A value ``x \approx d`` with ``k`` decimal places must be
within half a unit of its last digit of one reference root, one value
for each root."""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction

import mpmath
import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.corpus import OR_LATEX
from incal.ir.nodes import EMPTY_SET, Approx, Dec, Eq, Expr, In, Interval, Le, Neg, Or, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import _unreadable, solve
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.router import RouteError, route
from incal.solvers.equation import solve_equation
from incal.verify.check import derivation_conditions, equivalent, verify_derivation
from incal.verify.intervals import (
    Scanner,
    box,
    decimal_text,
    decimals_for,
    derivative,
    enclose,
    precision,
    rounded,
)
from incal.verify.numeric import numeric_certificate
from incal.verify.relations import same_solutions

X = sympy.Symbol("x", real=True)
x = Sym("x")
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _goal(latex: str) -> Eq:
    problem = route(parse_latex(latex).expr, "solve")
    assert isinstance(problem.goal, Eq) and problem.variable == x
    return problem.goal


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]):  # type: ignore[no-untyped-def]
    return equivalent(a, b, None, where)


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


# -- references (oracles) ------------------------------------------------------------------
def _function(goal: Eq) -> Callable[[mpmath.mpf], mpmath.mpf]:
    f = sympy.lambdify(X, to_sympy(goal.lhs) - to_sympy(goal.rhs), "mpmath")
    return f  # type: ignore[no-any-return]


def _polynomial_roots(goal: Eq) -> list[mpmath.mpf]:
    """SymPy's real roots of the polynomial ``lhs - rhs``, distinct."""
    p = sympy.Poly(sympy.together(to_sympy(goal.lhs) - to_sympy(goal.rhs)).as_numer_denom()[0], X)
    roots = sympy.real_roots(p)
    with mpmath.workdps(40):
        values = sorted({mpmath.mpf(str(sympy.N(r, 40))) for r in roots})
    return values


def _grid_roots(goal: Eq, lo: float = -20, hi: float = 20, step: float = 0.05) -> list[mpmath.mpf]:
    """mpmath's ``findroot`` (secant) from every grid point in ``[lo, hi]``;
    the roots it converges to inside ``[lo, hi]``, each once."""
    f = _function(goal)
    found: list[mpmath.mpf] = []
    with mpmath.workdps(40):
        n = round((hi - lo) / step)
        for i in range(n + 1):
            start = mpmath.mpf(lo) + i * mpmath.mpf(step)
            try:
                r = mpmath.findroot(f, start, tol=mpmath.mpf(10) ** -30)
            except (ValueError, ZeroDivisionError, TypeError, OverflowError):
                continue
            if mpmath.im(r) != 0:
                continue
            r = mpmath.re(r)
            try:
                # polished by modified Newton, which also converges fast
                # at a multiple root (``\\tan x - x`` at 0)
                r = mpmath.re(mpmath.findroot(f, r, solver="mnewton"))
            except (ValueError, ZeroDivisionError, TypeError, OverflowError):
                continue
            value = f(r)
            if not lo - 1e-9 <= r <= hi + 1e-9 or abs(value) > mpmath.mpf(10) ** -20:
                continue
            # a multiple root (``\\tan x - x`` at 0) converges slowly: roots
            # closer than 1e-6 are one root
            if all(abs(r - s) > mpmath.mpf(10) ** -6 for s in found):
                found.append(r)
    return sorted(found)


def _values(answer: Expr) -> list[tuple[Fraction, Fraction]]:
    """``(value, half a unit)`` of each item of an answer; exact values
    have 0."""
    items = answer.items if isinstance(answer, Or) else (answer,)
    out: list[tuple[Fraction, Fraction]] = []
    for item in items:
        if isinstance(item, Approx):
            rhs = item.rhs
            negative = isinstance(rhs, Neg)
            text = rhs.arg if negative else rhs
            assert isinstance(text, Dec)
            places = len(text.text.split(".")[1]) if "." in text.text else 0
            value = Fraction(text.text) * (-1 if negative else 1)
            out.append((value, Fraction(1, 2 * 10**places)))
        else:
            assert isinstance(item, Eq) and item.lhs == x
            with mpmath.workdps(40):
                v = mpmath.mpf(str(sympy.N(to_sympy(item.rhs), 40)))
            out.append((Fraction(mpmath.nstr(v, 35)), Fraction(0)))
    return out


def _matches(answer: Expr, reference: list[mpmath.mpf]) -> None:
    """One value for each reference root, each within half a unit of its
    last digit (exact values within 1e-25)."""
    values = sorted(_values(answer))
    assert len(values) == len(reference), (to_latex(answer), reference)
    for (d, h), r in zip(values, reference, strict=True):
        with mpmath.workdps(40):
            gap = abs(mpmath.mpf(d.numerator) / d.denominator - r)
        assert gap <= mpmath.mpf(h.numerator) / h.denominator + mpmath.mpf(10) ** -25, (d, r)


def _solved(latex: str, digits: int = 4) -> tuple[Expr, tuple[Step, ...]]:
    goal = _goal(latex)
    d = solve_equation(goal, x, Context(variable=x), numeric=True, digits=digits)
    assert d is not None, latex
    v = verify_derivation(d, None, unknown=x)
    statuses = [s.verification.status for s in _walk(v.steps) if s.verification]
    assert all(s in OK for s in statuses), [(s.rule_id, s.verification) for s in _walk(v.steps)]
    return v.result, v.steps


# -- polynomials -------------------------------------------------------------------------------
POLYNOMIALS = [
    "x^3-3x+1=0",
    "x^5-x-1=0",
    "x^4-4x+1=0",
    "x^4-2x^2-x+1=0",
    "2x^3=6x-1",
    "x^{10}-x-1=0",
    "x^3-x^2-x-1=0",
    "x^5-5x^3+4x+1=0",
    "1000x^3-x-1=0",
    "x^3-0.001x-0.00001=0",
]


@pytest.mark.parametrize("latex", POLYNOMIALS)
def test_polynomial_roots_match_sympy(latex: str) -> None:
    answer, steps = _solved(latex)
    _matches(answer, _polynomial_roots(_goal(latex)))
    rules = [s.rule_id for s in _walk(steps)]
    assert "eq.bracket_roots" in rules and rules[-1] == "eq.refine_roots"


def test_four_significant_digits_and_trailing_zeros() -> None:
    """``0.2510`` keeps its zero; a small root gets more places."""
    answer, _ = _solved("x^4-4x+1=0")
    assert "0.2510" in to_latex(answer)
    answer, _ = _solved("x^3-0.001x-0.00001=0")
    for d, h in _values(answer):
        places = len(str(h.denominator)) - 1
        if abs(d) < Fraction(1, 10):
            assert places >= 5, d


def test_polynomial_without_real_root() -> None:
    """``x^4 + x + 1``: SymPy finds no real root; Sturm's count gives ∅."""
    goal = _goal("x^4+x+1=0")
    assert _polynomial_roots(goal) == []
    answer, steps = _solved("x^4+x+1=0")
    assert answer == In(x, EMPTY_SET)
    assert [s.rule_id for s in _walk(steps)] == ["eq.no_real_roots"]


def test_exact_factor_and_numerical_factor() -> None:
    """``(x - 1)(x^3 - 3x + 1)``: the rational root exactly, the cubic's
    roots numerically, inside the factoring steps."""
    answer, _ = _solved("(x-1)(x^3-3x+1)=0")
    _matches(answer, _polynomial_roots(_goal("(x-1)(x^3-3x+1)=0")))
    assert isinstance(answer, Or) and Eq(x, parse_latex("1").expr) in answer.items


# -- other equations ---------------------------------------------------------------------------
OTHERS = [
    r"x=\cos x",
    "e^x=3-x",
    r"\ln x=-x",
    r"x e^x=1",
    r"\sqrt{x}=\cos x",
    r"e^{-x}=x",
    r"\cos x=x^2",
    "x^3=e^x",
    r"\sin x=\frac{x}{10}",
    r"|x|=\cos x",
    r"\ln x=\frac{1}{x}",
    r"\frac{1}{x}=x^3-1",
]


@pytest.mark.parametrize("latex", OTHERS)
def test_other_roots_match_mpmath(latex: str) -> None:
    answer, steps = _solved(latex)
    _matches(answer, _grid_roots(_goal(latex)))
    assert not derivation_conditions(steps), "the search is complete here"


def test_x_to_the_x() -> None:
    """``x^x = 2``: SymPy's ``solve`` gives ``e^{W(\\ln 2)}`` (``findroot``
    overflows far from the root)."""
    exact = sympy.solve(X**X - 2, X)
    with mpmath.workdps(40):
        reference = sorted(mpmath.mpf(str(sympy.N(r, 40))) for r in exact if r.is_real)
    answer, _ = _solved("x^x=2")
    _matches(answer, reference)


def test_exact_roots_are_written_exactly() -> None:
    """``2^x = x^2``: SymPy's ``solve`` gives 2 and 4 exactly; the third root
    only numerically."""
    goal = _goal("2^x=x^2")
    exact = sympy.solve(sympy.Eq(sympy.Integer(2) ** X, X**2), X)
    assert {sympy.Integer(2), sympy.Integer(4)} <= set(exact)
    answer, _ = _solved("2^x=x^2")
    assert to_latex(answer) == r"x \approx -0.7667 \text{ or } x = 2 \text{ or } x = 4"
    _matches(answer, _grid_roots(goal))


def test_tan_x_equals_x_holds_in_the_window() -> None:
    """Infinitely many roots: the answer holds for ``-20 \\le x \\le 20``,
    which the steps state as a condition."""
    goal = _goal(r"\tan x=x")
    answer, steps = _solved(r"\tan x=x")
    window = derivation_conditions(steps)
    assert len(window) == 1 and to_latex(window[0]) == r"-20 \le x \le 20"
    _matches(answer, _grid_roots(goal, step=0.01))


def test_fifteen_digits() -> None:
    answer, _ = _solved(r"x=\cos x", digits=15)
    assert to_latex(answer) == r"x \approx 0.739085133215161"
    _matches(answer, _grid_roots(_goal(r"x=\cos x")))


# -- the pipeline -----------------------------------------------------------------------------
def test_pipeline_numeric_answer_and_alternate_form() -> None:
    doc = solve("x^5-x-1=0", task="solve")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "numeric"
    answer = doc["answer"]
    assert answer is not None
    assert answer["latex"] == r"x \approx 1.1673"
    assert answer["text"] == "x ~= 1.1673"
    assert "complete" not in answer and "note_key" not in answer
    sharp = parse_latex(answer["alt_forms"][0]["latex"]).expr
    _matches(sharp, _polynomial_roots(_goal("x^5-x-1=0")))
    assert len(str(sharp.rhs.text)) >= 16  # type: ignore[attr-defined]


def test_pipeline_incomplete_answer() -> None:
    doc = solve(r"\tan x=x", task="solve")
    assert doc["status"] == "full_steps"
    answer = doc["answer"]
    assert answer is not None
    assert answer["complete"] is False
    assert answer["searched"]["latex"] == r"-20 \le x \le 20"
    assert answer["note_key"] == "answer-incomplete"
    assert "-20" in answer["note"]
    assert [c["latex"] for c in doc["conditions"]] == [r"-20 \le x \le 20"]


def test_answer_parses_back() -> None:
    """Item by item, as the corpus reads answers."""
    doc = solve("2^x=x^2", task="solve")
    assert doc["answer"] is not None
    pieces = [p.strip() for p in doc["answer"]["latex"].split(OR_LATEX)]
    back = [parse_latex(p).expr for p in pieces]
    assert [to_latex(b) for b in back] == pieces
    assert " or ".join(to_text(b) for b in back) == "x ~= -0.7667 or x = 2 or x = 4"
    assert doc["answer"]["text"] == "x ~= -0.7667 or x = 2 or x = 4"


def test_sympy_is_not_asked_for_irreducible_quartics() -> None:
    assert _unreadable(_goal("x^4-4x+1=0"), x)
    assert not _unreadable(_goal("x^4-5x^2+6=0"), x)  # (x^2 - 2)(x^2 - 3)
    assert not _unreadable(_goal("x^3-3x+1=0"), x)
    assert not _unreadable(_goal(r"\sin x=x"), x)


def test_the_router_refuses_approx_problems() -> None:
    with pytest.raises(RouteError):
        route(parse_latex(r"x \approx 2").expr, "solve")


# -- the certificate --------------------------------------------------------------------------
def _approx(value: str) -> Expr:
    return Approx(x, Neg(Dec(value[1:])) if value.startswith("-") else Dec(value))


def test_certificate_accepts_and_rejects() -> None:
    goal = _goal("x^3-3x+1=0")
    good = Or((_approx("-1.8794"), _approx("0.3473"), _approx("1.5321")))
    assert same_solutions(goal, good, x, _compare).status is VStatus.NUMERIC
    missing = Or((_approx("-1.8794"), _approx("0.3473")))
    assert same_solutions(goal, missing, x, _compare).status is VStatus.FAILED
    off = Or((_approx("-1.8794"), _approx("0.3474"), _approx("1.5321")))
    assert same_solutions(goal, off, x, _compare).status is VStatus.FAILED


def test_certificate_for_other_equations() -> None:
    goal = _goal(r"\sin x=\frac{x}{10}")
    found, _ = _solved(r"\sin x=\frac{x}{10}")
    assert same_solutions(goal, found, x, _compare).status in OK
    assert isinstance(found, Or)
    without_zero = Or(tuple(i for i in found.items if not isinstance(i, Eq)))
    check = same_solutions(goal, without_zero, x, _compare)
    assert check.status is VStatus.FAILED and "missing" in check.method


def test_certificate_needs_the_window_for_tan() -> None:
    goal = _goal(r"\tan x=x")
    found, steps = _solved(r"\tan x=x")
    assert same_solutions(goal, found, x, _compare).status is VStatus.UNKNOWN
    window = derivation_conditions(steps)
    assert same_solutions(goal, found, x, _compare, window).status is VStatus.NUMERIC


def test_a_failure_is_not_claimed_under_other_conditions() -> None:
    """A missing root may be one that a condition the search does not read
    excludes: the verdict is then unknown, not failed."""
    goal = _goal("x^5-x-1=0")
    wrong = _approx("1.5")
    assert numeric_certificate(goal, wrong, x, _compare, ()).status is VStatus.FAILED  # type: ignore[union-attr]
    other = (parse_latex(r"x \ne 3").expr,)
    found = numeric_certificate(goal, wrong, x, _compare, other)
    assert found is not None and found.status is VStatus.UNKNOWN


def test_bracketed_statement() -> None:
    goal = _goal("x^3-3x+1=0")
    inside = Interval(parse_latex("0").expr, parse_latex("1").expr, True, True)
    one = In(x, inside)
    from incal.ir.nodes import And  # noqa: PLC0415 - only here

    bracketed = And((goal, one))
    # the equation has roots outside (0, 1): not the same solutions
    assert same_solutions(goal, bracketed, x, _compare).status is VStatus.FAILED
    window = (Le(parse_latex("0").expr, x), Le(x, parse_latex("1").expr))
    assert same_solutions(goal, bracketed, x, _compare, window).status is VStatus.PASSED


# -- interval arithmetic and the differentiator --------------------------------------------------
FUNCTIONS = [
    r"x^3-2x",
    r"e^{x}\sin x",
    r"\ln(x^2+1)",
    r"\frac{x}{x^2+1}",
    r"\sqrt{x^2+1}",
    r"\tan x",
    r"\arctan x",
    r"x^x",
    r"2^{x}",
    r"\cos(x^2)",
    r"\sqrt[3]{x}",
]


@pytest.mark.parametrize("latex", FUNCTIONS)
def test_derivative_matches_mpmath(latex: str) -> None:
    e = parse_latex(latex).expr
    f = sympy.lambdify(X, to_sympy(e), "mpmath")
    d = derivative(e, x)
    g = sympy.lambdify(X, to_sympy(d), "mpmath")
    with mpmath.workdps(30):
        for point in ("0.3", "0.7", "1.3", "2.1"):
            p = mpmath.mpf(point)
            assert abs(g(p) - mpmath.diff(f, p)) < mpmath.mpf(10) ** -15, point


@pytest.mark.parametrize("latex", FUNCTIONS)
def test_enclosures_contain_the_value(latex: str) -> None:
    e = parse_latex(latex).expr
    f = sympy.lambdify(X, to_sympy(e), "mpmath")
    with precision():
        for lo, hi in ((Fraction(3, 10), Fraction(7, 10)), (Fraction(1), Fraction(11, 10))):
            found = enclose(e, x, box(lo, hi))
            assert found is not None
            with mpmath.workdps(30):
                for t in (lo, (lo + hi) / 2, hi):
                    v = f(mpmath.mpf(t.numerator) / t.denominator)
                    assert found.a - mpmath.mpf(10) ** -25 <= v <= found.b + mpmath.mpf(10) ** -25


def test_scanner_finds_the_roots_of_cos() -> None:
    """``\\cos x`` on ``[0, 10]``: the roots ``π/2, 3π/2, 5π/2`` (SymPy)."""
    e = parse_latex(r"\cos x").expr
    with precision():
        pieces = Scanner(e, x, ()).scan(Fraction(0), Fraction(10), ())
    ones = [p for p in pieces if p.kind == "one"]
    roots = [r for r in sympy.solveset(sympy.cos(X), X, sympy.Interval(0, 10))]
    assert len(ones) == len(roots) == 3
    for p, r in zip(ones, sorted(roots, key=float), strict=True):
        assert p.lo < Fraction(float(r)) < p.hi


def test_rounding_helpers() -> None:
    assert decimals_for(Fraction(1), Fraction(2)) == 4
    assert decimals_for(Fraction(1, 10**4), Fraction(2, 10**4)) == 7
    assert rounded(Fraction(25, 1000), 2) == Fraction(3, 100)
    assert rounded(Fraction(-25, 1000), 2) == Fraction(-3, 100)
    assert decimal_text(Fraction(251, 1000), 4) == "0.2510"
