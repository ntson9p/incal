r"""Series with a letter besides the index (work package P5.4): the
certificates reject wrong answers, and the answers around the main one. The
textbook list with values of SymPy and mpmath is
``tests/unit/test_power_series_list.py``."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import replace
from typing import Any

import mpmath
import pytest

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, neg, num
from incal.ir.nodes import (
    And,
    Claim,
    Expr,
    Frac,
    Int,
    Le,
    Lt,
    Mul,
    Ne,
    Sum,
    Sym,
    Tuple,
)
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_power import sum_as_function, variable_of, where_it_converges
from incal.pipeline_series import _integral_solver, _number
from incal.verify.check import worst_status
from incal.verify.evaluate import mp_value
from incal.verify.power_series import check_region, claims_of, conditions_on_letters, read_powers
from incal.verify.series_functions import Domain, verify_functions

X = Sym("x")
GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def series(term: str, first: int = 1) -> Sum:
    e = parse_latex(rf"\sum_{{n={first}}}^{{\infty}} \left({term}\right)").expr
    assert isinstance(e, Sum)
    return e


def region(s: Sum) -> Any:
    ctx = Context(variable=X)
    found = where_it_converges(s, X, ctx, _integral_solver(ctx))
    assert found is not None
    return found[0]


# -- the certificate for the region --------------------------------------------------------------
def with_where(answer: Expr, where: Expr) -> Expr:
    claims = claims_of(answer)
    said = Claim("converges_for", (where,))
    radius = claims.get("radius")
    return said if radius is None else Tuple((said, radius), answer.meta)


def wrong_regions(answer: Expr) -> Iterable[Expr]:
    """The other choices of ``<`` and ``\\le``, and other ends."""
    (where,) = claims_of(answer)["converges_for"].items
    assert isinstance(where, And)
    low, high = where.items
    for a in (Lt, Le):
        for b in (Lt, Le):
            other = And((a(low.lhs, low.rhs), b(high.lhs, high.rhs)))  # type: ignore[attr-defined]
            if other != where:
                yield with_where(answer, other)
    wider = add(high.rhs, num(1) if high.rhs == Int(1) else Frac(Int(1), Int(9)))  # type: ignore[attr-defined]
    yield with_where(answer, And((low, type(high)(high.lhs, wider))))  # type: ignore[attr-defined, call-arg]
    narrower = add(low.lhs, Frac(Int(1), Int(9)))  # type: ignore[attr-defined]
    yield with_where(answer, And((type(low)(narrower, low.rhs), high)))  # type: ignore[attr-defined, call-arg]


INTERVALS = [
    r"\frac{x^n}{n}",
    r"\frac{(-1)^n x^n}{n}",
    r"\frac{x^n}{n^2}",
    r"n x^n",
    r"\frac{(x-2)^n}{n 3^n}",
    r"\frac{(3-2x)^n}{\sqrt{n}}",
    r"\frac{n^n}{n!} x^n",
    r"\frac{(n!)^2}{(2n)!} x^n",
    r"\frac{x^{2n}}{4^n n}",
    r"\frac{x^{3n}}{8^n n}",
    r"\binom{-1/2}{n} x^n",
    r"\frac{x^n}{\ln(n+1)}",
]


@pytest.mark.parametrize("term", INTERVALS)
def test_another_interval_is_rejected(term: str) -> None:
    s = series(term)
    answer = region(s).result
    assert check_region(s, answer, X).status in GOOD
    seen = 0
    for wrong in wrong_regions(answer):
        found = check_region(s, wrong, X)
        assert found.status is VStatus.FAILED, (wrong, found)
        seen += 1
    assert seen == 5


@pytest.mark.parametrize("term", INTERVALS[:6])
def test_another_radius_is_rejected(term: str) -> None:
    s = series(term)
    answer = region(s).result
    claims = claims_of(answer)
    (r,) = claims["radius"].items
    for other in (Mul((Int(2), r)), Frac(r, Int(2)), add(r, Frac(Int(1), Int(100)))):
        wrong = Tuple((claims["converges_for"], Claim("radius", (other,))), answer.meta)
        assert check_region(s, wrong, X).status is VStatus.FAILED


@pytest.mark.parametrize(
    ("term", "wrong"),
    [
        (r"\frac{x^n}{n!}", Claim("converges_only", (parse_latex("x=0").expr,))),
        (r"\frac{x^n}{n!}", Claim("converges_for", (parse_latex("-1<x<1").expr,))),
        (r"n! x^n", Claim("converges_everywhere", (X,))),
        (r"n! x^n", Claim("converges_for", (parse_latex("-1<x<1").expr,))),
        (r"n! (x-1)^n", Claim("converges_only", (parse_latex("x=0").expr,))),
        (r"\frac{x^n}{n}", Claim("converges_everywhere", (X,))),
        (r"\frac{1}{x^n}", Claim("converges_for", (parse_latex("-1<x<1").expr,))),
        (r"(\ln x)^n", Claim("converges_for", (parse_latex("0<x<e").expr,))),
        (r"x(1-x)^n", Claim("converges_for", (parse_latex("0<x<2").expr,))),
    ],
)
def test_a_wrong_claim_is_rejected(term: str, wrong: Expr) -> None:
    assert check_region(series(term), wrong, X).status is VStatus.FAILED


def test_the_radius_of_a_series_that_always_converges_is_not_a_number() -> None:
    everywhere = Claim("converges_everywhere", (X,))
    wrong = Tuple((everywhere, Claim("radius", (Int(5),))), region(series("x^n")).result.meta)
    assert check_region(series(r"\frac{x^n}{n!}"), wrong, X).status is VStatus.FAILED


# -- the certificate for the function -------------------------------------------------------------
FUNCTIONS = [
    (r"x^n", 0),
    (r"n x^n", 1),
    (r"\frac{x^n}{n}", 1),
    (r"\frac{x^n}{n!}", 0),
    (r"\frac{(-1)^n x^{2n+1}}{2n+1}", 0),
    (r"\frac{(-1)^n x^{2n}}{(2n)!}", 0),
    (r"\binom{2n}{n} x^n", 0),
    (r"\frac{(x-2)^n}{n 3^n}", 1),
]


def function(s: Sum) -> tuple[Any, Expr]:
    """The verified solution, and the set in it."""
    ctx = Context(variable=X)
    found = sum_as_function(region(s), X, ctx, _integral_solver(ctx), lambda t: _number(t, ctx))
    assert found is not None
    claim = claims_of(region(s).result)
    if "converges_everywhere" in claim:
        return found, parse_latex("-6 \\le x \\le 6").expr
    return found, claim["converges_for"].items[0]


@pytest.mark.parametrize(("term", "first"), FUNCTIONS)
def test_another_function_is_rejected(term: str, first: int) -> None:
    s = series(term, first)
    found, where = function(s)
    assert found.status.status in GOOD
    d = replace(found.d, steps=found.d.steps[1:])
    domain = Domain(X, where)
    assert worst_status(verify_functions(d, domain).steps) in GOOD
    end = d.steps[-1]
    tiny = Frac(Int(1), Int(10**6))
    for wrong in (neg(end.after), add(end.after, Mul((tiny, X))), add(end.after, tiny)):
        steps = (*d.steps[:-1], replace(end, after=wrong))
        checked = verify_functions(replace(d, steps=steps, result=wrong), domain)
        assert worst_status(checked.steps) is VStatus.FAILED, wrong


def test_the_function_is_not_confirmed_where_the_series_diverges() -> None:
    s = series("x^n", 0)
    found, _where = function(s)
    d = replace(found.d, steps=found.d.steps[1:])
    for claimed in ("-2<x<1", r"-1 \le x<1", "-1<x<3"):
        domain = Domain(X, parse_latex(claimed).expr)
        assert worst_status(verify_functions(d, domain).steps) not in GOOD


# -- the answers ----------------------------------------------------------------------------------
def answer(latex: str, task: str = "auto") -> Any:
    doc = solve(latex, task=task)
    assert doc["status"] == "full_steps", doc.get("error")
    return doc


def at(latex: str, x: float) -> Any:
    return mp_value(parse_latex(latex).expr, {X: mpmath.mpf(x)})


def total(term: Any, first: int = 0) -> Any:
    return mpmath.nsum(term, [first, mpmath.inf])


def test_two_formulas_for_the_signs_of_the_letter() -> None:
    doc = answer(r"\sum_{n=0}^{\infty} \frac{x^n}{(2n)!}")
    assert [c["latex"] for c in doc["conditions"]] == [r"x \ge 0"]
    found = at(doc["answer"]["latex"], 2.5)
    assert abs(found - total(lambda n: mpmath.mpf(2.5) ** n / mpmath.factorial(2 * n))) < 1e-14
    note = doc["answer"]["note"]
    assert "x < 0" in note
    other = note.rpartition(r"is \(")[2].partition(r"\)")[0]
    expected = total(lambda n: mpmath.mpf(-2.5) ** n / mpmath.factorial(2 * n))
    assert abs(at(other, -2.5) - expected) < 1e-14


@pytest.mark.parametrize(
    ("latex", "left_out", "term", "first"),
    [
        (r"\sum_{n=0}^{\infty} \frac{x^n}{n+1}", 0, lambda n, x: x**n / (n + 1), 0),
        (r"\sum_{n=0}^{\infty} \frac{x^2}{(1+x^2)^n}", 0, lambda n, x: x * x / (1 + x * x) ** n, 0),
        (r"\sum_{n=1}^{\infty} \frac{x^n}{n(n+1)}", 1, lambda n, x: x**n / (n * (n + 1)), 1),
    ],
)
def test_the_value_where_the_formula_has_none_is_given_next_to_it(
    latex: str, left_out: int, term: Any, first: int
) -> None:
    doc = answer(latex)
    conditions = " ".join(c["latex"] for c in doc["conditions"])
    x = mpmath.mpf(1) / 2
    assert abs(at(doc["answer"]["latex"], 0.5) - total(lambda n: term(n, x), first)) < 1e-12
    note = doc["answer"]["note"]
    assert f"x = {left_out}" in note
    if left_out == 0:
        assert rf"x \neq {left_out}" in conditions
    value = note.partition(rf"x = {left_out}\)")[2].partition(r"is \(")[2].partition(r"\)")[0]
    here = total(lambda n: term(n, mpmath.mpf(left_out)), first)
    assert abs(at(value, 0) - here) < 1e-9


def test_the_zeroth_power_of_zero_is_named() -> None:
    notes = answer(r"\sum_{n=0}^{\infty} (x-3)^n")["assumptions"]
    assert [n["id"] for n in notes] == ["series-center-power"]
    assert "x - 3" in notes[0]["message"]
    assert answer(r"\sum_{n=1}^{\infty} (x-3)^n")["assumptions"] == []


def test_the_condition_on_a_letter() -> None:
    doc = answer(r"\sum_{n=0}^{\infty} \frac{(\ln a)^n}{n!} x^n")
    assert [c["latex"] for c in doc["conditions"]] == ["a > 0"]
    assert doc["answer"]["latex"] == "a^{x}"


@pytest.mark.parametrize(
    ("latex", "reason"),
    [
        (r"\sum_{n=0}^{\infty} (xy)^n", "series-which-letter"),
        (r"\sum_{n=0}^{\infty} \frac{x^n}{y^n}", "series-which-letter"),
        (r"\sum_{n=1}^{\infty} \frac{\cos(nx)}{n}", "series-letters-unknown"),
        (r"\sum_{n=0}^{\infty} \frac{x^n}{n}", "series-undefined-term"),
        (r"\sum_{n=1}^{\infty} \frac{x^n}{n-3}", "series-undefined-term"),
        (r"\sum_{n=m}^{\infty} x^n", "series-not-yet"),
    ],
)
@pytest.mark.parametrize("task", ["auto", "convergence"])
def test_no_answer_with_a_reason(latex: str, reason: str, task: str) -> None:
    doc = solve(latex, task=task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == reason


def test_without_a_formula_the_answer_is_where_the_series_converges() -> None:
    latex = r"\sum_{n=1}^{\infty} \frac{x^n}{n^2}"
    assert solve(latex)["answer"] == solve(latex, task="convergence")["answer"]


def test_an_index_is_not_a_condition() -> None:
    doc = answer(r"\sum_{n=1}^{\infty} \left(\sum_{k=1}^{n} k\right) x^n")
    assert [c["latex"] for c in doc["conditions"]] == ["-1 < x < 1"]


# -- reading the term ----------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("term", "letter"),
    [
        (r"a^n x^n", "x"),
        (r"\frac{(x-a)^n}{b^n}", "x"),
        (r"a r^n", "r"),
        (r"\frac{(kt)^n}{n!}", "t"),
        (r"\frac{s^n}{n}", "s"),
        (r"(xy)^n", None),
    ],
)
def test_which_letter_is_the_variable(term: str, letter: str | None) -> None:
    s = series(term)
    letters = {e for e in s.expr.free_symbols() if e != s.var}
    found = variable_of(s, letters)
    assert (None if found is None else found.name) == letter


@pytest.mark.parametrize(
    ("term", "conditions"),
    [
        (r"\frac{(\ln a)^n}{n!} x^n", ["a > 0"]),
        (r"\frac{x^n}{a^n}", ["a != 0"]),
        (r"\frac{x^n}{n}", []),
    ],
)
def test_conditions_on_the_other_letters(term: str, conditions: list[str]) -> None:
    found = conditions_on_letters(series(term), X)
    assert [f"{c.lhs.name} {'!=' if isinstance(c, Ne) else '>'} 0" for c in found] == conditions  # type: ignore[attr-defined]


@pytest.mark.parametrize(
    "term",
    [
        r"\frac{3 x^{2n+1}}{5^{n+2} n}",
        r"\frac{(2x-1)^n}{(-3)^{n-1} n!}",
        r"\left(\frac{x-1}{x+1}\right)^n n^2",
        r"\frac{e^{-nx} x^2}{\sqrt{n}}",
        r"2^{2n-1} (x+4)^{3n} \binom{2n}{n}",
    ],
)
def test_the_parts_of_a_term_multiply_to_the_term(term: str) -> None:
    s = series(term)
    p = read_powers(s.expr, s.var)
    assert p is not None
    assert p.c.free_of(X)
    assert p.front.free_of(s.var)
    assert p.base.free_of(s.var)
    with mpmath.workdps(30):
        for n in (1, 2, 5, 8):
            for x in (mpmath.mpf(3) / 7, mpmath.mpf(9) / 4):
                front, c, ratio, base = (
                    mp_value(e, {X: x, s.var: mpmath.mpf(n)})
                    for e in (p.front, p.c, p.ratio, p.base)
                )
                a = mp_value(s.expr, {X: x, s.var: mpmath.mpf(n)})
                assert abs(front * c * (ratio * base) ** n - a) < mpmath.mpf(10) ** -20 * abs(a)
