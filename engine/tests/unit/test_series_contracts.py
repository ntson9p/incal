"""P5.0 contracts (ADR-0019): sums, products, factorials and binomials in
the IR, the parser, the printers, the evaluator and the SymPy adapter; the
claims about convergence and expansions; the routing of ``convergence``,
``taylor`` and ``series``; and the pipeline's answer while they have no
solver."""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import (
    COMBINATORIAL,
    KNOWN_FUNCTIONS,
    SPECIAL_FUNCTIONS,
    Add,
    Apply,
    Claim,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Le,
    Limit,
    Meta,
    Mul,
    Neg,
    Pow,
    Product,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.subst import substitute
from incal.oracle.sympy_adapter import from_sympy, to_sympy
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.present.text import to_text
from incal.router import TASKS, Problem, RouteError, route
from incal.router import series as routing
from incal.verify import equivalent
from incal.verify.evaluate import MAX_FACTORIAL, MAX_TERMS, exact_value, mp_value
from incal.verify.limits import WITNESS_INDEX, witnessed_no_limit

x = Sym("x")
k, n = Sym("k", Domain.INTEGER), Sym("n", Domain.INTEGER)
INF = Const(ConstKind.INF)
E = Const(ConstKind.E)
SQUARES = Sum(Pow(k, Int(2)), k, Int(1), n)


def _factorial(a: Expr) -> Expr:
    return Apply("factorial", (a,))


def _binomial(a: Expr, b: Expr) -> Expr:
    return Apply("binomial", (a, b))


# -- the IR ------------------------------------------------------------------------
def test_the_index_is_a_whole_number() -> None:
    with pytest.raises(ValueError, match="whole number"):
        Sum(x, x, Int(1), Int(3))
    with pytest.raises(TypeError):
        SQUARES.rebuild((k, Int(1), Int(1), n))
    assert SQUARES.rebuild(SQUARES.children()) == SQUARES
    assert Product(*SQUARES.children()) != SQUARES  # type: ignore[arg-type]
    assert Sum(k, k, Int(1), INF).is_infinite and not SQUARES.is_infinite


def test_the_index_is_bound() -> None:
    assert substitute(SQUARES, {n: Int(4)}) == Sum(Pow(k, Int(2)), k, Int(1), Int(4))
    assert substitute(SQUARES, {k: Int(4)}) == SQUARES
    # the bounds stand outside: \sum_{k=1}^{k} k only replaces the upper k
    odd = Sum(k, k, Int(1), k)
    assert substitute(odd, {k: Int(4)}) == Sum(k, k, Int(1), Int(4))
    # the same for \int_0^x x\,dx, whose upper bound is the outer x
    area = Integral(x, x, Int(0), x)
    assert substitute(area, {x: Int(2)}) == Integral(x, x, Int(0), Int(2))


def test_factorials_are_not_named_functions() -> None:
    assert COMBINATORIAL <= KNOWN_FUNCTIONS
    assert not COMBINATORIAL & SPECIAL_FUNCTIONS
    for source in (
        r"\factorial(3)",
        r"\operatorname{factorial}(3)",
        r"\operatorname{binomial}(3,2)",
    ):
        with pytest.raises(ParseError):
            parse_latex(source)
    with pytest.raises(ValueError, match="argument"):
        Apply("binomial", (n,))


# -- claims ------------------------------------------------------------------------
SERIES = Sum(Frac(Pow(x, n), _factorial(n)), n, Int(0), INF)


@pytest.mark.parametrize(
    ("claim", "latex", "text"),
    [
        (Claim("converges_absolutely", ()), r"\text{converges absolutely}", "converges absolutely"),
        (
            Claim("converges_conditionally", ()),
            r"\text{converges conditionally}",
            "converges conditionally",
        ),
        (Claim("converges", ()), r"\text{converges}", "converges"),
        (Claim("diverges", ()), r"\text{diverges}", "diverges"),
        (
            Claim("converges_for", (Le(Neg(Int(1)), x),)),
            r"\text{converges for } -1 \le x",
            "converges for -1 <= x",
        ),
        (
            Claim("converges_everywhere", (x,)),
            r"\text{converges for all } x",
            "converges for all x",
        ),
        (
            Claim("converges_only", (Eq(x, Int(0)),)),
            r"\text{converges only for } x = 0",
            "converges only for x = 0",
        ),
        (
            Claim("radius", (Int(1),)),
            r"\text{radius of convergence: } 1",
            "radius of convergence: 1",
        ),
        (Claim("valid_everywhere", (x,)), r"\text{for all } x", "for all x"),
        (Claim("valid_for", (Le(x, Int(1)),)), r"\text{for } x \le 1", "for x <= 1"),
        (
            Claim("expansion", (Pow(E, x), SERIES, Add((Int(1), x)))),
            r"e^{x} = \sum_{n=0}^{\infty} \frac{x^{n}}{n!} = 1 + x + \cdots",
            "e^x = sum(x^n/n!, n, 0, oo) = 1 + x + ...",
        ),
        (
            Claim("expansion", (Frac(Int(1), x), Frac(Int(1), x))),
            r"\frac{1}{x} = \frac{1}{x} + \cdots",
            "1/x = 1/x + ...",
        ),
        (Claim("from_right", (x, Int(0))), "x = 0^{+}", "x = 0+"),
        (Claim("from_left", (x, Frac(Int(1), Int(2)))), r"x = \frac{1}{2}^{-}", "x = (1/2)-"),
    ],
)
def test_claims_about_series_are_printed(claim: Claim, latex: str, text: str) -> None:
    assert to_latex(claim) == latex
    assert to_text(claim) == text
    assert claim.rebuild(claim.children()) == claim


def test_the_parts_of_a_claim_are_checked() -> None:
    with pytest.raises(ValueError, match="lists nothing"):
        Claim("diverges", (x,))
    with pytest.raises(ValueError, match="first terms"):
        Claim("expansion", (x,))


# -- parsing and printing -----------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "latex", "text"),
    [
        (r"\sum_{k=1}^{n} k^2", r"\sum_{k=1}^{n} k^{2}", "sum(k^2, k, 1, n)"),
        (r"\sum^{n}_{k=1} k^2", r"\sum_{k=1}^{n} k^{2}", "sum(k^2, k, 1, n)"),
        (r"\sum\limits_{k=1}^n k", r"\sum_{k=1}^{n} k", "sum(k, k, 1, n)"),
        (r"\sum_{n \ge 1} \frac{1}{n^2}", r"\sum_{n=1}^{\infty} \frac{1}{n^{2}}", None),
        (r"\sum_{1 \le k \le n} k", r"\sum_{k=1}^{n} k", None),
        (r"\prod_{k=1}^{n} \frac{k+1}{k}", None, "product((k + 1)/k, k, 1, n)"),
        # the product after it, \cdot and / included, up to + or -
        (r"\sum_{n=1}^{\infty} n \cdot 2^{-n}", r"\sum_{n=1}^{\infty} n \cdot 2^{-n}", None),
        (r"\sum_{n=1}^{\infty} n/2^n", None, "sum(n/2^n, n, 1, oo)"),
        (r"\sum_{k=1}^{n} k + 1", r"\sum_{k=1}^{n} k + 1", "sum(k, k, 1, n) + 1"),
        (r"\sum_{k=1}^{n} (k + 1)", r"\sum_{k=1}^{n} (k + 1)", "sum(k + 1, k, 1, n)"),
        (
            r"\sum_{n=1}^{\infty} -\frac{1}{n}",
            r"\sum_{n=1}^{\infty} \left(-\frac{1}{n}\right)",
            None,
        ),
        (r"2\sum_{k=1}^{n} k", r"2\sum_{k=1}^{n} k", "2*sum(k, k, 1, n)"),
        (r"\sum_{k=1}^{n} k + \sum_{k=1}^{n} k^2", None, "sum(k, k, 1, n) + sum(k^2, k, 1, n)"),
        (r"\sum_{i=1}^{n}\sum_{j=1}^{i} ij", None, "sum(sum(i*j, j, 1, i), i, 1, n)"),
        (r"\left(\sum_{k=1}^n k\right)^2", None, "sum(k, k, 1, n)^2"),
        (r"\sum_{n=1}^{\infty} \sin \frac{1}{n}", None, "sum(sin(1/n), n, 1, oo)"),
        # i and e are letters when they are an index
        (r"\sum_{i=1}^{n} i^2", r"\sum_{i=1}^{n} i^{2}", None),
        (r"\sum_{e=1}^{3} e", None, "sum(e, e, 1, 3)"),
        # factorials bind before powers and products
        ("n!^2", "(n!)^{2}", "(n!)^2"),
        ("2n!", r"2 \cdot n!", "2*n!"),
        ("(2n)!", "(2n)!", "(2*n)!"),
        ("n(n-1)!", "n(n - 1)!", "n*(n - 1)!"),
        ("-n!", "-n!", "-n!"),
        ("(n!)!", "(n!)!", "(n!)!"),
        ("2^{n!}", "2^{n!}", "2^(n!)"),
        (r"\sin n!", r"\sin(n!)", "sin(n!)"),
        (r"\frac{(n+1)!}{n!}", r"\frac{(n + 1)!}{n!}", "(n + 1)!/n!"),
        (r"(5!)^2x", "(5!)^{2}x", "(5!)^2*x"),
        (r"\binom{n}{k}", r"\binom{n}{k}", "binomial(n, k)"),
        (r"\dbinom n2^2", r"\binom{n}{2}^{2}", "binomial(n, 2)^2"),
        (r"\left(\tbinom{n}{k}+1\right)^2", r"\left(\binom{n}{k} + 1\right)^{2}", None),
    ],
)
def test_sums_and_factorials_are_read_and_printed(
    source: str, latex: str | None, text: str | None
) -> None:
    expr = parse_latex(source).expr
    printed = to_latex(expr)
    if latex is not None:
        assert printed == latex
    if text is not None:
        assert to_text(expr) == text
    assert parse_latex(printed).expr == expr


def test_powers_with_the_function_hint_keep_the_brackets() -> None:
    squared = Pow(_factorial(Int(5)), Int(2), Meta(hints=("fn_power",)))
    assert to_latex(squared) == "(5!)^{2}"
    assert to_latex(Mul((Apply("sin", (x,)), _factorial(n)))) == r"\sin(x) \cdot n!"


@pytest.mark.parametrize(
    ("source", "whole", "real"),
    [
        (r"\sum_{k=1}^{n} kx", "kn", "x"),
        (r"\sum_{k=m}^{2n} ak", "kmn", "a"),
        (r"n! + n + x", "n", "x"),
        (r"\binom{n}{r} p^r", "nr", "p"),
        (r"\lim_{n\to\infty} \frac{n!}{n^n}", "n", ""),
        (r"\lim_{n\to\infty} \frac{1}{n}", "n", ""),
        (r"\lim_{x\to\infty} \frac{1}{x}", "", "x"),
        (r"\lim_{n\to 0} \frac{\sin n}{n}", "", "n"),
        (r"\lim_{n\to-\infty} \frac{1}{n}", "", "n"),
        (r"\lim_{n\to\infty} \int_0^1 x^n\,dx", "n", "x"),
        (r"\lim_{n\to\infty} \frac{d}{dn} n^2", "", "n"),
    ],
)
def test_whole_number_letters(source: str, whole: str, real: str) -> None:
    letters = {s.name: s.domain for _, s in parse_latex(source).expr.walk() if isinstance(s, Sym)}
    assert "".join(sorted(s for s, d in letters.items() if d is Domain.INTEGER)) == whole
    assert "".join(sorted(s for s, d in letters.items() if d is Domain.REAL)) == real


@pytest.mark.parametrize(
    ("source", "key", "span"),
    [
        (r"\sum", "parse-sum-subscript", (0, 4)),
        (r"\sum k", "parse-sum-subscript", (0, 4)),
        (r"\sum_{k} k", "parse-sum-subscript", (5, 8)),
        (r"\sum_{2=k}^{n} k", "parse-sum-subscript", (5, 10)),
        (r"\sum_{k>1} k", "parse-sum-subscript", (5, 10)),
        (r"\prod^{n} k", "parse-sum-subscript", (0, 9)),
        (r"\sum_{k=1} k", "parse-sum-bounds", (0, 10)),
        (r"\sum_{1\le k\le n}^{3} k", "parse-sum-bounds", (0, 22)),
        (r"\sum_{k=1}^{n}", "parse-sum-missing-operand", (0, 14)),
        (r"\sum_{k=1}^{n} + 1", "parse-sum-missing-operand", (0, 14)),
        (r"\sum_{k=1}_{2} k", "parse-double-script", (10, 11)),
        (r"\sum_{k=1}^10 k", "parse-script-needs-braces", (10, 13)),
        (r"\sum_{k=1}^{n} k^2 + k", "parse-sum-scope", (21, 22)),
        (r"k\sum_{k=1}^{n} k", "parse-sum-scope", (0, 1)),
        (r"\sum_{k=1}^{n} k = k", "parse-sum-scope", (19, 20)),
        (r"\sum_{k=1}^{k} k", "parse-sum-scope", (12, 13)),
        (r"\sum_{i=1}^{3} i + i", "parse-sum-scope", (19, 20)),
        (r"2^n!", "parse-factorial-scope", (0, 4)),
        (r"\sin(n)!", "parse-factorial-scope", (0, 8)),
        (r"f(n)!", "parse-factorial-scope", (0, 5)),
        (r"n!!", "parse-unsupported", (0, 3)),
        (r"!", "parse-missing-operand", None),
        (r"\binom{n}", "parse-missing-argument", None),
        (r"\binom{}{k}", "parse-empty-argument", (6, 8)),
        (r"{n \choose k}", "parse-unsupported", (3, 10)),
        (r"1+\frac{1}{2}+\cdots", "parse-unsupported", (14, 20)),
    ],
)
def test_parse_errors(source: str, key: str, span: tuple[int, int] | None) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(source)
    assert err.value.key == key, err.value.message
    if span is not None:
        assert err.value.span == span
    assert err.value.message


def test_a_list_after_a_sum_may_use_the_index_again() -> None:
    # each item of a list is its own expression; the router then refuses this one
    expr = parse_latex(r"\sum_{k=1}^{n} k^2,\ k=4").expr
    assert isinstance(expr, Tuple)


# -- values ------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "value"),
    [
        (r"\sum_{k=1}^{4} k^2", 30),
        (r"\sum_{k=-2}^{2} k^2", 10),
        (r"\sum_{k=1}^{0} k", 0),
        (r"\prod_{k=1}^{0} k", 1),
        (r"\prod_{k=1}^{5} k", 120),
        (r"\sum_{k=1}^{100} (-1)^k k", 50),
        (r"\sum_{i=1}^{3}\sum_{j=1}^{i} ij", 25),
        (r"\sum_{k=0}^{5} \binom{5}{k}", 32),
        (r"0!", 1),
        (r"5!", 120),
        (r"(3!)!", 720),
        (r"\binom{5}{2}", 10),
        (r"\binom{2}{5}", 0),
        (r"\binom{\frac{1}{2}}{2}", Fraction(-1, 8)),
        (r"\binom{-1}{3}", -1),
    ],
)
def test_values_agree_with_sympy(source: str, value: int | Fraction) -> None:
    expr = parse_latex(source).expr
    exact = exact_value(expr, {})
    assert exact == Fraction(value)
    reference = to_sympy(expr).doit()
    assert Fraction(int(reference.p), int(reference.q)) == exact
    numeric = mp_value(expr, {})
    assert numeric is not None
    assert abs(numeric - mpmath.mpf(exact.numerator) / exact.denominator) < 1e-12


@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=5}^{3} k",  # below the empty sum
        r"\sum_{k=1}^{1/2} k",
        rf"\sum_{{k=1}}^{{{MAX_TERMS + 1}}} k",
        r"(-1)!",
        r"(1/2)!",
        r"\binom{3}{-1}",
        r"\binom{3}{1/2}",
        # an infinite sum never has a value here, not even a convergent one
        r"\sum_{n=1}^{\infty} \frac{1}{n^2}",
        r"\sum_{n=1}^{\infty} (-1)^n",
        r"\sum_{n=0}^{\infty} 2^n",
        r"\prod_{n=1}^{\infty} \frac{1}{2}",
    ],
)
def test_no_value(source: str) -> None:
    expr = parse_latex(source).expr
    assert exact_value(expr, {}) is None
    assert mp_value(expr, {}) is None


def test_large_factorials_are_floats() -> None:
    big = Int(MAX_FACTORIAL + 1)
    assert exact_value(_factorial(big), {}) is None
    value = mp_value(_factorial(big), {})
    assert value is not None
    assert abs(value / mpmath.factorial(MAX_FACTORIAL + 1) - 1) < 1e-10


@pytest.mark.parametrize(
    "source",
    [
        r"((9^{64})^{64})^{64}",  # to the 64th: 53 million bits
        r"\prod_{k=1}^{300} (k!)^{64}",
    ],
)
def test_exact_values_do_not_grow_without_bound(source: str) -> None:
    big = parse_latex(source).expr
    assert exact_value(Pow(big, Int(64)), {}) is None
    assert exact_value(Apply("binomial", (big, Int(2000))), {}) is None
    assert mp_value(big, {}) is not None


def test_nested_sums_have_one_bound_for_all_terms() -> None:
    # 600 + 600^2 terms are too many, 100 + 5050 are not; the count starts
    # again for the next value
    too_many = parse_latex(r"\sum_{i=1}^{600} \sum_{j=1}^{600} ij").expr
    assert exact_value(too_many, {}) is None
    assert mp_value(too_many, {}) is None
    fine = parse_latex(r"\sum_{i=1}^{100} \sum_{j=1}^{i} 1").expr
    for _ in range(5):
        assert exact_value(fine, {}) == 5050
        assert mp_value(fine, {}) == 5050


def test_factorials_of_huge_numbers_have_no_value() -> None:
    # (n^n)! at the limit's samples n = 10^{2^k}: found by a random input
    # that ran for minutes
    assert mp_value(_factorial(Pow(Int(10), Int(100))), {}) is not None
    assert mp_value(_factorial(Pow(Int(10), Pow(Int(10), Int(4)))), {}) is None
    limit = parse_latex(r"\lim_{n\to\infty} \sin((n^n)!)").expr
    with mpmath.workdps(50):
        assert mp_value(limit, {}) is None


def test_large_powers_of_numbers_are_exact() -> None:
    x = Sym("x")
    assert exact_value(Pow(Neg(Int(1)), Int(1001)), {}) == -1
    assert exact_value(Pow(Int(2), Int(1001)), {}) == Fraction(2**1001)
    assert exact_value(Pow(Int(2), Int(10**7)), {}) is None  # too many digits
    # with a letter in the base the degree stays small enough for the samples
    assert exact_value(Pow(x, Int(1001)), {x: Fraction(2)}) is None


@pytest.mark.parametrize(
    ("a", "b", "same"),
    [
        (r"\sum_{k=1}^{n} k^2", r"\frac{n(n+1)(2n+1)}{6} + 0 \cdot n!", True),
        (r"\sum_{k=1}^{n} k^2", r"\frac{n(n+1)(2n+3)}{10} + 0 \cdot n!", False),
        (r"\sum_{k=0}^{n} \binom{n}{k}", r"2^n + 0 \cdot n!", True),
        (r"\prod_{k=1}^{n} k", r"n!", True),
        (r"(n+1)!", r"(n+1) n!", True),
        (r"(n+1)!", r"n \cdot n!", False),
        (r"\sum_{k=5}^{n} 1", r"n-4 + 0 \cdot n!", True),
    ],
)
def test_equality_at_whole_numbers(a: str, b: str, same: bool) -> None:
    # 0 n! makes n a whole number on the right side too
    result = equivalent(parse_latex(a).expr, parse_latex(b).expr)
    assert (result.status in (VStatus.PASSED, VStatus.NUMERIC)) is same
    assert (result.status is VStatus.FAILED) is not same


# -- SymPy --------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\sum_{k=1}^{n} k^2",
        r"\sum_{n=1}^{\infty} \frac{1}{n^2}",
        r"\prod_{k=1}^{n} \frac{k+1}{k}",
        r"n!",
        r"\binom{n}{k}",
    ],
)
def test_sympy_round_trip(source: str) -> None:
    expr = parse_latex(source).expr
    assert from_sympy(to_sympy(expr)) == expr


# -- routing -----------------------------------------------------------------------
def _route(source: str, task: str) -> Problem:
    return route(parse_latex(source).expr, task)


def test_the_new_tasks_are_accepted() -> None:
    assert routing.TASKS == ("convergence", "taylor", "series")
    assert set(routing.TASKS) <= set(TASKS)
    assert len(set(TASKS)) == len(TASKS)


@pytest.mark.parametrize(
    ("source", "task", "kind", "variable"),
    [
        (r"\sum_{k=1}^{n} k^2", "auto", "sum", "k"),
        (r"2\sum_{k=1}^{n} k + n", "auto", "sum", "k"),
        (r"\prod_{k=1}^{n} \frac{k+1}{k}", "auto", "sum", "k"),
        (r"\sum_{n=1}^{\infty} \frac{1}{n^2}", "auto", "sum", "n"),
        (r"\sum_{k=5}^{4} k", "auto", "sum", "k"),
        (r"\sum_{n=1}^{\infty} \frac{x^n}{n}", "convergence", "convergence", "n"),
    ],
)
def test_sums_are_routed(source: str, task: str, kind: str, variable: str) -> None:
    p = _route(source, task)
    assert (p.kind, p.task) == (kind, task)
    assert p.variable is not None and p.variable.name == variable
    assert p.goal == parse_latex(source).expr


@pytest.mark.parametrize(
    ("source", "task", "kind", "function", "centre", "degree"),
    [
        (r"e^x", "taylor", "taylor", "e^{x}", "0", None),
        (r"\ln x,\ x=1", "taylor", "taylor", r"\ln x", "1", None),
        (r"\cos x,\ x=0,\ n=4", "taylor", "taylor", r"\cos x", "0", 4),
        (r"\cos x,\ n=0", "taylor", "taylor", r"\cos x", "0", 0),
        (r"f(t)=\sin t,\ t=\frac{\pi}{2}", "taylor", "taylor", r"\sin t", r"\frac{\pi}{2}", None),
        (r"y=\sqrt{x},\ x=4,\ n=2", "taylor", "taylor", r"\sqrt{x}", "4", 2),
        (r"3! x", "taylor", "taylor", r"3! x", "0", None),
        (r"\frac{1}{x(1-x)}", "series", "expansion", r"\frac{1}{x(1 - x)}", "0", None),
        (r"\sqrt{x^2+x},\ x=\infty", "series", "expansion", r"\sqrt{x^{2} + x}", r"\infty", None),
        (r"e^x,\ x=-\infty", "series", "expansion", "e^{x}", r"-\infty", None),
    ],
)
def test_expansions_are_read(  # noqa: PLR0917 - one parameter per column of the table
    source: str, task: str, kind: str, function: str, centre: str, degree: int | None
) -> None:
    p = _route(source, task)
    assert (p.kind, p.task) == (kind, task)
    assert p.expansion is not None and p.function == p.expansion.function
    assert p.expansion.function.body == parse_latex(function).expr
    assert to_latex(p.expansion.centre) == centre
    assert p.expansion.degree == degree
    assert p.shown == parse_latex(source).expr


@pytest.mark.parametrize(
    ("source", "centre", "side", "degree"),
    [
        (r"\sqrt{x},\ x=0^+", "0", "+", None),
        (r"\sqrt{x}, x=0^{-}, n=3", "0", "-", 3),
        (r"f(x)=\frac{1}{x},\ x=\frac{\pi}{2}^+", r"\frac{\pi}{2}", "+", None),
        (r"\frac{1}{x},\ x=-2^-", "-2", "-", None),
        (r"\frac{1}{x},\ x=0", "0", None, None),
        (r"n!", r"\infty", None, None),
        (r"\binom{2n}{n},\ n=\infty", r"\infty", None, None),
    ],
)
def test_the_side_of_a_point_is_read(
    source: str, centre: str, side: str | None, degree: int | None
) -> None:
    p = _route(source, "series")
    assert p.expansion is not None
    found = (to_latex(p.expansion.centre), p.expansion.side, p.expansion.degree)
    assert found == (centre, side, degree)


def test_a_point_with_a_side_is_printed_and_read_again() -> None:
    for source in (r"\sqrt{x},\ x = 0^{+}", r"f(x) = \ln x,\ x = 0^{-},\ n = 3"):
        expr = parse_latex(source).expr
        assert to_latex(expr) == source


@pytest.mark.parametrize("source", ["x=0^+ + 1", "x=2^+3", "0^+=x", "x=0^+=3", "x<0^+", "0^+"])
def test_a_side_belongs_to_the_end_of_a_point(source: str) -> None:
    with pytest.raises(ParseError):
        parse_latex(source)


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"\sum_{k=1}^{n} k^2", "differentiate", "route-sum-task"),
        (r"\sum_{k=1}^{n} k^2", "domain", "route-sum-task"),
        (r"\sum_{k=1}^{n} k = 10", "solve", "route-sum-task"),
        (r"\sum_{k=1}^{n} k = 10", "auto", "route-sum-form"),
        (r"\sum_{k=1}^{n} k^2,\ n=4", "auto", "route-sum-form"),
        (r"\int_0^1 \sum_{n=0}^{3} x^n\,dx", "auto", "route-sum-calculus"),
        (r"\lim_{n\to\infty} \frac{1}{n}\sum_{k=1}^{n} \frac{k}{n}", "auto", "route-sum-calculus"),
        (r"\sum_{k=1/2}^{3} k", "auto", "route-sum-bounds"),
        (r"\sum_{k=1}^{\pi} k", "auto", "route-sum-bounds"),
        (r"\sum_{k=-\infty}^{3} k", "auto", "route-sum-bounds"),
        (r"\sum_{k=1}^{-\infty} k", "auto", "route-sum-bounds"),
        (r"\sum_{k=5}^{3} k", "auto", "route-sum-order"),
        (r"\frac{1}{n^2}", "convergence", "route-convergence-form"),
        (r"\sum_{n=1}^{5} n", "convergence", "route-convergence-form"),
        (r"2\sum_{n=1}^{\infty} n", "convergence", "route-convergence-form"),
        (r"\prod_{n=1}^{5} n", "convergence", "route-convergence-form"),
        (
            r"\sum_{n=1}^{\infty} \sum_{k=1}^{\infty} \frac{1}{2^{n+k}}",
            "convergence",
            "route-convergence-form",
        ),
        (r"\sum_{n=1}^{\infty} \int_0^1 x^n\,dx", "convergence", "route-sum-calculus"),
        (r"\sum_{n=0}^{3} x^n", "taylor", "route-taylor-form"),
        (r"n!", "taylor", "route-taylor-form"),
        (r"\cos x,\ 5", "taylor", "route-taylor-form"),
        (r"\cos x,\ x=0,\ x=1", "taylor", "route-taylor-form"),
        (r"\cos x,\ m=4", "taylor", "route-taylor-form"),
        (r"ax", "taylor", "route-taylor-variables"),
        (r"f(x)=ax", "series", "route-taylor-variables"),
        (r"\cos x,\ x=a", "taylor", "route-taylor-centre"),
        (r"\cos x,\ x=\infty", "taylor", "route-taylor-centre"),
        (r"\sqrt{x},\ x=0^+", "taylor", "route-taylor-side"),
        (r"\sqrt{x},\ x=\infty^+", "series", "route-taylor-centre"),
        (r"\sqrt{x},\ x=0^+,\ x=1", "series", "route-taylor-form"),
        (r"\sqrt{x},\ y=0^+", "series", "route-taylor-form"),
        (r"\sqrt{x},\ x=0^+", "auto", "route-claim-input"),
        (r"x=0^+", "solve", "route-claim-input"),
        (r"n!,\ n=2", "series", "route-series-whole"),
        (r"\binom{x}{2},\ x=0^+", "series", "route-series-whole"),
        (r"\cos x,\ x=\infty+1", "series", "route-taylor-centre"),
        (r"\cos x,\ x=0,\ n=21", "taylor", "route-taylor-degree"),
        (r"\cos x,\ x=0,\ n=-1", "taylor", "route-taylor-degree"),
        (r"\cos x,\ x=0,\ n=\frac{1}{2}", "taylor", "route-taylor-degree"),
        (r"x^2=1", "taylor", "route-function-form"),
        (r"x\cdot n!", "auto", "route-whole-number"),
        (r"n!", "differentiate", "route-whole-number"),
        (r"n!=120", "auto", "route-whole-number"),
        (r"\frac{d}{dn} n!", "auto", "route-whole-number"),
        (r"\binom{n}{2}", "domain", "route-whole-number"),
        (r"\lim_{n\to 3} n!", "auto", "route-sequence-limit"),
        (r"\lim_{n\to -\infty} n!", "limit", "route-sequence-limit"),
    ],
)
def test_route_errors(source: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        _route(source, task)
    assert err.value.key == key
    assert key in load_bundle("en").messages


# -- the pipeline ------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "value"),
    [
        (r"\lim_{n\to\infty} \frac{n!}{n^n}", "0"),
        (r"\lim_{n\to\infty} \frac{n!}{2^n}", r"\infty"),
        (r"\lim_{n\to\infty} \frac{(n+1)!}{n \cdot n!}", "1"),
    ],
)
def test_limits_with_factorials_are_right_or_unsolved(source: str, value: str) -> None:
    doc = solve(source)
    if doc["answer"] is not None:
        assert doc["answer"]["latex"] == value


@pytest.mark.parametrize(
    "source",
    [
        r"\lim_{n\to\infty} \cos(\pi n!)",  # 1: every term from n = 2 on is 1
    ],
)
def test_no_limit_over_the_reals_does_not_decide_a_sequence(source: str) -> None:
    # SymPy and the steps look at real n, where \cos(\pi n!) oscillates
    doc = solve(source)
    assert doc["status"] == "unsolved" and doc["answer"] is None


def test_limit_of_a_constant_is_evaluated_once() -> None:
    # \binom{\ln k}{\sin n} has no value: every stage was tried at every precision
    constant = parse_latex(r"\lim_{x\to 0} \binom{5}{2}").expr
    with mpmath.workdps(50):
        assert mp_value(constant, {}) == 10


@pytest.mark.parametrize(
    ("source", "value"),
    [
        (r"\lim_{n\to\infty} (-1)^n n^0 0!", None),
        (r"\lim_{n\to\infty} \binom{n}{0} \sin(\pi n)", 0),
        (r"\lim_{n\to\infty} \binom{n}{0} \cos(2\pi n)", 1),
        (r"\lim_{n\to\infty} \binom{n}{0} \cos(\frac{2\pi n}{3})", None),
        (r"\lim_{n\to\infty} \frac{(-1)^n}{n!}", 0),
        (r"\lim_{n\to 3} n!", None),
    ],
)
def test_numerical_limits_of_sequences(source: str, value: int | None) -> None:
    limit = parse_latex(source).expr
    assert isinstance(limit, Limit)
    whole = Limit(substitute(limit.expr, {Sym("n"): n}), n, limit.point)
    with mpmath.workdps(50):  # as the verifier: a limit needs more than 20 digits
        found = mp_value(whole, {})
    if value is None:
        assert found is None
    else:
        assert found is not None and abs(found - value) < 1e-10


def test_real_witnesses_do_not_decide_a_sequence() -> None:
    k_ = WITNESS_INDEX
    pi = Const(ConstKind.PI)
    witnesses = (
        ("a_k", Mul((Int(2), pi, k_))),
        ("b_k", Add((pi, Mul((Int(2), pi, k_))))),
    )
    real = Limit(Apply("cos", (x,)), x, INF)
    whole = Limit(Apply("cos", (n,)), n, INF)
    assert witnessed_no_limit(real, witnesses).status is VStatus.NUMERIC
    assert witnessed_no_limit(whole, witnesses).status is VStatus.UNKNOWN
