r"""The certificate of finite sums and products (incal.verify.sums): what is
proven, what is only compared, and above all what is refused. The true
equalities are textbook identities; every one is also added up here term by
term, so no expected value rests on the certificate itself."""

from __future__ import annotations

from fractions import Fraction

import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Domain, Expr, Ge, Int, Ne, Sym
from incal.ir.subst import substitute
from incal.parse import parse_latex
from incal.verify import equivalent
from incal.verify.evaluate import exact_value
from incal.verify.sums import compared, has_open_sum, proven

WHOLE = {name: Sym(name, Domain.INTEGER) for name in "nmkijr"}
n, m = WHOLE["n"], WHOLE["m"]
LATE = "".join(f"(n-{i})" for i in range(1, 13))
"""Zero for n = 1, …, 12: what a comparison of small values cannot see."""


def _read(source: str, whole: str = "nmkij") -> Expr:
    e = parse_latex(source).expr
    return substitute(e, {Sym(c): WHOLE[c] for c in whole})


PROVEN = [
    # one sum and its closed form
    (r"\sum_{k=1}^{n} k", r"\frac{n(n+1)}{2}"),
    (r"\sum_{k=1}^{n} k^2", r"\frac{n(n+1)(2n+1)}{6}"),
    (r"\sum_{k=0}^{n} 2^k", r"2^{n+1}-1"),
    (r"\sum_{k=1}^{n} \frac{1}{k(k+1)}", r"\frac{n}{n+1}"),
    (r"\sum_{k=1}^{n} k\cdot k!", r"(n+1)!-1"),
    (r"\sum_{k=1}^{n} (-1)^k k", r"\frac{(-1)^n(2n+1)-1}{4}"),
    (r"\sum_{k=1}^{n} \frac{1}{k(k+2)}", r"\frac{3}{4}-\frac{1}{2(n+1)}-\frac{1}{2(n+2)}"),
    # other bounds
    (r"\sum_{k=m}^{n} k", r"\frac{(n-m+1)(n+m)}{2}"),
    (r"\sum_{k=1}^{2n} k", r"n(2n+1)"),
    (r"\sum_{k=n}^{2n} k", r"\frac{3n(n+1)}{2}"),
    (r"\sum_{k=1}^{n-1} k", r"\frac{n(n-1)}{2}"),
    (r"\sum_{k=1}^{n^2} k", r"\frac{n^2(n^2+1)}{2}"),
    (r"\sum_{k=15}^{n} k", r"\frac{n(n+1)}{2}-105"),
    # products
    (r"\prod_{k=1}^{n} k", "n!"),
    (r"\prod_{k=1}^{n} \frac{k+1}{k}", "n+1"),
    (r"\prod_{k=2}^{n} (1-\frac{1}{k^2})", r"\frac{n+1}{2n}"),
    (r"\prod_{k=1}^{n} (2k)", r"2^n n!"),
    # letters that are no bounds
    (r"\sum_{k=0}^{n} x^k", r"\frac{1-x^{n+1}}{1-x}"),
    (r"\prod_{k=1}^{n} x^k", r"x^{\sum_{k=1}^{n} k}"),
    # a factor in front that changes with n, but is never 0
    (r"\frac{1}{n^2}\sum_{k=1}^{n} k", r"\frac{n+1}{2n}"),
    (r"(n+3)\sum_{k=1}^{n} k", r"\frac{n(n+1)(n+3)}{2}"),
    # sums on both sides
    (r"\sum_{k=1}^{n} (3k^2-2k)", r"3\sum_{k=1}^{n} k^2-2\sum_{k=1}^{n} k"),
    (r"3\sum_{k=1}^{n} k^2-2\sum_{k=1}^{n} k", r"\frac{n(n+1)(2n+1)}{2}-2\sum_{k=1}^{n} k"),
    (r"\sum_{k=1}^{n} nk", r"n\sum_{k=1}^{n} k"),
    (r"\sum_{k=2}^{n+1} (k-1)", r"\sum_{k=1}^{n} k"),
    (r"\sum_{k=5}^{n} k^2", r"\sum_{k=1}^{n} k^2-30"),
    (r"2\sum_{k=1}^{n} \frac{1}{k}+\sum_{k=1}^{n} \frac{1}{k}", r"3\sum_{k=1}^{n} \frac{1}{k}"),
    # a sum in a sum
    (r"\sum_{i=1}^{n}\sum_{j=1}^{i} j", r"\sum_{i=1}^{n} \frac{i(i+1)}{2}"),
    (r"\sum_{i=1}^{n}\sum_{j=1}^{i} j", r"\frac{n(n+1)(n+2)}{6}"),
]


def _agree(a: Expr, b: Expr) -> bool:
    """The two sides at whole values of the letters, added up exactly (some
    have no terms or very long fractions there; most are compared)."""
    pairs = [
        (exact_value(a, env), exact_value(b, env))
        for i in range(1, 21)
        for env in ({n: Fraction(i), m: Fraction(i // 2 + 1), Sym("x"): Fraction(i, 23)},)
    ]
    known = [(u, v) for u, v in pairs if u is not None and v is not None]
    return len(known) >= 6 and all(u == v for u, v in known)


@pytest.mark.parametrize(("a", "b"), PROVEN)
def test_identities_are_proven(a: str, b: str) -> None:
    lhs, rhs = _read(a), _read(b)
    assert _agree(lhs, rhs)
    v = equivalent(lhs, rhs)
    assert v.status is VStatus.PASSED, v
    assert "induction" in v.method or "same sums" in v.method


@pytest.mark.parametrize(
    ("a", "b"),
    [
        # terms that depend on n: compared, never "passed"
        (r"\sum_{k=0}^{n} \binom{n}{k}", "2^n"),
        (r"\sum_{k=1}^{n} nk", r"\frac{n^2(n+1)}{2}"),
        # values that are not rational: 50 digits
        (r"\sum_{k=1}^{n} \ln\frac{k+1}{k}", r"\ln(n+1)"),
        (r"\sum_{k=1}^{n} (\sqrt{k+1}-\sqrt{k})", r"\sqrt{n+1}-1"),
        # n(n-40) is 0 at n = 40, where the equality says nothing
        (r"(n-40)\sum_{k=1}^{n} k", r"\frac{n(n+1)(n-40)}{2}"),
    ],
)
def test_without_an_exact_proof_the_status_is_numeric(a: str, b: str) -> None:
    v = equivalent(_read(a), _read(b))
    assert v.status is VStatus.NUMERIC, v


@pytest.mark.parametrize(
    ("a", "b"),
    [
        (r"\sum_{k=1}^{n} k", r"\frac{n(n+1)}{2}+1"),
        (r"\sum_{k=0}^{n} x^k", r"\frac{1-x^{n}}{1-x}"),
        (r"\prod_{k=1}^{n} k", "(n+1)!"),
        (r"\sum_{k=1}^{n} \frac{1}{k}", r"\ln n"),
        (r"\sum_{k=1}^{n} (-1)^k", "0"),
        (r"\sum_{k=m}^{n} k", r"\frac{n(n+1)}{2}-\frac{m(m+1)}{2}"),
        # equal for n = 1, …, 12
        (r"\sum_{k=1}^{n} k", rf"\frac{{n(n+1)}}{{2}}+{LATE}"),
        (r"\sum_{k=1}^{n} k^2", rf"\sum_{{k=1}}^{{n}} k^2+{LATE}"),
        (r"\sum_{k=0}^{n} \binom{n}{k}", rf"2^n+{LATE}"),
        (r"\prod_{k=1}^{n} k", rf"n!+{LATE}"),
    ],
)
def test_false_equalities_fail(a: str, b: str) -> None:
    v = equivalent(_read(a), _read(b))
    assert v.status is VStatus.FAILED, v


@pytest.mark.parametrize(
    ("a", "b"),
    [
        # the step holds, the start does not
        (r"\sum_{k=1}^{n} k", r"\frac{n(n+1)}{2}+7"),
        (r"\prod_{k=1}^{n} k", r"3\cdot n!"),
        # the start holds, the step does not
        (r"\sum_{k=1}^{n} k^2", r"n^2"),
        (r"\sum_{k=1}^{n} k", rf"\frac{{n(n+1)}}{{2}}+{LATE}"),
        # true for one sum only
        (r"\sum_{k=1}^{n} k+\sum_{k=1}^{n} k^2", r"2\sum_{k=1}^{n} k"),
        # both sides 0 for the sums' own values, but not equal as sums
        (r"\sum_{k=1}^{2n} (-1)^k", "1"),
    ],
)
def test_the_induction_alone_refuses_false_equalities(a: str, b: str) -> None:
    """Without the values that ``equivalent`` compares first."""
    assert proven(_read(a), _read(b), equivalent) is None


def test_conditions_say_where_the_induction_starts() -> None:
    """``\\sum_{k=1}^{n} k - \\sum_{k=1}^{4} k`` is ``\\sum_{k=5}^{n} k``."""
    a, b = _read(r"\sum_{k=5}^{n} k"), _read(r"\frac{n(n+1)}{2}-10")
    v = proven(a, b, equivalent, (Ge(n, Int(5)),))
    assert v is not None and v.status is VStatus.PASSED
    assert "n = 4" in v.method  # the empty sum: 0 on both sides


def test_a_condition_on_a_letter_that_is_no_bound() -> None:
    x = Sym("x")
    a, b = _read(r"\sum_{k=1}^{n} x^k"), _read(r"\frac{x-x^{n+1}}{1-x}")
    v = equivalent(a, b, None, (Ne(x, Int(1)), Ge(n, Int(1))))
    assert v.status is VStatus.PASSED


def test_open_sums() -> None:
    assert has_open_sum(_read(r"1+\sum_{k=1}^{n} k"))
    assert not has_open_sum(_read(r"\sum_{k=1}^{9} x^k"))
    assert not has_open_sum(_read(r"\sum_{k=1}^{\infty} \frac{1}{k^2}"))
    assert not has_open_sum(_read("n^2"))


def test_comparing_needs_enough_values() -> None:
    a = _read(r"\sum_{k=1}^{n} \frac{1}{k-5}")
    v = compared(a, a)
    assert v.status is VStatus.UNKNOWN  # a value for n = 1, …, 4 only


def test_the_certificate_is_deterministic() -> None:
    a, b = _read(r"\sum_{k=m}^{n} x^k"), _read(r"\frac{x^m-x^{n+1}}{1-x}")
    assert equivalent(a, b) == equivalent(a, b)
    assert equivalent(a, b).status is VStatus.PASSED
