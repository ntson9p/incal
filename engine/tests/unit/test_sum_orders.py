r"""Finite sums that the problem collections of P5.8 asked for: signs that
change inside a sum, two sums in the other order, and powers over a row of Pascal's
triangle.

The expected values are added up term by term with fractions."""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from math import comb, factorial
from typing import Any

import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Expr, Ge, Int, Le, Sum, Sym
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.solvers.sums.ranges import cut_at_a_zero, exchanged
from incal.verify.check import equivalent
from incal.verify.evaluate import exact_value
from incal.verify.row_differences import over_a_row, read_row
from incal.verify.sum_ranges import in_other_order

Value = Callable[[int], Fraction | int]
Q = Fraction


def parsed(latex: str) -> Expr:
    return parse_latex(latex).expr


def letter(e: Expr, name: str = "n") -> Sym | None:
    return next((s for s in e.free_symbols() if s.name == name), None)


def solved(latex: str) -> tuple[Expr, dict[str, Any]]:
    doc = solve(latex)
    assert doc["status"] == "full_steps", doc.get("error_key")
    return parsed(doc["answer"]["latex"]), doc


def every(steps: list[Any]) -> list[Any]:
    return [x for s in steps for x in (s, *every(s.get("children") or []))]


def first_of(doc: dict[str, Any]) -> int:
    """The least ``n`` that the answer is stated for."""
    stated = [c["latex"].split() for c in doc["conditions"]]
    return max([1, *(int(c[-1]) for c in stated if c[0] == "n" and c[1] == r"\ge")])


def check(latex: str, value: Value, count: int = 7) -> dict[str, Any]:
    answer, doc = solved(latex)
    n = letter(answer)
    for v in range(first_of(doc), first_of(doc) + count):
        assert exact_value(answer, {} if n is None else {n: Fraction(v)}) == value(v), v
    assert {s["verification"]["status"] for s in every(doc["steps"])} <= {"passed", "numeric"}
    return doc


SIGNS: list[tuple[str, Value]] = [
    (r"\sum_{k=1}^{n} |k-n|", lambda n: sum(abs(k - n) for k in range(1, n + 1))),
    (r"\sum_{k=0}^{2n} |k-n|", lambda n: sum(abs(k - n) for k in range(2 * n + 1))),
    (r"\sum_{k=1}^{2n-1} |n-k|", lambda n: sum(abs(k - n) for k in range(1, 2 * n))),
    (r"\sum_{k=1}^{3n} k|k-n|", lambda n: sum(k * abs(k - n) for k in range(1, 3 * n + 1))),
    (
        r"\sum_{i=1}^{n}\sum_{j=1}^{n} |i-j|",
        lambda n: sum(abs(i - j) for i in range(1, n + 1) for j in range(1, n + 1)),
    ),
]


@pytest.mark.parametrize(("latex", "value"), SIGNS, ids=[r[0] for r in SIGNS])
def test_absolute_values_are_cut_where_the_sign_changes(latex: str, value: Value) -> None:
    check(latex, value)


DOUBLE: list[tuple[str, Value]] = [
    # the inner sum has no formula as it stands; the other order has one
    (
        r"\sum_{i=1}^{n}\sum_{j=i}^{n} \frac{i}{j}",
        lambda n: sum(Q(i, j) for i in range(1, n + 1) for j in range(i, n + 1)),
    ),
    (r"\sum_{i=1}^{4}\sum_{j=1}^{i} \frac{i}{j}", lambda _: Q(107, 6)),
    (
        r"\sum_{i=1}^{n}\sum_{j=1}^{i} (i+j)",
        lambda n: sum(i + j for i in range(1, n + 1) for j in range(1, i + 1)),
    ),
]


@pytest.mark.parametrize(("latex", "value"), DOUBLE, ids=[r[0] for r in DOUBLE])
def test_double_sums(latex: str, value: Value) -> None:
    check(latex, value)


ROWS: list[tuple[str, Value]] = [
    (r"\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k}k^n", factorial),
    (r"\sum_{k=1}^{n} (-1)^{k}\binom{n}{k}k^n", lambda n: (-1) ** n * factorial(n)),
    (r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^{n-1}", lambda _: 0),
    (r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(3-2k)^{n-2}", lambda _: 0),
    (
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(2k+1)^n",
        lambda n: sum((-1) ** k * comb(n, k) * (2 * k + 1) ** n for k in range(n + 1)),
    ),
    (
        r"\sum_{k=1}^{n} (-1)^{k+1}\binom{n}{k}(5-3k)^n",
        lambda n: sum((-1) ** (k + 1) * comb(n, k) * (5 - 3 * k) ** n for k in range(1, n + 1)),
    ),
    (
        r"\sum_{k=0}^{n-1} (-1)^{k}\binom{n}{k}(n-k)^{n}",
        lambda n: sum((-1) ** k * comb(n, k) * (n - k) ** n for k in range(n)),
    ),
    (
        r"\sum_{k=0}^{2n} (-1)^{k}\binom{2n}{k}k^{2n}",
        lambda n: sum((-1) ** k * comb(2 * n, k) * k ** (2 * n) for k in range(2 * n + 1)),
    ),
]


@pytest.mark.parametrize(("latex", "value"), ROWS, ids=[r[0] for r in ROWS])
def test_powers_over_a_row(latex: str, value: Value) -> None:
    doc = check(latex, value)
    assert "sum.row_difference" in [s["rule_id"] for s in every(doc["steps"])]


def test_a_letter_in_the_power_does_not_matter() -> None:
    answer, doc = solved(r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(x-k)^{n}")
    assert equivalent(answer, parsed("n!")).status is VStatus.PASSED
    assert doc["verification"]["status"] == "passed"


WRONG = [
    # a sign, a factor, a degree that is too large, and the exponents where it fails
    (r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^n", "n!"),
    (r"\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k}(2k)^n", "n!"),
    (r"\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k}k^{n+1}", "0"),
    (r"\sum_{k=0}^{n} (-1)^{n-k}\binom{n}{k}(k+1)^{n-1}", "1"),
    (r"\sum_{k=0}^{n} \binom{n}{k}k^n", "n!"),
    (r"\sum_{k=0}^{n-1} (-1)^{n-k}\binom{n}{k}k^n", "n!"),
    (r"\sum_{k=0}^{2n} |k-n|", "n^2"),
    (r"\sum_{i=1}^{n}\sum_{j=i}^{n} \frac{i}{j}", r"\sum_{j=1}^{n}\sum_{i=1}^{n} \frac{i}{j}"),
    (r"\sum_{i=1}^{n}\sum_{j=i}^{n} \frac{i}{j}", r"\sum_{j=2}^{n}\sum_{i=1}^{j} \frac{i}{j}"),
    (r"\sum_{i=1}^{n}\sum_{j=1}^{i} \frac{i}{j}", r"\sum_{j=1}^{n}\sum_{i=1}^{j} \frac{i}{j}"),
    (r"\sum_{k=1}^{2n} |k-n|", r"\sum_{k=1}^{2n} (k-n)"),
    (r"\sum_{k=1}^{2n} |k-n|", r"\sum_{k=1}^{n} (n-k) + \sum_{k=n+2}^{2n} (k-n)"),
    (r"\sum_{k=1}^{2n} |k-n|", r"\sum_{k=1}^{n} (n-k) + \sum_{k=n+1}^{2n+1} (k-n)"),
]


@pytest.mark.parametrize(("a", "b"), WRONG)
def test_wrong_values_and_orders_are_refused(a: str, b: str) -> None:
    one, other = parsed(a), parsed(b)
    n = letter(one)
    assert n is not None
    v = equivalent(one, other, conditions=(Ge(n, Int(1)),))
    assert v.status in (VStatus.FAILED, VStatus.UNKNOWN), v
    # and never with the names of the new certificates
    assert "n times" not in v.method and "indices" not in v.method


def test_a_value_that_fails_at_the_first_places_needs_a_condition() -> None:
    r"""``\sum (-1)^k \binom{n}{k} (k+1)^{n-2} = 0`` is false at ``n = 1``."""
    s = parsed(r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(k+1)^{n-2}")
    n = letter(s)
    assert n is not None
    assert exact_value(s, {n: Fraction(1)}) == Fraction(1, 2)
    assert equivalent(s, Int(0)).status is not VStatus.PASSED
    assert equivalent(s, Int(0), conditions=(Ge(n, Int(3)),)).status is VStatus.PASSED


def test_the_theorem_looks_at_every_place_where_it_does_not_hold() -> None:
    r"""On its own, without the comparison of values that comes before it: with
    another letter in the power, and for a row that gets shorter."""

    def alone(latex: str, *conditions: Expr) -> bool:
        return over_a_row(parsed(latex), Int(0), equivalent, conditions) is not None

    power = r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(xk+1)^{n-2}"
    n = letter(parsed(power))
    assert n is not None
    assert not alone(power)
    assert not alone(power, Ge(n, Int(2)))
    assert alone(power, Ge(n, Int(3)))
    # at n = 5 the only term is 1
    shorter = r"\sum_{k=0}^{5-n} (-1)^{k}\binom{5-n}{k}(k+1)^{4-n}"
    assert exact_value(parsed(shorter), {n: Fraction(5)}) == 1
    assert not alone(shorter, Le(n, Int(5)))
    assert alone(r"\sum_{k=0}^{2n+1} (-1)^{k}\binom{2n+1}{k}(3k-1)^{2n}")


def test_an_inner_sum_without_a_value_for_some_indices() -> None:
    r"""``\sum_{j=1}^{i-n}`` has no meaning for ``i < n``, so nothing may be said
    about the double sum."""
    s = parsed(r"\sum_{i=1}^{2n}\sum_{j=1}^{i-n} j")
    t = parsed(r"\sum_{i=1}^{2n}\frac{(i-n)(i-n+1)}{2}")
    n = letter(s)
    assert n is not None
    assert equivalent(s, t, conditions=(Ge(n, Int(3)),)).status is not VStatus.PASSED


def test_the_readers_refuse_what_does_not_fit() -> None:
    def read(latex: str) -> Any:
        e = parsed(latex)
        assert isinstance(e, Sum)
        return read_row(e)

    assert read(r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^n") is not None
    for latex in (
        r"\sum_{k=0}^{n} \binom{n}{k}k^n",
        r"\sum_{k=0}^{n} (-1)^{2k}\binom{n}{k}k^n",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}^2k^n",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^{n+1}",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^{2n}",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}(k^2+1)^{n}",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n}{k}k^{n}2^k",
        r"\sum_{k=0}^{n} (-1)^{k}\binom{n+k}{k}k^{n}",
    ):
        assert read(latex) is None, latex


def test_the_other_order_needs_bounds_that_fit() -> None:
    fits = parsed(r"\sum_{i=1}^{n}\sum_{j=i+1}^{n+1} \frac{1}{j}")
    assert isinstance(fits, Sum)
    other = in_other_order(fits)
    assert other is not None
    n = letter(fits)
    assert n is not None
    for v in range(1, 6):
        assert exact_value(fits, {n: Q(v)}) == exact_value(other, {n: Q(v)})
    assert exchanged(fits) is not None
    for latex in (
        r"\sum_{i=1}^{n}\sum_{j=i}^{2n} \frac{1}{j}",
        r"\sum_{i=1}^{n}\sum_{j=i}^{2i} \frac{1}{j}",
        r"\sum_{i=1}^{n}\sum_{j=i+3}^{n} \frac{1}{j}",
    ):
        e = parsed(latex)
        assert isinstance(e, Sum)
        assert in_other_order(e) is None, latex


def test_no_cut_at_a_place_that_may_not_be_a_whole_number() -> None:
    e = parsed(r"\sum_{k=1}^{n} |k-x|")
    assert isinstance(e, Sum)
    assert cut_at_a_zero(e) is None
