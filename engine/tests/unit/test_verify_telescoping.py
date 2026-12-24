r"""The proofs for sums by a recurrence (P5.7): closed forms, sums with the same
terms, sums counted from another index, and the single steps. Every wrong claim
has to be refused. Which claims are true is decided by SymPy, which adds the
sums up (:mod:`sums_by_adding`)."""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import replace

import pytest
import sympy
from sums_by_adding import VALUES, added, same

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import mul
from incal.ir.nodes import Eq, Expr, Ge, Int, Sum, Sym
from incal.ir.subst import substitute
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.present.latex import to_latex
from incal.solvers.sums import solve_sums
from incal.solvers.sums.common import conditions
from incal.solvers.sums.parity import even_and_odd
from incal.solvers.sums.recurrence import recurrence_steps
from incal.verify import equivalent
from incal.verify.same_terms import same_terms
from incal.verify.telescoping import (
    by_recurrence,
    equation,
    has_values,
    moving_letters,
    question,
    relation_of,
)
from incal.verify.telescoping_steps import verify_sum_step, verify_sum_steps

FINE = (VStatus.PASSED, VStatus.NUMERIC)


def claim(latex: str) -> tuple[Sum, Expr]:
    eq = parse_latex(latex).expr
    assert isinstance(eq, Eq) and isinstance(eq.lhs, Sum)
    return eq.lhs, eq.rhs


def is_true(a: Expr, b: Expr, first: int, last: int = 12) -> bool:
    """Both sides added up by SymPy for ``n`` from ``first`` to ``last``."""
    u, v = to_sympy(a), to_sympy(b)
    for n in range(first, last + 1):
        env = {**VALUES, "n": sympy.Integer(n), "m": sympy.Integer(5)}
        x, y = added(u, env), added(v, env)
        if not (x.is_finite and y.is_finite and same(x, y)):
            return False
    return True


# -- closed forms ----------------------------------------------------------------------------------
TRUE = [
    (r"\sum_{k=0}^{n}\binom{n}{k}=2^n", 0),
    (r"\sum_{k=0}^{n}\binom{n}{k}^2=\binom{2n}{n}", 0),
    (r"\sum_{k=0}^{n}k\binom{n}{k}=n2^{n-1}", 0),
    (r"\sum_{k=0}^{n}\binom{2k}{k}\binom{2n-2k}{n-k}=4^n", 0),
    (r"\sum_{k=0}^{n}2^{-k}\binom{n+k}{k}=2^n", 0),
    (r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}\binom{2k}{k}4^{-k}=\frac{1}{4^n}\binom{2n}{n}", 0),
    (r"\sum_{k=0}^{2n}(-1)^k\binom{2n}{k}^3=(-1)^n\frac{(3n)!}{(n!)^3}", 0),
    (r"\sum_{k=0}^{n}\frac{(-1)^k}{2k+1}\binom{n}{k}=\frac{4^n(n!)^2}{(2n+1)!}", 0),
    (r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\binom{m+n}{n}", 0),
    (r"\sum_{k=0}^{n}\binom{a}{k}\binom{b}{n-k}=\binom{a+b}{n}", 0),
    (
        r"\sum_{k=0}^{n}\binom{n-k}{k}=\frac{1}{\sqrt{5}}\left(\left(\frac{1+\sqrt5}{2}\right)^{n+1}"
        r"-\left(\frac{1-\sqrt5}{2}\right)^{n+1}\right)",
        0,
    ),
    (r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}\binom{3k}{n}=(-3)^n", 0),
    (r"\sum_{k=0}^{n}\binom{n}{k}x^k=(1+x)^n", 0),
    (r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}\frac{1}{x+k}=\frac{n!}{x\prod_{k=1}^{n}(x+k)}", 0),
    (r"\sum_{k=0}^{n}\binom{n}{k}\frac{1}{k+1}=\frac{2^{n+1}-1}{n+1}", 0),
    (r"\sum_{k=0}^{n}\binom{n+k}{k}=\binom{2n+1}{n}", 0),
    (r"\sum_{k=0}^{n}\binom{2n}{k}=2^{2n-1}+\frac12\binom{2n}{n}", 0),
    # right from n = 1 on only
    (r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}=0", 1),
    (r"\sum_{k=0}^{n}\binom{n}{2k}=2^{n-1}", 1),
    (r"\sum_{k=0}^{n}\binom{n}{k}^2=\frac{2n}{n}\binom{2n-1}{n}", 1),
    # a rest that is 0
    (r"\sum_{k=0}^{n}\binom{n}{k}=2^n+\binom{n}{n+1}", 0),
]


@pytest.mark.parametrize(("latex", "first"), TRUE)
def test_true_formulas_are_proven(latex: str, first: int) -> None:
    a, b = claim(latex)
    n = moving_letters(a)[0]
    assert is_true(a, b, first)
    found = by_recurrence(a, b, (Ge(n, Int(first)),))
    assert found is not None and found.status is VStatus.PASSED
    if first:  # there is no proof for the values before
        assert by_recurrence(a, b, (Ge(n, Int(0)),)) is None


WRONG = [
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+1",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+n",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^{n+1}",
    r"\sum_{k=0}^{n}\binom{n}{k}^2=\binom{2n}{n+1}",
    r"\sum_{k=0}^{n}\binom{n}{k}^2=\binom{2n+1}{n}",
    r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}=0",
    r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}^2=(-1)^{n/2}\binom{n}{n/2}",
    r"\sum_{k=0}^{n}\binom{2k}{k}\binom{2n-2k}{n-k}=4^n+0^n",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+\binom{0}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\binom{m+n}{n+1}",
    # right for the first values of n
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+\binom{5}{n}\binom{n}{5}",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+n(n-1)(n-2)(n-3)(n-4)(n-5)(n-6)(n-7)(n-8)(n-9)",
]


@pytest.mark.parametrize("latex", WRONG)
def test_wrong_formulas_are_refused(latex: str) -> None:
    a, b = claim(latex)
    assert not is_true(a, b, 0)
    assert by_recurrence(a, b, conditions(a)) is None
    assert equivalent(a, b, None, conditions(a)).status is VStatus.FAILED


NO_VALUE = [
    # 0/0 at one place, which SymPy cancels, and 0^0
    r"\sum_{k=0}^{n}\binom{n}{k}^2=\frac{n}{n}\binom{2n}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}=\frac{(n-3)2^n}{n-3}",
    r"\sum_{k=0}^{n}\binom{n}{k}^2=\frac{n-7}{n-7}\binom{2n}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n+\binom{0}{n}-0^n",
    r"\sum_{k=0}^{n}\binom{n}{k}=2^n\frac{\binom{n}{60}}{\binom{n}{60}}",
]
NO_VALUE_FOR_A_LETTER = [
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\frac{m-2}{m-2}\binom{m+n}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\frac{n-m}{n-m}\binom{m+n}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\frac{2n-m-3}{2n-m-3}\binom{m+n}{n}",
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}=\frac{(m-n)!}{(m-n)!}\binom{m+n}{n}",
]


@pytest.mark.parametrize("latex", NO_VALUE_FOR_A_LETTER)
def test_a_formula_needs_a_value_for_every_letter(latex: str) -> None:
    a, b = claim(latex)
    assert by_recurrence(a, b, conditions(a)) is None
    assert equivalent(a, b, None, conditions(a)).status is not VStatus.PASSED


def test_a_denominator_that_is_never_zero() -> None:
    for one in (r"\frac{2n-2m+1}{2n-2m+1}", r"\frac{n+m+1}{n+m+1}", r"\frac{(n+m)!}{(n+m)!}"):
        a, b = claim(rf"\sum_{{k=0}}^{{n}}\binom{{n}}{{k}}\binom{{m}}{{k}}={one}\binom{{m+n}}{{n}}")
        found = by_recurrence(a, b, conditions(a))
        assert found is not None and found.status is VStatus.PASSED, one


@pytest.mark.parametrize("latex", NO_VALUE)
def test_a_formula_needs_a_value_for_every_n(latex: str) -> None:
    a, b = claim(latex)
    assert by_recurrence(a, b, conditions(a)) is None
    assert equivalent(a, b, None, conditions(a)).status is VStatus.FAILED


LATE = [
    # the first difference is at a place that the constants show
    r"\sum_{k=1}^{n}k=\frac{n(n+1)(n-45)}{2(n-45)}",
    r"\sum_{k=0}^{n}k\cdot k!=(n+1)!-1+\binom{n}{70}",
    r"\sum_{k=1}^{n}\frac{1}{k(k+1)}=\frac{n(n-90)}{(n+1)(n-90)}",
    r"\sum_{k=0}^{n}\binom{n}{k}^2=\binom{2n}{n}+\frac{1}{(n-40)!}",
]


@pytest.mark.parametrize("latex", LATE)
def test_a_difference_far_from_the_start(latex: str) -> None:
    a, b = claim(latex)
    assert equivalent(a, b, None, conditions(a)).status is VStatus.FAILED


def test_a_difference_that_is_not_seen_is_no_proof() -> None:
    a, b = claim(r"\sum_{k=0}^{n}\binom{n}{k}^2=\binom{2n}{n}+\binom{n}{50}")
    assert equivalent(a, b, None, conditions(a)).status is not VStatus.PASSED


# -- the same terms --------------------------------------------------------------------------------
SAME = [
    (r"\sum_{k=0}^{n}\frac{1}{k!(n-k)!}", r"\frac{1}{n!}\sum_{k=0}^{n}\binom{n}{k}"),
    (r"\sum_{k=0}^{n}\frac{x^k}{k!(n-k)!}", r"\frac{1}{n!}\sum_{k=0}^{n}\binom{n}{k}x^k"),
    (r"\sum_{k=1}^{n}\binom{n}{k}", r"\sum_{k=0}^{n}\binom{n}{k}-1"),
    (r"\sum_{k=2}^{n}\binom{n}{k}", r"\sum_{j=0}^{n}\binom{n}{j}-1-n"),
    (r"\sum_{k=1}^{n}k\binom{n}{k}", r"n\sum_{k=1}^{n}\binom{n-1}{k-1}"),
    (
        r"\sum_{k=0}^{n}(k+n)\binom{n}{k}",
        r"\sum_{k=0}^{n}k\binom{n}{k}+n\sum_{k=0}^{n}\binom{n}{k}",
    ),
    (r"\sum_{k=0}^{n+2}\binom{n}{k}", r"\sum_{k=0}^{n}\binom{n}{k}"),
    (
        r"\sum_{k=0}^{n}\binom{n+1}{k}",
        r"\sum_{k=0}^{n}\binom{n}{k}+\sum_{k=1}^{n}\binom{n}{k-1}",
    ),
    (r"\sum_{k=1}^{n}\frac{k}{(n+k)k!}", r"\sum_{k=1}^{n}\frac{1}{(n+k)(k-1)!}"),
]
OTHERS = [
    (r"\sum_{k=0}^{n}\frac{1}{k!(n-k)!}", r"\frac{1}{(n+1)!}\sum_{k=0}^{n}\binom{n}{k}"),
    (r"\sum_{k=1}^{n}\binom{n}{k}", r"\sum_{k=0}^{n}\binom{n}{k}-n"),
    (r"\sum_{k=1}^{n}\binom{n}{k}", r"\sum_{k=0}^{n}\binom{n}{k}"),
    (r"\sum_{k=0}^{n}\binom{n}{k}", r"\sum_{k=0}^{n-1}\binom{n}{k}"),
    (r"\sum_{k=0}^{n}\binom{n}{k}", r"\sum_{k=0}^{n}\binom{n}{k+1}"),
    (r"\sum_{k=2}^{n}\binom{n}{k}", r"\sum_{j=0}^{n}\binom{n}{j}-1-n^2"),
    (
        r"\sum_{k=0}^{n}\binom{n}{k}",
        r"\sum_{k=0}^{n}\binom{n}{k}+\frac{(n-20)(n-21)}{n!}",
    ),
]


@pytest.mark.parametrize(("a", "b"), SAME)
def test_the_same_terms(a: str, b: str) -> None:
    u, v = parse_latex(a).expr, parse_latex(b).expr
    assert is_true(u, v, 2)
    found = same_terms(u, v)
    assert found is not None and found.status is VStatus.PASSED


@pytest.mark.parametrize(("a", "b"), OTHERS)
def test_other_terms(a: str, b: str) -> None:
    u, v = parse_latex(a).expr, parse_latex(b).expr
    assert not is_true(u, v, 1)
    found = same_terms(u, v)
    assert found is None or found.status not in FINE
    assert equivalent(u, v).status is VStatus.FAILED


MOVED = [
    # counted from another index, and backwards
    (r"\sum_{k=n}^{2n}\sqrt{k}", r"\sum_{k=0}^{n}\sqrt{n+k}", True),
    (r"\sum_{k=0}^{n}\sqrt{n-k}", r"\sum_{k=0}^{n}\sqrt{k}", True),
    (r"\sum_{k=1}^{n}\sin(n+1-k)", r"\sum_{j=1}^{n}\sin j", True),
    (r"\sum_{k=n}^{2n}\sqrt{k}", r"\sum_{k=0}^{n}\sqrt{n+k+1}", False),
    (r"\sum_{k=n}^{2n}\sqrt{k}", r"\sum_{k=0}^{n+1}\sqrt{n+k}", False),
    (r"\sum_{k=0}^{n}\sqrt{n-k}", r"\sum_{k=1}^{n+1}\sqrt{k}", False),
]


@pytest.mark.parametrize(("a", "b", "right"), MOVED)
def test_counted_from_another_index(a: str, b: str, right: bool) -> None:
    u, v = parse_latex(a).expr, parse_latex(b).expr
    assert is_true(u, v, 1) is right
    assert equivalent(u, v).status is (VStatus.PASSED if right else VStatus.FAILED)


# -- the recurrence as it is written ---------------------------------------------------------------
def test_a_recurrence_has_a_value_for_every_n() -> None:
    s = parse_latex(r"\sum_{k=0}^{2n}\binom{3n}{n+k}").expr
    assert isinstance(s, Sum)
    (n,) = moving_letters(s)
    q = question(s, n, conditions(s))
    assert q is not None
    r = relation_of(q)
    assert r is not None
    eq = equation(q, r)
    assert has_values(q, r, eq)
    for one in (r"\frac{n}{n}", r"\frac{n-4}{n-4}", r"\frac{0^n}{0^n}"):
        factor = parse_latex(one).expr
        factor = substitute(factor, dict.fromkeys(factor.free_symbols(), n))
        assert not has_values(q, r, Eq(eq.lhs, mul(factor, eq.rhs))), one


# -- steps -----------------------------------------------------------------------------------------
Check = Callable[[Step], Step]


def nested(step: Step, where: tuple[int, ...] = ()) -> Iterator[tuple[tuple[int, ...], Step]]:
    yield where, step
    for i, c in enumerate(step.children):
        yield from nested(c, (*where, i))


def put(step: Step, where: tuple[int, ...], new: Step) -> Step:
    if not where:
        return new
    i, *rest = where
    kids = list(step.children)
    kids[i] = put(kids[i], tuple(rest), new)
    return replace(step, children=tuple(kids))


def at(step: Step, where: tuple[int, ...]) -> Step:
    for i in where:
        step = step.children[i]
    return step


def steps_of(latex: str) -> list[tuple[Step, Check]]:
    """The steps with the function that checks each one in its place."""
    s = parse_latex(latex).expr
    assert isinstance(s, Sum)
    done = solve_sums(s, Context())
    if done is not None:
        return [(x, verify_sum_step) for x in done.steps if x.rule_id == "sum.recurrence"]
    found = recurrence_steps(s)
    assert found is not None
    parts = even_and_odd(found, Context())
    steps = [*found.steps, *(parts[1] if parts else ())]
    where = (Ge(found.recurrence.n, Int(found.question.first)),)

    def check(i: int) -> Check:
        return lambda x: verify_sum_steps(s, (*steps[:i], x, *steps[i + 1 :]), where)[i]

    return [(x, check(i)) for i, x in enumerate(steps)]


CHANGED = [
    r"\sum_{k=0}^{n}\binom{2k}{k}\binom{2n-2k}{n-k}",
    r"\sum_{k=0}^{n}\binom{n}{k}^3",
    r"\sum_{k=0}^{n}(-1)^k\binom{n}{k}^2",
    r"\sum_{k=1}^{n}\frac{(-1)^k}{k}\binom{n}{k}",
    r"\sum_{k=0}^{n}\frac{n!}{k!}",
    r"\sum_{k=0}^{n}\frac{1}{\binom{n}{k}}",
    r"\sum_{k=0}^{n}\binom{n}{k}\binom{m}{k}x^k",
]
MOST = 8
"""Numbers changed in each step."""


@pytest.mark.parametrize("latex", CHANGED)
def test_a_step_with_one_number_changed_is_refused(latex: str) -> None:
    tried = 0
    for step, check in steps_of(latex):
        for where, x in nested(check(step)):
            assert x.verification is not None, x.rule_id
            assert x.verification.status in FINE, x.rule_id
            if not x.rule_id.startswith(("zeil.", "sum.recurrence")):
                continue
            numbers = [(p, y) for p, y in x.after.walk() if isinstance(y, Int)][:MOST]
            for path, number in numbers:
                wrong = replace(x, after=x.after.replace_at(path, Int(number.value + 1)))
                v = at(check(put(step, where, wrong)), where).verification
                assert v is not None
                assert v.status not in FINE, (x.rule_id, to_latex(wrong.after))
                tried += 1
    assert tried >= 10


def test_first_values_are_not_given_twice() -> None:
    steps = steps_of(r"\sum_{k=0}^{n}\binom{n}{k}^3")
    step, check = next((s, c) for s, c in steps if s.rule_id == "zeil.values")
    twice = replace(step, after=step.after.rebuild((step.after.children()[0],) * 2))
    v = check(twice).verification
    assert v is not None and v.status not in FINE


def test_the_letter_of_the_sum() -> None:
    s = parse_latex(r"\sum_{k=m}^{n}\binom{n}{k}").expr
    assert isinstance(s, Sum)
    assert [x.name for x in moving_letters(s)] == ["n"]
    assert all(isinstance(x, Sym) for x in moving_letters(s))
