r"""The certificate for the closed form of a recurrence (work package P5.7):
which formulas it accepts, and the wrong formulas and wrong steps that it has
to refuse."""

from __future__ import annotations

import copy
from collections.abc import Iterator
from dataclasses import replace

import pytest

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.nodes import Apply, Eq, Expr, Gt, Int, Ne, Sym, Tuple
from incal.oracle import symbolic_equal
from incal.parse import parse_latex
from incal.present.text import to_text
from incal.router import route
from incal.solvers.recurrences.common import Names
from incal.solvers.recurrences.solver import solve_recurrence
from incal.verify.constants import UnsupportedError
from incal.verify.denominators import defined
from incal.verify.exponential_polynomials import vanishes
from incal.verify.recurrence_steps import _Checker, _solved
from incal.verify.recurrences import (
    Recurrence,
    _goes_on,
    ends_at,
    orbit_of,
    period_of,
    verify_formulas,
)
from incal.verify.towers import tower_vanishes

N = next(iter(parse_latex("a_n").expr.free_symbols()))
FINE = (VStatus.PASSED, VStatus.NUMERIC)


def expr(latex: str) -> Expr:
    """An expression in a whole number ``n``, as in the formulas."""
    said = parse_latex(rf"a_n={latex}").expr
    assert isinstance(said, Eq)
    return said.rhs


def recurrence(latex: str) -> Recurrence:
    rec = route(parse_latex(latex).expr).recurrence
    assert rec is not None
    return rec


def status(
    latex: str, *formulas: str, constants: str = "", where: tuple[Expr, ...] = ()
) -> VStatus:
    rec = recurrence(latex)
    said = dict(zip(rec.names, (expr(f) for f in formulas), strict=True))
    letters = tuple(Sym(c) for c in constants.split())
    return verify_formulas(rec, said, letters, where).status


# -- formulas --------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "formula", "constants"),
    [
        ("a_{n+1}=2a_n+1,a_0=0", "2^n-1", ""),
        ("a_{n+1}=2a_n+1", "C2^n-1", "C"),
        ("a_{n+2}=5a_{n+1}-6a_n", "A2^n+B3^n", "A B"),
        ("a_{n+2}=4a_{n+1}-4a_n", "(A+Bn)2^n", "A B"),
        ("a_{n+2}=-a_n", r"A\cos\frac{n\pi}{2}+B\sin\frac{n\pi}{2}", "A B"),
        (
            "F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1",
            r"\frac{1}{\sqrt5}(\frac{1+\sqrt5}{2})^n-\frac{1}{\sqrt5}(\frac{1-\sqrt5}{2})^n",
            "",
        ),
        ("a_{n+1}=(n+1)a_n,a_0=1", "n!", ""),
        (r"a_n=a_{n-1}+\frac1n,a_0=0", r"\sum_{k=1}^{n}\frac1k", ""),
        ("a_{n+1}=a_n^2,a_0=3", "3^{2^n}", ""),
        ("a_{n+1}=a_n^2-2,a_0=1", r"2\cos(\frac{2^n\pi}{3})", ""),
        (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=1", r"\frac{1}{n+1}", ""),
        ("T(n)=2T(n/2)+n,T(1)=1", r"n\log_2 n+n", ""),
        ("T(n)=2T(n/2)+n", r"n\log_2 n+Cn", "C"),
    ],
)
def test_right_formulas_are_proven(latex: str, formula: str, constants: str) -> None:
    assert status(latex, formula, constants=constants) is VStatus.PASSED


@pytest.mark.parametrize(
    ("latex", "formula", "constants"),
    [
        # another recurrence
        ("a_{n+1}=2a_n+1,a_0=0", "3^n-1", ""),
        ("a_{n+1}=2a_n+1,a_0=0", "2^n+1", ""),
        ("a_{n+1}=a_n+n,a_0=1", r"\frac{n(n+1)}{2}+1", ""),
        # another first value
        ("a_{n+1}=2a_n+1,a_0=0", "2^{n+1}-1", ""),
        ("F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1", r"(\frac{1+\sqrt5}{2})^n", ""),
        # not every solution
        ("a_{n+1}=2a_n+1", "2^n-1", ""),
        ("a_{n+2}=5a_{n+1}-6a_n", "C2^n", "C"),
        ("a_{n+2}=5a_{n+1}-6a_n", "A2^n+B2^{n+1}", "A B"),
        ("a_{n+2}=5a_{n+1}-6a_n", "(A+B)2^n+(A+B)3^n", "A B"),
        # a constant that the first value fixes
        ("a_{n+1}=2a_n,a_0=1", "C2^n", "C"),
        # right for the first indices only
        ("a_{n+1}=2a_n,a_0=1", "2^n+n(n-1)(n-2)(n-3)(n-4)(n-5)(n-6)(n-7)(n-8)(n-9)", ""),
        (r"a_{n+1}=\frac{a_n}{1+a_n},a_0=-\frac{1}{100}", r"\frac{1}{n-100}", ""),
        # close to it
        ("a_{n+1}=2a_n+1,a_0=0", r"2^n-1+\frac{n}{10^{40}}", ""),
        ("a_{n+1}=2a_n,a_0=1", r"2^n\cos(2\pi n)+\sin(\pi n)+\frac{n}{10^{12}}", ""),
        # towers
        ("a_{n+1}=a_n^2,a_0=3", "3^{2n}", ""),
        ("a_{n+1}=a_n^2,a_0=3", "3^{2^n+1}", ""),
        ("a_{n+1}=a_n^2-2,a_0=1", r"2\cos(\frac{2^n\pi}{5})", ""),
        # powers of 2 only
        ("T(n)=2T(n/2)+n,T(1)=1", r"n\log_2 n", ""),
        ("T(n)=2T(n/2)+n,T(1)=1", r"n\ln n+n", ""),
    ],
)
def test_wrong_formulas_are_refused(latex: str, formula: str, constants: str) -> None:
    assert status(latex, formula, constants=constants) not in FINE


def test_formulas_of_two_sequences() -> None:
    latex = "a_{n+1}=a_n+2b_n,b_{n+1}=2a_n+b_n,a_0=1,b_0=0"
    a, b = r"\frac{3^n+(-1)^n}{2}", r"\frac{3^n-(-1)^n}{2}"
    assert status(latex, a, b) is VStatus.PASSED
    assert status(latex, b, a) not in FINE
    assert status(latex, a, a) not in FINE


def test_the_sign_of_a_square_root() -> None:
    latex = "a_{n+1}^2=4a_n^2,a_0=1,a_n>0"
    assert status(latex, "2^n") in FINE
    assert status(latex, "(-2)^n") not in FINE


def test_a_condition_on_a_letter() -> None:
    latex = "a_{n+1}=ra_n+d"
    formula = r"Cr^n-\frac{d}{r-1}"
    where = (Ne(Sym("r"), Int(1)),)
    assert status(latex, formula, constants="C", where=where) in FINE
    assert status(latex, r"Cr^n+\frac{d}{r-1}", constants="C", where=where) not in FINE


# -- parts of the certificate ----------------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "zero"),
    [
        (r"2\cdot2^n-2^{n+1}", True),
        (r"(-1)^n-\cos(n\pi)", True),
        (r"(\sqrt2)^{2n}-2^n", True),
        (r"4^n-2^{2n}", True),
        (r"\sin(n+1)-\sin n\cos1-\cos n\sin1", True),
        (r"(n+1)3^n-n3^n-3^n", True),
        (r"2^n-n", False),
        (r"(-1)^n-1", False),
        (r"\sin(\frac{n\pi}{2})", False),
        (r"(\frac{1+\sqrt5}{2})^n-(\frac{1-\sqrt5}{2})^n", False),
    ],
)
def test_sums_of_powers_that_vanish(latex: str, zero: bool) -> None:
    assert vanishes(expr(latex), N) is zero


@pytest.mark.parametrize(
    ("latex", "zero"),
    [
        ("(3^{2^n})^2-3^{2^{n+1}}", True),
        (r"(2\cos(\frac{2^n\pi}{3}))^2-2-2\cos(\frac{2^{n+1}\pi}{3})", True),
        ("6^{2^n}-2^{2^n}3^{2^n}", True),
        ("(3^{2^n})^2-3^{2^n+2}", False),
        ("2^{2^n}-2^{3^n}", False),
        (r"\cos(\frac{2^n\pi}{3})-\cos(\frac{2^{n+1}\pi}{3})-1", False),
    ],
)
def test_towers_that_vanish(latex: str, zero: bool) -> None:
    assert tower_vanishes(expr(latex), N) is zero


def test_a_root_of_a_letter_needs_its_sign() -> None:
    x = Sym("x")
    e = expr(r"\sqrt{x^2}-x")
    with pytest.raises(UnsupportedError):
        tower_vanishes(e, N)
    assert tower_vanishes(e, N, (x,))


def test_a_wave_inside_an_angle_is_not_read() -> None:
    # the wave cos(n pi/3) was once left out, which made this 1 - 1
    with pytest.raises(UnsupportedError):
        tower_vanishes(expr(r"\cos(\cos(\frac{n\pi}{3}))-1"), N)


@pytest.mark.parametrize(
    ("latex", "found"),
    [
        (r"\frac{1}{n+1}", VStatus.PASSED),
        (r"\frac{1}{n^2-2}", VStatus.PASSED),
        (r"\frac{1}{3^n-2^n+1}", VStatus.PASSED),
        (r"\frac{n}{n!2^n}", VStatus.PASSED),
        (r"\sum_{k=1}^{n}\frac1k", VStatus.PASSED),
        (r"\frac{1}{n-300}", VStatus.FAILED),
        (r"\frac{1}{2^n-2}", VStatus.FAILED),
        (r"(n-4)^{-2}", VStatus.FAILED),
        (r"\sum_{k=0}^{n}\frac1k", VStatus.FAILED),
    ],
)
def test_denominators(latex: str, found: VStatus) -> None:
    assert defined(expr(latex), N, 0).status is found


def test_where_a_sequence_ends() -> None:
    rec = recurrence(r"a_{n+1}=\frac{a_n}{1+a_n},a_0=-\frac{1}{100}")
    assert ends_at(rec, {"a": expr(r"\frac{1}{n-100}")}) == ("a", 100)
    rec = recurrence(r"a_{n+1}=\frac{a_n}{1+a_n},a_0=1")
    assert ends_at(rec, {"a": expr(r"\frac{1}{n+1}")}) is None


def test_bars_around_an_element_do_not_fix_it() -> None:
    """``|a_{n+1}|`` has the values of a line at 0, 1 and 2, but ``-a_{n+1}`` is possible too."""
    for latex in (r"|a_{n+1}|=2a_n", r"|a_{n+1}|-2a_n=0"):
        rec = recurrence(latex)
        assert _solved(rec, rec.equations[0]) is None
        assert not _goes_on(rec, rec.equations[0], {}, ())
    rec = recurrence("3a_{n+1}-2a_n=0")
    assert _solved(rec, rec.equations[0]) is not None


def test_a_period_is_the_shortest_one() -> None:
    found = period_of(recurrence(r"a_{n+1}=\frac{1}{1-a_n},a_0=2"), 24)
    assert found is not None and found[0] == 3
    assert period_of(recurrence("a_{n+1}=a_n+1,a_0=2"), 24) is None
    # n outside of the indices: equal elements are not enough
    assert period_of(recurrence("a_{n+1}=a_n(n-1)(n-2)(n-3)+1,a_1=1"), 24) is None


def test_elements_one_after_the_other() -> None:
    orbit = orbit_of(recurrence("F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1"))
    assert orbit is not None
    orbit.run(30)
    assert orbit.values["F", 30] == 832040


# -- steps -----------------------------------------------------------------------------------------
STEPS = [
    "a_{n+1}=2a_n+1,a_0=0",
    "a_{n}=a_{n-1}+3,a_1=2",
    "a_{n+1}=2a_n+3^n,a_0=1",
    "a_{n+1}=(n+1)a_n+1,a_0=1",
    "F_n=F_{n-1}+F_{n-2},F_0=0,F_1=1",
    "a_{n+2}=6a_{n+1}-9a_n,a_0=1,a_1=9",
    "a_{n+2}=2a_{n+1}-2a_n,a_0=0,a_1=1",
    "a_{n+2}-5a_{n+1}+6a_n=4n,a_0=1,a_1=1",
    r"a_{n+1}=\frac{3a_n+1}{a_n+3},a_0=2",
    r"a_{n+1}=\frac{a_n}{1+a_n},a_0=1",
    "a_{n+1}=2a_n^2,a_0=3",
    "a_{n+1}=a_n^2-2,a_0=3",
    r"a_{n+1}=\sqrt{2a_n^2+1},a_0=0",
    r"\frac{a_{n+1}}{a_n}=n+2,a_0=3",
    "a_{n+1}=a_n+2b_n,b_{n+1}=2a_n+b_n,a_0=1,b_0=0",
    "a_{n+1}=2a_n,b_{n+1}=a_n+b_n,a_0=1,b_0=0",
    "T(n)=2T(n/2)+n,T(1)=1",
]


def steps_of(latex: str) -> tuple[_Checker, tuple[Step, ...]]:
    rec = recurrence(latex)
    found = solve_recurrence(rec, Names.of(rec), Context(variable=rec.n))
    assert found is not None
    return _Checker(rec, found.conditions, symbolic_equal), found.steps


def with_one_number_changed(e: Expr) -> Iterator[Expr]:
    for path, x in e.walk():
        if isinstance(x, Int):
            yield e.replace_at(path, Int(x.value + 1))


@pytest.mark.parametrize("latex", STEPS)
def test_a_step_with_one_number_changed_is_refused(latex: str) -> None:
    checker, steps = steps_of(latex)
    count = 0
    for step in steps:
        for wrong in with_one_number_changed(step.after):
            v = copy.deepcopy(checker).guarded(replace(step, after=wrong)).verification
            assert v is not None and v.status not in FINE, (step.rule_id, to_text(wrong))
            count += 1
        v = checker.guarded(step).verification
        assert v is not None and v.status is VStatus.PASSED, step.rule_id
    assert count >= 5


def test_two_relations_are_the_same_only_with_the_same_first_values() -> None:
    checker, steps = steps_of("a_{n+1}=2a_n+1,a_0=0")
    put = next(s for s in steps if s.rule_id == "rec.substitution")
    assert isinstance(put.after, Tuple)
    relation, given = put.after.items
    assert isinstance(given, Eq)
    wrong = put.after.rebuild((relation, Eq(given.lhs, Int(7))))
    found = checker.guarded(replace(put, after=wrong)).verification
    assert found is not None and found.status is VStatus.FAILED


def test_a_step_of_another_form_is_not_accepted() -> None:
    checker, steps = steps_of("a_{n+1}=2a_n+1,a_0=0")
    for step in steps:
        for after in (Int(1), Eq(Int(1), Int(1)), Gt(Apply("a", (N,)), Int(0))):
            v = copy.deepcopy(checker).guarded(replace(step, after=after)).verification
            assert v is not None and v.status not in FINE, step.rule_id
