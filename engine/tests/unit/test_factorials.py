r"""Factorials and binomial coefficients in algebra (P5.1a): their values,
the quotients that cancel, and what they leave alone. Values are compared
with SymPy's, equalities with the verifier's exact evaluation."""

from __future__ import annotations

import pytest
import sympy

from incal.algebra.factorials import (
    cancel_factorials,
    difference,
    polynomial_binomial,
    registry,
    work_out_factorials,
)
from incal.algebra.simplify import simplified
from incal.core.rules import Context
from incal.core.steps import Derivation, VStatus
from incal.ir.nodes import Apply, Domain, Expr, Int, Sym
from incal.ir.normal import MAX_FOLDED_FACTORIAL, rational_value
from incal.ir.subst import substitute
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.document import steps_doc
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.verify import equivalent, verify_derivation

n = Sym("n", Domain.INTEGER)


def _read(source: str) -> Expr:
    return substitute(parse_latex(source).expr, {Sym("n"): n, Sym("k"): Sym("k", Domain.INTEGER)})


@pytest.mark.parametrize("a", range(0, 13))
def test_values_agree_with_sympy(a: int) -> None:
    assert rational_value(Apply("factorial", (Int(a),))) == int(sympy.factorial(a))
    for b in range(0, 14):
        assert rational_value(Apply("binomial", (Int(a), Int(b)))) == int(sympy.binomial(a, b))


@pytest.mark.parametrize("source", [r"(-3)!", r"(\frac{1}{2})!", r"\binom{5}{-1}"])
def test_no_value_outside_the_whole_numbers(source: str) -> None:
    e = parse_latex(source).expr
    assert rational_value(e) is None
    assert simplified(e) == e or "!" in to_latex(simplified(e)) or "binom" in to_latex(e)


def test_a_binomial_of_a_fraction() -> None:
    value = rational_value(_read(r"\binom{\frac{1}{2}}{3}"))
    expected = sympy.binomial(sympy.Rational(1, 2), 3)
    assert value is not None
    assert (value.numerator, value.denominator) == (expected.p, expected.q)


def test_large_factorials_stay_written() -> None:
    e = Apply("factorial", (Int(MAX_FOLDED_FACTORIAL + 1),))
    assert rational_value(e) is None
    assert simplified(e) == e


@pytest.mark.parametrize(
    ("source", "plain"),
    [
        (r"\frac{d}{dx} 3! x^2", r"\frac{d}{dx} 6 x^2"),
        (r"\int 3! x\,dx", r"\int 6 x\,dx"),
        (r"\int_0^1 \binom{4}{2} x\,dx", r"\int_0^1 6 x\,dx"),
        (r"x^2 = \binom{4}{2}", r"x^2 = 6"),
        (r"x - \frac{x^3}{3!} = 0", r"x - \frac{x^3}{6} = 0"),
        (r"x = 3!", "x = 2 + 4"),
        (r"\lim_{x\to 2} 3! x", r"\lim_{x\to 2} 6x"),
    ],
)
def test_factorials_of_numbers_are_numbers(source: str, plain: str) -> None:
    """The answer and its status are those of the problem with the number."""
    doc, other = solve(source), solve(plain)
    assert doc["status"] == other["status"] == "full_steps"
    assert doc["answer"] == other["answer"]
    assert doc["verification"]["status"] == other["verification"]["status"]


@pytest.mark.parametrize(
    ("source", "answer"), [("x = 3!", "x = 6"), ("x = 2+3", "x = 5"), ("x = 5", "x = 5")]
)
def test_a_solved_equation_is_worked_out(source: str, answer: str) -> None:
    doc = solve(source)
    assert doc["answer"] is not None and doc["answer"]["latex"] == answer
    assert doc["verification"]["status"] == "passed"


@pytest.mark.parametrize(
    ("source", "expected"),
    [
        (r"\frac{(n+1)!}{n!}", "n + 1"),
        (r"\frac{(n-1)!}{(n+1)!}", r"\frac{1}{n(n + 1)}"),
        (r"\frac{(2n+2)!}{(2n)!}", "(2n + 1)(2n + 2)"),
        (r"\frac{(n+1)! - n!}{n!}", "n"),
        (r"\frac{(n+1)!}{n \cdot n!}", r"\frac{n + 1}{n}"),
        (r"\frac{n!}{(n+2)!} \cdot (n+1)", r"\frac{1}{n + 2}"),
    ],
)
def test_quotients_cancel(source: str, expected: str) -> None:
    e = _read(source)
    out = cancel_factorials(e)
    v = equivalent(e, out)
    assert v.status is VStatus.PASSED, v
    assert "factorial" not in {node.fn for _, node in out.walk() if isinstance(node, Apply)}
    # the same value as SymPy's own simplification, however it is written
    ours, theirs = to_sympy(out), sympy.combsimp(to_sympy(e))
    assert sympy.cancel(ours - theirs) == 0
    assert to_latex(simplified(out)) == expected or to_latex(out) == expected


@pytest.mark.parametrize("source", [r"\frac{(2n)!}{n!}", r"\frac{n!}{2^n}", r"n! + 1", r"n^2"])
def test_what_does_not_cancel_stays(source: str) -> None:
    e = _read(source)
    assert equivalent(e, cancel_factorials(e)).status is not VStatus.FAILED
    assert to_latex(simplified(cancel_factorials(e))) == to_latex(simplified(e))


def test_the_difference_of_two_arguments() -> None:
    assert difference(_read("2n+3"), _read("2n+1")) == 2
    assert difference(_read("n"), _read("n+4")) == -4
    assert difference(_read("2n"), _read("n")) is None
    assert difference(_read(r"n+\frac{1}{2}"), _read("n")) is None


@pytest.mark.parametrize(
    ("source", "expected"),
    [(r"\binom{n}{2}", True), (r"\binom{n+1}{3}", True), (r"\binom{n}{9}", False)],
)
def test_small_binomials_are_polynomials(source: str, expected: bool) -> None:
    e = _read(source)
    out = polynomial_binomial(e)
    assert (out is not None) is expected
    if out is not None:
        assert equivalent(e, out).status is VStatus.PASSED


def test_every_rule_verifies_and_has_its_messages() -> None:
    bundle = load_bundle("en")
    missing = [k for key in registry.messages() for k in (key, f"{key}.title") if not bundle.has(k)]
    assert not missing
    e = _read(r"5! + \binom{6}{2} + 11!")
    d = next(work_out_factorials.run(e, Context()), None)
    assert d is not None
    checked: Derivation = verify_derivation(d)
    assert [s.rule_id for s in checked.steps].count("val.factorial") == 2
    assert all(
        s.verification is not None and s.verification.status is VStatus.PASSED
        for s in checked.steps
    )
    assert steps_doc(checked.steps, bundle)
