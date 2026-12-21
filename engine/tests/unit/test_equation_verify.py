"""Checking equation steps (ADR-0017 §3): real roots of polynomials by
Sturm's theorem, polynomials read by interpolation, and the certificates of
:mod:`incal.verify.relations`.

Expected values come from SymPy (the oracle): root counts and rational
roots from ``real_roots``, factors from ``factor_list``, solution sets from
``solveset``. Wrong steps are made from right ones by changing a value."""

from __future__ import annotations

import random
from fractions import Fraction

import pytest
import sympy

from incal.algebra import poly
from incal.core.steps import Level, Msg, Step, StepKind, Verification, VStatus
from incal.ir.build import add, mul, power, sub, sym
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Ne,
    Or,
    Root,
)
from incal.oracle import from_sympy, symbolic_equal, to_sympy
from incal.parse import parse_latex
from incal.verify import equivalent
from incal.verify.check import step_equivalence
from incal.verify.polynomial import read_polynomial
from incal.verify.relations import (
    domain_conditions,
    finite_values,
    normal,
    same_solutions,
)

x = sym("x")
X = sympy.Symbol("x", real=True)


def _poly(coefficients: list[int]) -> poly.Poly:
    return poly.trim([Fraction(c) for c in coefficients])


def _sympy_poly(p: poly.Poly) -> sympy.Poly:
    return sympy.Poly([sympy.Rational(c.numerator, c.denominator) for c in reversed(p)], X)


def _random_polynomials(n: int) -> list[poly.Poly]:
    rng = random.Random(20261221)
    out: list[poly.Poly] = []
    while len(out) < n:
        degree = rng.randint(1, 7)
        coefficients = [rng.randint(-6, 6) for _ in range(degree + 1)]
        if coefficients[-1] == 0:
            continue
        # some with repeated and rational roots: multiply by (qx - p)^m
        if rng.random() < 0.5:
            factor = _poly([rng.randint(-4, 4), rng.randint(1, 3)])
            p = _poly(coefficients)
            for _ in range(rng.randint(1, 2)):
                p = poly.mul(p, factor)
            out.append(p)
        else:
            out.append(_poly(coefficients))
    return out


# -- Sturm, rational roots ---------------------------------------------------------------
@pytest.mark.parametrize("p", _random_polynomials(60))
def test_real_root_count_and_rational_roots_agree_with_sympy(p: poly.Poly) -> None:
    sp = _sympy_poly(p)
    distinct = set(sympy.real_roots(sp))
    assert poly.count_real_roots(p) == len(distinct)
    rational = sorted(r for r in distinct if r.is_Rational)
    found = poly.rational_roots(p)
    assert found is not None
    assert [sympy.Rational(r.numerator, r.denominator) for r in found] == rational
    expected = sympy.Poly(sympy.sqf_part(sp), X).monic().all_coeffs()
    assert _sympy_poly(poly.squarefree(p)).all_coeffs() == expected


@pytest.mark.parametrize("p", _random_polynomials(20))
def test_real_roots_in_an_interval_agree_with_sympy(p: poly.Poly) -> None:
    lo, hi = Fraction(-5, 3), Fraction(7, 4)
    assume = poly.value(p, lo) != 0 and poly.value(p, hi) != 0
    if not assume:
        pytest.skip("an end of the interval is a root")
    # SymPy counts roots in [lo, hi]; with neither end a root that is (lo, hi]
    expected = sympy.Poly(sympy.sqf_part(_sympy_poly(p)), X).count_roots(
        sympy.Rational(-5, 3), sympy.Rational(7, 4)
    )
    assert poly.count_real_roots(p, lo, hi) == expected


def test_zero_polynomial_has_no_count() -> None:
    with pytest.raises(ValueError, match="zero polynomial"):
        poly.count_real_roots(())


# -- reading polynomials ------------------------------------------------------------------
@pytest.mark.parametrize(
    "latex",
    [
        r"x^2-5x+6",
        r"(x-2)(x-3)(2x+1)",
        r"\frac{x^3}{4}-\frac{2}{3}x+1",
        r"(x+1)^{5}-x",
        r"3",
        r"2(x-1)^2-2x^2+4x",
    ],
)
def test_read_polynomial_agrees_with_sympy(latex: str) -> None:
    e = parse_latex(latex).expr
    p = read_polynomial(e, x)
    assert p is not None
    expected = sympy.Poly(sympy.expand(to_sympy(e)), X).all_coeffs()
    assert _sympy_poly(p).all_coeffs() == expected


@pytest.mark.parametrize(
    "latex",
    [r"\frac{x^2-1}{x-1}", r"\sqrt{x}+1", r"\sin x", r"x^{-1}", r"2^{x}", r"x+y", r"\frac{1}{x}"],
)
def test_read_polynomial_refuses_other_expressions(latex: str) -> None:
    assert read_polynomial(parse_latex(latex).expr, x) is None


# -- certificates ---------------------------------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, symbolic_equal, where)


def _check(a: Expr, b: Expr) -> VStatus:
    return same_solutions(a, b, x, _compare).status


def _eq(latex: str) -> Eq:
    e = parse_latex(latex).expr
    assert isinstance(e, Eq)
    return e


def _solutions(eq: Eq) -> list[Expr]:
    """SymPy's real solutions, as IR numbers."""
    found = sympy.solveset(sympy.Eq(to_sympy(eq.lhs), to_sympy(eq.rhs)), X, sympy.S.Reals)
    if found is sympy.S.EmptySet:
        return []
    assert isinstance(found, sympy.FiniteSet)
    return [from_sympy(v) for v in sorted(found, key=sympy.default_sort_key)]


def _cases(values: list[Expr]) -> Expr:
    if not values:
        return In(x, EMPTY_SET)
    eqs = [Eq(x, v) for v in values]
    return eqs[0] if len(eqs) == 1 else Or(tuple(eqs))


EQUATIONS = [
    r"2x+3=7",
    r"x^2-5x+6=0",
    r"x^2=2x+1",
    r"x^3-x=0",
    r"x^3-1=0",
    r"x^4-5x^2+4=0",
    r"x^2+1=0",
    r"(x-1)^2=0",
    r"2x^3-3x^2-11x+6=0",
    r"x^4=16",
]


@pytest.mark.parametrize("latex", EQUATIONS)
def test_solved_form_with_the_oracles_roots_passes(latex: str) -> None:
    eq = _eq(latex)
    assert _check(eq, _cases(_solutions(eq))) == VStatus.PASSED


@pytest.mark.parametrize("latex", EQUATIONS)
def test_a_missing_or_changed_root_fails(latex: str) -> None:
    eq = _eq(latex)
    roots = _solutions(eq)
    if roots:
        assert _check(eq, _cases(roots[:-1])) == VStatus.FAILED
        changed = [*roots[:-1], add(roots[-1], Int(1))]
        if len({str(to_sympy(v)) for v in changed}) == len(changed):
            assert _check(eq, _cases(changed)) == VStatus.FAILED
    else:
        assert _check(eq, Eq(x, Int(0))) == VStatus.FAILED


@pytest.mark.parametrize("latex", EQUATIONS)
def test_zero_product_of_the_oracles_factors(latex: str) -> None:
    eq = _eq(latex)
    _, factors = sympy.factor_list(to_sympy(sub(eq.lhs, eq.rhs)))
    pieces = [from_sympy(f) for f, _ in factors]
    if len(pieces) < 2:
        pytest.skip("irreducible")
    split = Or(tuple(Eq(f, Int(0)) for f in pieces))
    assert _check(eq, split) == VStatus.PASSED
    product = mul(*(power(from_sympy(f), m) if m > 1 else from_sympy(f) for f, m in factors))
    assert _check(eq, Eq(product, Int(0))) == VStatus.PASSED
    wrong = Or((Eq(add(pieces[0], Int(1)), Int(0)), *(Eq(f, Int(0)) for f in pieces[1:])))
    assert _check(eq, wrong) == VStatus.FAILED


def test_irrational_roots_pass_and_a_wrong_one_fails() -> None:
    eq = _eq(r"x^2-2x-1=0")
    good = Or((Eq(x, add(Int(1), Root(Int(2), Int(2)))), Eq(x, sub(Int(1), Root(Int(2), Int(2))))))
    assert _check(eq, good) in (VStatus.PASSED, VStatus.NUMERIC)
    bad = Or((Eq(x, add(Int(1), Root(Int(2), Int(2)))), Eq(x, sub(Int(1), Root(Int(3), Int(2))))))
    assert _check(eq, bad) == VStatus.FAILED


def test_moving_terms_and_dividing() -> None:
    assert _check(_eq(r"2x+3=7"), _eq(r"2x=4")) == VStatus.PASSED
    assert _check(_eq(r"2x=4"), _eq(r"x=2")) == VStatus.PASSED
    assert _check(_eq(r"2x+3=7"), _eq(r"2x=10")) == VStatus.FAILED


def test_every_real_number_and_no_real_number() -> None:
    assert _check(_eq(r"2(x+1)=2x+2"), In(x, REALS)) == VStatus.PASSED
    assert _check(_eq(r"2(x+1)=2x+3"), In(x, REALS)) == VStatus.FAILED
    assert _check(_eq(r"2(x+1)=2x+3"), In(x, EMPTY_SET)) == VStatus.PASSED
    assert _check(_eq(r"x^2+x+1=0"), In(x, EMPTY_SET)) == VStatus.PASSED


def test_a_step_that_changes_the_domain_has_no_certificate() -> None:
    # x/x = 1 holds for x ≠ 0 only: 0 is a real number that does not solve it
    assert _check(_eq(r"\frac{x}{x}=1"), In(x, REALS)) == VStatus.FAILED
    assert _check(_eq(r"\sqrt{x}^2=x"), In(x, REALS)) == VStatus.FAILED
    assert _check(_eq(r"\frac{x}{x}=1"), _eq(r"1=1")) == VStatus.UNKNOWN
    # clearing a denominator without stating x ≠ 1
    assert _check(_eq(r"\frac{x}{x-1}=2"), _eq(r"x=2(x-1)")) == VStatus.UNKNOWN


def test_clearing_denominators_with_the_exclusion_stated() -> None:
    start = _eq(r"\frac{x}{x-1}=2")
    stated = And((start, Ne(x, Int(1))))
    cleared = And((_eq(r"x=2(x-1)"), Ne(x, Int(1))))
    assert _check(start, stated) == VStatus.PASSED
    assert _check(stated, cleared) == VStatus.PASSED
    # an exclusion the domain does not imply is not "stated"
    assert _check(start, And((start, Ne(x, Int(2))))) == VStatus.UNKNOWN


def test_candidates_checked_against_conditions() -> None:
    both = Or((Eq(x, Int(2)), Eq(x, Int(-1))))
    conditioned = And((both, Ge(x, Int(0))))
    assert _check(conditioned, Eq(x, Int(2))) == VStatus.PASSED
    assert _check(conditioned, both) == VStatus.FAILED
    assert _check(conditioned, Eq(x, Int(-1))) == VStatus.FAILED
    excluded = And((both, Ne(x, Int(2))))
    assert _check(excluded, Eq(x, Int(-1))) == VStatus.PASSED
    assert _check(And((Eq(x, Int(1)), Ne(x, Int(1)))), In(x, EMPTY_SET)) == VStatus.PASSED


def test_set_form_and_structure() -> None:
    roots = Or((Eq(x, Int(2)), Eq(x, Int(3))))
    assert _check(roots, In(x, FiniteSet((Int(3), Int(2))))) == VStatus.PASSED
    assert _check(roots, In(x, FiniteSet((Int(3),)))) == VStatus.FAILED
    nested = Or((Eq(x, Int(1)), Or((Eq(x, Int(2)), In(x, EMPTY_SET)))))
    assert normal(nested, x) == Or((Eq(x, Int(1)), Eq(x, Int(2))))
    assert finite_values(nested, x) == (Int(1), Int(2))
    assert finite_values(In(x, EMPTY_SET), x) == ()
    # one case solved at a time, in either order
    split = Or((_eq(r"x-2=0"), _eq(r"x+3=0")))
    assert _check(split, Or((Eq(x, Int(-3)), Eq(x, Int(2))))) == VStatus.PASSED
    assert _check(split, Or((_eq(r"x-2=0"), Eq(x, Int(-3))))) == VStatus.PASSED


def test_domain_conditions() -> None:
    e = parse_latex(r"\frac{\sqrt{x+2}}{x-1}+\ln(x)").expr
    found = domain_conditions(e, x)
    assert found is not None
    assert set(found) == {
        Ne(sub(x, Int(1)), Int(0)),
        Ge(add(x, Int(2)), Int(0)),
        Gt(x, Int(0)),
    }
    # the tangent and the secant need cos x ≠ 0, the cotangent and the cosecant sin x ≠ 0
    cos_x, sin_x = Apply("cos", (x,)), Apply("sin", (x,))
    assert domain_conditions(parse_latex(r"\tan x").expr, x) == (Ne(cos_x, Int(0)),)
    assert domain_conditions(parse_latex(r"\csc x").expr, x) == (Ne(sin_x, Int(0)),)
    assert domain_conditions(parse_latex(r"\arcsin x").expr, x) is None  # not written yet
    assert domain_conditions(parse_latex(r"x^2+\sin x").expr, x) == ()
    assert domain_conditions(Frac(Int(1), x), x) == (Ne(x, Int(0)),)


def test_steps_on_statements_use_the_unknown() -> None:
    def step(before: Expr, after: Expr) -> Step:
        return Step("eq.test", StepKind.REWRITE, Level.MAJOR, Msg.of("t"), before, after)

    good = step(_eq(r"2x+3=7"), _eq(r"2x=4"))
    bad = step(_eq(r"2x+3=7"), _eq(r"x=3"))
    assert step_equivalence(good, unknown=x).status == VStatus.PASSED
    assert step_equivalence(bad, unknown=x).status == VStatus.FAILED
    # without the unknown, v1's equation check applies
    assert step_equivalence(good).status == VStatus.PASSED
