"""Property-based tests (docs/07 §3): for random expressions in the
Phase 0 grammar (sums of constant multiples of powers of x), the derivative
solver succeeds, no step fails verification and the answer agrees with the
SymPy oracle. Derandomized so CI runs are reproducible."""

from __future__ import annotations

from fractions import Fraction

from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, mul, num, sym
from incal.ir.nodes import Derivative, Expr, Int, Neg, Pow
from incal.solvers.derivative import solve_derivative
from incal.verify import equivalent, verify_derivation, worst_status

x = sym("x")

coefficients = st.integers(min_value=-9, max_value=9).filter(lambda n: n != 0)
exponents = st.one_of(
    st.integers(min_value=-4, max_value=6).filter(lambda n: n not in (0, 1)),
    st.sampled_from([Fraction(1, 2), Fraction(3, 2), Fraction(-1, 2), Fraction(2, 3)]),
)


@st.composite
def terms(draw: st.DrawFn) -> Expr:
    c = draw(coefficients)
    kind = draw(st.sampled_from(["power", "linear", "constant"]))
    if kind == "constant":
        return num(c)
    body: Expr = x if kind == "linear" else Pow(x, num(draw(exponents)))
    if c == 1:
        return body
    if c == -1:
        return Neg(body)
    return Neg(mul(Int(-c), body)) if c < 0 else mul(Int(c), body)


@st.composite
def problems(draw: st.DrawFn) -> Derivative:
    parts = draw(st.lists(terms(), min_size=1, max_size=4))
    order = draw(st.sampled_from([1, 1, 1, 2]))
    return Derivative(add(*parts), x, order)


@settings(
    max_examples=40,
    derandomize=True,
    deadline=None,
    suppress_health_check=[HealthCheck.too_slow],
)
@given(problems())
def test_random_polynomials_differentiate_and_verify(problem: Derivative) -> None:
    d = solve_derivative(problem, Context(variable=x))
    assert d is not None
    d = verify_derivation(d)
    assert worst_status(d.steps) != VStatus.FAILED
    expected = oracle.differentiate(problem.expr, problem.var, problem.order)
    assert equivalent(d.result, expected).status in (VStatus.PASSED, VStatus.NUMERIC)
