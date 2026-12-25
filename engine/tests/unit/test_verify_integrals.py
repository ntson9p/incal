"""Verification of integrals (docs/07 §1.1, docs/13 §3.5): antiderivatives
up to a constant, substitution steps, definite integrals by quadrature.

Correct antiderivatives come from the SymPy oracle at test time (CLAUDE.md:
expected answers come from oracles); the wrong ones are deliberate
perturbations.
"""

from __future__ import annotations

import random
import signal
import sys
import threading
import time
from fractions import Fraction

import mpmath
import pytest

from incal import oracle
from incal.core.steps import Level, Msg, Step, StepKind, VStatus
from incal.ir.build import add, apply, sym
from incal.ir.nodes import Apply, At, Const, ConstKind, Expr, Int, Integral, Mul, Sym
from incal.parse import parse_latex
from incal.verify import (
    antiderivative,
    check,
    equivalent,
    equivalent_up_to_constant,
    step_equivalence,
)
from incal.verify.check import derivative_view
from incal.verify.evaluate import mp_value
from incal.verify.intervals import UnsupportedError, derivative

x, u = sym("x"), sym("u")


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


@pytest.mark.parametrize(
    "integrand",
    [
        r"x e^{x}",
        r"\sin x\cos x",
        r"\frac{1}{1+x^2}",
        r"\frac{1}{\sqrt{1-x^2}}",
        r"x^{3}-2x+5",
        r"e^{-x^2}",
        r"\frac{\sin x}{x}",
    ],
)
def test_oracle_antiderivatives_verify(integrand: str) -> None:
    f = p(integrand)
    F = oracle.integrate(f, x)
    v = antiderivative(f, F, x, oracle.symbolic_equal)
    assert v.status in (VStatus.PASSED, VStatus.NUMERIC), v.method


@pytest.mark.parametrize(
    ("integrand", "wrong"),
    [
        (r"x e^{x}", r"x e^{x}+e^{x}"),
        (r"\cos x", r"-\sin x"),
        (r"x^{2}", r"\frac{x^{3}}{3}+x"),
    ],
)
def test_wrong_antiderivatives_fail(integrand: str, wrong: str) -> None:
    v = antiderivative(p(integrand), p(wrong), x)
    assert v.status == VStatus.FAILED
    assert "derivatives differ" in v.method


def test_a_constant_does_not_matter() -> None:
    f = p(r"\sec^2 x")
    F = add(oracle.integrate(f, x), Int(7), sym("C"))
    assert antiderivative(f, F, x).status != VStatus.FAILED


def test_complex_antiderivative_of_a_real_integrand_fails() -> None:
    # SymPy's log(x) for 1/x is not real for x < 0 (docs/05 §7: ln|x|)
    f = p(r"\frac{1}{x}")
    assert antiderivative(f, oracle.integrate(f, x), x).status == VStatus.FAILED
    assert antiderivative(f, p(r"\ln|x|"), x).status == VStatus.NUMERIC


def test_antiderivative_valid_on_one_interval_only_fails() -> None:
    # arcsec x has derivative 1/(|x|√(x²−1)), not 1/(x√(x²−1)), for x < −1
    v = antiderivative(p(r"\frac{1}{x\sqrt{x^2-1}}"), Apply("arcsec", (x,)), x)
    assert v.status == VStatus.FAILED


@pytest.mark.parametrize(
    "integrand",
    [
        r"\frac{1}{i+\cot x}",
        r"e^{ix}",
        r"\frac{x}{(1+ix)^{2}}",
        # real at the isolated points where tan(c + x) = 0, which rational
        # points hit (c = 2, x = -2)
        r"\frac{\cos(c+x)}{1+i\tan(c+x)}",
    ],
)
def test_an_integrand_with_i_that_is_real_nowhere_is_checked_with_complex_values(
    integrand: str,
) -> None:
    f = p(integrand)
    F = oracle.integrate(f, x)
    v = antiderivative(f, F, x, oracle.symbolic_equal)
    assert v.status in (VStatus.PASSED, VStatus.NUMERIC), v.method
    assert "real nowhere" in v.method
    assert antiderivative(f, add(F, x), x).status is VStatus.FAILED


def test_without_i_a_nowhere_real_integrand_stays_unverified() -> None:
    # sampling cannot rule out a narrow interval where it is real
    f = p(r"\frac{1}{\sqrt{-9-4x^2}}")
    v = antiderivative(f, oracle.integrate(f, x), x)
    assert v.status is VStatus.UNKNOWN, v.method


def test_only_points_where_the_integrand_is_real_count() -> None:
    # arcsin x is real only on [-1, 1], where 1/√(1−x²) is real
    v = antiderivative(p(r"\frac{1}{\sqrt{1-x^2}}"), apply("arcsin", x), x)
    assert v.status in (VStatus.PASSED, VStatus.NUMERIC)


def test_a_point_where_a_denominator_is_zero_proves_nothing(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    # Rubi's optimal answer (rubi-6.7.1-0885, d renamed k), valid where
    # b^2 != k^2 and b^2 != 9k^2. At b = 4, k = 4/3 its denominators are 0;
    # 50-digit rounding made that point a false "derivatives differ".
    integrand = p(r"e^{a+bx}\cosh^{3}(c+kx)")
    answer = p(
        r"-\frac{6bk^{2}e^{a+bx}\cosh(c+kx)}{b^{4}-10b^{2}k^{2}+9k^{4}}"
        r"+\frac{be^{a+bx}\cosh^{3}(c+kx)}{b^{2}-9k^{2}}"
        r"+\frac{6k^{3}e^{a+bx}\sinh(c+kx)}{b^{4}-10b^{2}k^{2}+9k^{4}}"
        r"-\frac{3ke^{a+bx}\cosh^{2}(c+kx)\sinh(c+kx)}{b^{2}-9k^{2}}"
    )
    pole = {"a": Fraction(-10, 9), "b": Fraction(4), "c": Fraction(3), "k": Fraction(4, 3)}
    draw = check._draw
    drawn: list[str] = []

    def at_the_pole_first(rng: random.Random, s: Sym) -> Fraction:
        drawn.append(s.name)
        if len(drawn) <= len(pole) + 1:
            return pole.get(s.name, Fraction(2))
        return draw(rng, s)

    monkeypatch.setattr(check, "_draw", at_the_pole_first)
    result = antiderivative(integrand, answer, x)
    assert result.status is VStatus.NUMERIC, result.method


def test_derivative_view() -> None:
    integral = Integral(p(r"\cos x"), x)
    assert derivative_view(integral, x) == p(r"\cos x")
    assert derivative_view(Int(3), x) == Int(0)
    # an integral inside a function cannot be seen through
    assert derivative_view(Apply("sin", (integral,)), x) is None
    # nor one multiplied by something that depends on x
    assert derivative_view(Mul((x, integral)), x) is None


def test_linearity_step_is_checked_up_to_a_constant() -> None:
    before = p(r"\int (x^{2}+\cos x)\,dx")
    after = add(Integral(p("x^2"), x), Integral(p(r"\cos x"), x))
    assert equivalent_up_to_constant(before, after, x).status != VStatus.FAILED
    wrong = add(Integral(p("x^2"), x), Integral(p(r"\sin x"), x))
    assert equivalent_up_to_constant(before, wrong, x).status == VStatus.FAILED


def _step(before: Expr, after: Expr, bindings: tuple[tuple[str, Expr], ...] = ()) -> Step:
    return Step(
        rule_id="test.step",
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of("test"),
        before=before,
        after=after,
        bindings=bindings,
    )


def test_substitution_steps_use_their_bindings() -> None:
    u_value = (("u", p("x^2")),)
    change = _step(p(r"\int 2x\cos(x^{2})\,dx"), Integral(p(r"\cos u"), u), u_value)
    assert step_equivalence(change).status != VStatus.FAILED
    wrong = _step(p(r"\int 2x\cos(x^{2})\,dx"), Integral(p(r"2\cos u"), u), u_value)
    assert step_equivalence(wrong).status == VStatus.FAILED
    back = _step(p(r"\sin u"), p(r"\sin(x^{2})"), u_value)
    assert step_equivalence(back).status != VStatus.FAILED
    wrong_back = _step(p(r"\sin u"), p(r"\sin(x^{3})"), u_value)
    assert step_equivalence(wrong_back).status == VStatus.FAILED


def test_antiderivative_at_a_new_variable_uses_the_chain_rule() -> None:
    expr = At(Integral(p(r"\cos u"), u), u, p("x^2"))
    view = derivative_view(expr, x)
    assert view is not None
    with mpmath.workdps(30):
        value = mp_value(view, {x: mpmath.mpf(1) / 2})
        expected = 2 * mpmath.mpf(1) / 2 * mpmath.cos(mpmath.mpf(1) / 4)
        assert abs(value - expected) < mpmath.mpf(10) ** -20


def test_steps_without_integrals_are_plain_equalities() -> None:
    assert step_equivalence(_step(p("2x+2x"), p("4x"))).status == VStatus.PASSED
    assert step_equivalence(_step(p("2x+2x"), p("4x+1"))).status == VStatus.FAILED


# -- definite integrals -----------------------------------------------------------------
def test_definite_integrals_by_quadrature() -> None:
    value = oracle.integrate_definite(p("x^2"), x, Int(0), Int(1))
    assert equivalent(p(r"\int_{0}^{1}x^{2}\,dx"), value).status == VStatus.NUMERIC
    assert equivalent(p(r"\int_{0}^{1}x^{2}\,dx"), p(r"\frac{1}{2}")).status == VStatus.FAILED
    gauss = Integral(p("e^{-x^2}"), x, Int(0), Const(ConstKind.INF))
    half_root_pi = oracle.integrate_definite(p("e^{-x^2}"), x, Int(0), Const(ConstKind.INF))
    assert equivalent(gauss, half_root_pi).status == VStatus.NUMERIC


def test_endpoint_singularities_are_integrated() -> None:
    # tanh-sinh needs guard digits for 1/√ at both ends
    e = p(r"\int_{0}^{1}\frac{1}{\sqrt{x(1-x)}}\,dx")
    value = oracle.integrate_definite(p(r"\frac{1}{\sqrt{x(1-x)}}"), x, Int(0), Int(1))
    assert equivalent(e, value).status == VStatus.NUMERIC


def test_a_pole_inside_the_interval_has_no_value() -> None:
    with mpmath.workdps(50):
        assert mp_value(p(r"\int_{-1}^{1}\frac{1}{x^{2}}\,dx"), {}) is None


def test_indefinite_integrals_have_no_value() -> None:
    assert mp_value(Integral(x, x), {x: mpmath.mpf(1)}) is None


# -- special functions -----------------------------------------------------------------------
@pytest.mark.parametrize(
    "name", ["erf", "erfc", "erfi", "Si", "Ci", "Shi", "Chi", "Ei", "li", "Gamma"]
)
def test_special_functions_round_trip_through_the_oracle(name: str) -> None:
    e = Apply(name, (x,))
    assert oracle.from_sympy(oracle.to_sympy(e)) == e
    with mpmath.workdps(30):
        assert mp_value(e, {x: mpmath.mpf(3) / 2}) is not None


def test_polylog_takes_two_arguments() -> None:
    e = Apply("polylog", (Int(2), x))
    assert oracle.from_sympy(oracle.to_sympy(e)) == e
    with pytest.raises(ValueError, match="polylog"):
        Apply("polylog", (x,))


@pytest.mark.parametrize("order", [2, 3, 5])
def test_the_derivative_of_a_polylogarithm(order: int) -> None:
    slope = derivative(Apply("polylog", (Int(order), Mul((Int(-2), x)))), x)
    with mpmath.workdps(30):
        for at in (mpmath.mpf(-1) / 3, mpmath.mpf(1) / 7, mpmath.mpf(3)):
            expected = mpmath.diff(lambda t: mpmath.polylog(order, -2 * t).real, at)
            found = mp_value(slope, {x: at})
            assert found is not None
            assert abs(found - expected) < mpmath.mpf(10) ** -15
    with pytest.raises(UnsupportedError):
        derivative(Apply("polylog", (sym("s"), x)), x)


def test_logarithmic_singularities_have_no_value() -> None:
    with mpmath.workdps(30):
        assert mp_value(Apply("li", (Int(1),)), {}) is None
        assert mp_value(Apply("Ci", (Int(0),)), {}) is None


# -- the oracle -----------------------------------------------------------------------------
def test_oracle_refuses_what_it_cannot_integrate() -> None:
    with pytest.raises(oracle.OracleError):
        oracle.integrate(p("x^{x}"), x)


def test_symbolic_check_does_not_integrate() -> None:
    assert oracle.symbolic_equal(Integral(x, x), p(r"\frac{x^2}{2}")) is None


@pytest.mark.skipif(
    not hasattr(signal, "setitimer") or threading.current_thread() is not threading.main_thread(),
    reason="needs SIGALRM in the main thread",
)
def test_time_limit_interrupts_and_nests() -> None:
    start = time.monotonic()
    with pytest.raises(oracle.OracleTimeoutError), oracle.time_limit(0.2):
        while True:
            time.sleep(0.01)
    assert time.monotonic() - start < 2
    # an inner limit never outlives an outer one, and the outer one survives it
    with pytest.raises(oracle.OracleTimeoutError), oracle.time_limit(0.3):
        with oracle.time_limit(5):
            pass
        while True:
            time.sleep(0.01)
    assert signal.getitimer(signal.ITIMER_REAL)[0] == 0


@pytest.mark.skipif(
    not hasattr(signal, "setitimer") or threading.current_thread() is not threading.main_thread(),
    reason="needs SIGALRM in the main thread",
)
def test_time_limit_cannot_be_swallowed() -> None:
    # SymPy's integrator catches ValueError (and Exception) in many places;
    # the limit must still end the block, and arrive as OracleTimeoutError
    start = time.monotonic()
    with pytest.raises(oracle.OracleTimeoutError), oracle.time_limit(0.2):
        while time.monotonic() - start < 5:
            try:
                time.sleep(0.01)
            except Exception:  # what library code does
                continue
    assert time.monotonic() - start < 2
    assert signal.getitimer(signal.ITIMER_REAL)[0] == 0


@pytest.mark.skipif(
    not hasattr(signal, "setitimer") or threading.current_thread() is not threading.main_thread(),
    reason="needs SIGALRM in the main thread",
)
def test_a_repeat_alarm_while_the_limit_ends_is_ignored() -> None:
    """Unwinding a deep SymPy stack can outlast the repeat interval: an
    alarm that lands in the limit's own code (turning the first alarm into
    OracleTimeoutError) is ignored, never raised past the limit."""
    from incal.oracle import limits  # noqa: PLC0415

    cm = limits.time_limit(30)
    cm.__enter__()
    handler = signal.getsignal(signal.SIGALRM)
    assert callable(handler)
    handler(signal.SIGALRM, cm.gen.gi_frame)  # inside time_limit itself: ignored
    try:
        handler(signal.SIGALRM, sys._getframe())  # inside the block: raised
    except BaseException as alarm:  # the alarm is a BaseException
        first = alarm
    else:
        pytest.fail("the alarm was not raised inside the block")
    with pytest.raises(oracle.OracleTimeoutError):
        cm.__exit__(type(first), first, first.__traceback__)
    assert signal.getitimer(signal.ITIMER_REAL)[0] == 0


def test_symbols_named_like_bindings_are_wrapped() -> None:
    # a step written in u is checked with u = x + 1
    st = _step(Sym("u"), p("x+1"), (("u", p("x+1")),))
    assert step_equivalence(st).status == VStatus.PASSED


def test_realness_sweep_reaches_beyond_the_derivative_points() -> None:
    # (x + 4)^{1/3} is the principal (complex) root below -4, where the
    # integrand x \sqrt[3]{x + 4} is real: a deliberately wrong form of the
    # antiderivative that agrees with it on [-4, 4].
    x = Sym("x")
    f = parse_latex(r"x\sqrt[3]{x+4}").expr
    wrong = parse_latex(r"\frac{3(x+4)^{7/3}}{7}-3(x+4)^{4/3}").expr
    assert antiderivative(f, wrong, x).status == VStatus.FAILED
    real = parse_latex(r"\frac{3\sqrt[3]{x+4}^{7}}{7}-3\sqrt[3]{x+4}^{4}").expr
    assert antiderivative(f, real, x).status != VStatus.FAILED


@pytest.mark.parametrize(
    "problem",
    [
        r"\int_{-\infty}^{0} e^x\,dx",
        r"\int_{-\infty}^{\infty}\frac{1}{1+x^2}\,dx",
        r"\int_{-2}^{2}|x|\,dx",
        r"\int_{-3}^{1}|x+1|\,dx",
    ],
)
def test_quadrature_on_infinite_ranges_and_kinks(problem: str) -> None:
    goal = parse_latex(problem).expr
    assert isinstance(goal, Integral)
    assert goal.lower is not None and goal.upper is not None
    value = oracle.integrate_definite(goal.expr, goal.var, goal.lower, goal.upper)
    assert equivalent(goal, value).status == VStatus.NUMERIC
    assert equivalent(goal, add(value, Int(1))).status == VStatus.FAILED


@pytest.mark.parametrize(
    ("latex", "edges"),
    [
        (r"\frac{(a+bx)^3}{(c+kx)^2}", False),
        (r"e^{x}\sin x + \tan x + \arctan x", False),
        (r"\ln|x+1| + x^{-3} + \sqrt[3]{x}", False),  # real wherever defined
        (r"\sqrt{1-x^2}", True),  # x = ±1 end its real domain
        (r"\ln(x+1)", True),
        (r"\arcsin x", True),
        (r"x^{\frac{1}{2}}", True),
        (r"x^{n}", True),
        (r"\int_0^x \sqrt{t}\,dt", True),
    ],
)
def test_where_the_real_domain_may_end(latex: str, edges: bool) -> None:
    from incal.verify.check import may_have_edges  # noqa: PLC0415

    assert may_have_edges(parse_latex(latex).expr) is edges
