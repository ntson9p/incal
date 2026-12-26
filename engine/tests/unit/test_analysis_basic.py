"""P4.9b: domain, intercepts, parity and period (ADR-0018).

Expected answers come from SymPy (``continuous_domain``, ``solveset``,
``periodicity``, and ``f(-x) ∓ f(x)`` simplified to 0) or from mpmath
values; never from the engine itself. Where SymPy is known to be wrong
(``periodicity(\\sin^2 x)`` is 2π), the cases are checked with mpmath.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import mpmath
import pytest
import sympy
from sympy.calculus.util import continuous_domain, periodicity

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Claim,
    Const,
    ConstKind,
    Domain,
    Expr,
    FiniteSet,
    In,
    Int,
    Interval,
    Ne,
    Neg,
    Sym,
    Tuple,
    Union,
)
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.router import route
from incal.solvers.analysis import solve_domain, solve_parity, solve_period
from incal.verify import equivalent
from incal.verify.analysis import (
    Definition,
    answer_check,
    claim_check,
    domain_check,
    verify_analysis,
)
from incal.verify.check import worst_status

X = Sym("x")
SX = sympy.Symbol("x", real=True)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str) -> Definition:
    problem = route(parse_latex(source).expr, "domain")
    fn = problem.function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _sympy_body(d: Definition) -> sympy.Expr:
    return to_sympy(d.body).subs({sympy.Symbol("x"): SX})


def _sympy_set(s: Expr) -> sympy.Set:
    """An IR set as a SymPy set (for comparing answers in the tests)."""
    if s == REALS:
        return sympy.S.Reals
    if s == EMPTY_SET:
        return sympy.S.EmptySet
    if isinstance(s, FiniteSet):
        return sympy.FiniteSet(*(to_sympy(v) for v in s.items))
    if isinstance(s, Union):
        return sympy.Union(*(_sympy_set(i) for i in s.items))
    assert isinstance(s, Interval)
    lo = -sympy.oo if _infinite(s.lo) else to_sympy(s.lo)
    hi = sympy.oo if _infinite(s.hi) else to_sympy(s.hi)
    return sympy.Interval(lo, hi, s.left_open, s.right_open)


def _infinite(e: Expr) -> bool:
    if isinstance(e, Neg):
        e = e.arg
    return isinstance(e, Const) and e.kind in (ConstKind.INF, ConstKind.NEG_INF)


def _verified(d: Definition, solver: Any) -> Any:
    found = solver(d, Context(variable=d.x))
    return verify_analysis(found, d)


# -- domain --------------------------------------------------------------------------
DOMAINS = [
    r"f(x)=\frac{\sqrt{x+3}}{x}",
    r"\ln(x^2-4)",
    r"\arcsin(2x-1)",
    r"\frac{1}{x^2-1}+\sqrt{4-x^2}",
    r"x^3-3x",
    r"\frac{x}{x^2+1}",
    r"\sqrt{x^2-9}",
    r"\log_2(5-x)",
    r"\frac{1}{\sqrt{x-1}}",
    r"\sqrt{-x^2-1}",
    r"\frac{2x}{x^2-5x+6}",
    r"\sqrt{\frac{x-1}{x+2}}",
]


@pytest.mark.parametrize("source", DOMAINS)
def test_the_domain_is_sympys(source: str) -> None:
    doc = solve(source, "domain")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    d = _definition(source)
    result = _verified(d, solve_domain).result
    assert isinstance(result, In)
    expected = continuous_domain(_sympy_body(d), SX, sympy.S.Reals)
    assert _sympy_set(result.set) == expected


def test_the_domain_in_an_interval_is_sympys() -> None:
    d = _definition(r"\frac{1}{x},\ -2 \le x \le 3")
    result = _verified(d, solve_domain).result
    assert isinstance(result, In)
    expected = continuous_domain(_sympy_body(d), SX, sympy.Interval(-2, 3))
    assert _sympy_set(result.set) == expected


FAMILY_DOMAINS = [
    r"\tan x",
    r"\tan(2x)",
    r"\frac{1}{\sin x}",
    r"\cot(\frac{x}{2})",
    r"\frac{1}{\sin x - \frac{1}{2}}",
    r"\sec(3x)+\sqrt{x}",
    r"\sqrt{x}\tan x",
]


@pytest.mark.parametrize("source", FAMILY_DOMAINS)
def test_points_left_out_are_where_sympy_says_f_is_undefined(source: str) -> None:
    doc = solve(source, "domain")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert [c["latex"] for c in doc["conditions"]] == [r"k \in \mathbb{Z}"]
    d = _definition(source)
    result = _verified(d, solve_domain).result
    expected = continuous_domain(_sympy_body(d), SX, sympy.S.Reals)
    items = result.items if isinstance(result, And) else (result,)
    excluded = [i for i in items if isinstance(i, Ne)]
    assert excluded
    for item in excluded:
        (k,) = (s for s in item.rhs.free_symbols() if s.domain is Domain.INTEGER)
        family = to_sympy(item.rhs)
        for n in range(-3, 4):
            point = family.subs({to_sympy(k): n})
            assert point not in expected, (source, n)
    for i in items:
        if isinstance(i, In):
            assert _sympy_set(i.set).is_superset(expected)


@pytest.mark.parametrize(
    ("source", "f"),
    [
        (r"\operatorname{Ei}(x-1)", lambda x: mpmath.ei(x - 1)),
        (r"\operatorname{li}(x)", mpmath.li),
        (r"\operatorname{Ci}(2-x)", lambda x: mpmath.ci(2 - x)),
        (r"\operatorname{Chi}(x+3)", lambda x: mpmath.chi(x + 3)),
    ],
)
def test_the_domain_of_special_functions_is_where_mpmath_has_real_values(
    source: str, f: Callable[[Any], Any]
) -> None:
    doc = solve(source, "domain")
    assert doc["status"] == "full_steps", doc.get("error_key")
    result = _verified(_definition(source), solve_domain).result
    assert isinstance(result, In)
    found = _sympy_set(result.set)
    for k in range(-20, 21):
        try:
            v = f(mpmath.mpf(k) / 4)
        except (ValueError, ZeroDivisionError):  # a logarithm of 0
            v = mpmath.inf
        real = bool(mpmath.isfinite(v)) and mpmath.im(v) == 0
        assert (sympy.Rational(k, 4) in found) == real, (source, k)


def test_a_part_whose_domain_is_not_known_is_refused() -> None:
    doc = solve(r"\Gamma(x)", "domain")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "domain-unsupported"


@pytest.mark.parametrize(
    ("source", "lo", "hi"), [(r"x^{1/3}", 0, sympy.oo), (r"x^{2/3}(6-x)^{1/3}", 0, 6)]
)
def test_a_principal_power_is_noted(source: str, lo: Any, hi: Any) -> None:
    """``u^{p/q}`` is the principal power (ADR-0018 §2): SymPy's value is
    real exactly on the engine's domain (``continuous_domain`` reads
    ``x^{1/3}`` as the real cube root instead)."""
    doc = solve(source, "domain")
    assert doc["status"] == "full_steps"
    assert [a["id"] for a in doc["assumptions"]] == ["assume-principal-power"]
    d = _definition(source)
    result = _verified(d, solve_domain).result
    assert isinstance(result, In)
    assert _sympy_set(result.set) == sympy.Interval(lo, hi)
    e = _sympy_body(d)
    for point in (-2, -1, sympy.Rational(-1, 3), 0, 1, 3, 6, 7, 20):
        assert bool(e.subs(SX, point).is_real) == (point in sympy.Interval(lo, hi)), point


def test_each_part_of_the_domain_has_its_reason() -> None:
    doc = solve(r"\frac{\sqrt{x+3}}{x}", "domain")
    first = doc["steps"][0]
    assert [c["rule_id"] for c in first["children"]] == ["fn.domain-part", "fn.domain-part"]
    assert "denominator" in first["children"][0]["explanation"]
    assert "radicand" in first["children"][1]["explanation"]


# -- intercepts ----------------------------------------------------------------------
INTERCEPTS = [
    r"f(x)=x^3-3x",
    r"x^2+1",
    r"\frac{x^2-4}{x-1}",
    r"\ln x",
    r"e^x-2",
    r"\sqrt{x+4}-1",
    r"|x|-2",
    r"x^2-5x+6",
    r"\frac{x+1}{x^2+1}",
]


def _intercepts(source: str) -> tuple[set[sympy.Expr], sympy.Expr | None]:
    """The x-intercepts' abscissas and the y-intercept's ordinate, as the
    engine finds them."""
    import incal.pipeline_analysis as pa  # noqa: PLC0415 - the IR of the answer

    d = _definition(source)
    found = pa._intercepts(d, Context(variable=X), None, _compare, True)
    assert found.status == "full_steps"
    assert found.answer is not None and isinstance(found.answer, Tuple)
    x_claim, y_claim = found.answer.items
    assert isinstance(x_claim, Claim) and isinstance(y_claim, Claim)
    xs = set()
    for p in x_claim.items:
        assert isinstance(p, Tuple) and p.items[1] == Int(0)
        xs.add(sympy.nsimplify(to_sympy(p.items[0])))
    y = None
    if y_claim.items:
        (point,) = y_claim.items
        assert isinstance(point, Tuple) and point.items[0] == Int(0)
        y = to_sympy(point.items[1])
    return xs, y


@pytest.mark.parametrize("source", INTERCEPTS)
def test_the_intercepts_are_sympys(source: str) -> None:
    doc = solve(source, "intercepts")
    assert doc["status"] == "full_steps", doc.get("error_key")
    d = _definition(source)
    e = _sympy_body(d)
    xs, y = _intercepts(source)
    expected = sympy.solveset(e, SX, sympy.S.Reals)
    assert expected.is_FiniteSet or expected is sympy.S.EmptySet
    assert {sympy.simplify(v) for v in expected} == {sympy.simplify(v) for v in xs}
    at_zero = e.subs(SX, 0)
    if at_zero.is_finite and at_zero.is_real:
        assert y is not None and sympy.simplify(y - at_zero) == 0
    else:
        assert y is None


def test_intercepts_in_an_interval_keep_the_roots_inside() -> None:
    xs, y = _intercepts(r"x^2-4,\ 0 \le x \le 5")
    expected = sympy.solveset(SX**2 - 4, SX, sympy.Interval(0, 5))
    assert xs == set(expected)
    assert y == -4


def test_a_family_of_x_intercepts_is_plural() -> None:
    doc = solve(r"\sin x", "intercepts")
    assert doc["status"] == "full_steps"
    assert doc["answer"]["latex"].startswith(r"\text{x-intercepts: } (\pi k, 0)")
    for n in range(-3, 4):
        assert sympy.sin(sympy.pi * n) == 0  # each listed point is a zero (SymPy)


# -- parity --------------------------------------------------------------------------
PARITY = [
    r"f(x)=x^3-3x",
    r"x^4-2x^2+1",
    r"x^2+x",
    r"\frac{x}{x^2+1}",
    r"\sin x\cos x",
    r"e^{x}+e^{-x}",
    r"\frac{1}{x^2-1}",
    r"x\sin x",
    r"|x|+1",
    r"\frac{1}{x}",
    r"x^2+x+1",
    r"\tan x",
    r"x^5-x^3",
]


def _sympy_parity(e: sympy.Expr) -> str:
    if sympy.simplify(e.subs(SX, -SX) - e) == 0:
        return "even"
    if sympy.simplify(e.subs(SX, -SX) + e) == 0:
        return "odd"
    return "neither"


@pytest.mark.parametrize("source", PARITY)
def test_the_parity_is_sympys(source: str) -> None:
    doc = solve(source, "parity")
    assert doc["status"] == "full_steps", doc.get("error_key")
    d = _definition(source)
    result = _verified(d, solve_parity).result
    assert isinstance(result, Claim)
    assert result.kind == _sympy_parity(_sympy_body(d))


@pytest.mark.parametrize("source", [r"\sqrt{x}", r"\sqrt{x+3}", r"\ln x"])
def test_a_domain_that_is_not_symmetric_gives_neither(source: str) -> None:
    d = _definition(source)
    expected = continuous_domain(_sympy_body(d), SX, sympy.S.Reals)
    assert any(a in expected and -a not in expected for a in (1, 4))  # SymPy's domain
    result = _verified(d, solve_parity)
    assert result.result == Claim("neither", (Sym("f"),))
    assert result.steps[-1].rule_id == "fn.parity-neither"


# -- period --------------------------------------------------------------------------
PERIODS = [
    r"\sin(2x)",
    r"3\cos(\frac{x}{2})+1",
    r"\tan(3x)",
    r"\sin x+\cos(2x)",
    r"\sin(2x)+\cos(3x)",
    r"\sin x\cos x",
    r"\tan x+\sin x",
    r"\sin(\pi x)",
    r"\sec x",
    r"\cos(4x)-\sin(6x)",
]


@pytest.mark.parametrize("source", PERIODS)
def test_the_period_is_sympys(source: str) -> None:
    doc = solve(source, "period")
    assert doc["status"] == "full_steps", doc.get("error_key")
    d = _definition(source)
    result = _verified(d, solve_period).result
    assert isinstance(result, Claim) and result.kind == "period"
    (t,) = result.items
    assert sympy.simplify(to_sympy(t) - periodicity(_sympy_body(d), SX)) == 0


@pytest.mark.parametrize("source", [r"\sin^2 x", r"\cos^2(3x)"])
def test_even_powers_halve_the_period(source: str) -> None:
    """SymPy's ``periodicity`` gives 2π for ``\\sin^2 x``; mpmath shows that
    the engine's period repeats the function and its halves and thirds do
    not."""
    d = _definition(source)
    result = _verified(d, solve_period).result
    (t,) = result.items
    e = sympy.lambdify(SX, _sympy_body(d), "mpmath")
    period = sympy.N(to_sympy(t), 30)
    with mpmath.workdps(30):
        points = [mpmath.mpf(a) / 7 for a in range(1, 6)]
        assert all(abs(e(a + period) - e(a)) < 1e-20 for a in points)
        for p in (2, 3):
            assert any(abs(e(a + period / p) - e(a)) > 1e-5 for a in points)


def test_a_rational_function_is_not_periodic() -> None:
    assert periodicity(SX**2 + 1, SX) is None  # SymPy
    doc = solve(r"x^2+1", "period")
    assert doc["status"] == "full_steps"
    assert doc["answer"]["latex"] == r"\text{not periodic}"


@pytest.mark.parametrize(
    ("source", "key"),
    [("5", "period-constant"), (r"x\sin x", "period-unknown"), (r"e^x", "period-unknown")],
)
def test_periods_it_cannot_find_are_refused(source: str, key: str) -> None:
    doc = solve(source, "period")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key


# -- the certificates reject wrong claims ---------------------------------------------
PI = Const(ConstKind.PI)


def _pt(a: Expr) -> Tuple:
    return Tuple((a, Int(0)))


@pytest.mark.parametrize(
    ("source", "claim"),
    [
        # SymPy: x^3 - 3x has three real roots
        (r"x^3-3x", Claim("x_intercepts", (_pt(Int(0)), _pt(parse_latex(r"\sqrt{3}").expr)))),
        # SymPy: the value at 0 is -1
        (r"x^2-1", Claim("y_intercept", (Tuple((Int(0), Int(1))),))),
        # SymPy: 0 is in the domain of x^2 - 1
        (r"x^2-1", Claim("y_intercept", ())),
        # SymPy: f(-x) + f(x) simplifies to 0, f(-x) - f(x) does not
        (r"x^3-3x", Claim("even", (Sym("f"),))),
        (r"x^3-3x", Claim("neither", (Sym("f"),))),
        # SymPy: periodicity(sin 2x) is pi, so 2pi is not the smallest
        (r"\sin(2x)", Claim("period", (parse_latex(r"2\pi").expr,))),
        # SymPy: periodicity(sin 2x) is pi, so pi/2 is not a period
        (r"\sin(2x)", Claim("period", (parse_latex(r"\frac{\pi}{2}").expr,))),
    ],
)
def test_a_wrong_claim_fails(source: str, claim: Claim) -> None:
    d = _definition(source)
    assert claim_check(claim, d, _compare).status is VStatus.FAILED


def test_a_wrong_domain_fails() -> None:
    d = _definition(r"\frac{1}{x}")
    assert continuous_domain(1 / SX, SX, sympy.S.Reals) != sympy.Interval.open(0, sympy.oo)
    wrong = In(X, Interval(Int(0), Const(ConstKind.INF), True, True))
    assert domain_check(wrong, d, _compare).status is VStatus.FAILED


def test_sympys_period_of_a_square_is_rejected() -> None:
    """SymPy's 2π for ``\\sin^2 x``: half of it repeats the function too."""
    d = _definition(r"\sin^2 x")
    two_pi = parse_latex(r"2\pi").expr
    assert claim_check(Claim("period", (two_pi,)), d, _compare).status is VStatus.FAILED


# -- every step verified, deterministic ----------------------------------------------
@pytest.mark.parametrize(
    ("source", "task"),
    [(s, "domain") for s in DOMAINS[:4] + FAMILY_DOMAINS[:2]]
    + [(s, "parity") for s in PARITY[:5]]
    + [(s, "period") for s in PERIODS[:5]],
)
def test_every_step_is_verified(source: str, task: str) -> None:
    d = _definition(source)
    solver = {"domain": solve_domain, "parity": solve_parity, "period": solve_period}[task]
    verified = _verified(d, solver)
    assert worst_status(verified.steps) in (VStatus.PASSED, VStatus.NUMERIC)
    check = (
        domain_check(verified.result, d, _compare, verified.steps)
        if task == "domain"
        else answer_check(verified.result, d, _compare)
    )
    assert check.status in (VStatus.PASSED, VStatus.NUMERIC)


@pytest.mark.parametrize(
    ("source", "task"),
    [(r"\frac{\sqrt{x+3}}{x}", "domain"), (r"x^3-3x", "intercepts"), (r"\tan x", "period")],
)
def test_solutions_are_deterministic(source: str, task: str) -> None:
    assert solve(source, task) == solve(source, task)


def test_steps_are_written_in_words() -> None:
    for source, task in [
        (r"\frac{\sqrt{x+3}}{x}", "domain"),
        (r"\tan(2x)", "domain"),
        (r"x^3-3x", "intercepts"),
        (r"\ln x", "intercepts"),
        (r"x^2+x", "parity"),
        (r"\sqrt{x}", "parity"),
        (r"\sin x\cos x", "period"),
        (r"\sin(2x)+\cos(3x)", "period"),
        (r"x^2", "period"),
    ]:
        doc = solve(source, task)
        for step in doc["steps"]:
            for s in (step, *step.get("children", [])):
                assert s["title"] and "fn-" not in s["title"], (source, s)
                assert s["explanation"] and "fn-" not in s["explanation"], (source, s)


def test_the_y_intercept_is_an_exact_value() -> None:
    assert sympy.sin(0) + 1 == 1  # SymPy
    doc = solve(r"\sin x+1", "intercepts")
    assert doc["answer"]["latex"].endswith(r"\text{y-intercept: } (0, 1)")
