"""P4.9c: critical points, monotonicity and local extrema (ADR-0018).

Expected answers come from SymPy: the critical points are the zeros of
``diff(f)`` inside the domain (``solveset`` on the interior of
``continuous_domain``) and the interior points where ``diff(f)`` is not
continuous; ``f`` increases (decreases) where ``solveset(diff(f) > 0)``
(``< 0``) says, up to those points; the local extrema follow from these
sets by the first-derivative test, with values ``f(c)`` from SymPy. For
functions with cube roots or absolute values (where SymPy's derivative
brings in ``sign``), the claims are checked with mpmath values of SymPy's
``f``: monotone on each interval claimed, larger (smaller) near a local
maximum (minimum). Never from the engine itself.
"""

from __future__ import annotations

from itertools import pairwise
from typing import Any

import mpmath
import pytest
import sympy
from sympy.calculus.util import continuous_domain

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Claim,
    Const,
    ConstKind,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    In,
    Int,
    Interval,
    Meta,
    Neg,
    Or,
    Sym,
    Tuple,
    Union,
)
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition, answer_check
from incal.verify.chart import critical_check
from incal.verify.signs import decide

X = Sym("x")
SX = sympy.Symbol("x", real=True)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str = "critical_points") -> Definition:
    problem = route(parse_latex(source).expr, task)
    fn = problem.function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _found(source: str, task: str) -> Any:
    d = _definition(source, task)
    return SOLVERS[task](d, Context(variable=d.x), None, _compare, False)


def _sympy(e: Expr) -> sympy.Expr:
    return to_sympy(e).subs({sympy.Symbol("x"): SX})


def _infinite(e: Expr) -> bool:
    if isinstance(e, Neg):
        e = e.arg
    return isinstance(e, Const) and e.kind in (ConstKind.INF, ConstKind.NEG_INF)


def _sympy_set(s: Expr) -> sympy.Set:
    if s == REALS:
        return sympy.S.Reals
    if s == EMPTY_SET:
        return sympy.S.EmptySet
    if isinstance(s, FiniteSet):
        return sympy.FiniteSet(*(_sympy(v) for v in s.items))
    if isinstance(s, Union):
        return sympy.Union(*(_sympy_set(i) for i in s.items))
    assert isinstance(s, Interval)
    lo = -sympy.oo if _infinite(s.lo) else _sympy(s.lo)
    hi = sympy.oo if _infinite(s.hi) else _sympy(s.hi)
    return sympy.Interval(lo, hi, s.left_open, s.right_open)


def _interval_set(d: Definition) -> sympy.Set:
    """The interval the function is given on (ℝ without one)."""
    if d.interval is None:
        return sympy.S.Reals
    items = d.interval.items if isinstance(d.interval, And) else (d.interval,)
    out: sympy.Set = sympy.S.Reals
    for item in items:
        out = out.intersect(
            sympy.solveset(_sympy(item.lhs) - _sympy(item.rhs) < 0, SX, sympy.S.Reals)
            if type(item).__name__ == "Lt"
            else sympy.solveset(_sympy(item.lhs) - _sympy(item.rhs) <= 0, SX, sympy.S.Reals)
        )
    return out


def _points(statement: Expr) -> sympy.Set:
    """``x = a or …`` (or ``x \\in ∅``) as a SymPy set."""
    if statement == In(X, EMPTY_SET):
        return sympy.S.EmptySet
    items = statement.items if isinstance(statement, Or) else (statement,)
    out = []
    for item in items:
        assert isinstance(item, Eq) and item.lhs == X
        out.append(_sympy(item.rhs))
    return sympy.FiniteSet(*out)


def _claims(answer: Expr) -> dict[str, list[Expr]]:
    assert isinstance(answer, Tuple)
    out: dict[str, list[Expr]] = {}
    for c in answer.items:
        assert isinstance(c, Claim)
        out[c.kind] = list(c.items)
    return out


# -- the SymPy reference ---------------------------------------------------------------
class Reference:
    """Critical points, sign sets and local extrema, from SymPy."""

    def __init__(self, d: Definition, within: sympy.Set | None = None) -> None:
        f = _sympy(d.body)
        self.f = f
        domain = continuous_domain(f, SX, within or _interval_set(d))
        inner = domain.interior
        fp = sympy.diff(f, SX)
        zeros = sympy.solveset(fp, SX, inner)
        undefined = sympy.Complement(inner, continuous_domain(fp, SX, inner))
        assert zeros.is_empty or isinstance(zeros, sympy.FiniteSet), zeros
        assert undefined.is_empty or isinstance(undefined, sympy.FiniteSet), undefined
        self.critical = sympy.Union(zeros, undefined)
        self.positive = sympy.solveset(fp > 0, SX, inner)
        self.negative = sympy.solveset(fp < 0, SX, inner)

    def turns(self) -> tuple[list[sympy.Expr], list[sympy.Expr]]:
        """The local maxima and minima by the first-derivative test."""
        points = sorted(self.critical, key=float)
        maxima, minima = [], []
        for c in points:
            gaps = [abs(float(c - q)) for q in points if q != c] + [1.0]
            delta = sympy.Rational(min(gaps)) / 4 if min(gaps) < 1 else sympy.Rational(1, 4)
            left, right = sympy.Interval.open(c - delta, c), sympy.Interval.open(c, c + delta)
            if left.is_subset(self.positive) and right.is_subset(self.negative):
                maxima.append(c)
            elif left.is_subset(self.negative) and right.is_subset(self.positive):
                minima.append(c)
        return maxima, minima


SMOOTH = [
    r"f(x)=x^3-3x",
    r"f(x)=x^4-2x^2",
    r"f(x)=xe^{-x}",
    r"f(x)=\frac{\ln x}{x}",
    r"f(x)=x\sqrt{4-x^2}",
    r"f(x)=\frac{x}{x^2+1}",
    r"f(x)=x+\frac{1}{x}",
    r"f(x)=x\ln x",
    r"f(x)=\frac{x^2}{x-1}",
    r"f(x)=e^{-x^2}",
    r"f(x)=\frac{x^2-1}{x^2+1}",
    r"f(x)=x^3-6x^2+9x+1",
    r"f(x)=\ln(x^2+1)",
    r"f(x)=x^2e^{-x}",
    r"f(x)=x-\ln x",
    r"f(x)=\frac{x^3}{x^2-4}",
    r"f(x)=x^5-5x",
    r"f(x)=\sqrt{x^2+1}",
    r"f(x)=x\sqrt{x+3}",
    r"f(x)=\frac{1}{x^2-1}",
    r"f(x)=\frac{x}{\ln x}",
    r"f(x)=x^3",
    r"f(x)=e^x",
    r"f(x)=\frac{1}{x}",
    r"f(x)=\sqrt{x}",
    r"f(x)=x^2,\ -1\le x\le 2",
    r"f(x)=\sin x+\cos x,\ 0\le x\le 2\pi",
    r"f(x)=\sin x,\ 0\le x\le 2\pi",
    r"f(x)=\cos^2 x,\ 0\le x\le \pi",
]


@pytest.mark.parametrize("source", SMOOTH)
def test_the_critical_points_are_sympys(source: str) -> None:
    found = _found(source, "critical_points")
    assert found.status == "full_steps"
    assert found.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
    expected = Reference(_definition(source)).critical
    assert _points(found.answer) == expected


@pytest.mark.parametrize("source", SMOOTH)
def test_increasing_and_decreasing_are_sympys(source: str) -> None:
    found = _found(source, "monotonicity")
    assert found.status == "full_steps"
    ref = Reference(_definition(source))
    claims = _claims(found.answer)
    for kind, signs in (("increasing", ref.positive), ("decreasing", ref.negative)):
        claimed = sympy.Union(*(_sympy_set(i) for i in claims[kind]))
        # joined across a critical point where f is continuous: the same set
        # up to the critical points
        assert sympy.Complement(claimed, ref.critical) == signs, kind
        for i in claims[kind]:
            assert isinstance(i, Interval) and i.left_open and i.right_open


@pytest.mark.parametrize("source", SMOOTH)
def test_the_local_extrema_are_sympys(source: str) -> None:
    found = _found(source, "extrema")
    assert found.status == "full_steps"
    ref = Reference(_definition(source))
    maxima, minima = ref.turns()
    claims = _claims(found.answer)
    for kind, expected in (("local_max", maxima), ("local_min", minima)):
        items = claims[kind]
        assert len(items) == len(expected), kind
        for item in items:
            assert isinstance(item, Eq)
            (c,) = item.lhs.args  # type: ignore[attr-defined]
            point = _sympy(c)
            assert any(sympy.simplify(point - e) == 0 for e in expected), (kind, point)
            assert sympy.simplify(_sympy(item.rhs) - ref.f.subs(SX, point)) == 0


def test_a_principal_power_is_defined_for_a_nonnegative_base() -> None:
    """``x^{2/3}`` is a principal power (ADR-0018, ``assume-principal-power``):
    SymPy's reference on ``[0, \\infty)``, where incal reads it as defined.
    The end 0 is not a critical point, and the solution says so."""
    source = r"f(x)=x^{2/3}(x-5)"
    ref = Reference(_definition(source), sympy.Interval(0, sympy.oo))
    assert _points(_found(source, "critical_points").answer) == ref.critical
    maxima, minima = ref.turns()
    claims = _claims(_found(source, "extrema").answer)
    assert len(claims["local_max"]) == len(maxima)
    assert len(claims["local_min"]) == len(minima)
    notes = [a["id"] for a in solve(source, "critical_points")["assumptions"]]
    assert "assume-principal-power" in notes
    assert "assume-critical-interior" in notes


# -- cube roots and absolute values: mpmath values of SymPy's f --------------------------
NOT_SMOOTH = [
    r"f(x)=\sqrt[3]{x}",
    r"f(x)=\sqrt[3]{x}(x-4)",
    r"f(x)=\sqrt[3]{x^2}(x-5)",
    r"f(x)=|x^2-4|",
    r"f(x)=|x|",
    r"f(x)=(x^2-1)^{2/3}",
]


def _value(f: sympy.Expr, t: mpmath.mpf) -> mpmath.mpf:
    with mpmath.workdps(30):
        return mpmath.mpf(sympy.N(f.subs(SX, sympy.Float(str(t), 30)), 30))


def _probe(lo: Expr, hi: Expr) -> list[mpmath.mpf]:
    a = mpmath.mpf(-8) if _infinite(lo) else mpmath.mpf(sympy.N(_sympy(lo), 30))
    b = mpmath.mpf(8) if _infinite(hi) else mpmath.mpf(sympy.N(_sympy(hi), 30))
    return [a + (b - a) * mpmath.mpf(j) / 12 for j in range(1, 12)]


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_monotone_where_claimed_by_values(source: str) -> None:
    found = _found(source, "monotonicity")
    assert found.status == "full_steps"
    f = _sympy(_definition(source).body)
    claims = _claims(found.answer)
    for kind, sign in (("increasing", 1), ("decreasing", -1)):
        for i in claims[kind]:
            assert isinstance(i, Interval)
            with mpmath.workdps(30):
                values = [_value(f, t) for t in _probe(i.lo, i.hi)]
            assert all(sign * (b - a) > 0 for a, b in pairwise(values))


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_local_extrema_by_values(source: str) -> None:
    found = _found(source, "extrema")
    assert found.status == "full_steps"
    f = _sympy(_definition(source).body)
    for kind, sign in (("local_max", 1), ("local_min", -1)):
        for item in _claims(found.answer)[kind]:
            assert isinstance(item, Eq)
            (c,) = item.lhs.args  # type: ignore[attr-defined]
            with mpmath.workdps(30):
                point = mpmath.mpf(sympy.N(_sympy(c), 30))
                at = _value(f, point)
                value = mpmath.mpf(sympy.N(_sympy(item.rhs), 30))
                assert abs(at - value) < mpmath.mpf(10) ** -20
            for h in (mpmath.mpf("0.01"), mpmath.mpf("0.001")):
                assert sign * (at - _value(f, point - h)) > 0
                assert sign * (at - _value(f, point + h)) > 0


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_critical_points_by_values(source: str) -> None:
    """At each critical point the difference quotients of SymPy's ``f`` go
    to 0, or the two sides disagree or grow without bound."""
    found = _found(source, "critical_points")
    assert found.status == "full_steps"
    f = _sympy(_definition(source).body)
    for c in _points(found.answer):
        with mpmath.workdps(30):
            point = mpmath.mpf(sympy.N(c, 30))
            at = _value(f, point)
            quotients = []
            for h in (mpmath.mpf(10) ** -8, mpmath.mpf(10) ** -10):
                right = (_value(f, point + h) - at) / h
                left = (at - _value(f, point - h)) / h
                quotients.append((left, right))
            (l1, r1), (l2, r2) = quotients
            flat = max(abs(l2), abs(r2)) < mpmath.mpf(10) ** -6
            corner = abs(l2 - r2) > mpmath.mpf(10) ** -3
            steep = max(abs(l2), abs(r2)) > 10 * max(abs(l1), abs(r1), 1)
            assert flat or corner or steep, (source, c)


# -- the pipeline ----------------------------------------------------------------------------
@pytest.mark.parametrize("task", ["critical_points", "monotonicity", "extrema"])
@pytest.mark.parametrize(
    "source", [r"f(x)=x^3-3x", r"f(x)=\frac{\ln x}{x}", r"f(x)=\sqrt[3]{x}(x-4)"]
)
def test_every_step_is_verified(source: str, task: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "full_steps", doc.get("error_key")

    def walk(step: dict[str, Any]) -> None:
        assert step["verification"]["status"] in ("passed", "numeric"), step["rule_id"]
        for child in step.get("children", []):
            walk(child)

    for step in doc["steps"]:
        walk(step)


def test_steps_are_written_in_words() -> None:
    for source, task in [
        (r"f(x)=x^3-3x", "extrema"),
        (r"f(x)=\frac{\ln x}{x}", "monotonicity"),
        (r"f(x)=\sqrt[3]{x}", "monotonicity"),
        (r"f(x)=\sqrt{x}", "critical_points"),
        (r"f(x)=\sin x+\cos x,\ 0\le x\le 2\pi", "extrema"),
        (r"f(x)=e^x", "extrema"),
    ]:
        doc = solve(source, task)
        for step in doc["steps"]:
            _in_words(step, source)


def _in_words(s: dict[str, Any], source: str) -> None:
    assert s["title"] and "fn-" not in s["title"], (source, s["rule_id"])
    assert s["explanation"] and "fn-" not in s["explanation"], (source, s["rule_id"])
    assert "{" + "$" not in s["explanation"]
    for c in s.get("children", []):
        _in_words(c, source)


def test_the_steps_follow_the_teachers_order() -> None:
    doc = solve(r"f(x)=\frac{\ln x}{x}", "extrema")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert ids == [
        "fn.domain-of",
        "fn.derivative",
        "fn.critical-zeros",
        "fn.derivative-undefined",
        "fn.critical-points",
        "fn.sign-chart",
        "fn.extrema",
    ]


def test_a_sum_with_denominators_is_written_as_one_fraction() -> None:
    doc = solve(r"f(x)=x^{2/3}(x-5)", "critical_points")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert "fn.one-fraction" in ids


def test_solutions_are_deterministic() -> None:
    for task in ("critical_points", "monotonicity", "extrema"):
        assert solve(r"f(x)=x\sqrt{4-x^2}", task) == solve(r"f(x)=x\sqrt{4-x^2}", task)


def test_ends_of_the_domain_are_noted() -> None:
    with_ends = solve(r"f(x)=x^2,\ -1\le x\le 2", "extrema")
    assert "assume-critical-interior" in [a["id"] for a in with_ends["assumptions"]]
    without = solve(r"f(x)=x^3-3x", "extrema")
    assert "assume-critical-interior" not in [a["id"] for a in without["assumptions"]]


def test_a_family_of_critical_points_on_the_real_line() -> None:
    found = _found(r"f(x)=x-2\sin x", "critical_points")
    assert found.status == "full_steps"
    expected = sympy.solveset(sympy.diff(SX - 2 * sympy.sin(SX), SX), SX, sympy.S.Reals)
    answer = found.answer
    assert isinstance(answer, Or)
    # each family a + 2πk: SymPy's ImageSets hold the same numbers for k = -2..2
    ours = {
        sympy.nsimplify(_sympy(i.rhs).subs(sympy.Symbol("k"), j))
        for i in answer.items
        for j in range(-2, 3)
        if isinstance(i, Eq)
    }
    for v in ours:
        assert v in expected
    for error_task in ("monotonicity", "extrema"):
        doc = solve(r"f(x)=x-2\sin x", error_task)
        assert doc["status"] == "unsolved" and doc["error_key"] == "analysis-periodic"


def test_a_constant_function_is_refused() -> None:
    doc = solve(r"f(x)=5", "critical_points")
    assert doc["status"] == "unsolved" and doc["error_key"] == "analysis-constant"


# -- wrong claims ------------------------------------------------------------------------------
def test_a_wrong_list_of_critical_points_fails() -> None:
    d = _definition(r"f(x)=x^3-3x")
    found = _found(r"f(x)=x^3-3x", "critical_points")
    facts = _facts(r"f(x)=x^3-3x", "critical_points")
    assert critical_check(found.answer, d, _compare, facts).status in (
        VStatus.PASSED,
        VStatus.NUMERIC,
    )
    for wrong in (
        Eq(X, Int(1)),
        Or((Eq(X, Neg(Int(1))), Eq(X, Int(0)), Eq(X, Int(1)))),
        In(X, EMPTY_SET),
    ):
        assert critical_check(wrong, d, _compare, facts).status is VStatus.FAILED


def _facts(source: str, task: str) -> Any:
    from incal.pipeline_analysis import _study  # noqa: PLC0415 - the facts the steps found

    d = _definition(source, task)
    return _study(d, Context(variable=d.x), None, _compare, False, chart=True).facts


def _open(lo: Expr, hi: Expr) -> Interval:
    return Interval(lo, hi, left_open=True, right_open=True)


INF = Const(ConstKind.INF)


@pytest.mark.parametrize(
    "claim",
    [
        Claim("increasing", (_open(Neg(INF), INF),)),
        Claim("increasing", (_open(Neg(INF), Neg(Int(1))),)),
        Claim("decreasing", (_open(Neg(INF), Neg(Int(1))), _open(Int(1), INF))),
        Claim("local_max", (Eq(Apply("f", (Int(1),)), Neg(Int(2))),)),
        Claim("local_max", (Eq(Apply("f", (Neg(Int(1)),)), Int(3)),)),
        Claim("local_min", ()),
    ],
)
def test_a_wrong_claim_fails(claim: Claim) -> None:
    d = _definition(r"f(x)=x^3-3x", "extrema")
    facts = _facts(r"f(x)=x^3-3x", "extrema")
    other = "decreasing" if claim.kind == "increasing" else "increasing"
    if claim.kind in ("increasing", "decreasing"):
        right = _claims(_found(r"f(x)=x^3-3x", "monotonicity").answer)[other]
        answer = Tuple((claim, Claim(other, tuple(right))), Meta(hints=("parts",)))
    else:
        found = _claims(_found(r"f(x)=x^3-3x", "extrema").answer)
        other = "local_min" if claim.kind == "local_max" else "local_max"
        answer = Tuple((claim, Claim(other, tuple(found[other]))), Meta(hints=("parts",)))
    assert answer_check(answer, d, _compare, facts).status is VStatus.FAILED


# -- the domain, the equation and the verifier changes it needed ---------------------------
@pytest.mark.parametrize(
    ("source", "interval"),
    [
        (
            r"f(x)=\tan x,\ -\frac{\pi}{2}<x<\frac{\pi}{2}",
            sympy.Interval.open(-sympy.pi / 2, sympy.pi / 2),
        ),
        (r"f(x)=\frac{1}{\sin x},\ 0<x<2\pi", sympy.Interval.open(0, 2 * sympy.pi)),
        (r"f(x)=\frac{x}{\ln x}", sympy.S.Reals),
    ],
)
def test_a_domain_with_points_left_out_is_sympys(source: str, interval: sympy.Set) -> None:
    doc = solve(source, "domain")
    assert doc["status"] == "full_steps", doc.get("error_key")
    found = _found(source, "domain")
    d = _definition(source, "domain")
    expected = continuous_domain(_sympy(d.body), SX, interval)
    answer = found.answer
    items = answer.items if isinstance(answer, And) else (answer,)
    ours: sympy.Set = sympy.S.Reals
    for item in items:
        if isinstance(item, In):
            ours = ours.intersect(_sympy_set(item.set))
        else:
            ours = sympy.Complement(ours, sympy.FiniteSet(_sympy(item.rhs)))  # type: ignore[attr-defined]
    assert ours == expected


def test_negative_ends_that_are_not_rational_are_ordered() -> None:
    """``x > -\\pi/2`` and ``x < 0`` is ``x \\in (-\\pi/2, 0)``: a test point
    between ``-\\pi/2`` and 0 (the sign of ``-\\pi/2`` once lost)."""
    pi = Const(ConstKind.PI)
    lo = Neg(Frac(pi, Int(2)))
    a = And((In(X, _open(lo, INF)), In(X, _open(Neg(INF), Int(0)))))
    b = In(X, _open(lo, Int(0)))
    found = decide(a, b, X, lambda p, q: VStatus.UNKNOWN, ())
    assert found is not None and found.status in (VStatus.PASSED, VStatus.NUMERIC)
    wrong = In(X, _open(lo, Int(1)))
    found = decide(a, wrong, X, lambda p, q: VStatus.UNKNOWN, ())
    assert found is not None and found.status is VStatus.FAILED


def test_a_positive_power_is_zero_where_its_base_is() -> None:
    doc = solve(r"3x^{1/3}=0", "solve")
    assert doc["status"] == "full_steps"
    assert "eq.zero_product" in [s["rule_id"] for s in doc["steps"]]
    assert sympy.solveset(3 * sympy.cbrt(SX), SX, sympy.S.Reals) == sympy.FiniteSet(0)
