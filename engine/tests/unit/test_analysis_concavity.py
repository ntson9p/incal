"""P4.9c: concavity and inflection points (ADR-0018).

Expected answers come from SymPy: ``f`` is concave up (down) where
``solveset(diff(f, x, 2) > 0)`` (``< 0``) on the interior of
``continuous_domain`` says, up to the points where ``diff(f, x, 2)`` is 0
or not continuous; an inflection point is such a point where the sign of
``diff(f, x, 2)`` changes, with the value ``f(c)`` from SymPy. For cube
roots and absolute values (corners and cusps), the claims are checked with
mpmath values of SymPy's ``f``: the slopes of its chords rise (fall) on
an interval claimed concave up (down), and the concavity changes at an
inflection point. Never from the engine itself.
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
    And,
    Claim,
    Const,
    ConstKind,
    Expr,
    Int,
    Interval,
    Meta,
    Neg,
    Sym,
    Tuple,
)
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition, answer_check
from incal.verify.chart import own_derivative, slope_joins
from incal.verify.evaluate import mp_value

X = Sym("x")
SX = sympy.Symbol("x", real=True)
INF = Const(ConstKind.INF)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str = "concavity") -> Definition:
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


def _end(e: Expr, side: int) -> sympy.Expr:
    return side * sympy.oo if _infinite(e) else _sympy(e)


def _open(i: Expr) -> sympy.Set:
    assert isinstance(i, Interval) and i.left_open and i.right_open
    return sympy.Interval.open(_end(i.lo, -1), _end(i.hi, 1))


def _interval_set(d: Definition) -> sympy.Set:
    """The interval the function is given on (ℝ without one)."""
    if d.interval is None:
        return sympy.S.Reals
    items = d.interval.items if isinstance(d.interval, And) else (d.interval,)
    out: sympy.Set = sympy.S.Reals
    for item in items:
        strict = type(item).__name__ == "Lt"
        gap = _sympy(item.lhs) - _sympy(item.rhs)
        out = out.intersect(sympy.solveset(gap < 0 if strict else gap <= 0, SX, sympy.S.Reals))
    return out


def _claims(answer: Expr) -> dict[str, list[Expr]]:
    items = answer.items if isinstance(answer, Tuple) else (answer,)
    out: dict[str, list[Expr]] = {}
    for c in items:
        assert isinstance(c, Claim)
        out[c.kind] = list(c.items)
    return out


# -- the SymPy reference ---------------------------------------------------------------
class Reference:
    """The sign sets of ``f''`` and the inflection points, from SymPy."""

    def __init__(self, d: Definition, within: sympy.Set | None = None) -> None:
        f = _sympy(d.body)
        self.f = f
        self.inner = continuous_domain(f, SX, within or _interval_set(d)).interior
        f2 = sympy.diff(f, SX, 2)
        zeros = sympy.solveset(f2, SX, self.inner)
        undefined = sympy.Complement(self.inner, continuous_domain(f2, SX, self.inner))
        assert zeros.is_empty or isinstance(zeros, sympy.FiniteSet), zeros
        assert undefined.is_empty or isinstance(undefined, sympy.FiniteSet), undefined
        self.cuts = sympy.Union(zeros, undefined)
        self.up = sympy.solveset(f2 > 0, SX, self.inner)
        self.down = sympy.solveset(f2 < 0, SX, self.inner)

    def inflections(self) -> list[sympy.Expr]:
        """The points of the interior where the sign of ``f''`` changes."""
        points = sorted(self.cuts, key=float)
        out = []
        for c in points:
            gaps = [abs(float(c - q)) for q in points if q != c] + [1.0]
            delta = sympy.Rational(min(gaps)) / 4 if min(gaps) < 1 else sympy.Rational(1, 4)
            left, right = sympy.Interval.open(c - delta, c), sympy.Interval.open(c, c + delta)
            for _ in range(30):  # inside the domain (x^2 ln x: c = e^{-3/2} near 0)
                if left.is_subset(self.inner) and right.is_subset(self.inner):
                    break
                delta /= 2
                left, right = sympy.Interval.open(c - delta, c), sympy.Interval.open(c, c + delta)
            if (left.is_subset(self.up) and right.is_subset(self.down)) or (
                left.is_subset(self.down) and right.is_subset(self.up)
            ):
                out.append(c)
        return out


SMOOTH = [
    r"f(x)=x^4-4x^3",
    r"f(x)=x^3-3x^2+4",
    r"f(x)=\frac{x}{x^2+1}",
    r"f(x)=\frac{1}{1+x^2}",
    r"f(x)=xe^x",
    r"f(x)=xe^{-x}",
    r"f(x)=e^{-x^2}",
    r"f(x)=\frac{\ln x}{x}",
    r"f(x)=x^2\ln x",
    r"f(x)=\ln(x^2+1)",
    r"f(x)=\arctan x",
    r"f(x)=x+\frac{1}{x}",
    r"f(x)=\frac{x}{x-1}",
    r"f(x)=2+2x^2-x^4",
    r"f(x)=\frac{x^2}{x^2-1}",
    r"f(x)=x^2e^{-x}",
    r"f(x)=x^4",
    r"f(x)=x^3",
    r"f(x)=x^5-5x^3",
    r"f(x)=\sin x,\ 0\le x\le 2\pi",
    r"f(x)=x+\cos x,\ 0\le x\le 2\pi",
    r"f(x)=\sin x+\cos x,\ 0\le x\le 2\pi",
    r"f(x)=x\sqrt{x+3}",
    r"f(x)=\sqrt{x^2+1}",
    r"f(x)=\frac{x^3}{x^2-4}",
    r"f(x)=x^3-6x^2+9x+1,\ -1\le x\le 5",
]


@pytest.mark.parametrize("source", SMOOTH)
def test_concave_up_and_down_are_sympys(source: str) -> None:
    found = _found(source, "concavity")
    assert found.status == "full_steps"
    assert found.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
    ref = Reference(_definition(source))
    claims = _claims(found.answer)
    for kind, signs in (("concave_up", ref.up), ("concave_down", ref.down)):
        claimed = sympy.Union(*(_open(i) for i in claims[kind]))
        # joined across a point where f'' is 0 without a change: the same
        # set up to the points that cut the chart
        assert sympy.Complement(claimed, ref.cuts) == signs, kind
        # maximal: f is twice differentiable inside its domain, so two
        # intervals of one kind meet only at a point outside it
        for a, b in pairwise(sorted(claims[kind], key=lambda i: float(_end(i.lo, -1)))):  # type: ignore[attr-defined]
            if _end(a.hi, 1) == _end(b.lo, -1):  # type: ignore[attr-defined]
                assert _end(a.hi, 1) not in ref.inner, (kind, a, b)  # type: ignore[attr-defined]


@pytest.mark.parametrize("source", SMOOTH)
def test_the_inflection_points_are_sympys(source: str) -> None:
    found = _found(source, "inflection_points")
    assert found.status == "full_steps"
    assert found.verification.status in (VStatus.PASSED, VStatus.NUMERIC)
    ref = Reference(_definition(source))
    expected = ref.inflections()
    items = _claims(found.answer)["inflection_points"]
    assert len(items) == len(expected)
    for item in items:
        assert isinstance(item, Tuple) and len(item.items) == 2
        point = _sympy(item.items[0])
        assert any(sympy.simplify(point - e) == 0 for e in expected), point
        assert sympy.simplify(_sympy(item.items[1]) - ref.f.subs(SX, point)) == 0


def test_a_principal_power_is_defined_for_a_nonnegative_base() -> None:
    """``x^{1/3}(x+4)`` with the principal power: SymPy's reference on
    ``[0, \\infty)``, where incal reads it as defined."""
    source = r"f(x)=x^{1/3}(x+4)"
    ref = Reference(_definition(source), sympy.Interval(0, sympy.oo))
    claims = _claims(_found(source, "concavity").answer)
    for kind, signs in (("concave_up", ref.up), ("concave_down", ref.down)):
        claimed = sympy.Union(*(_open(i) for i in claims[kind]))
        assert sympy.Complement(claimed, ref.cuts) == signs, kind
    items = _claims(_found(source, "inflection_points").answer)["inflection_points"]
    assert [_sympy(i.items[0]) for i in items] == ref.inflections()  # type: ignore[attr-defined]


# -- corners and cusps: mpmath values of SymPy's f ---------------------------------------
NOT_SMOOTH = [
    r"f(x)=\sqrt[3]{x}",
    r"f(x)=\sqrt[3]{x}(x+4)",
    r"f(x)=\sqrt[3]{x^2}",
    r"f(x)=x|x|",
    r"f(x)=|x^2-4|",
    r"f(x)=x^2+|x|",
    r"f(x)=x^2-|x|",
]


def _value(f: sympy.Expr, t: mpmath.mpf) -> mpmath.mpf:
    with mpmath.workdps(30):
        return mpmath.mpf(sympy.N(f.subs(SX, sympy.Float(str(t), 30)), 30))


def _probe(lo: Expr, hi: Expr) -> list[mpmath.mpf]:
    a = mpmath.mpf(-8) if _infinite(lo) else mpmath.mpf(sympy.N(_sympy(lo), 30))
    b = mpmath.mpf(8) if _infinite(hi) else mpmath.mpf(sympy.N(_sympy(hi), 30))
    return [a + (b - a) * mpmath.mpf(j) / 12 for j in range(1, 12)]


def _slopes(f: sympy.Expr, points: list[mpmath.mpf]) -> list[mpmath.mpf]:
    values = [_value(f, t) for t in points]
    return [(v - u) / (b - a) for (a, u), (b, v) in pairwise(zip(points, values, strict=True))]


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_concave_where_claimed_by_values(source: str) -> None:
    found = _found(source, "concavity")
    assert found.status == "full_steps"
    f = _sympy(_definition(source).body)
    claims = _claims(found.answer)
    for kind, sign in (("concave_up", 1), ("concave_down", -1)):
        for i in claims[kind]:
            assert isinstance(i, Interval)
            with mpmath.workdps(30):
                slopes = _slopes(f, _probe(i.lo, i.hi))
            assert all(sign * (b - a) > 0 for a, b in pairwise(slopes)), (kind, i)


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_intervals_of_one_kind_stay_apart_only_at_a_kink(source: str) -> None:
    """Two intervals of one kind that meet at ``c`` are not one: the
    chords across ``c`` bend the other way (a corner or a cusp)."""
    found = _found(source, "concavity")
    f = _sympy(_definition(source).body)
    for kind, sign in (("concave_up", 1), ("concave_down", -1)):
        items = sorted(_claims(found.answer)[kind], key=lambda i: float(_end(i.lo, -1)))  # type: ignore[attr-defined]
        for a, b in pairwise(items):
            assert isinstance(a, Interval) and isinstance(b, Interval)
            if a.hi != b.lo:
                continue
            with mpmath.workdps(30):
                c = mpmath.mpf(sympy.N(_sympy(a.hi), 30))
                h = mpmath.mpf("0.001")
                left, right = _slopes(f, [c - h, c, c + h])
            assert sign * (right - left) < 0, (kind, a.hi)


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_inflection_points_by_values(source: str) -> None:
    found = _found(source, "inflection_points")
    assert found.status == "full_steps"
    f = _sympy(_definition(source).body)
    for item in _claims(found.answer)["inflection_points"]:
        assert isinstance(item, Tuple)
        with mpmath.workdps(30):
            c = mpmath.mpf(sympy.N(_sympy(item.items[0]), 30))
            assert abs(_value(f, c) - mpmath.mpf(sympy.N(_sympy(item.items[1]), 30))) < 1e-20
            h = mpmath.mpf("0.01")
            before = _slopes(f, [c - 3 * h, c - 2 * h, c - h])
            after = _slopes(f, [c + h, c + 2 * h, c + 3 * h])
        bend_before, bend_after = before[1] - before[0], after[1] - after[0]
        assert bend_before * bend_after < 0, item


@pytest.mark.parametrize("source", NOT_SMOOTH)
def test_the_inflection_points_are_where_the_concavity_changes(source: str) -> None:
    """The points between an interval concave up and one concave down."""
    concave = _claims(_found(source, "concavity").answer)
    ends = sorted(
        [(i, "up") for i in concave["concave_up"]] + [(i, "down") for i in concave["concave_down"]],
        key=lambda p: float(_end(p[0].lo, -1)),  # type: ignore[attr-defined]
    )
    changes = [
        _sympy(a.hi)  # type: ignore[attr-defined]
        for (a, ka), (b, kb) in pairwise(ends)
        if ka != kb and a.hi == b.lo  # type: ignore[attr-defined]
    ]
    items = _claims(_found(source, "inflection_points").answer)["inflection_points"]
    assert [_sympy(i.items[0]) for i in items] == changes  # type: ignore[attr-defined]


# -- joining across a point: the slope's one-sided limits ----------------------------------
@pytest.mark.parametrize(
    ("source", "sign", "joins"),
    [
        (r"x^4", 1, True),  # f'(0) exists
        (r"x^{4/3}", 1, True),
        (r"x^2+|x|", 1, True),  # the slope jumps up: still convex
        (r"x^2-|x|", 1, False),  # the slope jumps down
        (r"\sqrt[3]{x^2}", -1, False),  # a cusp
    ],
)
def test_cells_of_one_sign_join_where_the_slope_allows(source: str, sign: int, joins: bool) -> None:
    d = Definition("f", (X,), parse_latex(source).expr, None)
    first = own_derivative(d)
    assert first is not None
    assert slope_joins(first, X, Int(0), sign) is joins


# -- the pipeline ----------------------------------------------------------------------------
@pytest.mark.parametrize("task", ["concavity", "inflection_points"])
@pytest.mark.parametrize(
    "source",
    [r"f(x)=x^4-4x^3", r"f(x)=\frac{\ln x}{x}", r"f(x)=\sqrt[3]{x^2}", r"f(x)=x^2e^{-x}"],
)
def test_every_step_is_verified(source: str, task: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "full_steps", doc.get("error_key")

    def walk(step: dict[str, Any]) -> None:
        assert step["verification"]["status"] in ("passed", "numeric"), step["rule_id"]
        assert step["title"] and "fn-" not in step["title"]
        assert step["explanation"] and "{" + "$" not in step["explanation"]
        for child in step.get("children", []):
            walk(child)

    for step in doc["steps"]:
        walk(step)


def test_the_steps_follow_the_teachers_order() -> None:
    doc = solve(r"f(x)=\frac{\ln x}{x}", "inflection_points")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert ids == [
        "fn.domain-of",
        "fn.derivative",
        "fn.derivative",
        "fn.second-zeros",
        "fn.derivative-undefined",
        "fn.inflection-candidates",
        "fn.sign-chart",
        "fn.inflection",
    ]
    titles = [s["title"] for s in doc["steps"]]
    assert titles[1:3] == ["The derivative", "The second derivative"]


def test_a_cusp_is_explained() -> None:
    doc = solve(r"f(x)=\sqrt[3]{x^2}", "concavity")
    last = doc["steps"][-1]
    assert last["explanation_key"] == "fn-concavity-apart"


def test_values_with_square_roots_are_multiplied_out() -> None:
    """``f(2 - \\sqrt{2})`` for ``x^2 e^{-x}``: no power of a sum is left."""
    doc = solve(r"f(x)=x^2e^{-x}", "inflection_points")
    assert "\\left(2 - \\sqrt{2}\\right)^{2}" not in doc["answer"]["latex"]

    def ids(s: dict[str, Any]) -> list[str]:
        return [s["rule_id"], *(i for c in s.get("children", []) for i in ids(c))]

    found = [i for s in doc["steps"] for i in ids(s)]
    assert "val.surd_power" in found and "val.negated_sum" in found


def test_solutions_are_deterministic() -> None:
    for task in ("concavity", "inflection_points"):
        assert solve(r"f(x)=\frac{x}{x^2+1}", task) == solve(r"f(x)=\frac{x}{x^2+1}", task)


def test_a_straight_line_is_refused() -> None:
    doc = solve(r"f(x)=2x+1", "concavity")
    assert doc["status"] == "unsolved" and doc["error_key"] == "analysis-linear"


def test_infinitely_many_points_need_an_interval() -> None:
    for task in ("concavity", "inflection_points"):
        doc = solve(r"f(x)=\sin x", task)
        assert doc["status"] == "unsolved" and doc["error_key"] == "inflection-periodic"


# -- wrong claims ------------------------------------------------------------------------------
def _facts(source: str) -> Any:
    from incal.pipeline_analysis import _study  # noqa: PLC0415 - the facts the steps found

    d = _definition(source)
    return _study(d, Context(variable=d.x), None, _compare, False, chart=True, order=2).facts


def _interval(lo: Expr, hi: Expr) -> Interval:
    return Interval(lo, hi, left_open=True, right_open=True)


@pytest.mark.parametrize(
    "answer",
    [
        # x^4 - 4x^3: up on (-∞, 0), (2, ∞), down on (0, 2), inflection (0, 0), (2, -16)
        Tuple(
            (
                Claim("concave_up", (_interval(Neg(INF), INF),)),
                Claim("concave_down", ()),
            ),
            Meta(hints=("parts",)),
        ),
        Tuple(
            (
                Claim("concave_up", (_interval(Neg(INF), Int(0)), _interval(Int(2), INF))),
                Claim("concave_down", (_interval(Int(0), Int(3)),)),
            ),
            Meta(hints=("parts",)),
        ),
        Tuple(
            (
                Claim("concave_up", (_interval(Neg(INF), Int(2)), _interval(Int(2), INF))),
                Claim("concave_down", ()),
            ),
            Meta(hints=("parts",)),
        ),
        Claim("inflection_points", (Tuple((Int(0), Int(0))),)),
        Claim("inflection_points", (Tuple((Int(0), Int(0))), Tuple((Int(2), Int(16))))),
        Claim("inflection_points", (Tuple((Int(0), Int(0))), Tuple((Int(3), Neg(Int(27)))))),
    ],
)
def test_a_wrong_claim_fails(answer: Expr) -> None:
    source = r"f(x)=x^4-4x^3"
    d = _definition(source)
    facts = _facts(source)
    assert answer_check(answer, d, _compare, facts).status is VStatus.FAILED


def test_the_right_claims_pass() -> None:
    source = r"f(x)=x^4-4x^3"
    d = _definition(source)
    facts = _facts(source)
    for task in ("concavity", "inflection_points"):
        answer = _found(source, task).answer
        assert answer_check(answer, d, _compare, facts).status in (
            VStatus.PASSED,
            VStatus.NUMERIC,
        )


# -- the verifier changes the second derivative needed ---------------------------------------
def test_the_derivative_of_a_first_power_is_defined_at_zero() -> None:
    """``(x^1)' = 1``, not ``1 \\cdot x^0``, which is not defined at 0."""
    d = Definition("f", (X,), parse_latex(r"x^3-3x^2+4").expr, None)
    second = own_derivative(d, 2)
    assert second is not None
    with mpmath.workdps(30):
        assert mp_value(second, {X: mpmath.mpf(0)}) == -6


def test_an_item_like_another_may_be_dropped_from_an_or() -> None:
    """``x = 0 or \\sqrt[3]{x} = 0`` and ``x = 0`` have the same solutions:
    the step that cubes one part is verified."""
    doc = solve(r"x\sqrt[3]{x}=0", "solve")
    assert doc["verification"]["status"] == "passed"

    def walk(step: dict[str, Any]) -> None:
        assert step["verification"]["status"] in ("passed", "numeric"), step["rule_id"]
        for child in step.get("children", []):
            walk(child)

    for step in doc["steps"]:
        walk(step)
    assert sympy.solveset(SX * sympy.cbrt(SX), SX, sympy.S.Reals) == sympy.FiniteSet(0)
