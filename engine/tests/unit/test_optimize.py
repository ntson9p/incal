"""P4.9d-1: the maximum and the minimum of a function of one variable
(ADR-0018 §5).

The expected values come from SymPy's ``maximum`` and ``minimum``
(``sympy.calculus.util``) on the interval the function is given on (ℝ
without one), and the points where they are taken from SymPy's
``solveset`` of ``f(x) = v`` on it (when SymPy cannot list them, from the
zeros of SymPy's derivative and the closed ends, kept where SymPy finds
``f = v``); never from the engine itself. A value that is not taken (only
approached, or infinite) means no maximum (minimum). Families of points
are compared by their members in a window.
"""

from __future__ import annotations

from typing import Any

import pytest
import sympy
from sympy.calculus.util import maximum, minimum

from incal.algebra.values import SURD_PRODUCT
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import Add, Apply, Claim, Eq, Expr, Int, Mul, Root, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.present.latex import to_latex
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition
from incal.verify.optimize import extreme_check

X = Sym("x")
SX = sympy.Symbol("x", real=True)
SK = sympy.Symbol("k", integer=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)
TASKS = {"maximum": "maximize", "minimum": "minimize"}
WINDOW = sympy.Interval(-10, 10)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str = "maximize") -> Definition:
    fn = route(parse_latex(source).expr, task).function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _found(source: str, kind: str, *, oracle: bool = True) -> Any:
    """The solver without SymPy's checks of the steps."""
    d = _definition(source, TASKS[kind])
    return SOLVERS[TASKS[kind]](d, Context(variable=d.x), None, _compare, oracle)


def _sympy(e: Expr) -> sympy.Expr:
    return to_sympy(e).subs({sympy.Symbol("x"): SX, sympy.Symbol("k"): SK})


def _domain(d: Definition) -> sympy.Set:
    """The interval the function is given on, and where SymPy sees it
    real."""
    out: sympy.Set = sympy.S.Reals
    if d.interval is not None:
        items = getattr(d.interval, "items", (d.interval,))
        for item in items:
            name = type(item).__name__
            gap = _sympy(item.lhs) - _sympy(item.rhs)
            if name in ("Gt", "Ge"):
                gap = -gap
            strict = name in ("Lt", "Gt")
            out = out.intersect(sympy.solveset(gap < 0 if strict else gap <= 0, SX, sympy.S.Reals))
    return out


def _reference(d: Definition, kind: str) -> tuple[sympy.Expr, sympy.Set | None]:
    """SymPy's maximum (minimum) and the points where ``f`` takes it, or
    ``None`` when it does not."""
    f, where = _sympy(d.body), _domain(d)
    best = (maximum if kind == "maximum" else minimum)(f, SX, where)
    if best.is_infinite:
        return best, None
    points = sympy.solveset(sympy.Eq(f, best), SX, where)
    if points.has(sympy.ConditionSet) or isinstance(points, sympy.Complement):
        candidates = list(sympy.solveset(sympy.diff(f, SX), SX, where))
        candidates += [e for e in (where.inf, where.sup) if e.is_finite and where.contains(e)]
        points = sympy.FiniteSet(
            *(c for c in candidates if sympy.simplify(f.subs(SX, c) - best) == 0)
        )
    if points == sympy.S.EmptySet:
        return best, None
    return best, points


def _in_window(points: list[sympy.Expr]) -> sympy.Set:
    """The points, a family ``c + pk`` as its members in the window."""
    out: list[sympy.Expr] = []
    for p in points:
        if p.has(SK):
            family = sympy.ImageSet(sympy.Lambda(SK, p), sympy.S.Integers)
            out.extend(family.intersect(WINDOW))
        else:
            out.append(p)
    return sympy.FiniteSet(*out)


def _same_points(a: sympy.Set, b: sympy.Set) -> bool:
    pa, pb = sorted(a, key=float), sorted(b, key=float)
    return len(pa) == len(pb) and all(
        sympy.simplify(u - v) == 0 for u, v in zip(pa, pb, strict=True)
    )


def _check_against_sympy(source: str, kind: str) -> None:
    doc = solve(source, TASKS[kind])
    assert doc["status"] == "full_steps", doc.get("error_key")
    found = _found(source, kind)
    claim = found.answer
    assert isinstance(claim, Claim) and claim.kind == kind
    best, points = _reference(_definition(source, TASKS[kind]), kind)
    if points is None:
        assert claim.items == (), to_latex(claim)
        return
    assert claim.items, f"SymPy: {best} at {points}"
    for item in claim.items:
        assert isinstance(item, Eq) and item.lhs.fn == "f"  # type: ignore[attr-defined]
        assert sympy.simplify(_sympy(item.rhs) - best) == 0, to_latex(claim)
    mine = _in_window([_sympy(i.lhs.args[0]) for i in claim.items])  # type: ignore[attr-defined]
    theirs = points.intersect(WINDOW) if not isinstance(points, sympy.FiniteSet) else points
    assert _same_points(mine, theirs), f"{to_latex(claim)}; SymPy: {points}"


# -- the answers, against SymPy ------------------------------------------------------------
MAXIMUM = [
    r"f(x)=x^3-3x,\ -2\le x\le 3",
    r"f(x)=x^3-3x,\ -2\le x\le 2",
    r"f(x)=x^2",
    r"f(x)=-x^2+4x",
    r"f(x)=\frac{x}{x^2+1}",
    r"f(x)=xe^{-x}",
    r"f(x)=\frac{1}{x}",
    r"f(x)=x,\ 0<x<1",
    r"f(x)=x^2,\ -1<x\le 2",
    r"f(x)=\sqrt{4-x^2}",
    r"f(x)=\frac{\ln x}{x}",
    r"f(x)=e^{-x^2}",
    r"f(x)=\arctan x",
    r"f(x)=x\ln x,\ 0<x\le 1",
    r"f(x)=\sin x,\ 0\le x\le \pi",
    r"f(x)=\tan x",
    r"f(x)=x\sqrt{1-x^2}",
    r"f(x)=x(10-2x)^2,\ 0\le x\le 5",
    r"f(x)=4x-x^2,\ x>1",
    r"f(x)=x^3-12x,\ -3<x<5",
    r"f(x)=\frac{x}{\sqrt{x^2+1}}",
    r"f(x)=\frac{x^2}{x^2-4}",
]
MINIMUM = [
    r"f(x)=x^3-3x,\ -2\le x\le 3",
    r"f(x)=x^2",
    r"f(x)=x^2-4x+5",
    r"f(x)=\frac{x}{x^2+1}",
    r"f(x)=xe^{-x}",
    r"f(x)=\frac{1}{x}",
    r"f(x)=x+\frac{1}{x},\ x>0",
    r"f(x)=x\ln x",
    r"f(x)=e^x",
    r"f(x)=x^4-2x^2",
    r"f(x)=\frac{x^2+1}{x-1},\ x>1",
    r"f(x)=\sqrt{x^2+1}",
    r"f(x)=|x-2|",
    r"f(x)=\frac{1}{x^2+1},\ -1\le x\le 2",
    r"f(x)=x^2,\ 0<x\le 1",
    r"f(x)=2x+\frac{8}{x},\ x>0",
    r"f(x)=x^2+\frac{16}{x},\ x>0",
    r"f(x)=\frac{x^2}{x^2-4}",
    r"f(x)=x^3-12x,\ -3<x<5",
    r"f(x)=\sqrt{x}",
    r"f(x)=\ln(x^2+1)",
    r"f(x)=\frac{\ln x}{x}",
]
PERIODIC_MAXIMUM = [
    r"f(x)=\sin x",
    r"f(x)=\cos x",
    r"f(x)=\sin x+\cos x",
    r"f(x)=2\sin(3x)+1",
    r"f(x)=\sin^2 x",
    r"f(x)=\cos^2 x",
    r"f(x)=\sin x\cos x",
    r"f(x)=1-\cos x",
    r"f(x)=\cos 2x",
]
PERIODIC_MINIMUM = [
    r"f(x)=\cos x",
    r"f(x)=1-\cos x",
    r"f(x)=\sin^2 x",
    r"f(x)=\sin x\cos x",
]
ALL = [(s, "maximum") for s in MAXIMUM + PERIODIC_MAXIMUM] + [
    (s, "minimum") for s in MINIMUM + PERIODIC_MINIMUM
]


@pytest.mark.parametrize(("source", "kind"), ALL)
def test_the_answer_is_sympys(source: str, kind: str) -> None:
    _check_against_sympy(source, kind)


def test_an_exponential_with_another_base() -> None:
    d = _definition(r"f(x)=2^x", "minimize")
    same = sympy.exp(SX * sympy.log(2))
    assert sympy.simplify(_sympy(d.body) - same) == 0
    assert minimum(same, SX, sympy.S.Reals) == 0  # approached, never taken: exp > 0
    found = _found(r"f(x)=2^x", "minimum")
    assert found.answer == Claim("minimum", ())


@pytest.mark.parametrize(("source", "kind"), ALL)
def test_the_steps_need_no_oracle(source: str, kind: str) -> None:
    found = _found(source, kind, oracle=False)
    assert found.status == "full_steps"
    assert found.verification.status in OK


# -- the steps -----------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "task"),
    [
        (r"f(x)=x^3-3x,\ -2\le x\le 3", "maximize"),
        (r"f(x)=x^3-12x,\ -3<x<5", "minimize"),
        (r"f(x)=\frac{x}{\sqrt{x^2+1}}", "maximize"),
        (r"f(x)=x\sqrt{1-x^2}", "maximize"),
        (r"f(x)=\frac{1}{x}", "minimize"),
        (r"f(x)=\sin x", "maximize"),
        (r"f(x)=\cos x", "minimize"),
    ],
)
def test_every_step_is_verified(source: str, task: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "full_steps", doc.get("error_key")

    def walk(step: Any) -> None:
        assert step["verification"]["status"] in ("passed", "numeric"), step["rule_id"]
        assert step["title"] and "opt-" not in step["title"]
        assert step["explanation"] and "{" + "$" not in step["explanation"]
        for child in step.get("children", []):
            walk(child)

    for step in doc["steps"]:
        walk(step)


def test_the_steps_follow_the_closed_interval_method() -> None:
    doc = solve(r"f(x)=x^3-3x,\ -2\le x\le 3", "maximize")
    assert [s["rule_id"] for s in doc["steps"]] == [
        "fn.domain-of",
        "fn.derivative",
        "fn.critical-zeros",
        "fn.critical-points",
        "opt.candidates",
        "opt.maximum",
    ]
    values = doc["steps"][4]
    assert values["after"] == r"(f(-2) = -2, f(-1) = 2, f(1) = -2, f(3) = 18)"
    assert doc["answer"]["latex"] == r"\text{maximum: } f(3) = 18"


def test_the_limits_at_the_open_ends_are_compared() -> None:
    doc = solve(r"f(x)=x^3-12x,\ -3<x<5", "minimize")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert ids[-4:] == ["opt.candidates", "fn.limit", "fn.limit", "opt.minimum"]
    assert doc["steps"][-1]["explanation_key"] == "opt-minimum-limits"
    assert doc["answer"]["latex"] == r"\text{minimum: } f(2) = -16"


def test_a_value_approached_and_not_taken_is_no_maximum() -> None:
    doc = solve(r"f(x)=\frac{x}{\sqrt{x^2+1}}", "maximize")
    assert doc["steps"][-1]["explanation_key"] == "opt-maximum-approached"
    assert doc["answer"]["latex"] == r"\text{no maximum}"
    doc = solve(r"f(x)=x^2", "maximize")
    assert doc["steps"][-1]["explanation_key"] == "opt-maximum-unbounded"


def test_a_maximum_taken_twice_lists_both_points() -> None:
    doc = solve(r"f(x)=x^3-3x,\ -2\le x\le 2", "maximize")
    assert doc["answer"]["latex"] == r"\text{maximum: } f(-1) = 2,\ f(2) = 2"


def test_a_value_with_roots_is_simplified() -> None:
    doc = solve(r"f(x)=x\sqrt{1-x^2}", "maximize")
    assert doc["answer"]["latex"] == (
        r"\text{maximum: } f\left(\frac{\sqrt{2}}{2}\right) = \frac{1}{2}"
    )


def test_a_periodic_function_is_studied_on_one_period() -> None:
    doc = solve(r"f(x)=\sin x", "maximize")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert ids[:3] == ["fn.period", "opt.period", "fn.domain-of"]
    assert ids[-2:] == ["opt.maximum", "opt.periodic"]
    assert doc["steps"][1]["explanation_key"] == "opt-maximum-period"
    assert doc["answer"]["latex"] == r"\text{maximum: } f\left(\frac{\pi}{2} + 2\pi k\right) = 1"


def test_the_end_of_the_period_is_the_family_of_0() -> None:
    doc = solve(r"f(x)=\cos x", "maximize")
    assert doc["steps"][-2]["after"] == r"\text{maximum: } f(0) = 1,\ f(2\pi) = 1"
    assert doc["answer"]["latex"] == r"\text{maximum: } f(2\pi k) = 1"


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"f(x)=5", "maximize", "analysis-constant"),
        (r"f(x)=x+\sin x", "maximize", "analysis-periodic"),
        (r"f(x,y)=x^2+y^2", "minimize", "analysis-not-yet"),
        (r"x^2,\ x=3", "maximize", "analysis-not-yet"),
    ],
)
def test_what_is_not_solved_yet(source: str, task: str, key: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key


def test_solutions_are_deterministic() -> None:
    for source, task in ((r"f(x)=x^3-12x,\ -3<x<5", "minimize"), (r"f(x)=\sin x", "maximize")):
        assert solve(source, task) == solve(source, task)


# -- the certificate -----------------------------------------------------------------------
def _at(point: Expr, value: Expr) -> Eq:
    return Eq(Apply("f", (point,)), value)


PI = parse_latex(r"\pi").expr
HALF_PI = parse_latex(r"\frac{\pi}{2}").expr
K = parse_latex(r"k").expr


@pytest.mark.parametrize(
    ("source", "claim"),
    [
        # a wrong value, or the other kind
        (r"f(x)=x^3-3x,\ -2\le x\le 3", Claim("maximum", (_at(Int(3), Int(17)),))),
        (r"f(x)=x^3-3x,\ -2\le x\le 3", Claim("maximum", (_at(Int(-1), Int(2)),))),
        (r"f(x)=x^3-3x,\ -2\le x\le 3", Claim("minimum", (_at(Int(3), Int(18)),))),
        # a point left out, or one too many
        (r"f(x)=x^3-3x,\ -2\le x\le 2", Claim("maximum", (_at(Int(2), Int(2)),))),
        (
            r"f(x)=x^3-3x,\ -2\le x\le 2",
            Claim("maximum", (_at(Int(-1), Int(2)), _at(Int(2), Int(2)), _at(Int(1), Int(2)))),
        ),
        # none, when there is one; one, when there is none
        (r"f(x)=x^3-3x,\ -2\le x\le 3", Claim("maximum", ())),
        (r"f(x)=x,\ 0<x<1", Claim("maximum", (_at(Int(1), Int(1)),))),
        (r"f(x)=x^2", Claim("maximum", (_at(Int(0), Int(0)),))),
        # a periodic function: one point, or a family with the wrong step
        (r"f(x)=\sin x", Claim("maximum", (_at(HALF_PI, Int(1)),))),
        (r"f(x)=\sin x", Claim("maximum", (_at(Add((HALF_PI, Mul((PI, K)))), Int(1)),))),
        (r"f(x)=\sin x", Claim("minimum", (_at(Add((HALF_PI, Mul((Int(2), PI, K)))), Int(1)),))),
        # not a maximum
        (r"f(x)=x^2", Claim("maximum", (Eq(Apply("g", (Int(0),)), Int(0)),))),
    ],
)
def test_a_wrong_claim_fails(source: str, claim: Claim) -> None:
    d = _definition(source)
    facts = _found(source, "maximum").facts  # the facts the solver's steps establish
    assert extreme_check(claim, d, _compare, facts).status is VStatus.FAILED


@pytest.mark.parametrize(("source", "kind"), ALL)
def test_the_right_claim_passes(source: str, kind: str) -> None:
    found = _found(source, kind, oracle=False)
    d = _definition(source, TASKS[kind])
    assert extreme_check(found.answer, d, _compare, found.facts).status in OK


def test_a_family_is_checked_only_with_a_verified_period() -> None:
    d = _definition(r"f(x)=\sin x")
    claim = _found(r"f(x)=\sin x", "maximum").answer
    # without the period fact, f on ℝ has infinitely many critical points
    assert extreme_check(claim, d, _compare, _facts_without_period(d)).status not in OK


def _facts_without_period(d: Definition) -> Any:
    from incal.pipeline_analysis import AnalysisError, _study  # noqa: PLC0415

    try:
        return dict(_study(d, Context(variable=d.x), None, _compare, True, chart=False).facts)
    except AnalysisError:
        return {}


# -- products of square roots --------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\frac{\sqrt{2}\sqrt{\frac{1}{2}}}{2}",
        r"-\frac{\sqrt{2}\sqrt{\frac{1}{2}}}{2}",
        r"\sqrt{\frac{1}{2}}",
        r"\sqrt{2}\sqrt{3}",
        r"\sqrt{\frac{3}{4}}",
        r"\sqrt{8}",
        r"\frac{\sqrt{6}\sqrt{3}}{3}",
    ],
)
def test_square_roots_are_multiplied(source: str) -> None:
    e = parse_latex(source).expr
    step = SURD_PRODUCT.apply(e, Context())
    assert step is not None
    after = step.after
    assert sympy.simplify(to_sympy(after) - to_sympy(e)) == 0
    # one root at most, of a whole number with no square factor
    roots = [n for _, n in after.walk() if isinstance(n, Root)]
    assert len(roots) <= 1
    for r in roots:
        assert isinstance(r.radicand, Int) and sympy.factorint(r.radicand.value)
        assert max(sympy.factorint(r.radicand.value).values()) == 1


@pytest.mark.parametrize(
    "source",
    [r"\frac{\sqrt{2}}{2}", r"2\sqrt{3}", r"-\sqrt{3}", r"\frac{1}{2}", r"\sqrt{2}\pi"],
)
def test_a_simplest_root_is_left(source: str) -> None:
    assert SURD_PRODUCT.apply(parse_latex(source).expr, Context()) is None
