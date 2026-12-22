"""P4.9c-4: the range of a function (ADR-0018 §4).

Expected ranges come from SymPy's ``function_range`` on the interval the
function is given on (ℝ without one); never from the engine itself. For
``2^x``, whose range SymPy gives as the empty set, the reference is
SymPy's range of ``e^{x\\ln 2}``, a form SymPy shows is the same function.
"""

from __future__ import annotations

from typing import Any

import pytest
import sympy
from sympy.calculus.util import function_range

from incal.algebra.values import RATIONALIZE
from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    In,
    Int,
    Interval,
    NamedSet,
    Neg,
    Sym,
    Tuple,
    Union,
)
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.present.latex import to_latex
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition
from incal.verify.image import images_check, range_check, values_check

X = Sym("x")
SX = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str) -> Definition:
    fn = route(parse_latex(source).expr, "range").function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _found(source: str, *, oracle: bool = True) -> Any:
    """The solver without SymPy's checks of the steps."""
    d = _definition(source)
    return SOLVERS["range"](d, Context(variable=d.x), None, _compare, oracle)


def _sympy(e: Expr) -> sympy.Expr:
    return to_sympy(e).subs({sympy.Symbol("x"): SX})


def _interval_set(d: Definition) -> sympy.Set:
    if d.interval is None:
        return sympy.S.Reals
    items = d.interval.items if isinstance(d.interval, And) else (d.interval,)
    out: sympy.Set = sympy.S.Reals
    for item in items:
        strict = type(item).__name__ == "Lt"
        gap = _sympy(item.lhs) - _sympy(item.rhs)  # type: ignore[attr-defined]
        out = out.intersect(sympy.solveset(gap < 0 if strict else gap <= 0, SX, sympy.S.Reals))
    return out


def _ir_set(e: Expr) -> sympy.Set:
    items = e.items if isinstance(e, Union) else (e,)
    out: list[sympy.Set] = []
    for item in items:
        if isinstance(item, NamedSet):
            out.append(sympy.S.Reals)
        elif isinstance(item, FiniteSet):
            out.append(sympy.FiniteSet(*(_sympy(v) for v in item.items)))
        else:
            assert isinstance(item, Interval), item
            lo, hi = _sympy(item.lo), _sympy(item.hi)
            out.append(sympy.Interval(lo, hi, item.left_open, item.right_open))
    return sympy.Union(*out)


def _pieces(s: sympy.Set) -> list[sympy.Set]:
    parts = list(s.args) if isinstance(s, sympy.Union) else [s]
    return sorted(parts, key=lambda p: float(p.inf) if p.inf.is_finite else -1e300)


def _same_sets(a: sympy.Set, b: sympy.Set) -> bool:
    """The same union of intervals: each end equal (``simplify``) and
    closed alike."""
    pa, pb = _pieces(a), _pieces(b)
    if len(pa) != len(pb):
        return False
    for p, q in zip(pa, pb, strict=True):
        if isinstance(p, sympy.FiniteSet) != isinstance(q, sympy.FiniteSet):
            return False
        if isinstance(p, sympy.FiniteSet):
            if len(p) != len(q) or any(
                sympy.simplify(u - v) != 0 for u, v in zip(sorted(p), sorted(q), strict=True)
            ):
                return False
            continue
        for u, v in ((p.inf, q.inf), (p.sup, q.sup)):
            if u.is_infinite or v.is_infinite:
                if u != v:
                    return False
            elif sympy.simplify(u - v) != 0:
                return False
        if (p.left_open, p.right_open) != (q.left_open, q.right_open):
            return False
    return True


def _reference(d: Definition) -> sympy.Set:
    return function_range(_sympy(d.body), SX, _interval_set(d))


# -- the ranges, against SymPy --------------------------------------------------------------
CASES = [
    r"f(x)=x^2",
    r"f(x)=x^2,\ -1\le x\le 2",
    r"f(x)=\frac{1}{x}",
    r"f(x)=\frac{x}{x^2+1}",
    r"f(x)=e^x",
    r"f(x)=\ln x",
    r"f(x)=\sqrt{x}",
    r"f(x)=\sqrt{4-x^2}",
    r"f(x)=\arctan x",
    r"f(x)=xe^{-x}",
    r"f(x)=\frac{1}{x^2+1}",
    r"f(x)=x+\frac{1}{x}",
    r"f(x)=x^3",
    r"f(x)=|x|",
    r"f(x)=x\ln x",
    r"f(x)=e^{-x^2}",
    r"f(x)=x,\ 0<x\le 1",
    r"f(x)=\frac{1}{x},\ 1\le x\le 2",
    r"f(x)=\frac{x-1}{x+1}",
    r"f(x)=\ln(x^2+1)",
    r"f(x)=x^4-2x^2",
    r"f(x)=3x+1",
    r"f(x)=e^{\frac{1}{x}}",
    r"f(x)=\frac{x}{x-1}",
    r"f(x)=\frac{x^2}{x^2-4}",
    r"f(x)=\frac{\ln x}{x}",
    r"f(x)=\sqrt{x^2-1}",
    r"f(x)=\cos x,\ 0\le x\le \pi",
    r"f(x)=\tan x,\ -\frac{\pi}{2}<x<\frac{\pi}{2}",
    r"f(x)=\frac{x^2-1}{x-1}",
    r"f(x)=x^2-4x+5",
    r"f(x)=\frac{x^2+1}{x-1}",
    r"f(x)=x^3-3x,\ -3\le x\le 3",
    r"f(x)=x^3-3x,\ -1<x<3",
    r"f(x)=\ln x,\ 1\le x<e",
    r"f(x)=\arcsin x",
    r"f(x)=x^2,\ 0.5\le x\le 1.5",
    r"f(x)=x^2-0.5x",
    r"f(x)=5",
    r"f(x)=\pi,\ 0\le x\le 1",
]
PERIODIC = [
    r"f(x)=\sin x",
    r"f(x)=\sin x,\ 0\le x\le 2\pi",
    r"f(x)=\cos 2x",
    r"f(x)=\sin x+\cos x",
    r"f(x)=\sin^2 x",
    r"f(x)=\tan x",
    r"f(x)=2\sin(3x)+1",
]


@pytest.mark.parametrize("source", CASES + PERIODIC)
def test_the_range_is_sympys(source: str) -> None:
    doc = solve(source, "range")
    assert doc["status"] == "full_steps", doc.get("error_key")
    found = _found(source)
    assert isinstance(found.answer, In) and found.answer.element == Apply("f", (X,))
    d = _definition(source)
    assert _same_sets(_ir_set(found.answer.set), _reference(d)), to_latex(found.answer)


def test_an_exponential_with_another_base() -> None:
    d = _definition(r"f(x)=2^x")
    same = sympy.exp(SX * sympy.log(2))
    assert sympy.simplify(_sympy(d.body) - same) == 0
    found = _found(r"f(x)=2^x")
    assert _same_sets(_ir_set(found.answer.set), function_range(same, SX, sympy.S.Reals))
    assert solve(r"f(x)=2^x", "range")["status"] == "full_steps"


@pytest.mark.parametrize("source", CASES + PERIODIC)
def test_the_steps_need_no_oracle(source: str) -> None:
    found = _found(source, oracle=False)
    assert found.status == "full_steps"
    assert found.verification.status in OK


# -- the steps ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"f(x)=x^2,\ -1\le x\le 2",
        r"f(x)=\frac{x}{x^2+1}",
        r"f(x)=\frac{x^2}{x^2-4}",
        r"f(x)=e^{\frac{1}{x}}",
        r"f(x)=\sin x",
        r"f(x)=5",
    ],
)
def test_every_step_is_verified(source: str) -> None:
    doc = solve(source, "range")
    assert doc["status"] == "full_steps", doc.get("error_key")

    def walk(step: Any) -> None:
        assert step["verification"]["status"] in ("passed", "numeric"), step["rule_id"]
        assert step["title"] and "fn-" not in step["title"]
        assert step["explanation"] and "{" + "$" not in step["explanation"]
        for child in step.get("children", []):
            walk(child)

    for step in doc["steps"]:
        walk(step)


def test_the_steps_follow_the_teachers_order() -> None:
    doc = solve(r"f(x)=\frac{x}{x^2+1}", "range")
    assert [s["rule_id"] for s in doc["steps"]] == [
        "fn.domain-of",
        "fn.derivative",
        "fn.critical-zeros",
        "fn.critical-points",
        "fn.sign-chart",
        "fn.range-values",
        "fn.limit",
        "fn.limit",
        "fn.range-images",
        "fn.range",
    ]
    keys = [s["explanation_key"] for s in doc["steps"]]
    assert keys[6:8] == ["fn-range-limit", "fn-range-limit"]


def test_the_values_taken_are_listed_in_order() -> None:
    doc = solve(r"f(x)=x^2,\ -1\le x\le 2", "range")
    last = doc["steps"][-1]
    assert last["before"].endswith(r"\cup \left\{0, 1, 4\right\}")
    assert doc["answer"]["latex"] == r"f(x) \in \left[0, 4\right]"


def test_an_end_with_a_root_is_written_without_a_root_in_a_denominator() -> None:
    doc = solve(r"f(x)=\frac{x^2+1}{x-1}", "range")
    assert doc["answer"]["latex"] == (
        r"f(x) \in \left(-\infty, 2 - 2\sqrt{2}\right] \cup \left[2 + 2\sqrt{2}, \infty\right)"
    )


def test_a_periodic_function_is_studied_on_one_period() -> None:
    doc = solve(r"f(x)=\sin x", "range")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert ids[:3] == ["fn.period", "fn.range-period", "fn.domain-of"]
    assert doc["steps"][1]["after"] == "f(x)"


def test_a_function_that_does_not_repeat_needs_an_interval() -> None:
    doc = solve(r"f(x)=x+\sin x", "range")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == "analysis-periodic"


def test_a_constant_function_takes_one_value() -> None:
    doc = solve(r"f(x)=5", "range")
    assert [s["rule_id"] for s in doc["steps"]] == ["fn.domain-of", "fn.range-constant"]
    assert doc["answer"]["latex"] == r"f(x) \in \left\{5\right\}"


def test_solutions_are_deterministic() -> None:
    for source in (r"f(x)=\frac{x^2}{x^2-4}", r"f(x)=\sin x"):
        assert solve(source, "range") == solve(source, "range")


# -- wrong claims ------------------------------------------------------------------------------
def _facts(d: Definition) -> Any:
    """The verified domain and derivative facts, which the claims rest on."""
    from incal.pipeline_analysis import _domain_fact, _study  # noqa: PLC0415 - the steps' facts

    ctx = Context(variable=d.x)
    if d.body.free_of(d.x):
        facts: dict[Expr, Any] = {}
        _domain_fact(d, ctx, None, _compare, steps=[], facts=facts)
        return facts
    return dict(_study(d, ctx, None, _compare, True, chart=True).facts)


def _in(s: Expr) -> In:
    return In(Apply("f", (X,)), s)


def _closed(lo: Expr, hi: Expr) -> Interval:
    return Interval(lo, hi, left_open=False, right_open=False)


INF = parse_latex(r"\infty").expr
NEG_INF = Neg(INF)
HALF = Frac(Int(1), Int(2))


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        # a wrong end
        (r"f(x)=x^2,\ -1\le x\le 2", _in(_closed(Int(1), Int(4)))),
        # an end closed that is open
        (
            r"f(x)=x^2,\ -1\le x\le 2",
            _in(Interval(Int(0), Int(4), left_open=False, right_open=True)),
        ),
        (r"f(x)=\frac{x}{x^2+1}", _in(Interval(Neg(HALF), HALF, True, False))),
        (r"f(x)=e^x", _in(Interval(Int(0), INF, False, True))),
        # a piece left out, or a value
        (
            r"f(x)=\frac{x^2}{x^2-4}",
            _in(Interval(NEG_INF, Int(0), left_open=True, right_open=False)),
        ),
        (
            r"f(x)=\frac{x^2}{x^2-4}",
            _in(
                Union(
                    (
                        Interval(NEG_INF, Int(0), left_open=True, right_open=True),
                        Interval(Int(1), INF, left_open=True, right_open=True),
                    )
                )
            ),
        ),
        (r"f(x)=x+\frac{1}{x}", _in(REALS)),
        (r"f(x)=e^x", _in(REALS)),
        # a constant function
        (r"f(x)=5", _in(FiniteSet((Int(6),)))),
        (r"f(x)=5", _in(REALS)),
        # not a range
        (r"f(x)=x^2", In(Apply("g", (X,)), REALS)),
        (r"f(x)=x^2", Eq(Apply("f", (X,)), Int(0))),
    ],
)
def test_a_wrong_range_fails(source: str, answer: Expr) -> None:
    d = _definition(source)
    assert range_check(answer, d, _compare, _facts(d)).status is VStatus.FAILED


@pytest.mark.parametrize(
    "source",
    [
        r"f(x)=x^2,\ -1\le x\le 2",
        r"f(x)=\frac{x}{x^2+1}",
        r"f(x)=\frac{x^2}{x^2-4}",
        r"f(x)=x+\frac{1}{x}",
        r"f(x)=5",
    ],
)
def test_the_right_range_passes(source: str) -> None:
    d = _definition(source)
    answer = _found(source, oracle=False).answer
    assert range_check(answer, d, _compare, _facts(d)).status in OK


def test_a_wrong_image_of_a_cell_fails() -> None:
    d = _definition(r"f(x)=x^2")
    facts = _facts(d)
    cells = (Interval(NEG_INF, Int(0), True, True), Interval(Int(0), INF, True, True))
    right = Tuple(
        (
            Eq(Apply("f", (cells[0],)), Interval(Int(0), INF, True, True)),
            Eq(Apply("f", (cells[1],)), Interval(Int(0), INF, True, True)),
        )
    )
    assert images_check(right, d, _compare, facts).status in OK
    wrong = Tuple(
        (
            Eq(Apply("f", (cells[0],)), Interval(Int(1), INF, True, True)),
            Eq(Apply("f", (cells[1],)), Interval(Int(0), INF, True, True)),
        )
    )
    assert images_check(wrong, d, _compare, facts).status is VStatus.FAILED


def test_a_wrong_value_fails() -> None:
    d = _definition(r"f(x)=x^2,\ -1\le x\le 2")
    right = Tuple((Eq(Apply("f", (Int(-1),)), Int(1)), Eq(Apply("f", (Int(2),)), Int(4))))
    assert values_check(right, d, _compare).status in OK
    wrong = Tuple((Eq(Apply("f", (Int(-1),)), Int(1)), Eq(Apply("f", (Int(2),)), Int(2))))
    assert values_check(wrong, d, _compare).status is VStatus.FAILED
    outside = Eq(Apply("f", (Int(3),)), Int(9))
    assert values_check(outside, d, _compare).status is VStatus.FAILED


# -- rationalized values ------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\frac{1}{\sqrt{2}}",
        r"\frac{2}{1+\sqrt{3}}",
        r"\frac{2}{1-\sqrt{3}}",
        r"-\frac{2(2-\sqrt{2})}{\sqrt{2}}",
        r"\frac{3+\sqrt{5}}{3-\sqrt{5}}",
    ],
)
def test_a_root_is_cleared_from_a_denominator(source: str) -> None:
    e = parse_latex(source).expr
    step = RATIONALIZE.apply(e, Context())
    assert step is not None
    after = step.after
    assert sympy.simplify(to_sympy(after) - to_sympy(e)) == 0
    assert not any(
        isinstance(n, Frac) and not n.den.free_symbols() and _has_root(n.den)
        for _, n in after.walk()
    )


def _has_root(e: Expr) -> bool:
    return "sqrt" in sympy.srepr(to_sympy(e))


@pytest.mark.parametrize(
    "source",
    [r"\frac{\sqrt{2}}{2}", r"\frac{3}{4}", r"\frac{1}{\sqrt{2}+\sqrt{3}}", r"\frac{1}{x}"],
)
def test_a_denominator_without_one_root_is_left(source: str) -> None:
    assert RATIONALIZE.apply(parse_latex(source).expr, Context()) is None
