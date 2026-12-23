"""P4.9a contracts (ADR-0018): claims in the IR and their words, primes,
``\\text{about}`` and ``\\equiv`` in the parser, the routing of the new
tasks, their messages, and the pipeline's answer while a task has no
solver."""

from __future__ import annotations

import re
from pathlib import Path

import pytest

from incal.ir.claims import PHRASES
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Claim,
    Const,
    ConstKind,
    Derivative,
    Eq,
    Expr,
    Int,
    Interval,
    Meta,
    Ne,
    Neg,
    Pow,
    Sym,
    Tuple,
)
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.messages import load_bundle
from incal.present.text import to_text
from incal.router import TASKS, RouteError, route
from incal.router import analysis as routing

x, y = Sym("x"), Sym("y")
f = Apply("f", (x,))
INF, NEG_INF = Const(ConstKind.INF), Const(ConstKind.NEG_INF)


def _open(a: Expr, b: Expr) -> Interval:
    return Interval(a, b, True, True)


def _parts(*items: Claim) -> Tuple:
    return Tuple(items, Meta(hints=("parts",)))


# -- the Claim node ------------------------------------------------------------
def test_claim_kinds_are_checked() -> None:
    with pytest.raises(ValueError, match="unknown claim kind"):
        Claim("decreasing_fast", ())
    with pytest.raises(ValueError, match="one function"):
        Claim("odd", ())
    with pytest.raises(ValueError, match="two sides"):
        Claim("identity", (x,))
    c = Claim("vertical_asymptotes", (Eq(x, Int(1)),))
    assert c.rebuild(c.children()) == c
    assert c != Claim("horizontal_asymptotes", (Eq(x, Int(1)),))


def test_every_kind_has_its_words() -> None:
    for kind, phrase in PHRASES.items():
        assert phrase.one, kind
        if phrase.layout == "label" and kind not in ALWAYS_LIST:
            assert phrase.none, kind


ALWAYS_LIST = {
    "counterexample",
    "about",
    # where a series converges or an expansion holds (ADR-0019 §5)
    "converges_for",
    "converges_everywhere",
    "converges_only",
    "radius",
    "valid_for",
    "valid_everywhere",
}
"""Labels without words for an empty list: such a claim lists something."""


@pytest.mark.parametrize("kind", sorted(ALWAYS_LIST))
def test_a_claim_without_words_for_nothing_lists_something(kind: str) -> None:
    assert not PHRASES[kind].none
    with pytest.raises(ValueError, match="lists something"):
        Claim(kind, ())


# -- printing ----------------------------------------------------------------------
@pytest.mark.parametrize(
    ("claim", "latex", "text"),
    [
        (Claim("odd", (Sym("f"),)), r"f \text{ is odd}", "f is odd"),
        (
            Claim("neither", (Sym("g"),)),
            r"g \text{ is neither even nor odd}",
            "g is neither even nor odd",
        ),
        (
            Claim("vertical_asymptotes", (Eq(x, Neg(Int(1))), Eq(x, Int(1)))),
            r"\text{vertical asymptotes: } x = -1,\ x = 1",
            "vertical asymptotes: x = -1, x = 1",
        ),
        (
            Claim("vertical_asymptotes", (Eq(x, Int(1)),)),
            r"\text{vertical asymptote: } x = 1",
            "vertical asymptote: x = 1",
        ),
        (Claim("slant_asymptotes", ()), r"\text{no slant asymptotes}", "no slant asymptotes"),
        (Claim("maximum", ()), r"\text{no maximum}", "no maximum"),
        (
            Claim("local_max", (Eq(Apply("f", (Neg(Int(1)),)), Int(2)),)),
            r"\text{local maximum: } f(-1) = 2",
            "local maximum: f(-1) = 2",
        ),
        (
            Claim(
                "local_min", (Eq(Apply("f", (Int(0),)), Int(0)), Eq(Apply("f", (Int(2),)), Int(0)))
            ),
            r"\text{local minima: } f(0) = 0,\ f(2) = 0",
            "local minima: f(0) = 0, f(2) = 0",
        ),
        (
            Claim("x_intercepts", (Tuple((Neg(Int(1)), Int(0))), Tuple((Int(1), Int(0))))),
            r"\text{x-intercepts: } (-1, 0),\ (1, 0)",
            "x-intercepts: (-1, 0), (1, 0)",
        ),
        (
            Claim(
                "identity",
                (Add((Pow(Apply("sin", (x,)), Int(2)), Pow(Apply("cos", (x,)), Int(2)))), Int(1)),
            ),
            r"(\sin x)^{2} + (\cos x)^{2} \equiv 1",
            "sin(x)^2 + cos(x)^2 ≡ 1",
        ),
        (
            Claim("not_identity", (Apply("sin", (x,)), Int(1))),
            r"\sin x \not\equiv 1",
            "sin(x) ≢ 1",
        ),
        (
            Claim("counterexample", (Eq(x, Int(0)), Ne(Int(0), Int(1)))),
            r"\text{counterexample: } x = 0,\ 0 \neq 1",
            "counterexample: x = 0, 0 != 1",
        ),
    ],
)
def test_claims_print_their_words(claim: Claim, latex: str, text: str) -> None:
    assert to_latex(claim) == latex
    assert to_text(claim) == text


def test_parts_are_joined_by_semicolons() -> None:
    answer = _parts(
        Claim("increasing", (_open(NEG_INF, Neg(Int(1))), _open(Int(1), INF))),
        Claim("decreasing", (_open(Neg(Int(1)), Int(1)),)),
    )
    assert to_latex(answer) == (
        r"\text{increasing on } \left(-\infty, -1\right),\ \left(1, \infty\right);\ "
        r"\text{decreasing on } \left(-1, 1\right)"
    )
    assert to_text(answer) == "increasing on (-oo, -1), (1, oo); decreasing on (-1, 1)"


@pytest.mark.parametrize(
    ("expr", "latex"),
    [
        (Derivative(f, x, 1), "f'(x)"),
        (Derivative(f, x, 2), "f''(x)"),
        (Derivative(f, x, 3), "f'''(x)"),
        (Derivative(f, x, 4), r"\frac{d^{4}}{dx^{4}}(f(x))"),
        (At(Derivative(f, x, 1), x, Neg(Int(1))), "f'(-1)"),
        (At(Derivative(f, x, 2), x, Int(0)), "f''(0)"),
        (Eq(Derivative(f, x, 1), Add((Int(3), x))), "f'(x) = 3 + x"),
        (Pow(Derivative(f, x, 1), Int(2)), "f'(x)^{2}"),
        (Derivative(Apply("g", (Sym("t"),)), Sym("t"), 1), "g'(t)"),
    ],
)
def test_derivatives_of_the_function_print_with_primes(expr: Expr, latex: str) -> None:
    assert to_latex(expr) == latex
    assert parse_latex(latex).expr == expr


def test_other_derivatives_keep_their_form() -> None:
    assert to_latex(Derivative(Apply("f", (Pow(x, Int(2)),)), x, 1)) == r"\frac{d}{dx}(f(x^{2}))"
    two = Apply("f", (x, y))
    assert to_latex(Derivative(two, x, 1, Meta(hints=("partial",)))) == (
        r"\frac{\partial}{\partial x}(f(x, y))"
    )
    assert to_latex(Derivative(Apply("sin", (x,)), x, 1)) == r"\frac{d}{dx}(\sin x)"


# -- parsing --------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [r"y=x^2,\ y=x,\ \text{about } y=-1", r"y=x^2,\ y=x,\ \text{ About  }y=-1"],
)
def test_the_axis_parses_as_a_claim(source: str) -> None:
    expr = parse_latex(source).expr
    assert isinstance(expr, Tuple)
    assert expr.items[2] == Claim("about", (Eq(y, Neg(Int(1))),))
    assert to_latex(expr) == r"y = x^{2},\ y = x,\ \text{about } y = -1"


def test_equiv_parses_as_an_identity() -> None:
    expr = parse_latex(r"\tan x \equiv \frac{\sin x}{\cos x}").expr
    assert isinstance(expr, Claim) and expr.kind == "identity"
    assert to_latex(expr) == r"\tan x \equiv \frac{\sin x}{\cos x}"


@pytest.mark.parametrize(
    ("source", "key"),
    [
        (r"\text{hello} x", "parse-unsupported-text"),
        (r"x=1 \text{ or } x=2", "parse-unsupported-text"),
        (r"x \text{about} y", "parse-misplaced-text"),
        (r"(\text{about } y=1)", "parse-misplaced-text"),
        (r"\frac{\text{about } y=1}{2}", "parse-misplaced-text"),
        (r"y=x,\ \text{about}", "parse-missing-operand"),
        (r"\text x", "parse-unsupported"),
        (r"\text{a{b}c}", "parse-unsupported"),
        (r"a \equiv b \equiv c", "parse-chained-relation"),
    ],
)
def test_text_and_equiv_errors(source: str, key: str) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(source)
    assert err.value.key == key


# -- routing ----------------------------------------------------------------------
def _route(source: str, task: str) -> routing.Problem:
    return route(parse_latex(source).expr, task)


def test_the_new_tasks_are_accepted() -> None:
    assert set(routing.TASKS) <= set(TASKS)
    assert len(set(TASKS)) == len(TASKS)


@pytest.mark.parametrize(
    ("source", "task", "name", "variables", "body"),
    [
        (r"f(x)=\frac{1}{x-1}", "domain", "f", "x", r"\frac{1}{x - 1}"),
        (r"y=x^3-3x", "critical_points", "f", "x", r"x^{3} - 3x"),
        (r"g(t)=\sin t", "period", "g", "t", r"\sin t"),
        (r"f^2+1", "range", "g", "f", r"f^{2} + 1"),
        (r"f(x,y)=x^2+y^2", "extrema", "f", "x,y", r"x^{2} + y^{2}"),
        (r"y^2+x^2+z", "critical_points", "f", "x,y,z", r"y^{2} + x^{2} + z"),
        (r"5", "range", "f", "x", "5"),
    ],
)
def test_the_function_is_read(source: str, task: str, name: str, variables: str, body: str) -> None:
    p = _route(source, task)
    assert p.kind == "analysis"
    assert p.function is not None
    assert p.function.name == name
    assert ",".join(v.name for v in p.function.variables) == variables
    assert to_latex(p.function.body) == body
    assert p.goal == Eq(p.function.call, p.function.body)


def test_interval_and_constraints() -> None:
    p = _route(r"x^3-3x,\ -2 \le x \le 3", "monotonicity")
    assert p.function is not None and p.function.interval is not None
    assert to_latex(p.function.interval) == r"-2 \le x \le 3"
    assert to_latex(p.shown) == r"x^{3} - 3x,\ -2 \le x \le 3"  # type: ignore[arg-type]
    p = _route(r"x^2,\ x \ge 0", "range")
    assert p.function is not None and to_latex(p.function.interval) == r"x \ge 0"  # type: ignore[arg-type]
    p = _route(r"xy,\ x+y=10", "maximize")
    assert p.kind == "optimization" and p.function is not None
    assert [to_latex(c) for c in p.function.constraints] == ["x + y = 10"]
    assert [v.name for v in p.function.variables] == ["x", "y"]
    p = _route(r"x^3-3x,\ -2 \le x \le 3", "minimize")
    assert p.kind == "optimization" and p.function is not None
    assert p.function.interval is not None


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"x^2+a", "domain", "route-analysis-parameters"),
        (r"f(x)=x^2+a", "domain", "route-analysis-parameters"),
        (r"f(x,y)=x+y", "domain", "route-analysis-variables"),
        (r"x+y+z+w+v", "critical_points", "route-analysis-variables"),
        (r"x^2,\ x \ge 0", "parity", "route-analysis-whole"),
        (r"x^3,\ y \ge 0", "monotonicity", "route-analysis-interval-variable"),
        (r"x^3,\ x=1", "monotonicity", "route-analysis-extra"),
        (r"x^3,\ 0 \le x \le 1,\ 1 \le x \le 2", "range", "route-analysis-extra"),
        (r"x^2+y^2,\ x+y=1,\ x \ge 0", "minimize", "route-analysis-extra"),
        (r"f(x)=\frac{d}{dx}x^2", "asymptotes", "route-function-calculus"),
        (r"f(x)=g(x)+1", "extrema", "route-function-unknown"),
        (r"f(x+1)=x", "domain", "route-function-form"),
        (r"x^2<1", "domain", "route-function-form"),
    ],
)
def test_function_errors(source: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        _route(source, task)
    assert err.value.key == key


@pytest.mark.parametrize(
    ("source", "task", "variable", "curves", "bounds", "axis", "notes"),
    [
        (r"y=x^2,\ y=x", "area", "x", ["x^{2}", "x"], None, None, ()),
        (r"y=x^2,\ x=0,\ x=1", "area", "x", ["x^{2}"], ("0", "1"), None, ("assume-region-axis",)),
        (
            r"\sin x,\ 0 \le x \le \pi",
            "area",
            "x",
            [r"\sin x"],
            ("0", r"\pi"),
            None,
            ("assume-region-axis",),
        ),
        (r"x=y^2,\ x=4", "area", "y", ["y^{2}", "4"], None, None, ()),
        (r"y=1,\ x=0,\ x=2", "area", "x", ["1"], ("0", "2"), None, ("assume-region-axis",)),
        (
            r"y=x^2,\ y=x,\ \text{about } y=-1",
            "volume",
            "x",
            ["x^{2}", "x"],
            None,
            "y = -1",
            (),
        ),
        (
            r"y=\sqrt{x},\ 0 \le x \le 4",
            "volume",
            "x",
            [r"\sqrt{x}"],
            ("0", "4"),
            "y = 0",
            ("assume-region-axis", "assume-axis-x"),
        ),
        (
            r"y=x^{3/2},\ 0 \le x \le 1",
            "arc_length",
            "x",
            [r"x^{\frac{3}{2}}"],
            ("0", "1"),
            None,
            (),
        ),
    ],
)
def test_regions_are_read(  # noqa: PLR0917 - one parameter per column of the table
    source: str,
    task: str,
    variable: str,
    curves: list[str],
    bounds: tuple[str, str] | None,
    axis: str | None,
    notes: tuple[str, ...],
) -> None:
    p = _route(source, task)
    assert p.kind == "application" and p.region is not None
    region = p.region
    assert region.variable.name == variable
    assert [to_latex(c) for c in region.curves] == curves
    assert (None if region.bounds is None else tuple(to_latex(b) for b in region.bounds)) == bounds
    assert (None if region.axis is None else to_latex(region.axis)) == axis
    assert p.notes == notes
    assert region.line is None


@pytest.mark.parametrize(
    ("source", "variable", "curves", "line"),
    [
        (r"y=\sqrt{x},\ y=0,\ x=4", "x", [r"\sqrt{x}", "0"], "4"),
        (r"y=x^2,\ x=1", "x", ["x^{2}"], "1"),
        (r"x=y^2,\ x=0,\ y=2", "y", ["y^{2}", "0"], "2"),
    ],
)
def test_one_line_is_read(source: str, variable: str, curves: list[str], line: str) -> None:
    p = _route(source, "area")
    assert p.region is not None
    assert p.region.variable.name == variable
    assert [to_latex(c) for c in p.region.curves] == curves
    assert p.region.bounds is None
    assert p.region.line is not None and to_latex(p.region.line) == line


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"y=x^2", "area", "route-region-bounds"),
        (r"y=x^2,\ x=1", "arc_length", "route-region-bounds"),
        (r"y=x^2,\ y=x,\ x=1,\ x=2,\ x=3", "area", "route-region-bounds"),
        (r"y=x^2,\ x=0,\ x=1,\ 0 \le x \le 1", "area", "route-region-bounds"),
        (r"y=x,\ x=y^2,\ x=1", "area", "route-region-mixed"),
        (r"y=x,\ y=x^2,\ y=x^3", "area", "route-region-curves"),
        (r"y=x,\ y=x^2,\ 0 \le x \le 1", "arc_length", "route-region-curves"),
        (r"y=t^2,\ y=t", "area", "route-region-letters"),
        (r"y=x^2,\ y=x,\ \text{about } y=-1", "area", "route-axis-task"),
        (r"y=x^2,\ y=x,\ \text{about } y=x", "volume", "route-axis-form"),
        (r"y=x^2,\ y=x,\ \text{about } y=-1,\ \text{about } x=1", "volume", "route-axis-task"),
        (r"y=x^2,\ x^2<1", "area", "route-region-form"),
    ],
)
def test_region_errors(source: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        _route(source, task)
    assert err.value.key == key


def test_identities_are_read() -> None:
    p = _route(r"\sin^2 x+\cos^2 x=1", "prove")
    assert p.kind == "identity" and p.task == "prove" and p.variable == x
    assert isinstance(p.goal, Claim) and p.goal.kind == "identity"
    p = _route(r"\tan t \equiv \frac{\sin t}{\cos t}", "auto")
    assert p.kind == "identity" and p.task == "prove" and p.variable == Sym("t")
    p = _route(r"\tan t \equiv \frac{\sin t}{\cos t}", "prove")
    assert p.kind == "identity"


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"\sin x + y = 1", "prove", "route-prove-variables"),
        (r"\sin x < 1", "prove", "route-prove-form"),
        (r"\sin x \equiv 1", "differentiate", "route-claim-input"),
        (r"y=x^2,\ \text{about } y=1", "auto", "route-claim-input"),
        (r"y=x^2,\ \text{about } y=1", "solve", "route-claim-input"),
    ],
)
def test_identity_and_claim_errors(source: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        _route(source, task)
    assert err.value.key == key


def test_auto_keeps_its_readings() -> None:
    """The new tasks are chosen by name: ``auto`` reads these inputs as before."""
    assert _route(r"y=x^3-3x", "auto").task == "differentiate"
    assert _route(r"x^2-1=0", "auto").kind == "equation"


# -- messages ---------------------------------------------------------------------
def test_every_new_routing_key_has_a_message() -> None:
    root = Path(routing.__file__).parent
    source = (root / "analysis.py").read_text() + (root / "route.py").read_text()
    keys = set(re.findall(r'"(route-[a-z-]+)"', source)) | {"assume-region-axis", "assume-axis-x"}
    bundle = load_bundle("en")
    missing = sorted(k for k in keys if not bundle.has(k))
    assert not missing
    for key in ("route-axis-form", "route-claim-input", "route-region-mixed"):
        assert "{" in bundle.format(key, {})  # the braces of \text{…} survive


# -- the pipeline -------------------------------------------------------------------
def test_every_task_has_its_solver() -> None:
    """Each ADR-0018 task is solved by its pipeline: the analysis solvers,
    the applications of integrals and the identity proofs (P4.9f)."""
    from incal import pipeline_analysis, pipeline_applications  # noqa: PLC0415
    from incal.router import analysis as tasks  # noqa: PLC0415

    routed = {t for name in dir(tasks) if name.endswith("_TASKS") for t in getattr(tasks, name)}
    applications = {"area", "volume", "arc_length"}
    assert routed - set(pipeline_analysis.SOLVERS) - applications == {"prove"}
    assert {"area", "length", "shells", "washers"} <= set(pipeline_applications.SOLVERS)
    doc = solve(r"\sin^2 x+\cos^2 x=1", "prove")
    assert doc["status"] == "full_steps" and doc["problem"]["task"] == "prove"


def test_assumptions_of_a_region_are_listed() -> None:
    doc = solve(r"y=\sqrt{x},\ 0 \le x \le 4", "volume")
    assert [a["id"] for a in doc["assumptions"]] == ["assume-region-axis", "assume-axis-x"]
    assert all(a["message"] for a in doc["assumptions"])


def test_a_claim_under_another_task_is_refused() -> None:
    doc = solve(r"\sin x \equiv 1", "differentiate")
    assert doc["status"] == "unsolved" and doc["error_key"] == "route-claim-input"
