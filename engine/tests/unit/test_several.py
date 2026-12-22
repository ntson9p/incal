"""P4.9d-2: functions of several variables (ADR-0018 §4 and §5).

The expected answers come from SymPy, never from the engine: the critical
points are SymPy's real solutions of ``∇f = 0`` (``solve``); the verdict at
each is the second-derivative test on SymPy's Hessian (``hessian``, its
determinant and ``f_xx``); ``no maximum`` (``no minimum``) means SymPy finds a
line ``t ↦ f(t a, t b)`` with the limit ``∞`` (``-∞``) as ``t → ∞`` for some
small integer direction; a maximum (minimum) is SymPy's largest (smallest)
value at its critical points, which a seeded scan of ``f`` with mpmath over
boxes of growing size and along rays does not exceed (fall below).
"""

from __future__ import annotations

import itertools
import random
from typing import Any

import mpmath
import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import num, system_answer
from incal.ir.nodes import Apply, Claim, Derivative, Eq, Expr, Int, Meta, Sym, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition, claim_check
from incal.verify.several import (
    classify,
    critical_check_several,
    defined_everywhere,
    holds_everywhere,
    leading_part,
    line_point,
    nonzero_factors,
    sign_class,
)
from incal.verify.systems import system_points

OK = (VStatus.PASSED, VStatus.NUMERIC)
T = sympy.Symbol("t", positive=True)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str) -> Definition:
    fn = route(parse_latex(source).expr, task).function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _found(source: str, task: str, *, oracle: bool = True) -> Any:
    """The solver, its steps verified without SymPy."""
    d = _definition(source, task)
    return SOLVERS[task](d, Context(variable=d.x), None, _compare, oracle)


def _symbols(d: Definition) -> list[sympy.Symbol]:
    """The variables as :func:`incal.oracle.to_sympy` writes them."""
    return [to_sympy(v) for v in d.variables]


def _f(d: Definition) -> sympy.Expr:
    return to_sympy(d.body)


def _same(a: sympy.Expr, b: sympy.Expr) -> bool:
    return bool(sympy.simplify(a - b) == 0)


def _same_points(a: list[tuple[sympy.Expr, ...]], b: list[tuple[sympy.Expr, ...]]) -> bool:
    left = list(b)
    for p in a:
        match = [q for q in left if all(_same(u, v) for u, v in zip(p, q, strict=True))]
        if not match:
            return False
        left.remove(match[0])
    return not left


# -- references ------------------------------------------------------------------------
def _ref_critical(d: Definition) -> list[tuple[sympy.Expr, ...]]:
    """SymPy's real solutions of ``∇f = 0``."""
    v, f = _symbols(d), _f(d)
    solutions = sympy.solve([sympy.diff(f, s) for s in v], v, dict=True)
    out: list[tuple[sympy.Expr, ...]] = []
    for s in solutions:
        assert all(w in s for w in v), "SymPy left an unknown free"
        p = tuple(sympy.nsimplify(s[w]) if s[w].is_Float else s[w] for w in v)
        if all(c.is_real for c in p):
            out.append(p)
    return out


def _ref_verdict(d: Definition, p: tuple[sympy.Expr, ...]) -> str | None:
    """The second-derivative test on SymPy's Hessian (two variables)."""
    v, f = _symbols(d), _f(d)
    h = sympy.hessian(f, v).subs(dict(zip(v, p, strict=True)))
    det, fxx = sympy.simplify(h.det()), sympy.simplify(h[0, 0])
    if det > 0:
        return "min" if fxx > 0 else "max"
    return "saddle" if det < 0 else None


def _ref_line(d: Definition, sign: int) -> bool:
    """A small integer direction along which SymPy finds ``f \\to sign·∞``."""
    v, f = _symbols(d), _f(d)
    for u in itertools.product(range(-2, 3), repeat=len(v)):
        if not any(u):
            continue
        g = f.subs({s: k * T for s, k in zip(v, u, strict=True)})
        if sympy.limit(g, T, sympy.oo) == sign * sympy.oo:
            return True
    return False


def _ref_scan(d: Definition, value: sympy.Expr, sign: int) -> None:
    """No point of a seeded scan has ``f`` beyond ``value`` (``sign`` 1: above)."""
    v, f = _symbols(d), _f(d)
    g = sympy.lambdify(v, f, "mpmath")
    bound = float(value)
    rng = random.Random(len(d.variables) * 7919 + len(str(d.body)))
    for radius in (0.5, 2.0, 10.0, 100.0):
        for _ in range(400):
            p = [rng.uniform(-radius, radius) for _ in v]
            got = float(mpmath.re(g(*p)))
            assert sign * (got - bound) <= 1e-9, (p, got, bound)


def _engine_points(answer: Expr, d: Definition) -> list[tuple[sympy.Expr, ...]]:
    points = system_points(answer, d.variables)
    assert points is not None
    return [tuple(to_sympy(c) for c in p if c is not None) for p in points]


def _claimed(c: Claim) -> list[tuple[tuple[sympy.Expr, ...], sympy.Expr | None]]:
    out: list[tuple[tuple[sympy.Expr, ...], sympy.Expr | None]] = []
    for item in c.items:
        if isinstance(item, Tuple):
            out.append((tuple(to_sympy(a) for a in item.items), None))
        else:
            assert isinstance(item, Eq) and isinstance(item.lhs, Apply)
            out.append((tuple(to_sympy(a) for a in item.lhs.args), to_sympy(item.rhs)))
    return out


def _all_verified(steps: tuple[Any, ...]) -> None:
    for s in steps:
        assert s.verification is not None and s.verification.status in OK, (
            s.rule_id,
            s.verification,
        )
        _all_verified(s.children)


# -- critical points -------------------------------------------------------------------
CRITICAL = [
    "f(x,y)=x^3-3xy+y^3",
    "f(x,y)=x^2+y^2-2x",
    "f(x,y)=x^2-y^2",
    "f(x,y)=xy",
    "f(x,y)=x^3-3x+y^2",
    "f(x,y)=-x^2-y^2+4",
    "f(x,y)=e^{-(x^2+y^2)}",
    "f(x,y)=x+y",
    "f(x,y)=x^2+xy+y^2-3x",
    "f(x,y)=2x^2-4xy+y^4+2",
    "f(x,y)=x^3+y^3-3x-12y+20",
    "f(x,y)=x^4-2x^2+y^2",
    "f(x,y)=ye^x",
    "f(x,y)=x^4+y^4",
    "f(x,y)=xe^{-(x^2+y^2)}",
    "f(x,y)=3x^2+2y^2-6x+4y+1",
    "f(u,v)=u^2+v^2-4u",
    "f(x,y)=\\frac{1}{x^2+y^2+1}",
    "f(x,y,z)=x^2+y^2+z^2-2z",
]


@pytest.mark.parametrize("source", CRITICAL)
def test_critical_points_match_sympy(source: str) -> None:
    found = _found(source, "critical_points")
    assert found.status == "full_steps", found.verification
    assert found.verification.status in OK
    d = _definition(source, "critical_points")
    assert _same_points(_engine_points(found.answer, d), _ref_critical(d))
    _all_verified(found.steps)


def test_critical_points_steps() -> None:
    found = _found("f(x,y)=x^3-3xy+y^3", "critical_points")
    assert [s.rule_id for s in found.steps] == [
        "fn.domain-everywhere",
        "fn.partial",
        "fn.partial",
        "fn.gradient-zero",
        "fn.critical-points-several",
    ]
    gradient = found.steps[3]
    assert gradient.children[0].rule_id == "fn.gradient-written"
    assert gradient.children[1].rule_id.startswith("sys.")
    assert to_latex(found.steps[1].before) == "f_{x}(x, y)"


def test_a_factor_that_is_never_zero_is_divided_out() -> None:
    found = _found("f(x,y)=e^{-(x^2+y^2)}", "critical_points")
    gradient = found.steps[3]
    rules = [c.rule_id for c in gradient.children]
    assert rules[:2] == ["fn.gradient-written", "fn.gradient-nonzero"]
    assert to_latex(gradient.children[1].after) == "x = 0 \\text{ and } y = 0"


def test_critical_points_document() -> None:
    doc = solve("f(x,y)=x^3-3xy+y^3", "critical_points")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "passed"
    assert [a["latex"] for a in doc["answer"]["alt_forms"]] == [
        "(x, y) \\in \\left\\{(0, 0), (1, 1)\\right\\}"
    ]
    titles = [s["title"] for s in doc["steps"]]
    assert "Set the partial derivatives to 0" in titles


# -- the second-derivative test --------------------------------------------------------
EXTREMA = [s for s in CRITICAL if "z" not in s and s not in ("f(x,y)=x^4+y^4",)]


@pytest.mark.parametrize("source", EXTREMA)
def test_extrema_match_sympy(source: str) -> None:
    found = _found(source, "extrema")
    assert found.status == "full_steps", found.verification
    d = _definition(source, "extrema")
    f, v = _f(d), _symbols(d)
    expected: dict[str, list[tuple[sympy.Expr, ...]]] = {"max": [], "min": [], "saddle": []}
    for p in _ref_critical(d):
        verdict = _ref_verdict(d, p)
        assert verdict is not None, "the test decides at every point of these cases"
        expected[verdict].append(p)
    assert isinstance(found.answer, Tuple)
    kinds = {"local_max": "max", "local_min": "min", "saddle": "saddle"}
    for c in found.answer.items:
        assert isinstance(c, Claim)
        claimed = _claimed(c)
        assert _same_points([p for p, _ in claimed], expected[kinds[c.kind]])
        for p, value in claimed:
            if value is not None:
                assert _same(value, f.subs(dict(zip(v, p, strict=True))))
    _all_verified(found.steps)


def test_extrema_steps() -> None:
    found = _found("f(x,y)=x^3-3x+y^2", "extrema")
    rules = [s.rule_id for s in found.steps]
    assert rules == [
        "fn.domain-everywhere",
        "fn.partial",
        "fn.partial",
        "fn.gradient-zero",
        "fn.critical-points-several",
        "fn.partial",
        "fn.partial",
        "fn.partial",
        "opt.hessian",
        "opt.hessian",
        "opt.values",
        "opt.second-derivative-test",
    ]
    assert [to_latex(s.before) for s in found.steps[5:8]] == [
        "f_{xx}(x, y)",
        "f_{xy}(x, y)",
        "f_{yy}(x, y)",
    ]
    saddle, minimum = found.steps[8], found.steps[9]
    assert saddle.explanation is not None and saddle.explanation.key == "opt-hessian-saddle"
    assert minimum.explanation is not None and minimum.explanation.key == "opt-hessian-min"
    assert to_text(found.answer) == (
        "no local maximum; local minimum: f(1, 0) = -2; saddle point: (-1, 0)"
    )


# -- maximum and minimum on the whole plane ----------------------------------------------
OPTIMIZE = [
    ("f(x,y)=x^3-3xy+y^3", "maximize"),
    ("f(x,y)=x^3-3xy+y^3", "minimize"),
    ("f(x,y)=x^2+y^2-2x", "maximize"),
    ("f(x,y)=x^2+y^2-2x", "minimize"),
    ("f(x,y)=x^2-y^2", "minimize"),
    ("f(x,y)=xy", "maximize"),
    ("f(x,y)=xy", "minimize"),
    ("f(x,y)=x^4+y^4-4xy", "maximize"),
    ("f(x,y)=-x^2-y^2+4", "maximize"),
    ("f(x,y)=-x^2-y^2+4", "minimize"),
    ("f(x,y)=x+y", "maximize"),
    ("f(x,y)=x^4+y^4", "minimize"),
    ("f(x,y)=x^4-2x^2+y^4", "minimize"),
    ("f(x,y)=x^2+xy+y^2-3x", "minimize"),
    ("f(x,y)=3x^2+2y^2-6x+4y+1", "minimize"),
    ("f(x,y)=ye^x", "minimize"),
    ("f(x,y)=xy(1-x-y)", "minimize"),
    ("f(u,v)=u^2+v^2-4u", "minimize"),
    ("f(x,y,z)=x^2+y^2+z^2-2z", "minimize"),
    ("f(x,y,z)=x^2+y^2+z^2-2z", "maximize"),
]


@pytest.mark.parametrize(("source", "task"), OPTIMIZE)
def test_optimize_matches_sympy(source: str, task: str) -> None:
    found = _found(source, task)
    assert found.status == "full_steps", found.verification
    assert found.notes == ()
    d = _definition(source, task)
    sign = 1 if task == "maximize" else -1
    c = found.answer
    assert isinstance(c, Claim) and c.kind == ("maximum" if sign > 0 else "minimum")
    if not c.items:
        assert _ref_line(d, sign)
    else:
        assert not _ref_line(d, sign)
        f, v = _f(d), _symbols(d)
        values = [f.subs(dict(zip(v, p, strict=True))) for p in _ref_critical(d)]
        best = max(values, key=float) if sign > 0 else min(values, key=float)
        where = [p for p, w in zip(_ref_critical(d), values, strict=True) if _same(w, best)]
        claimed = _claimed(c)
        assert _same_points([p for p, _ in claimed], where)
        assert all(value is not None and _same(value, best) for _, value in claimed)
        _ref_scan(d, best, sign)
    _all_verified(found.steps)


def test_no_maximum_by_a_line() -> None:
    found = _found("f(x,y)=xy", "maximize")
    assert [s.rule_id for s in found.steps] == [
        "fn.domain-everywhere",
        "opt.line",
        "fn.limit",
        "opt.maximum",
    ]
    assert to_latex(found.steps[1].before) == "f(t, t)"
    assert to_latex(found.steps[1].after) == "t^{2}"
    assert found.steps[3].explanation.key == "opt-maximum-line"


def test_minimum_of_a_quadratic() -> None:
    found = _found("f(x,y)=x^2+y^2-2x", "minimize")
    assert found.steps[-1].rule_id == "opt.minimum"
    assert found.steps[-1].explanation.key == "opt-minimum-quadratic"
    assert to_latex(found.answer) == "\\text{minimum: } f(1, 0) = -1"
    doc = solve("f(x,y)=x^2+y^2-2x", "minimize")
    assert doc["verification"]["status"] == "passed"


def test_minimum_of_a_polynomial_that_grows() -> None:
    found = _found("f(x,y)=x^4-2x^2+y^4", "minimize")
    assert found.steps[-1].explanation.key == "opt-minimum-growth"
    assert to_text(found.answer) == "minimum: f(-1, 0) = -1, f(1, 0) = -1"


def test_local_only_with_a_note() -> None:
    found = _found("f(x,y)=e^{-(x^2+y^2)}", "maximize")
    assert found.status == "full_steps"
    assert to_latex(found.answer) == "\\text{local maximum: } f(0, 0) = 1"
    assert found.notes == ("optimize-local-only",)
    d = _definition("f(x,y)=e^{-(x^2+y^2)}", "maximize")
    assert _ref_verdict(d, (sympy.Integer(0), sympy.Integer(0))) == "max"
    doc = solve("f(x,y)=e^{-(x^2+y^2)}", "maximize")
    assert "optimize-local-only" in [a["id"] for a in doc["assumptions"]]


def test_local_minima_when_not_proven_global() -> None:
    # f = 2(x - y)^2 + (y^2 - 1)^2 + 1: the minimum is 1, but the leading
    # part y^4 leaves out x, so it is not proven here: the answer says local
    found = _found("f(x,y)=2x^2-4xy+y^4+2", "minimize")
    assert found.answer.kind == "local_min"
    assert found.notes == ("optimize-local-only",)


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        ("f(x,y)=\\ln(x)+y", "critical_points", "analysis-domain-several"),
        ("f(x,y)=|x|+y^2", "extrema", "analysis-domain-several"),
        ("f(x,y)=x^2+2xy+y^2", "critical_points", "critical-infinite-several"),
        ("f(x,y)=x^2y", "extrema", "critical-infinite-several"),
        ("f(x,y)=x^4+y^4", "extrema", "extrema-undecided-several"),
        ("f(x,y,z)=x^2+y^2+z^2", "extrema", "analysis-not-yet"),
        ("f(x,y)=\\frac{1}{x^2+y^2+1}", "minimize", "optimize-unclassified"),
        ("f(x,y)=e^{-(x^2+y^2)}", "minimize", "optimize-unclassified"),
    ],
)
def test_refused(source: str, task: str, key: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key


def test_deterministic() -> None:
    for task in ("critical_points", "extrema", "minimize"):
        a = solve("f(x,y)=x^3-3x+y^2", task)
        b = solve("f(x,y)=x^3-3x+y^2", task)
        assert a == b


# -- the certificates -------------------------------------------------------------------
def _facts(source: str, task: str) -> tuple[Definition, Any]:
    return _definition(source, task), _found(source, task).facts


def _claim(kind: str, items: list[Expr]) -> Claim:
    return Claim(kind, tuple(items))


def _value(name: str, point: tuple[int, ...], v: int) -> Eq:
    return Eq(Apply(name, tuple(num(c) for c in point)), num(v))


def test_wrong_local_claims_fail() -> None:
    d, facts = _facts("f(x,y)=x^3-3xy+y^3", "extrema")
    right = claim_check(_claim("local_min", [_value("f", (1, 1), -1)]), d, _compare, facts)
    assert right.status in OK
    for c in (
        _claim("local_min", [_value("f", (0, 0), 0)]),  # a saddle point
        _claim("local_min", [_value("f", (1, 1), 1)]),  # the wrong value
        _claim("local_min", []),  # one is left out
        _claim("saddle", [Tuple((Int(1), Int(1)))]),
        _claim("local_max", [_value("f", (1, 1), -1)]),
    ):
        assert claim_check(c, d, _compare, facts).status is VStatus.FAILED, to_text(c)


def test_wrong_global_claims_fail() -> None:
    d, facts = _facts("f(x,y)=-x^2-y^2+4", "maximize")
    assert claim_check(_claim("maximum", []), d, _compare, facts).status is VStatus.FAILED
    wrong = _claim("maximum", [_value("f", (1, 0), 3)])
    assert claim_check(wrong, d, _compare, facts).status is VStatus.FAILED
    d, facts = _facts("f(x,y)=x^2+y^2-2x", "minimize")
    assert claim_check(_claim("maximum", [_value("f", (1, 0), -1)]), d, _compare, facts).status is (
        VStatus.FAILED
    )
    d, facts = _facts("f(x,y)=x^4-2x^2+y^4", "minimize")
    half = _claim("minimum", [_value("f", (1, 0), -1)])  # (-1, 0) is left out
    assert claim_check(half, d, _compare, facts).status is VStatus.FAILED


def test_a_maximum_needs_a_proof() -> None:
    # e^{-(x^2+y^2)} has its largest value 1 at (0, 0), but neither proof
    # applies, so the claim is not certified (the answer says local)
    d, facts = _facts("f(x,y)=e^{-(x^2+y^2)}", "maximize")
    claim = _claim("maximum", [Eq(Apply("f", (Int(0), Int(0))), Int(1))])
    assert claim_check(claim, d, _compare, facts).status is VStatus.UNKNOWN


def test_critical_points_need_the_fact() -> None:
    d = _definition("f(x,y)=x^2+y^2-2x", "critical_points")
    x, y = d.variables
    answer = system_answer([(Int(1), Int(0))], (x, y))
    assert critical_check_several(answer, d, _compare, {}).status is VStatus.UNKNOWN
    facts = _found("f(x,y)=x^2+y^2-2x", "critical_points").facts
    assert critical_check_several(answer, d, _compare, facts).status in OK
    wrong = system_answer([(Int(0), Int(0))], (x, y))
    assert critical_check_several(wrong, d, _compare, facts).status is VStatus.FAILED


# -- the pieces --------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "expected"),
    [
        ("x^2+1", "+"),
        ("x^2+y^2", "0+"),
        ("-x^2-y^4-3", "-"),
        ("e^{-(x^2+y^2)}", "+"),
        ("\\frac{1}{x^2+y^2+1}", "+"),
        ("|x|", "0+"),
        ("\\sqrt{x^2+1}", "+"),
        ("x-1", None),
        ("x^3", None),
        ("xy", None),
    ],
)
def test_sign_class(source: str, expected: str | None) -> None:
    assert sign_class(parse_latex(source).expr) == expected


def test_holds_everywhere() -> None:
    assert holds_everywhere(parse_latex("x^2+y^2+1 \\ne 0").expr)
    assert holds_everywhere(parse_latex("x^2+y^2 \\ge 0").expr)
    assert not holds_everywhere(parse_latex("x^2+y^2 > 0").expr)
    assert not holds_everywhere(parse_latex("x > 0").expr)


def test_nonzero_factors() -> None:
    rest, dropped = nonzero_factors(parse_latex("-2xe^{-(x^2+y^2)}").expr)
    assert to_latex(rest) == "x"
    assert [to_latex(c) for c in dropped] == ["-1", "2", "e^{-(x^{2} + y^{2})}"]
    same = parse_latex("2y").expr
    assert nonzero_factors(same) == (same, ())  # numbers alone stay
    quotient = nonzero_factors(parse_latex("\\frac{2x}{x^2+1}").expr)
    assert to_latex(quotient[0]) == "x"


def test_defined_everywhere() -> None:
    assert defined_everywhere(_definition("f(x,y)=\\ln(x^2+y^2+1)", "extrema"))
    assert defined_everywhere(_definition("f(x,y)=\\sin(x)+\\cos(y)", "extrema"))
    assert not defined_everywhere(_definition("f(x,y)=\\sqrt{y}+x", "extrema"))
    assert not defined_everywhere(_definition("f(x,y)=x^{2/3}+y^2", "extrema"))
    assert not defined_everywhere(_definition("f(x,y)=x^2+|y|", "extrema"))


def test_leading_part() -> None:
    d = _definition("f(x,y)=x^4-2x^2+y^4", "minimize")
    found = leading_part(d, _compare)
    assert found is not None and found[1] == 1 and to_latex(found[0]) == "x^{4} + y^{4}"
    for source in ("f(x,y)=x^4+y^4-4xy", "f(x,y)=-x^2-y^2+4"):
        found = leading_part(_definition(source, "minimize"), _compare)
        assert found is not None
    assert leading_part(_definition("f(x,y)=2x^2-4xy+y^4+2", "minimize"), _compare) is None
    assert leading_part(_definition("f(x,y)=x^3+y^3", "minimize"), _compare) is None
    assert leading_part(_definition("f(x,y)=x^2y^2+x^4", "minimize"), _compare) is None


def test_classify() -> None:
    from incal.verify.chart import Numbers  # noqa: PLC0415 - one use

    n = Numbers(_compare)
    m = parse_latex
    assert classify([[Int(2), Int(0)], [Int(0), Int(2)]], n) == "min"
    assert classify([[m("-2").expr, Int(0)], [Int(0), m("-3").expr]], n) == "max"
    assert classify([[Int(0), Int(1)], [Int(1), Int(0)]], n) == "saddle"
    assert classify([[Int(1), Int(1)], [Int(1), Int(1)]], n) is None
    three = [[Int(2), Int(0), Int(0)], [Int(0), Int(2), Int(0)], [Int(0), Int(0), Int(2)]]
    assert classify(three, n) == "min"


def test_line_point() -> None:
    t = Sym("t")
    assert [to_latex(e) for e in line_point((1, 0), t)] == ["t", "0"]
    assert [to_latex(e) for e in line_point((-1, 2), t)] == ["-t", "2t"]


def test_partial_derivatives_are_printed_with_subscripts() -> None:
    x, y = Sym("x"), Sym("y")
    f = Apply("f", (x, y))
    assert to_latex(Derivative(f, x)) == "f_{x}(x, y)"
    assert to_latex(Derivative(f, y, 2)) == "f_{yy}(x, y)"
    assert to_latex(Derivative(Derivative(f, x), y)) == "f_{xy}(x, y)"
    assert to_text(Derivative(Derivative(f, x), y)) == "f_xy(x, y)"
    short = Apply("f", (x, y), Meta(hints=("short",)))
    assert to_latex(Derivative(short, x, 2)) == "f_{xx}"
    # one variable keeps its primes, and a partial-derivative problem its ∂
    assert to_latex(Derivative(Apply("f", (x,)), x)) == "f'(x)"
    partial = Derivative(f, x, 1, Meta(hints=("partial",)))
    assert to_latex(partial) == "\\frac{\\partial}{\\partial x}(f(x, y))"


def test_the_line_parameter_is_a_new_letter() -> None:
    found = _found("f(s,t)=st", "maximize")
    assert found.status == "full_steps"
    assert to_latex(found.steps[1].before) == "f(r, r)"
    assert to_latex(found.answer) == "\\text{no maximum}"
