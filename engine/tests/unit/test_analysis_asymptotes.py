"""P4.9c: asymptotes (ADR-0018 §4).

Expected answers come from SymPy: a vertical asymptote ``x = c`` is a
finite boundary point of ``continuous_domain`` where ``f`` is not defined
and a one-sided ``limit`` from inside the domain is infinite; a horizontal
one ``y = L`` is a finite ``limit`` at ``±∞``; a slant one ``y = mx + b``
has ``m = limit(f/x)`` finite and not 0 and ``b = limit(f - mx)`` finite.
For periodic functions, the family claimed is compared with SymPy's
asymptotes on ``[-2\\pi, 2\\pi]``. Never from the engine itself.
"""

from __future__ import annotations

from typing import Any

import pytest
import sympy
from sympy.calculus.util import continuous_domain

from incal.core.rules import Context
from incal.core.steps import VStatus
from incal.ir.build import add, mul
from incal.ir.nodes import (
    And,
    Claim,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Interval,
    Meta,
    Neg,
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

X = Sym("x")
Y = Sym("y")
SX = sympy.Symbol("x", real=True)
PI = sympy.pi


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str = "asymptotes") -> Definition:
    problem = route(parse_latex(source).expr, task)
    fn = problem.function
    assert fn is not None
    return Definition(fn.name, fn.variables, fn.body, fn.interval)


def _found(source: str, task: str = "asymptotes", *, oracle: bool = False) -> Any:
    """The solver without SymPy's checks (with the oracle's limits where
    ``oracle``)."""
    d = _definition(source, task)
    return SOLVERS[task](d, Context(variable=d.x), None, _compare, oracle)


def _sympy(e: Expr) -> sympy.Expr:
    return to_sympy(e).subs({sympy.Symbol("x"): SX})


def _interval_set(d: Definition) -> sympy.Set:
    """The interval the function is given on (ℝ without one)."""
    if d.interval is None:
        return sympy.S.Reals
    items = d.interval.items if isinstance(d.interval, And) else (d.interval,)
    out: sympy.Set = sympy.S.Reals
    for item in items:
        strict = type(item).__name__ == "Lt"
        gap = _sympy(item.lhs) - _sympy(item.rhs)  # type: ignore[attr-defined]
        out = out.intersect(sympy.solveset(gap < 0 if strict else gap <= 0, SX, sympy.S.Reals))
    return out


def _claims(answer: Expr) -> dict[str, list[Expr]]:
    items = answer.items if isinstance(answer, Tuple) else (answer,)
    out: dict[str, list[Expr]] = {}
    for c in items:
        assert isinstance(c, Claim)
        out[c.kind] = list(c.items)
    return out


def _rhs(items: list[Expr]) -> list[sympy.Expr]:
    out = []
    for item in items:
        assert isinstance(item, Eq)
        out.append(_sympy(item.rhs))
    return out


def _same(claimed: list[sympy.Expr], expected: list[sympy.Expr]) -> bool:
    if len(claimed) != len(expected):
        return False
    return all(any(sympy.simplify(c - e) == 0 for e in expected) for c in claimed)


# -- the SymPy reference ---------------------------------------------------------------
def _limit(f: sympy.Expr, end: sympy.Expr) -> sympy.Expr:
    return sympy.limit(f, SX, end)


def _finite(value: sympy.Expr) -> bool:
    """A finite limit: a real number (``AccumBounds(-1, 1)`` means there is
    no limit)."""
    return (
        not isinstance(value, sympy.AccumBounds) and bool(value.is_finite) and bool(value.is_real)
    )


class Reference:
    """The asymptotes of ``f`` by SymPy's limits."""

    def __init__(self, d: Definition, within: sympy.Set | None = None) -> None:
        self.f = to_sympy(d.body).subs({sympy.Symbol(d.x.name, real=True): SX})
        self.natural = continuous_domain(self.f, SX, sympy.S.Reals)
        self.domain = continuous_domain(self.f, SX, within or _interval_set(d))

    def vertical(self) -> list[sympy.Expr]:
        out = []
        for c in sorted(self.domain.boundary, key=float):
            if not c.is_finite or self.natural.contains(c) is sympy.true:
                continue
            sides = [
                direction
                for direction, near in (
                    ("-", c - sympy.Rational(1, 10**6)),
                    ("+", c + sympy.Rational(1, 10**6)),
                )
                if self.domain.contains(near) is sympy.true
            ]
            if any(sympy.limit(self.f, SX, c, d).is_infinite for d in sides):
                out.append(c)
        return out

    def _ends(self) -> list[sympy.Expr]:
        return [
            end
            for end, inside in ((sympy.oo, self.domain.sup), (-sympy.oo, self.domain.inf))
            if inside == end
        ]

    def horizontal(self) -> list[sympy.Expr]:
        out: list[sympy.Expr] = []
        for end in self._ends():
            value = _limit(self.f, end)
            if _finite(value) and not any(sympy.simplify(value - v) == 0 for v in out):
                out.append(value)
        return out

    def slant(self) -> list[sympy.Expr]:
        out: list[sympy.Expr] = []
        for end in self._ends():
            if not _limit(self.f, end).is_infinite:
                continue
            m = _limit(self.f / SX, end)
            if not _finite(m) or m == 0:
                continue
            b = _limit(self.f - m * SX, end)
            if _finite(b) and not any(sympy.simplify(m * SX + b - v) == 0 for v in out):
                out.append(m * SX + b)
        return out


CASES = [
    r"f(x)=\frac{1}{x-1}",
    r"f(x)=\frac{x+2}{x-1}",
    r"f(x)=\frac{x^2}{x^2-4}",
    r"f(x)=\frac{3x^2+1}{2x^2-x}",
    r"f(x)=\frac{x^2-1}{x-1}",
    r"f(x)=\frac{x^2+x-2}{x^2-1}",
    r"f(x)=\frac{x^3}{x^2-4}",
    r"f(x)=\frac{x^2+1}{x-1}",
    r"f(x)=\frac{x^2}{x+1}",
    r"f(x)=\frac{x^3+1}{x^2}",
    r"f(x)=\frac{2x^3-x}{x^2+1}",
    r"f(x)=\frac{x}{x^2-3x+2}",
    r"f(x)=\frac{1}{x^2}",
    r"f(x)=x+\frac{1}{x}",
    r"f(x)=x+2+\frac{1}{x}",
    r"f(x)=\ln x",
    r"f(x)=\ln(x^2-1)",
    r"f(x)=\frac{1}{\ln x}",
    r"f(x)=x\ln x",
    r"f(x)=\frac{\ln x}{x}",
    r"f(x)=x-\ln x",
    r"f(x)=e^x",
    r"f(x)=xe^{-x}",
    r"f(x)=e^{-x^2}",
    r"f(x)=e^{1/x}",
    r"f(x)=xe^{1/x}",
    r"f(x)=\frac{e^x}{x}",
    r"f(x)=\frac{1}{e^x-1}",
    r"f(x)=\frac{2^x}{2^x+1}",
    r"f(x)=\arctan x",
    r"f(x)=x\arctan x",
    r"f(x)=\frac{x}{\sqrt{x^2+1}}",
    r"f(x)=\frac{x}{\sqrt{x^2-4}}",
    r"f(x)=\sqrt{x^2+4x}",
    r"f(x)=\sqrt{x^2-1}",
    r"f(x)=\frac{1}{\sqrt{x}}",
    r"f(x)=\frac{\sqrt{x}}{x-1}",
    r"f(x)=\frac{|x|}{x}",
    r"f(x)=\frac{\sin x}{x}",
    r"f(x)=2x+\frac{\sin x}{x}",
    r"f(x)=x\sin x",
    r"f(x)=\sin x",
    r"f(x)=x^2",
    r"f(x)=\frac{1}{x},\ 0<x<1",
    r"f(x)=\frac{1}{x},\ -2\le x\le 2",
    r"g(t)=\frac{1}{t-2}",
]


@pytest.mark.parametrize("source", CASES)
def test_the_asymptotes_are_sympys(source: str) -> None:
    doc = solve(source, "asymptotes")
    assert doc["status"] in ("full_steps", "partial_steps"), doc.get("error_key")
    assert doc["verification"]["status"] in ("passed", "numeric")
    claims = _claims(_found(source, oracle=True).answer)
    d = _definition(source)
    ref = Reference(d)
    sub = {sympy.Symbol(d.x.name, real=True): SX}
    vertical = [c.subs(sub) for c in _rhs(claims["vertical_asymptotes"])]
    assert _same(vertical, ref.vertical()), (vertical, ref.vertical())
    assert _same(_rhs(claims["horizontal_asymptotes"]), ref.horizontal())
    slant = [s.subs(sub) for s in _rhs(claims["slant_asymptotes"])]
    assert _same(slant, ref.slant()), (slant, ref.slant())


@pytest.mark.parametrize("source", [c for c in CASES if c != r"f(x)=x\arctan x"])
def test_the_steps_need_no_oracle_where_the_limits_have_steps(source: str) -> None:
    assert _found(source).status == "full_steps"


# -- periodic functions: a family of vertical asymptotes -------------------------------------
PERIODIC = [
    r"f(x)=\tan x",
    r"f(x)=\sec x",
    r"f(x)=\cot x",
    r"f(x)=\frac{1}{\sin x}",
    r"f(x)=\tan 2x",
    r"f(x)=\frac{1}{\sin x\cos x}",
    r"f(x)=\frac{1}{1+\sin x}",
]


def _members(family: sympy.Expr, lo: sympy.Expr, hi: sympy.Expr) -> list[sympy.Expr]:
    k = [s for s in family.free_symbols if s.name == "k"]
    assert len(k) == 1
    out = []
    for j in range(-12, 13):
        v = sympy.nsimplify(family.subs(k[0], j))
        if bool(lo <= v) and bool(v <= hi):
            out.append(v)
    return out


@pytest.mark.parametrize("source", PERIODIC)
def test_a_periodic_function_has_a_family_of_asymptotes(source: str) -> None:
    doc = solve(source, "asymptotes")
    assert doc["status"] in ("full_steps", "partial_steps"), doc.get("error_key")
    d = _definition(source)
    claims = _claims(_found(source, oracle=True).answer)
    assert claims["horizontal_asymptotes"] == [] and claims["slant_asymptotes"] == []
    lo, hi = -2 * PI, 2 * PI
    claimed: list[sympy.Expr] = []
    for family in _rhs(claims["vertical_asymptotes"]):
        claimed.extend(_members(family, lo, hi))
    expected = Reference(d, sympy.Interval(lo, hi)).vertical()
    assert _same(claimed, expected), (claimed, expected)


def test_a_periodic_function_on_an_interval() -> None:
    source = r"f(x)=\tan x,\ 0\le x\le\pi"
    doc = solve(source, "asymptotes")
    assert doc["status"] == "full_steps"
    d = _definition(source)
    claims = _claims(_found(source).answer)
    assert _same(_rhs(claims["vertical_asymptotes"]), Reference(d).vertical())
    assert claims["horizontal_asymptotes"] == [] and claims["slant_asymptotes"] == []


def test_an_asymptote_family_that_does_not_repeat_is_refused() -> None:
    doc = solve(r"f(x)=\tan x+x", "asymptotes")
    assert doc["status"] == "unsolved" and doc["error_key"] == "asymptotes-periodic"


# -- the steps --------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"f(x)=\frac{x^2+1}{x-1}",
        r"f(x)=\frac{x}{\sqrt{x^2-4}}",
        r"f(x)=\sec x",
        r"f(x)=x-\ln x",
        r"f(x)=\frac{x^2-1}{x-1}",
        r"f(x)=x\sin x",
        r"f(x)=\frac{1}{x},\ -2\le x\le 2",
    ],
)
def test_every_step_is_verified(source: str) -> None:
    doc = solve(source, "asymptotes")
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
    doc = solve(r"f(x)=\frac{x^2+1}{x-1}", "asymptotes")
    assert [s["rule_id"] for s in doc["steps"]] == [
        "fn.domain-of",
        "fn.vertical-candidates",
        "fn.limit",
        "fn.limit",
        "fn.vertical-asymptotes",
        "fn.limit",
        "fn.limit",
        "fn.horizontal-asymptotes",
        "fn.limit",
        "fn.limit",
        "fn.limit",
        "fn.limit",
        "fn.slant-asymptotes",
    ]
    keys = [s["explanation_key"] for s in doc["steps"]]
    assert keys[2:4] == ["fn-limit-left", "fn-limit-right"]
    assert keys[8:10] == ["fn-slant-slope", "fn-slant-intercept"]


def test_a_hole_is_not_an_asymptote() -> None:
    doc = solve(r"f(x)=\frac{x^2-1}{x-1}", "asymptotes")
    keys = [s["explanation_key"] for s in doc["steps"]]
    assert "fn-vertical-asymptotes-holes-only" in keys


def test_the_line_term_cancels_before_the_intercept() -> None:
    doc = solve(r"f(x)=x-\ln x", "asymptotes")
    intercepts = [s for s in doc["steps"] if s["explanation_key"] == "fn-slant-intercept"]
    assert intercepts and intercepts[0]["children"][0]["rule_id"] == "fn.slant-cancel"


def test_a_periodic_function_uses_its_period() -> None:
    doc = solve(r"f(x)=\sec x", "asymptotes")
    ids = [s["rule_id"] for s in doc["steps"]]
    assert "fn.periodic-shift" in ids and "fn.periodic-no-limit" in ids


def test_a_limit_without_steps_is_a_gap() -> None:
    """``\\lim_{x\\to\\infty}(x\\arctan x - \\frac{\\pi}{2}x)`` has no steps yet:
    the answer stands, with a gap step."""
    doc = solve(r"f(x)=x\arctan x", "asymptotes")
    assert doc["status"] == "partial_steps"


def test_solutions_are_deterministic() -> None:
    for source in (r"f(x)=\frac{x^2+1}{x-1}", r"f(x)=\tan x"):
        assert solve(source, "asymptotes") == solve(source, "asymptotes")


# -- wrong claims ------------------------------------------------------------------------------
def _facts(d: Definition) -> Any:
    """The verified domain, the fact the claims rest on."""
    from incal.pipeline_analysis import _domain_fact  # noqa: PLC0415 - the fact the steps found

    facts: dict[Expr, Any] = {}
    _domain_fact(d, Context(variable=d.x), None, _compare, steps=[], facts=facts)
    return facts


def _parts(vertical: list[Expr], horizontal: list[Expr], slant: list[Expr]) -> Tuple:
    return Tuple(
        (
            Claim("vertical_asymptotes", tuple(Eq(X, v) for v in vertical)),
            Claim("horizontal_asymptotes", tuple(Eq(Y, v) for v in horizontal)),
            Claim("slant_asymptotes", tuple(Eq(Y, v) for v in slant)),
        ),
        Meta(hints=("parts",)),
    )


ONE = Int(1)
K = Sym("k", Domain.INTEGER)
PI_IR = Const(ConstKind.PI)
INF = Const(ConstKind.INF)
HALF_PI = Frac(PI_IR, Int(2))


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        # (x^2 + 1)/(x - 1): x = 1; none; y = x + 1
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([Int(2)], [], [add(X, ONE)])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([], [], [add(X, ONE)])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([ONE, Neg(ONE)], [], [add(X, ONE)])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([ONE], [ONE], [add(X, ONE)])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([ONE], [], [X])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([ONE], [], [])),
        (r"f(x)=\frac{x^2+1}{x-1}", _parts([ONE], [], [add(X, ONE), Neg(add(X, ONE))])),
        # x/sqrt(x^2 + 1): none; y = 1, y = -1; none
        (r"f(x)=\frac{x}{\sqrt{x^2+1}}", _parts([], [ONE], [])),
        (r"f(x)=\frac{x}{\sqrt{x^2+1}}", _parts([Int(0)], [ONE, Neg(ONE)], [])),
        # (x^2 - 1)/(x - 1): a hole at 1, not an asymptote
        (r"f(x)=\frac{x^2-1}{x-1}", _parts([ONE], [], [add(X, ONE)])),
        # tan x: x = pi/2 + pi k; none; none
        (r"f(x)=\tan x", _parts([mul(PI_IR, K)], [], [])),
        (r"f(x)=\tan x", _parts([HALF_PI], [], [])),
        (r"f(x)=\tan x", _parts([add(HALF_PI, mul(Int(2), mul(PI_IR, K)))], [], [])),
        (r"f(x)=\tan x", _parts([add(HALF_PI, mul(PI_IR, K))], [Int(0)], [])),
    ],
)
def test_a_wrong_claim_fails(source: str, answer: Expr) -> None:
    d = _definition(source)
    assert answer_check(answer, d, _compare, _facts(d)).status is VStatus.FAILED


@pytest.mark.parametrize(
    "source", [r"f(x)=\frac{x^2+1}{x-1}", r"f(x)=\frac{x}{\sqrt{x^2+1}}", r"f(x)=\tan x"]
)
def test_the_right_claims_pass(source: str) -> None:
    d = _definition(source)
    assert answer_check(_found(source).answer, d, _compare, _facts(d)).status in (
        VStatus.PASSED,
        VStatus.NUMERIC,
    )


# -- the domain: every part real (the verifier's _value) ---------------------------------------
def _ir_set(e: Expr) -> sympy.Set:
    if isinstance(e, Union):
        return sympy.Union(*(_ir_set(i) for i in e.items))
    assert isinstance(e, Interval)
    lo = -sympy.oo if e.lo in (Neg(INF), Const(ConstKind.NEG_INF)) else _sympy(e.lo)
    hi = sympy.oo if e.hi == INF else _sympy(e.hi)
    return sympy.Interval(lo, hi, e.left_open, e.right_open)


@pytest.mark.parametrize(
    "source",
    [r"f(x)=\frac{x}{\sqrt{x^2-4}}", r"f(x)=\frac{x}{\sqrt{x-4}}", r"f(x)=\frac{1}{\sqrt{4-x^2}}"],
)
def test_a_root_of_a_negative_number_is_not_defined(source: str) -> None:
    """``\\frac{0}{\\sqrt{-4}}`` is not ``0``: the domain is SymPy's."""
    d = _definition(source, "domain")
    found = _found(source, "domain")
    assert found.status == "full_steps"
    assert isinstance(found.answer, In)
    assert _ir_set(found.answer.set) == continuous_domain(_sympy(d.body), SX, sympy.S.Reals)
