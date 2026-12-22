r"""P4.9d-3: maxima and minima under equality constraints, by Lagrange
multipliers (ADR-0018 §4 and §5).

The expected answers come from SymPy, never from the engine:

* the candidates are SymPy's real solutions of the Lagrange system
  ``∇f = λ_1 ∇g_1 + … + λ_m ∇g_m``, ``g_j = c_j`` (``solve``), with, for one
  constraint, its real solutions of ``∇g = 0``, ``g = c``;
* a maximum (minimum) is SymPy's largest (smallest) value at its
  candidates, which a seeded scan of points of the constraint set (the
  last variables found by SymPy from random values of the others) does
  not exceed (fall below);
* ``no maximum`` (``no minimum``) means SymPy finds a real branch of the
  constraints, solved for some of the variables, along which its limit of
  ``f`` is ``∞`` (``-∞``) as ``t → ∞`` for a small integer direction of
  the others;
* a local claim is the bordered Hessian test on SymPy's matrix
  ``\begin{pmatrix} 0 & g_x & g_y \\ g_x & L_{xx} & L_{xy} \\ g_y & L_{xy} &
  L_{yy} \end{pmatrix}`` at SymPy's solutions, ``L = f - λ g``.
"""

from __future__ import annotations

import itertools
import random
from dataclasses import replace
from fractions import Fraction
from typing import Any

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import num
from incal.ir.nodes import Apply, Claim, Eq, Expr, FiniteSet, Frac, Int, Tuple
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.pipeline_analysis import SOLVERS
from incal.pipeline_lagrange import constraints_of
from incal.present.latex import to_latex
from incal.router import route
from incal.verify import equivalent
from incal.verify.analysis import Definition, claim_check
from incal.verify.lagrange import (
    LAGRANGE_FACTS,
    bordered,
    graph_restrictions,
    linear_restriction,
    rank,
)

OK = (VStatus.PASSED, VStatus.NUMERIC)
T = sympy.Symbol("t", positive=True)


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)


def _definition(source: str, task: str) -> Definition:
    fn = route(parse_latex(source).expr, task).function
    assert fn is not None
    constraints = constraints_of(fn.name, fn.variables, fn.constraints)
    return Definition(fn.name, fn.variables, fn.body, fn.interval, constraints)


def _found(source: str, task: str) -> Any:
    """The solver, its steps verified without SymPy."""
    d = _definition(source, task)
    return SOLVERS[task](d, Context(variable=d.x), None, _compare, True)


def _symbols(d: Definition) -> list[sympy.Symbol]:
    return [to_sympy(v) for v in d.variables]


def _f(d: Definition) -> sympy.Expr:
    return to_sympy(d.body)


def _gs(d: Definition) -> list[sympy.Expr]:
    """Each constraint as ``g - c``."""
    return [to_sympy(c.function.body) - to_sympy(c.value) for c in d.constraints]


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


def _real(p: tuple[sympy.Expr, ...]) -> bool:
    return all(c.is_real for c in p)


# -- references ------------------------------------------------------------------------
def _ref_solutions(d: Definition) -> list[tuple[sympy.Expr, ...]]:
    """SymPy's real solutions ``(x, y, …, λ, …)`` of the Lagrange system."""
    v, f, gs = _symbols(d), _f(d), _gs(d)
    lams = list(sympy.symbols(f"l0:{len(gs)}"))
    eqs = [
        sympy.diff(f, s) - sum(lam * sympy.diff(g, s) for lam, g in zip(lams, gs, strict=True))
        for s in v
    ]
    out: list[tuple[sympy.Expr, ...]] = []
    for s in sympy.solve([*eqs, *gs], [*v, *lams], dict=True):
        assert all(w in s for w in [*v, *lams]), "SymPy left an unknown free"
        p = tuple(s[w] for w in [*v, *lams])
        if _real(p):
            out.append(p)
    return out


def _ref_candidates(d: Definition) -> list[tuple[sympy.Expr, ...]]:
    """The points of SymPy's Lagrange solutions and, for one constraint,
    its real points where ``∇g = 0`` on the constraint, each once."""
    v, gs = _symbols(d), _gs(d)
    points = [p[: len(v)] for p in _ref_solutions(d)]
    if len(gs) == 1:
        (g,) = gs
        for s in sympy.solve([*(sympy.diff(g, w) for w in v), g], v, dict=True):
            p = tuple(s.get(w, w) for w in v)
            if _real(p):
                points.append(p)
    out: list[tuple[sympy.Expr, ...]] = []
    for p in points:
        if not any(all(_same(a, b) for a, b in zip(p, q, strict=True)) for q in out):
            out.append(p)
    return out


def _ref_unbounded(d: Definition, sign: int) -> bool:
    """A real branch of the constraints solved for the last variables, and a
    small integer direction of the others, along which SymPy's limit of
    ``f`` is ``sign · ∞``."""
    v, f, gs = _symbols(d), _f(d), _gs(d)
    m = len(gs)
    for solved in itertools.combinations(v, m):
        free = [w for w in v if w not in solved]
        try:
            branches = sympy.solve(gs, list(solved), dict=True)
        except NotImplementedError:
            continue
        for branch in branches:
            if not all(w in branch for w in solved):
                continue
            for u in itertools.product(range(-1, 2), repeat=len(free)):
                if not any(u):
                    continue
                line = {w: k * T for w, k in zip(free, u, strict=True)}
                values = [branch[w].subs(line) for w in solved]
                if not all(val.subs(T, 10).is_real for val in values):
                    continue
                along = f.subs({**dict(zip(solved, values, strict=True)), **line})
                if sympy.limit(along, T, sympy.oo) == sign * sympy.oo:
                    return True
    return False


def _ref_scan(d: Definition, value: sympy.Expr, sign: int) -> int:
    """No point of a seeded scan of the constraint set has ``f`` beyond
    ``value``: random rational values of the first variables, the last
    ones SymPy's real solutions of the constraints. The number of points."""
    v, f, gs = _symbols(d), _f(d), _gs(d)
    m = len(gs)
    free, solved = v[: len(v) - m], v[len(v) - m :]
    bound = float(value)
    rng = random.Random(len(v) * 7919 + len(str(d.body)))
    seen = 0
    for _ in range(60):
        at = {w: sympy.Rational(rng.randint(-400, 400), 100) for w in free}
        for s in sympy.solve([g.subs(at) for g in gs], solved, dict=True):
            p = {**at, **s}
            if not all(w in p for w in v) or not all(complex(p[w]).imag == 0 for w in v):
                continue
            got = float(f.subs(p))
            assert sign * (got - bound) <= 1e-9, (p, got, bound)
            seen += 1
    return seen


def _ref_bordered(d: Definition, p: tuple[sympy.Expr, ...]) -> str | None:
    """The bordered Hessian test at a solution ``(x, y, λ)``."""
    (x, y), f, (g,) = _symbols(d), _f(d), _gs(d)
    lam = sympy.Symbol("lam")
    lagrangian = f - lam * g
    h = sympy.Matrix(
        [
            [0, sympy.diff(g, x), sympy.diff(g, y)],
            [sympy.diff(g, x), sympy.diff(lagrangian, x, x), sympy.diff(lagrangian, x, y)],
            [sympy.diff(g, y), sympy.diff(lagrangian, x, y), sympy.diff(lagrangian, y, y)],
        ]
    )
    det = sympy.simplify(h.det().subs({x: p[0], y: p[1], lam: p[2]}))
    return "max" if det > 0 else "min" if det < 0 else None


def _claimed(c: Claim) -> list[tuple[tuple[sympy.Expr, ...], sympy.Expr]]:
    out: list[tuple[tuple[sympy.Expr, ...], sympy.Expr]] = []
    for item in c.items:
        assert isinstance(item, Eq) and isinstance(item.lhs, Apply)
        out.append((tuple(to_sympy(a) for a in item.lhs.args), to_sympy(item.rhs)))
    return out


def _all_verified(steps: tuple[Step, ...]) -> None:
    for s in steps:
        assert s.verification is not None and s.verification.status in OK, (
            s.rule_id,
            s.verification,
        )
        _all_verified(s.children)


# -- the answers -----------------------------------------------------------------------
GLOBAL = [
    (r"f(x,y)=xy,\ x+y=10", "maximize"),  # Stewart §14.8
    (r"f(x,y)=x^2-y^2,\ x^2+y^2=1", "maximize"),
    (r"f(x,y)=x^2-y^2,\ x^2+y^2=1", "minimize"),
    (r"f(x,y)=3x+y,\ x^2+y^2=10", "maximize"),
    (r"f(x,y)=3x+y,\ x^2+y^2=10", "minimize"),
    (r"f(x,y)=xy,\ 4x^2+y^2=8", "maximize"),
    (r"f(x,y)=xy,\ 4x^2+y^2=8", "minimize"),
    (r"f(x,y)=x^2y,\ x^2+y^2=3", "maximize"),
    (r"f(x,y)=x^2+y^2,\ xy=1", "minimize"),
    (r"f(x,y)=x+y,\ y=x^2", "minimize"),
    (r"f(x,y)=x^3+y^3,\ x+y=2", "minimize"),
    (r"f(x,y)=x^4+y^4,\ x+y=2", "minimize"),
    (r"f(x,y,z)=x^2+y^2+z^2,\ x+y+z=12", "minimize"),
    (r"f(x,y,z)=2x+2y+z,\ x^2+y^2+z^2=9", "maximize"),
    (r"f(x,y,z)=2x+2y+z,\ x^2+y^2+z^2=9", "minimize"),
    (r"f(x,y,z)=x^2+y^2+z^2,\ x+y+z=1,\ x-y=0", "minimize"),
]
NONE = [
    (r"f(x,y)=xy,\ x+y=10", "minimize"),
    (r"f(x,y)=x+y,\ xy=1", "maximize"),
    (r"f(x,y)=x+y,\ xy=1", "minimize"),
    (r"f(x,y)=x+y,\ y=x^2", "maximize"),
    (r"f(x,y)=x^2+y^2,\ xy=1", "maximize"),
    (r"f(x,y)=x,\ x^2y=1", "maximize"),
    (r"f(x,y)=y,\ x^2-y^2=1", "maximize"),
    (r"f(x,y,z)=x^2+y^2+z^2,\ x+y+z=12", "maximize"),
    (r"f(x,y,z)=xyz,\ x+y+z=3,\ x-y=0", "maximize"),
]


@pytest.mark.parametrize(("source", "task"), GLOBAL + NONE)
def test_optimize_matches_sympy(source: str, task: str) -> None:
    found = _found(source, task)
    assert found.status == "full_steps", found.verification
    assert found.notes == ()
    d = _definition(source, task)
    sign = 1 if task == "maximize" else -1
    c = found.answer
    assert isinstance(c, Claim) and c.kind == ("maximum" if sign > 0 else "minimum")
    if not c.items:
        assert (source, task) in NONE
        assert _ref_unbounded(d, sign) or not _ref_candidates(d)
    else:
        assert (source, task) in GLOBAL
        f, v = _f(d), _symbols(d)
        candidates = _ref_candidates(d)
        values = [f.subs(dict(zip(v, p, strict=True))) for p in candidates]
        best = max(values, key=float) if sign > 0 else min(values, key=float)
        where = [p for p, w in zip(candidates, values, strict=True) if _same(w, best)]
        claimed = _claimed(c)
        assert _same_points([p for p, _ in claimed], where)
        assert all(_same(value, best) for _, value in claimed)
        assert _ref_scan(d, best, sign) > 20
        assert not _ref_unbounded(d, sign)
    _all_verified(found.steps)


@pytest.mark.parametrize("task", ["maximize", "minimize"])
def test_local_claims_by_the_bordered_hessian(task: str) -> None:
    source = r"f(x,y)=x,\ x^2-y^2=1"
    found = _found(source, task)
    assert found.status == "full_steps"
    assert found.notes == ("optimize-local-only-constraint",)
    d = _definition(source, task)
    wanted = "max" if task == "maximize" else "min"
    assert found.answer.kind == f"local_{wanted}"
    expected = [p[:2] for p in _ref_solutions(d) if _ref_bordered(d, p) == wanted]
    claimed = _claimed(found.answer)
    assert _same_points([p for p, _ in claimed], expected)
    f, v = _f(d), _symbols(d)
    assert all(_same(value, f.subs(dict(zip(v, p, strict=True)))) for p, value in claimed)
    assert [s.rule_id for s in found.steps].count("opt.bordered") == 2
    _all_verified(found.steps)
    doc = solve(source, task)
    assert "optimize-local-only-constraint" in [a["id"] for a in doc["assumptions"]]


# -- the steps of each method -------------------------------------------------------------
def _top(found: Any) -> list[tuple[str, str]]:
    return [(s.rule_id, s.explanation.key) for s in found.steps if s.rule_id != "fn.partial"]


def test_a_closed_and_bounded_constraint() -> None:
    found = _found(r"f(x,y)=x^2-y^2,\ x^2+y^2=1", "maximize")
    assert _top(found) == [
        ("opt.constraint", "opt-constraint"),
        ("fn.domain-everywhere", "opt-domain-everywhere-one"),
        ("opt.regular", "opt-regular"),
        ("opt.lagrange", "opt-lagrange"),
        ("opt.lagrange-candidates", "opt-lagrange-candidates"),
        ("opt.values", "opt-candidate-values"),
        ("opt.maximum", "opt-maximum-bounded"),
    ]
    assert to_latex(found.answer) == r"\text{maximum: } f(-1, 0) = 1,\ f(1, 0) = 1"


def test_linear_constraints_restricted() -> None:
    found = _found(r"f(x,y)=xy,\ x+y=10", "maximize")
    keys = _top(found)
    assert keys[2] == ("opt.regular-constant", "opt-regular-constant")
    assert keys[-2:] == [
        ("opt.restrict", "opt-restrict"),
        ("opt.maximum", "opt-maximum-restricted"),
    ]
    restrict = found.steps[-2]
    assert to_latex(restrict.before) == "f(x, 10 - x)"
    assert to_latex(restrict.after) == "10x - x^{2}"
    assert to_latex(found.answer) == r"\text{maximum: } f(5, 5) = 25"


def test_no_minimum_along_a_line_of_the_constraint() -> None:
    found = _found(r"f(x,y)=xy,\ x+y=10", "minimize")
    assert [r for r, _ in _top(found)][2:] == ["opt.line", "fn.limit", "opt.minimum"]
    assert found.steps[-1].explanation.key == "opt-minimum-line"


def test_no_maximum_along_a_curve_of_the_constraint() -> None:
    found = _found(r"f(x,y)=x+y,\ xy=1", "maximize")
    assert _top(found)[2:] == [
        ("opt.curve", "opt-curve"),
        ("fn.limit", "opt-line-limit"),
        ("opt.maximum", "opt-maximum-curve"),
    ]
    curve = found.steps[2]
    assert to_latex(curve.before) == r"f\left(t, \frac{1}{t}\right)"
    assert to_latex(dict(curve.explanation.params)["nonzero"]) == r"x \neq 0"
    found = _found(r"f(x,y)=x+y,\ y=x^2", "maximize")
    assert found.steps[2].explanation.key == "opt-curve-everywhere"


def test_a_function_that_grows_on_the_constraint() -> None:
    found = _found(r"f(x,y)=x^2+y^2,\ xy=1", "minimize")
    assert found.steps[-1].explanation.key == "opt-minimum-constraint-quadratic"
    found = _found(r"f(x,y)=x^4+y^4,\ x+y=2", "minimize")
    assert found.steps[-1].explanation.key == "opt-minimum-constraint-growth"


def test_no_candidate_no_maximum() -> None:
    found = _found(r"f(x,y)=y,\ x^2-y^2=1", "maximize")
    assert _top(found)[-2:] == [
        ("opt.lagrange-candidates", "opt-lagrange-candidates-none"),
        ("opt.maximum", "opt-maximum-no-candidates"),
    ]


def test_the_document() -> None:
    doc = solve(r"f(x,y)=xy,\ x+y=10", "maximize")
    assert doc["status"] == "full_steps"
    assert doc["verification"]["status"] == "passed"
    assert doc["answer"]["latex"] == r"\text{maximum: } f(5, 5) = 25"


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"f(x)=x,\ x=1", "maximize", "optimize-constraints-count"),
        (r"x+y+z,\ x^2+y^2=1,\ x+z=1", "maximize", "optimize-constraints-form"),
        (r"x+y+z,\ x+y=1,\ 2x+2y=3", "maximize", "optimize-constraints-dependent"),
        (r"\ln(x)+y,\ x+y=2", "maximize", "analysis-domain-several"),
        (r"xy,\ x+y=10", "critical_points", "route-analysis-extra"),
        # local minima only (the bordered Hessian is negative at both): no
        # maximum is proven, and none is claimed
        (r"f(x,y)=x^2+y^2,\ x^2-y^2=1", "maximize", "optimize-unclassified"),
    ],
)
def test_refused(source: str, task: str, key: str) -> None:
    doc = solve(source, task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key


def test_deterministic() -> None:
    for source, task in (GLOBAL[0], NONE[1], (r"f(x,y)=x,\ x^2-y^2=1", "maximize")):
        assert solve(source, task) == solve(source, task)


# -- the certificates -------------------------------------------------------------------
def _facts(source: str, task: str) -> tuple[Definition, Any]:
    found = _found(source, task)
    return _definition(source, task), found


def _value(name: str, point: tuple[int, ...], v: int) -> Eq:
    return Eq(Apply(name, tuple(num(c) for c in point)), num(v))


def test_wrong_global_claims_fail() -> None:
    d, found = _facts(r"f(x,y)=x^2-y^2,\ x^2+y^2=1", "maximize")
    facts = found.facts
    assert claim_check(found.answer, d, _compare, facts).status in OK
    for c in (
        Claim("maximum", ()),  # it has one: the constraint set is bounded
        Claim("maximum", (_value("f", (1, 0), 1),)),  # (-1, 0) is left out
        Claim("maximum", (_value("f", (0, 1), -1), _value("f", (0, -1), -1))),
        Claim("maximum", (_value("f", (1, 0), 2), _value("f", (-1, 0), 2))),
    ):
        assert claim_check(c, d, _compare, facts).status is VStatus.FAILED, to_latex(c)


def test_a_maximum_needs_a_proof() -> None:
    # (-1, 0) is a local maximum on x^2 - y^2 = 1, but no proof shows a
    # largest value of all, so the claim is not certified (the answer says local)
    d, found = _facts(r"f(x,y)=x,\ x^2-y^2=1", "maximize")
    claim = Claim("maximum", (_value("f", (-1, 0), -1),))
    assert claim_check(claim, d, _compare, found.facts).status is VStatus.UNKNOWN
    # f(-1, -1) = -2 on xy = 1: f grows without bound along (t, 1/t)
    d, found = _facts(r"f(x,y)=x+y,\ xy=1", "maximize")
    claim = Claim("maximum", (_value("f", (-1, -1), -2),))
    assert claim_check(claim, d, _compare, found.facts).status is VStatus.UNKNOWN


def test_wrong_local_claims_fail() -> None:
    d = _definition(r"f(x,y)=x,\ x^2-y^2=1", "maximize")
    facts = _found(r"f(x,y)=x,\ x^2-y^2=1", "maximize").facts
    right = Claim("local_max", (_value("f", (-1, 0), -1),))
    assert claim_check(right, d, _compare, facts).status in OK
    for c in (
        Claim("local_max", (_value("f", (1, 0), 1),)),  # a local minimum
        Claim("local_min", (_value("f", (-1, 0), -1),)),
        Claim("local_max", ()),
    ):
        assert claim_check(c, d, _compare, facts).status is VStatus.FAILED, to_latex(c)


def _step(found: Any, rule: str) -> Step:
    return next(s for s in found.steps if s.rule_id == rule)


def test_the_fact_certificates_reject_wrong_steps() -> None:
    source = r"f(x,y)=x+y,\ xy=1"
    d, found = _facts(source, "maximize")
    facts = found.facts
    constraint = _step(found, "opt.constraint")
    check = LAGRANGE_FACTS["opt.constraint"]
    assert check(constraint, d, _compare, facts).status in OK
    x, y = d.variables
    wrong = replace(constraint, before=Eq(Apply("g", (x, y)), Int(2)))
    assert check(wrong, d, _compare, facts).status is VStatus.FAILED
    curve = _step(found, "opt.curve")
    check = LAGRANGE_FACTS["opt.curve"]
    assert check(curve, d, _compare, facts).status in OK
    t = curve.before.args[0]
    off = replace(curve, before=Apply("f", (t, Frac(Int(2), t))))
    assert check(off, d, _compare, facts).status is VStatus.FAILED
    d, found = _facts(r"f(x,y)=x^2-y^2,\ x^2+y^2=1", "maximize")
    listed = _step(found, "opt.lagrange-candidates")
    check = LAGRANGE_FACTS["opt.lagrange-candidates"]
    assert check(listed, d, _compare, found.facts).status in OK
    assert isinstance(listed.after, FiniteSet)
    fewer = replace(listed, after=FiniteSet(listed.after.items[1:]))
    assert check(fewer, d, _compare, found.facts).status is VStatus.FAILED
    d, found = _facts(r"f(x,y)=xy,\ x+y=10", "maximize")
    gradient = _step(found, "opt.regular-constant")
    check = LAGRANGE_FACTS["opt.regular-constant"]
    assert check(gradient, d, _compare, found.facts).status in OK
    bad = replace(gradient, after=Tuple((Int(1), Int(2))))
    assert check(bad, d, _compare, found.facts).status is VStatus.FAILED


# -- the pieces --------------------------------------------------------------------------
def test_rank_is_exact() -> None:
    one, two = Fraction(1), Fraction(2)
    assert rank([[one, one], [two, two]]) == 1
    assert rank([[one, one, one], [one, -one, Fraction(0)]]) == 2
    assert rank([[Fraction(0), Fraction(0)]]) == 0


def test_the_restrictions() -> None:
    d = _definition(r"f(x,y,z)=x^2+y^2+z^2,\ x+y+z=1,\ x-y=0", "minimize")
    r = linear_restriction(d)
    assert r is not None and len(r.free) == 1
    # the verifier's own solution is on both constraints
    f, gs, v = _f(d), _gs(d), _symbols(d)
    point = [to_sympy(e) for e in r.point(d)]
    assert all(_same(g.subs(dict(zip(v, point, strict=True))), 0) for g in gs)
    assert _same(to_sympy(r.function.body), f.subs(dict(zip(v, point, strict=True))))
    d = _definition(r"f(x,y)=x+y,\ xy=1", "maximize")
    assert linear_restriction(d) is None
    graphs = graph_restrictions(d)
    assert [to_latex(g.equations[0]) for g in graphs] == [r"y = \frac{1}{x}", r"x = \frac{1}{y}"]
    assert not any(g.everywhere for g in graphs)
    for g in graphs:
        (solved,) = g.equations
        e = _gs(d)[0].subs({to_sympy(solved.lhs): to_sympy(solved.rhs)})
        assert _same(e, 0)
    d = _definition(r"f(x,y)=x+y,\ x+y^2=1", "maximize")
    (graph,) = graph_restrictions(d)
    assert graph.everywhere and to_latex(graph.equations[0]) == "x = 1 - y^{2}"
    d = _definition(r"f(x,y)=x,\ x^2-y^2=1", "maximize")
    assert graph_restrictions(d) == []


def _fraction(e: sympy.Expr) -> Fraction:
    r = sympy.Rational(e)
    return Fraction(int(r.p), int(r.q))


def test_bordered_numbers_are_sympys() -> None:
    d = _definition(r"f(x,y)=x,\ x^2-y^2=1", "maximize")
    solutions = _ref_solutions(d)
    assert len(solutions) == 2
    for p in solutions:
        value = bordered(d, tuple(num(_fraction(c)) for c in p))
        assert value is not None
        sign = sympy.sign(to_sympy(value))
        assert ("max" if sign > 0 else "min" if sign < 0 else None) == _ref_bordered(d, p)


def test_constraint_names_skip_the_letters_in_use() -> None:
    d = _definition(r"g(x,y)=x+y,\ xy=1", "maximize")
    assert [c.function.name for c in d.constraints] == ["h"]
