r"""Inequality methods with steps (P4.6c): linear inequalities and chains,
sign charts of polynomials and fractions, absolute values, roots, powers
and logarithms.

Each case is solved by :func:`incal.solvers.inequality.solve_inequality`;
every step must verify (``passed`` or ``numeric``, never ``unknown``),
and the answer must be the set SymPy finds (the oracle's
``solve_real``, which also leaves out where the inequality is undefined).
Nothing here is decided by hand: which pairs of statements are right is
asked of SymPy too.
"""

from __future__ import annotations

import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Step, StepKind, Verification, VStatus
from incal.ir.nodes import And, Expr, In, Interval, NamedSet, Or, Sym, Union
from incal.ir.nodes import FiniteSet as IRFiniteSet
from incal.oracle import solve_real, to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.router import route
from incal.solvers.inequality import is_set_answer, solve_inequality
from incal.verify import equivalent
from incal.verify.check import verify_derivation
from incal.verify.relations import same_solutions

X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def _walk(steps: tuple[Step, ...]) -> list[Step]:
    return [s for top in steps for s in top.walk()]


def _set(s: Expr, x: Sym) -> sympy.Set:
    """SymPy's set for an answer in interval notation."""
    assert isinstance(s, In) and s.element == x, s
    return _sympy_of(s.set)


def _sympy_of(s: Expr) -> sympy.Set:
    if isinstance(s, NamedSet):
        return sympy.S.Reals
    if isinstance(s, IRFiniteSet):
        return sympy.FiniteSet(*(to_sympy(v) for v in s.items))
    if isinstance(s, Union):
        return sympy.Union(*(_sympy_of(i) for i in s.items))
    assert isinstance(s, Interval)
    return sympy.Interval(to_sympy(s.lo), to_sympy(s.hi), s.left_open, s.right_open)


def _same_sets(a: sympy.Set, b: sympy.Set) -> bool:
    empty = sympy.SymmetricDifference(a, b).is_empty
    if empty is None:  # ends SymPy cannot order as written (log 1/5 against -log 5)
        empty = sympy.SymmetricDifference(_tidy(a), _tidy(b)).is_empty
    assert empty is not None, (a, b)
    return bool(empty)


def _tidy(s: sympy.Set) -> sympy.Set:
    if isinstance(s, sympy.Interval):
        ends = (sympy.simplify(s.start), sympy.simplify(s.end))
        return sympy.Interval(*ends, s.left_open, s.right_open)
    if isinstance(s, sympy.FiniteSet):
        return sympy.FiniteSet(*(sympy.simplify(v) for v in s.args))
    if isinstance(s, (sympy.Union, sympy.Complement, sympy.Intersection)):
        return type(s)(*(_tidy(a) for a in s.args))
    return s


def _oracle(s: Expr, x: Sym) -> sympy.Set:
    """The oracle's set for a statement (``and``/``or`` part by part)."""
    if isinstance(s, And):
        return sympy.Intersection(*(_oracle(i, x) for i in s.items))
    if isinstance(s, Or):
        return sympy.Union(*(_oracle(i, x) for i in s.items))
    return _set(solve_real(s, x), x)


def _solved(latex: str) -> tuple[Expr, Sym, Expr, list[Step]]:
    problem = route(p(latex), "solve")
    goal, x = problem.goal, problem.variable
    assert x is not None and problem.kind == "inequality"
    found = solve_inequality(goal, x, Context(variable=x))
    assert found is not None, latex
    d = verify_derivation(found, unknown=x)
    steps = _walk(d.steps)
    assert all(s.verification is not None and s.verification.status in OK for s in steps), [
        (s.rule_id, s.verification) for s in steps
    ]
    assert is_set_answer(d.result, x), to_latex(d.result)
    assert _same_sets(_set(d.result, x), _oracle(goal, x)), (latex, to_latex(d.result))
    return goal, x, d.result, steps


CASES = [
    # linear and chains
    (r"2x+3<7", ["ineq.divide"]),
    (r"-3x+1\ge 7", ["ineq.divide"]),
    (r"3<x", ["ineq.swap_sides"]),
    (r"5-2x>x+11", None),
    (r"x+1<x+3", None),
    (r"x+3<x+1", None),
    (r"-3<2x+1\le 7", None),
    (r"-4<1-x<2", None),
    (r"2x+1<\ln 5", None),
    (r"x\ne 3", None),
    (r"\frac{x}{2}-1\le\frac{x}{3}", None),
    # polynomials
    (r"x^2-5x+6<0", ["ineq.sign_chart"]),
    (r"x^2\ge 4", ["ineq.sign_chart"]),
    (r"4>x^2", None),
    (r"x^3-x>0", None),
    (r"x^2-2x-1>0", ["ineq.zeros"]),
    (r"2x^2+2x-1\le 0", None),
    (r"x^4-5x^2+4<0", None),
    (r"x^3-2x^2-x+2\ge 0", None),
    (r"x^2+x+1>0", None),
    (r"x^2+1<0", None),
    (r"x^2(x-1)\ge 0", None),
    (r"(x-1)(x+2)^2<0", None),
    (r"2x^2-3x-2\le 0", None),
    (r"x^2\ne 4", None),
    # fractions
    (r"\frac{x-1}{x+2}\ge 0", ["ineq.sign_chart"]),
    (r"\frac{1}{x}<2", ["ineq.common_denominator"]),
    (r"\frac{x^2-1}{x-3}\le 0", None),
    (r"\frac{x+1}{x-1}>2", None),
    (r"\frac{2}{x-1}\ge\frac{1}{x+1}", None),
    (r"\frac{(x-1)(x-2)}{x-2}\ge 0", None),
    (r"\frac{1}{x^2+1}>0", None),
    (r"\frac{x-3}{(x+1)^2}<0", None),
    (r"\frac{3}{x-2}\ne 0", None),
    (r"\frac{x}{x-1}\le\frac{1}{x}", None),
    (r"x+\frac{4}{x}\ge 4", None),
    # absolute values
    (r"|2x-1|<5", ["ineq.abs"]),
    (r"|x-3|\ge 2", ["ineq.abs", "ineq.unite"]),
    (r"|x-1|<|x+3|", ["ineq.abs"]),
    (r"|x|\le 0", None),
    (r"|x+1|>-2", None),
    (r"|x+1|<-2", None),
    (r"|x-2|\ne 3", ["ineq.intersect"]),
    (r"|x|<x+2", None),
    (r"|x|+3\ge 5", ["ineq.isolate"]),
    (r"-2|x-1|>-4", ["ineq.divide"]),
    (r"|x^2-4|<5", None),
    # roots
    (r"\sqrt{x-1}<3", ["ineq.root"]),
    (r"\sqrt{x+2}>x", ["ineq.root", "ineq.unite"]),
    (r"\sqrt[3]{x}<2", ["ineq.root"]),
    (r"\sqrt{x}\ge -1", None),
    (r"\sqrt{x}<-1", None),
    (r"\sqrt{2x+1}\le x-1", None),
    (r"\sqrt{x}+1>3", ["ineq.isolate"]),
    (r"2-\sqrt{x}\le 1", None),
    (r"3<\sqrt{x}", ["ineq.swap_sides"]),
    (r"\sqrt{x-4}>0", None),
    # powers and logarithms
    (r"2^x>8", ["ineq.exp"]),
    (r"\left(\frac{1}{2}\right)^x>8", ["ineq.exp"]),
    (r"e^x<5", ["ineq.exp"]),
    (r"3^{2x-1}\ge 3^{x+2}", ["ineq.exp"]),
    (r"2^x>-1", None),
    (r"2^x\le 0", None),
    (r"5\cdot 2^x<1", None),
    (r"\ln x<1", ["ineq.log"]),
    (r"\log_2(x-1)\le 3", ["ineq.log"]),
    (r"\ln(x+1)>\ln(2x-3)", ["ineq.log"]),
    (r"\log_{\frac{1}{3}}x>2", ["ineq.log"]),
    (r"\ln x\ge 0", None),
]


@pytest.mark.parametrize(("latex", "rules"), CASES, ids=[c[0] for c in CASES])
def test_each_method_end_to_end(latex: str, rules: list[str] | None) -> None:
    _, _, _, steps = _solved(latex)
    used = {s.rule_id for s in steps}
    for rule in rules or ():
        assert rule in used, (latex, sorted(used))


def test_a_negative_number_turns_the_inequality_around() -> None:
    _, _, _, steps = _solved(r"-3x+1\ge 7")
    divide = next(s for s in steps if s.rule_id == "ineq.divide")
    assert divide.explanation is not None
    assert divide.explanation.key == "ineq-divide-negative"


def test_an_irrational_zero_is_found_by_its_own_steps() -> None:
    _, _, _, steps = _solved(r"x^2-2x-1>0")
    zeros = next(s for s in steps if s.rule_id == "ineq.zeros")
    assert zeros.kind is StepKind.CHECK and zeros.children


def test_the_pipeline_shows_every_step() -> None:
    for latex in (r"|2x-1|<5", r"\sqrt{x+2}>x", r"\log_2(x-1)\le 3", r"\frac{1}{x}<2"):
        doc = solve(latex, "auto")
        assert doc["status"] == "full_steps", latex
        assert doc["verification"]["status"] in ("passed", "numeric")

        def statuses(steps: list[dict[str, object]]) -> list[object]:
            found: list[object] = []
            for s in steps:
                verification = s["verification"]
                assert isinstance(verification, dict)
                found.append(verification["status"])
                children = s["children"]
                assert isinstance(children, list)
                found += statuses(children)
            return found

        assert set(statuses(doc["steps"])) <= {"passed", "numeric"}, latex


# -- the "inequalities scaled" certificate -----------------------------------------------------
PAIRS = [
    (r"\sqrt{x}+1>3", r"\sqrt{x}>2"),
    (r"\sqrt{x}+1>3", r"\sqrt{x}<2"),
    (r"2-\sqrt{x}\le 1", r"-\sqrt{x}\le -1"),
    (r"2-\sqrt{x}\le 1", r"\sqrt{x}\ge 1"),
    (r"2-\sqrt{x}\le 1", r"\sqrt{x}\le 1"),
    (r"5\cdot 2^x<1", r"2^x<\frac{1}{5}"),
    (r"5\cdot 2^x<1", r"2^x>\frac{1}{5}"),
    (r"-2\sqrt{x}<4", r"\sqrt{x}>-2"),
    (r"-2\sqrt{x}<4", r"\sqrt{x}<-2"),
    (r"\sqrt{x}+1\ne 3", r"\sqrt{x}\ne 2"),
    (r"\sqrt{x}+1\ne 3", r"\sqrt{x}\ne 3"),
]


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


@pytest.mark.parametrize(("before", "after"), PAIRS, ids=[f"{a} => {b}" for a, b in PAIRS])
def test_scaled_inequalities_are_verified_exactly_when_sympy_agrees(
    before: str, after: str
) -> None:
    x = Sym("x")
    a, b = p(before), p(after)
    right = _same_sets(_oracle(a, x), _oracle(b, x))
    found = same_solutions(a, b, x, _compare)
    if right:
        assert found.status in OK, found
    else:
        assert found.status not in OK, found
