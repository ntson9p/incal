r"""Parameters in equations, inequalities and systems (ADR-0017 §8, P4.8b).

The unknown is the letter after a comma (``A=\pi r^2,\ r``), else ``x``,
``y``, ``z``, ``w``, ``t`` in that order; every other letter is a
parameter. The answer holds in a main case: the steps state each condition
they need, and the answer lists them.

The answers are checked against SymPy (``solveset`` and ``solve``, at test
time) at rational values of the parameters where the conditions hold; and
each condition is needed: where it fails, the answer's formula is undefined
or not real, or SymPy finds other solutions.
"""

from __future__ import annotations

import random
from typing import Any

import pytest
import sympy

from incal.core.steps import Verification, VStatus
from incal.ir.nodes import And, Eq, Expr, Ge, Gt, Le, Lt, Ne, Or, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.schema import SolutionDoc, StepDoc
from incal.router import RouteError, route
from incal.verify import equivalent
from incal.verify.relations import same_solutions
from incal.verify.systems import same_system_solutions

POINTS = 5
"""Values of the parameters at which each answer is compared with SymPy's."""


def p(source: str) -> Expr:
    return parse_latex(source).expr


def compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def _statuses(steps: list[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["verification"]["status"])
        out.extend(_statuses(s["children"]))
    return out


def _parts(latex: str, word: str) -> list[Expr]:
    return [p(t.strip()) for t in latex.split(rf"\text{{ {word} }}")]


def _conditions(doc: SolutionDoc) -> list[Expr]:
    return [p(c["latex"]) for c in doc["conditions"]]


def _holds(condition: Any, point: dict[Any, Any]) -> bool:
    value = condition.subs(point)
    return bool(value) if value in (sympy.true, sympy.false) else False


def _points(
    params: list[Any], conditions: list[Any], seed: str, holds: bool = True
) -> list[dict[Any, Any]]:
    """Rational values of the parameters where every condition holds."""
    rng = random.Random(seed)
    found: list[dict[Any, Any]] = []
    for _ in range(400):
        point = {s: sympy.Rational(rng.randint(-9, 9), rng.randint(1, 4)) for s in params}
        if all(_holds(c, point) for c in conditions) == holds:
            found.append(point)
        if len(found) == POINTS:
            break
    return found


def _breaking(params: list[Any], condition: Any, seed: str) -> dict[Any, Any] | None:
    """Values of the parameters where ``condition`` fails: for ``p \\ne q``
    one where ``p = q``."""
    if isinstance(condition, sympy.Ne):
        rng = random.Random(seed)
        d = condition.lhs - condition.rhs
        for s in params:
            if not d.has(s):
                continue
            others = {o: sympy.Rational(rng.randint(1, 9), rng.randint(1, 4)) for o in params}
            others.pop(s)
            roots = [r for r in sympy.solve(d.subs(others), s) if r.is_real]
            if roots:
                return {**others, s: roots[0]}
        return None
    found = _points(params, [condition], seed, holds=False)
    return found[0] if found else None


def _number(e: Any) -> Any | None:
    """``e`` as an exact real number, or ``None`` (undefined, not real)."""
    if e.has(sympy.zoo, sympy.nan, sympy.oo, -sympy.oo) or e.free_symbols:
        return None
    v = sympy.nsimplify(sympy.simplify(e))
    return v if v.is_real else None


def _same_values(ours: list[Any], theirs: Any) -> bool:
    """The same set of numbers (two values of the answer may coincide)."""
    if not isinstance(theirs, sympy.FiniteSet):
        return False
    close = [[abs(sympy.N(o - t, 30)) < 1e-20 for t in theirs] for o in ours]
    return all(any(row) for row in close) and all(
        any(row[j] for row in close) for j in range(len(theirs))
    )


def _solutions(statement: Any, x: Any, point: dict[Any, Any]) -> Any | None:
    """SymPy's real solutions of ``statement`` at ``point``, or ``None`` where
    it is undefined there (a bound ``\\frac{1}{0}``)."""
    try:
        at = statement.subs(point)
    except TypeError:  # an inequality with an infinite or complex side
        return None
    if at.has(sympy.zoo, sympy.nan):
        return None
    return sympy.solveset(at, x, sympy.S.Reals)


def _parameters(goal: Expr, unknowns: tuple[Sym, ...]) -> list[Any]:
    letters = sorted({s.name for s in goal.free_symbols()} - {u.name for u in unknowns})
    return [sympy.Symbol(n, real=True) for n in letters]


# -- equations -------------------------------------------------------------------------------
EQUATIONS = [
    r"ax+b=0",
    r"x^2=a",
    r"x^3=a",
    r"A=\pi r^2,\ r",
    r"v=u+at,\ t",
    r"x^2+bx+c=0",
    r"ax^2+bx+c=0",
    r"V=\frac{4}{3}\pi r^3,\ r",
    r"ax+bx=c",
    r"ax+b=cx+d",
    r"F=ma,\ a",
    r"PV=nRT,\ T",
    r"E=mc^2,\ c",
    r"a^2+b^2=c^2,\ b",
    r"y=mx+b,\ x",
    r"C=2\pi r,\ r",
    r"\frac{x}{b}=c",
    r"\frac{ax}{2}=c",
    r"2ax=6",
    r"ax-b=2x",
    r"A=\frac{1}{2}bh,\ h",
    r"x+a=2x-b",
    r"\frac{x}{a}+\frac{x}{b}=1",
    r"\frac{x}{a}-\frac{1}{b}=\frac{x}{c}",
    r"a(x-1)=b",
    r"x^2+bx=0",
    r"ax^2=bx",
    # perfect squares: no condition, and no \sqrt{a^2}
    r"x^2=a^2",
    r"4x^2=b^2c^4",
    r"x^2=2a^2",
    r"x^2=\frac{a^2}{b^2}",
    r"x^2-6ax+9a^2=b^2",
    r"x^2+2ax-3a^2=0",
    r"3x^2+5ax-2a^2=0",
    r"v_0t=\omega_0,\ t",
]


@pytest.mark.parametrize("source", EQUATIONS)
def test_equation_with_parameters(source: str) -> None:
    doc = solve(source, "solve")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] == "passed"
    assert set(_statuses(doc["steps"])) == {"passed"}
    problem = route(p(source), "solve")
    x = problem.variable
    assert x is not None and problem.parameters
    goal = problem.goal
    assert isinstance(goal, Eq)
    answer = doc["answer"]
    assert answer is not None
    values = [to_sympy(e.rhs) for e in _parts(answer["latex"], "or") if isinstance(e, Eq)]
    X = to_sympy(x)
    assert all(not v.has(X) for v in values)
    params = _parameters(goal, (x,))
    conditions = [to_sympy(c) for c in _conditions(doc)]
    equation = sympy.Eq(to_sympy(goal.lhs), to_sympy(goal.rhs))
    points = _points(params, conditions, source)
    assert len(points) == POINTS
    for point in points:
        theirs = sympy.solveset(equation.subs(point), X, sympy.S.Reals)
        ours = [_number(v.subs(point)) for v in values]
        assert all(o is not None for o in ours), (source, point)
        assert _same_values(ours, theirs), (source, point, ours, theirs)
    for c in conditions:  # each condition is needed
        point = _breaking(params, c, source)
        assert point is not None, (source, c)
        ours = [_number(v.subs(point)) for v in values]
        if any(o is None for o in ours):
            continue
        theirs = sympy.solveset(equation.subs(point), X, sympy.S.Reals)
        assert not _same_values(ours, theirs), (source, c, point)


def test_main_case_note_names_the_excluded_case() -> None:
    doc = solve(r"ax+b=0", "solve")
    answer = doc["answer"]
    assert answer is not None
    assert answer["note_key"] == "answer-main-case"
    assert r"a \neq 0" in answer["note"] and "a = 0" in answer["note"]
    assert [c["latex"] for c in doc["conditions"]] == [r"a \neq 0"]


def test_domain_conditions_are_not_cases() -> None:
    # b ≠ 0 is where the equation is defined, not a case left out
    doc = solve(r"\frac{x}{b}=c", "solve")
    answer = doc["answer"]
    assert answer is not None
    assert "note" not in answer
    assert [c["latex"] for c in doc["conditions"]] == [r"b \neq 0"]


def test_steps_state_their_conditions() -> None:
    doc = solve(r"x^2=a", "solve")
    rules = [s["rule_id"] for s in doc["steps"]]
    assert rules == ["eq.root"]
    assert r"a \ge 0" in doc["steps"][0]["explanation"]


@pytest.mark.parametrize(
    ("source", "answer"),
    [
        (r"x^2=a^2", r"x = a \text{ or } x = -a"),
        (r"x^2=12a^2", r"x = 2\sqrt{3}a \text{ or } x = -2\sqrt{3}a"),
        (r"x^2-6ax+9a^2=b^2", r"x = 3a + b \text{ or } x = 3a - b"),
        (r"x^2+2ax-3a^2=0", r"x = a \text{ or } x = -3a"),
    ],
)
def test_the_root_of_a_square_is_written_out(source: str, answer: str) -> None:
    doc = solve(source, "solve")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == answer
    assert doc["conditions"] == []


def test_an_unknown_that_cancels_is_not_split_into_cases() -> None:
    # x + a = x + b holds for every x when a = b and for none otherwise:
    # two cases, which are not solved here
    assert solve(r"x+a=x+b", "solve")["status"] == "unsolved"


# -- inequalities ----------------------------------------------------------------------------
INEQUALITIES = [
    r"ax>b",
    r"ax+c\le b",
    r"x+a>b",
    r"a-x<b",
    r"2ax\ge 6",
    r"a^2x>1",
    r"\frac{x}{a}<b",
    r"ax>bx",
    r"-ax<b",
    r"ax+b<cx+d",
    r"a^2bx\le c",
]


@pytest.mark.parametrize("source", INEQUALITIES)
def test_inequality_with_parameters(source: str) -> None:
    doc = solve(source, "solve")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] == "passed"
    assert set(_statuses(doc["steps"])) == {"passed"}
    problem = route(p(source), "solve")
    x = problem.variable
    assert x is not None and problem.parameters
    answer = doc["answer"]
    assert answer is not None and answer["alt_forms"]
    written = to_sympy(p(answer["alt_forms"][0]["latex"]))
    X = to_sympy(x)
    params = _parameters(problem.goal, (x,))
    conditions = [to_sympy(c) for c in _conditions(doc)]
    inequality = to_sympy(problem.goal)
    points = _points(params, conditions, source)
    assert len(points) == POINTS
    for point in points:
        theirs = _solutions(inequality, X, point)
        ours = _solutions(written, X, point)
        assert ours is not None and ours == theirs, (source, point, ours, theirs)
    for c in conditions:
        point = _breaking(params, c, source)
        assert point is not None, (source, c)
        ours = _solutions(written, X, point)
        if ours is None:
            continue  # the answer's bound is undefined there
        assert ours != _solutions(inequality, X, point), (source, c, point)


def test_dividing_by_a_negative_parameter_turns_the_sign() -> None:
    # -a x < b: the main case is a > 0, where -a is negative
    doc = solve(r"-ax<b", "solve")
    divide = [s for s in doc["steps"] if s["rule_id"] == "ineq.divide"]
    assert len(divide) == 1
    assert "turns around" in divide[0]["explanation"]
    assert [c["latex"] for c in doc["conditions"]] == ["a > 0"]


# -- systems ---------------------------------------------------------------------------------
SYSTEMS = [
    r"x+y=a,\ x-y=b,\ x,\ y",
    r"x+y=a, x-y=b",
    r"2x+3y=a, x-y=b",
    r"2x+3y=a, 3x-2y=b",
    r"x+2y=p, 3x-y=q",
    r"x+y+z=a, x-y=b, y-z=c",
    r"ax+y=1, x-y=0",
    r"ax+by=c, x-y=0",
    r"ax+y=b, x+ay=b",
]


@pytest.mark.parametrize("source", SYSTEMS)
def test_system_with_parameters(source: str) -> None:
    doc = solve(source, "solve")
    assert doc["status"] == "full_steps", doc.get("error_key")
    assert doc["verification"]["status"] == "passed"
    assert set(_statuses(doc["steps"])) == {"passed"}
    problem = route(p(source), "solve")
    unknowns = problem.unknowns
    assert problem.parameters
    answer = doc["answer"]
    assert answer is not None
    found = {e.lhs: to_sympy(e.rhs) for e in _parts(answer["latex"], "and") if isinstance(e, Eq)}
    assert set(found) == set(unknowns)
    syms = [to_sympy(u) for u in unknowns]
    goal = problem.goal
    assert isinstance(goal, And)
    equations = [
        sympy.Eq(to_sympy(e.lhs), to_sympy(e.rhs)) for e in goal.items if isinstance(e, Eq)
    ]
    params = _parameters(goal, unknowns)
    conditions = [to_sympy(c) for c in _conditions(doc)]
    points = _points(params, conditions, source)
    assert len(points) == POINTS
    for point in points:
        theirs = sympy.solve([e.subs(point) for e in equations], syms, dict=True)
        assert len(theirs) == 1, (source, point, theirs)
        for u, s in zip(unknowns, syms, strict=True):
            ours = _number(found[u].subs(point))
            assert ours is not None and sympy.simplify(ours - theirs[0][s]) == 0, (source, point)
    for c in conditions:
        point = _breaking(params, c, source)
        assert point is not None, (source, c)
        values = [_number(found[u].subs(point)) for u in unknowns]
        assert any(v is None for v in values), (source, c, point)


def test_dependent_equations_with_parameters_are_not_solved() -> None:
    # x + y = a, 2x + 2y = b has solutions only when b = 2a: two cases
    assert solve(r"x+y=a, 2x+2y=b", "solve")["status"] == "unsolved"


# -- the verifier: SymPy must agree with every verdict ---------------------------------------
def _sympy_set(s: Expr, x: Any, point: dict[Any, Any]) -> Any | None:
    items = s.items if isinstance(s, Or) else (s,)
    out: Any = sympy.S.EmptySet
    for item in items:
        found = _solutions(to_sympy(item), x, point)
        if found is None:
            return None
        out = out | found
    return out


VERDICTS = [
    # (before, after, conditions, the verifier certifies it)
    ("ax>b", r"x>\frac{b}{a}", ["a>0"], True),
    ("-ax<b", r"x>-\frac{b}{a}", ["a>0"], True),
    ("a^2x>1", r"x>\frac{1}{a^2}", [r"a \ne 0"], True),
    ("ax>bx", "x>0", ["a>b"], True),
    ("ax+b=0", r"x=-\frac{b}{a}", [r"a \ne 0"], True),
    ("x^2=a", r"x=\sqrt{a} \text{ or } x=-\sqrt{a}", [r"a \ge 0"], True),
    ("ax^2+bx=0", r"x=0 \text{ or } x=-\frac{b}{a}", [r"a \ne 0"], True),
    ("x(ax+b)=0", r"x=0 \text{ or } ax+b=0", [], True),
    ("ax>b", r"x<\frac{b}{a}", ["a>0"], False),
    ("ax>b", r"x\ge\frac{b}{a}", ["a>0"], False),
    ("ax>b", r"x>\frac{b}{a}", [], False),
    ("ax>b", r"x>\frac{b}{a}", [r"a \ne 0"], False),
    ("-ax<b", r"x<-\frac{b}{a}", ["a>0"], False),
    ("a^2x>1", r"x>\frac{1}{a^2}", [], False),
    ("ax>bx", "x>0", [r"a \ne b"], False),
    ("ax>bx", "x<0", ["a>b"], False),
    ("ax^2+bx=0", r"x=0 \text{ or } x=\frac{b}{a}", [r"a \ne 0"], False),
    ("ax^2+bx=0", r"x=-\frac{b}{a}", [r"a \ne 0"], False),
    ("x(ax+b)=0", r"x=0 \text{ or } ax-b=0", [], False),
    ("x(ax+b)=0", "ax+b=0", [], False),
    ("ax+b=0", r"x=-\frac{b}{a}", [], False),
    ("x^2=a", r"x=\sqrt{a} \text{ or } x=-\sqrt{a}", [], False),
    # a \ge 0 and a \ne 0, or \sqrt a \ne 0, say that a is positive
    (r"\sqrt{a}x=b", r"x=\frac{b}{\sqrt{a}}", [r"a \ge 0", r"a \ne 0"], True),
    (r"\sqrt{a}x=b", r"x=\frac{b}{\sqrt{a}}", [r"\sqrt{a} \ne 0"], True),
    (r"(a^2-b^2)x>1", r"x>\frac{1}{a^2-b^2}", ["a>b", "b>0"], True),
    (r"(a^2-b^2)x>1", r"x>\frac{1}{a^2-b^2}", ["a>b"], False),
]


def _statement(source: str) -> Expr:
    parts = _parts(source, "or")
    return parts[0] if len(parts) == 1 else Or(tuple(parts))


@pytest.mark.parametrize(("before", "after", "where", "certified"), VERDICTS)
def test_parametric_certificates(
    before: str, after: str, where: list[str], certified: bool
) -> None:
    x = Sym("x")
    a, b = _statement(before), _statement(after)
    conditions = tuple(p(c) for c in where)
    found = same_solutions(a, b, x, compare, conditions)
    assert (found.status in (VStatus.PASSED, VStatus.NUMERIC)) == certified, found.method
    params = _parameters(And((a, b)), (x,))
    X = to_sympy(x)
    points = _points(params, [to_sympy(c) for c in conditions], before + after)
    agree = all(_sympy_set(a, X, pt) == _sympy_set(b, X, pt) for pt in points)
    broken = _points(params, [to_sympy(c) for c in conditions], before, holds=False)
    if certified:  # SymPy finds the same solutions wherever the conditions hold
        assert agree
    else:  # and somewhere they differ (or the conditions do not say where they agree)
        assert (
            not agree
            or not conditions
            or any(_sympy_set(a, X, pt) != _sympy_set(b, X, pt) for pt in broken)
        )


SYSTEM_VERDICTS = [
    ("x+y=a; x-y=b", r"x=\frac{a+b}{2}; y=\frac{a-b}{2}", [], True),
    ("ax+y=1; x-y=0", r"x=\frac{1}{a+1}; y=\frac{1}{a+1}", [r"a \ne -1"], True),
    ("x+y=a; x-y=b", r"x=\frac{a+b}{2}; y=\frac{a+b}{2}", [], False),
    ("x+y=a; x-y=b", r"x=\frac{a-b}{2}; y=\frac{a+b}{2}", [], False),
    ("x+y=a; 2x+2y=b", r"x=\frac{a}{2}; y=\frac{a}{2}", [], False),
    ("ax+y=1; x-y=0", r"x=\frac{1}{a+1}; y=\frac{1}{a+1}", [], False),
    ("ax+y=1; x-y=0", r"x=\frac{1}{a-1}; y=\frac{1}{a-1}", [r"a \ne 1"], False),
    ("ax+ay=a; x+y=1", r"x=\frac{1}{2}; y=\frac{1}{2}", [r"a \ne 0"], False),
]


@pytest.mark.parametrize(("before", "after", "where", "certified"), SYSTEM_VERDICTS)
def test_parametric_system_certificates(
    before: str, after: str, where: list[str], certified: bool
) -> None:
    xy = (Sym("x"), Sym("y"))
    a = And(tuple(p(t) for t in before.split(";")))
    b = And(tuple(p(t) for t in after.split(";")))
    conditions = tuple(p(c) for c in where)
    found = same_system_solutions(a, b, xy, compare, conditions)
    assert (found.status in (VStatus.PASSED, VStatus.NUMERIC)) == certified, found.method
    syms = [to_sympy(u) for u in xy]
    params = _parameters(And((a, b)), xy)
    points = _points(params, [to_sympy(c) for c in conditions], before + after)

    def solutions(s: And, pt: dict[Any, Any]) -> Any:
        eqs = [
            sympy.Eq(to_sympy(e.lhs), to_sympy(e.rhs)).subs(pt)
            for e in s.items
            if isinstance(e, Eq)
        ]
        return sympy.linsolve(eqs, syms)

    agree = all(solutions(a, pt) == solutions(b, pt) for pt in points)
    assert agree == certified or not certified


def test_a_letter_that_can_be_0_below_a_root_is_not_certified() -> None:
    x = Sym("x")
    before, after = p(r"\sqrt{a}x=b"), p(r"x=\frac{b}{\sqrt{a}}")
    found = same_solutions(before, after, x, compare, (p(r"a \ge 0"),))
    assert found.status not in (VStatus.PASSED, VStatus.NUMERIC), found.method
    X = to_sympy(x)
    both = {to_sympy(p(s)): sympy.Integer(0) for s in "ab"}  # 0 = 0, and no value for x
    assert _sympy_set(before, X, both) != _sympy_set(after, X, both)


# -- the unknown -----------------------------------------------------------------------------
def _names(s: tuple[Sym, ...]) -> list[str]:
    return [v.name for v in s]


@pytest.mark.parametrize(
    ("source", "unknown", "parameters"),
    [
        (r"A=\pi r^2,\ r", "r", ["A"]),
        (r"v=u+at,\ t", "t", ["a", "u", "v"]),
        (r"ax+b=0", "x", ["a", "b"]),
        (r"A=lw", "w", ["A", "l"]),
        (r"PV=nRT,\ T", "T", ["P", "R", "V", "n"]),
    ],
)
def test_the_unknown_of_an_equation(source: str, unknown: str, parameters: list[str]) -> None:
    problem = route(p(source), "solve")
    assert problem.variable is not None and problem.variable.name == unknown
    assert _names(problem.parameters) == parameters


@pytest.mark.parametrize(
    ("source", "unknowns", "parameters"),
    [
        (r"x+y=a,\ x-y=b,\ x,\ y", ["x", "y"], ["a", "b"]),
        (r"x+y=a, x-y=b", ["x", "y"], ["a", "b"]),
        (r"a+b=3, a-b=1", ["a", "b"], []),
        (r"2s+3t=7, 3s+5t=11", ["s", "t"], []),
    ],
)
def test_the_unknowns_of_a_system(source: str, unknowns: list[str], parameters: list[str]) -> None:
    problem = route(p(source), "solve")
    assert _names(problem.unknowns) == unknowns
    assert _names(problem.parameters) == parameters


@pytest.mark.parametrize(
    ("source", "key"),
    [
        (r"x+y=3,\ z", "route-solve-unknown-absent"),
        (r"x+y=3,\ x,\ y", "route-solve-unknown"),
        (r"a+b=3", "route-solve-unknown"),
    ],
)
def test_an_unknown_that_cannot_be_told(source: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        route(p(source), "solve")
    assert err.value.key == key


def test_auto_keeps_the_v1_readings() -> None:
    # an explicit function is differentiated, as in v1
    assert route(p(r"A=\pi r^2")).task == "differentiate"
    assert route(p(r"y=mx+b")).task == "differentiate"
    # one of x, y, z, w, t with other letters: solved for it
    problem = route(p(r"ax+b=0"))
    assert problem.task == "solve"
    assert problem.variable == Sym("x")


def test_inequality_conditions_are_relations() -> None:
    for c in _conditions(solve(r"ax>bx", "solve")):
        assert isinstance(c, (Gt, Ge, Lt, Le, Ne))
