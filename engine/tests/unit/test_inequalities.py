r"""Inequalities (P4.6): the parser's relations and chains, routing, the
interval notation of answers, the SymPy oracle's sets, and the two new
certificates: the sign certificate (:mod:`incal.verify.signs`), which
decides statements on signs of rational functions exactly, and the
removal of a monotone function (:mod:`incal.verify.monotone`).

Which steps are right is not decided here by hand: every pair of
statements is also handed to SymPy (``solveset`` over the reals, sets
intersected and joined for ``and`` and ``or``), and the verifier must say
"same solutions" exactly when SymPy's two sets are equal.
"""

from __future__ import annotations

import random
from fractions import Fraction

import pytest
import sympy

from incal.core.steps import Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    Add,
    And,
    Const,
    ConstKind,
    Eq,
    Expr,
    FiniteSet,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    NamedSet,
    Ne,
    Or,
    Pow,
    Sym,
    Union,
)
from incal.oracle import OracleError, solve_real, to_sympy
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.router import RouteError, route
from incal.solvers.inequality import inequality_form, is_set_answer, set_form
from incal.verify import equivalent
from incal.verify.relations import same_solutions
from incal.verify.signs import decide, isolate, simplest

x = Sym("x")
X = sympy.Symbol("x", real=True)
OK = (VStatus.PASSED, VStatus.NUMERIC)
INF, NEG_INF = Const(ConstKind.INF), Const(ConstKind.NEG_INF)


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def _statement(text: str) -> Expr:
    """LaTeX statements joined by `` or `` / `` and `` (one kind per text)."""
    for word, kind in ((" or ", Or), (" and ", And)):
        if word in text:
            return kind(tuple(_statement(t) for t in text.split(word)))
    return p(text)


def _interval(lo: str, hi: str, left: str, right: str) -> Interval:
    def end(t: str) -> Expr:
        return INF if t == "oo" else NEG_INF if t == "-oo" else p(t)

    return Interval(end(lo), end(hi), left == "(", right == ")")


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def _equal(a: Expr, b: Expr) -> VStatus:
    return equivalent(a, b, None, ()).status


# -- SymPy's sets ------------------------------------------------------------------------
def _sympy_set(s: Expr) -> sympy.Set:
    if isinstance(s, And):
        return sympy.Intersection(*(_sympy_set(i) for i in s.items))
    if isinstance(s, Or):
        return sympy.Union(*(_sympy_set(i) for i in s.items))
    if isinstance(s, In):
        assert s.element == x
        return _sympy_of(s.set)
    found = sympy.solveset(to_sympy(s), X, sympy.S.Reals)
    assert not isinstance(found, sympy.ConditionSet), s
    return _tidy(found)


def _tidy(s: sympy.Set) -> sympy.Set:
    """Ends simplified, so that SymPy can order ``-\\log 8/\\log 2`` and
    ``-3``."""
    if isinstance(s, sympy.Interval):
        ends = (sympy.simplify(s.start), sympy.simplify(s.end))
        return sympy.Interval(*ends, s.left_open, s.right_open)
    if isinstance(s, sympy.FiniteSet):
        return sympy.FiniteSet(*(sympy.simplify(v) for v in s.args))
    if isinstance(s, (sympy.Union, sympy.Complement, sympy.Intersection)):
        return type(s)(*(_tidy(a) for a in s.args))
    return s


def _sympy_of(s: Expr) -> sympy.Set:
    if isinstance(s, NamedSet):
        return sympy.S.Reals
    if isinstance(s, FiniteSet):
        return sympy.FiniteSet(*(to_sympy(v) for v in s.items))
    if isinstance(s, Union):
        return sympy.Union(*(_sympy_of(i) for i in s.items))
    assert isinstance(s, Interval)
    return sympy.Interval(to_sympy(s.lo), to_sympy(s.hi), s.left_open, s.right_open)


def _sympy_same(a: Expr, b: Expr) -> bool:
    difference = sympy.SymmetricDifference(_sympy_set(a), _sympy_set(b))
    empty = difference.is_empty
    assert empty is not None, (to_latex(a), to_latex(b))
    return bool(empty)


# -- parser, printer, router ---------------------------------------------------------------
@pytest.mark.parametrize(
    ("latex", "expected"),
    [
        ("x<3", Lt(x, Int(3))),
        ("x\\lt 3", Lt(x, Int(3))),
        ("x>3", Gt(x, Int(3))),
        ("x\\le 3", Le(x, Int(3))),
        ("x\\leq 3", Le(x, Int(3))),
        ("x\\leqslant 3", Le(x, Int(3))),
        ("x<=3", Le(x, Int(3))),
        ("x≤3", Le(x, Int(3))),
        ("x\\ge 3", Ge(x, Int(3))),
        ("x>=3", Ge(x, Int(3))),
        ("x≥3", Ge(x, Int(3))),
        ("x\\ne 3", Ne(x, Int(3))),
        ("x\\neq 3", Ne(x, Int(3))),
        ("x≠3", Ne(x, Int(3))),
        ("-1<x\\le 2", And((Lt(num(-1), x), Le(x, Int(2))))),
        ("5>x\\ge -1", And((Gt(Int(5), x), Ge(x, num(-1))))),
    ],
)
def test_relations_and_chains_parse(latex: str, expected: Expr) -> None:
    assert p(latex) == expected


def test_a_chain_shares_its_middle_term() -> None:
    e = p("-3<2x+1\\le 7")
    assert isinstance(e, And)
    first, second = e.items
    assert isinstance(first, Lt) and isinstance(second, Le)
    assert first.rhs == second.lhs == p("2x+1")


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        ("1<x>2", "parse-chained-relation"),
        ("1<x\\ne 2", "parse-chained-relation"),
        ("1<x<2<3", "parse-chained-relation"),
        ("x=1<2", "parse-chained-relation"),
        ("x<1=2", "parse-chained-relation"),
        ("\\sqrt{x<1}", "parse-misplaced-relation"),
        ("\\left.x^2\\right|_{x<2}", "parse-eval-point"),
    ],
)
def test_malformed_relations_are_named(latex: str, key: str) -> None:
    with pytest.raises(ParseError) as info:
        parse_latex(latex)
    assert info.value.key == key


def test_chains_print_as_chains() -> None:
    assert to_latex(p("-3<2x+1\\le 7")) == "-3 < 2x + 1 \\le 7"
    assert to_text(p("-3<2x+1\\le 7")) == "-3 < 2*x + 1 <= 7"
    assert to_latex(p("5>x\\ge -1")) == "5 > x \\ge -1"
    # different middle terms, or two directions: an "and"
    assert to_latex(And((Gt(x, Int(0)), Lt(x, Int(3))))) == "x > 0 \\text{ and } x < 3"
    assert to_latex(And((Lt(Int(0), x), Gt(Int(3), x)))) == "0 < x \\text{ and } 3 > x"


def test_inequalities_route_to_solve() -> None:
    for latex in ("x<3", "x^2\\ge 4", "-1<x\\le 2", "x\\ne 1"):
        for task in ("auto", "solve"):
            problem = route(p(latex), task)
            assert (problem.task, problem.kind, problem.variable) == ("solve", "inequality", x)
    assert route(p("x^2=4"), "auto").kind == "equation"
    assert route(p("y=x^2"), "auto").task == "differentiate"


@pytest.mark.parametrize(
    ("latex", "key"),
    [
        ("2<3", "route-solve-no-unknown"),
        ("x+y<1", "route-solve-parameters"),
        ("\\frac{d}{dx}x^2<1", "route-solve-calculus"),
    ],
)
def test_inequalities_that_are_not_solved_yet(latex: str, key: str) -> None:
    with pytest.raises(RouteError) as info:
        route(p(latex), "auto")
    assert info.value.key == key


# -- interval notation -----------------------------------------------------------------------
@pytest.mark.parametrize(
    ("statement", "interval"),
    [
        ("x<4", "x \\in \\left(-\\infty, 4\\right)"),
        ("x\\ge -3", "x \\in \\left[-3, \\infty\\right)"),
        ("4>x", "x \\in \\left(-\\infty, 4\\right)"),
        ("-2<x\\le 3", "x \\in \\left(-2, 3\\right]"),
        ("5\\ge x>1", "x \\in \\left(1, 5\\right]"),
        ("x<-2 or x\\ge 1", "x \\in \\left(-\\infty, -2\\right) \\cup \\left[1, \\infty\\right)"),
        ("x=0 or x\\ge 1", "x \\in \\left\\{0\\right\\} \\cup \\left[1, \\infty\\right)"),
    ],
)
def test_solved_inequalities_in_interval_notation(statement: str, interval: str) -> None:
    s = _statement(statement)
    found = set_form(s, x)
    assert found is not None and to_latex(found) == interval
    assert is_set_answer(found, x)
    back = inequality_form(found, x)
    assert back is not None
    # the round trip and the step to interval notation are verified
    assert same_solutions(s, found, x, _compare).status is VStatus.PASSED
    assert same_solutions(back, found, x, _compare).status is VStatus.PASSED


def test_all_and_nothing_have_no_inequality_form() -> None:
    assert inequality_form(In(x, REALS), x) is None
    assert inequality_form(In(x, EMPTY_SET), x) is None
    assert set_form(Or((Lt(x, Int(1)), Ge(x, Int(1)))), x) is not None
    assert set_form(Eq(x, x), x) is None


# -- the oracle ------------------------------------------------------------------------------
@pytest.mark.parametrize(
    "latex",
    [
        "x^2-5x+6<0",
        "x^2-5x+6\\ge 0",
        "x^2\\ne 4",
        "-3<2x+1\\le 7",
        "\\frac{x-1}{x+2}\\ge 0",
        "|2x-1|<5",
        "x^2+1<0",
        "x^2+1>0",
        "x^2(x-1)\\ge 0",
        "x^2-2x-1>0",
        "\\sqrt{x+2}>x",
        "2^{x}\\ge 8",
    ],
)
def test_the_oracle_answers_in_interval_notation(latex: str) -> None:
    goal = p(latex)
    found = solve_real(goal, x)
    assert is_set_answer(found, x), to_latex(found)
    assert _sympy_same(goal, found)
    # and the engine's verifier agrees with SymPy on its own
    assert same_solutions(goal, found, x, _compare).status in OK


@pytest.mark.parametrize(
    ("latex", "denominator"),
    [
        ("\\frac{(x-1)(x-2)}{x-2}\\ge 0", "x-2"),
        ("(x+4)^2(x+4)^{-1}\\le 0", "x+4"),
        ("\\frac{x}{x}\\ge 1", "x"),
        ("\\frac{x^3-x}{x^2-1}>0", "x^2-1"),
    ],
)
def test_the_oracle_leaves_out_where_the_problem_is_undefined(latex: str, denominator: str) -> None:
    # SymPy cancels the denominator and would keep its zeros
    goal = p(latex)
    found = solve_real(goal, x)
    zeros = sympy.solveset(to_sympy(p(denominator)), X, sympy.S.Reals)
    expected = sympy.Complement(_sympy_set(goal), zeros)
    assert sympy.SymmetricDifference(expected, _sympy_set(found)).is_empty is True


def test_the_oracle_refuses_what_it_cannot_read() -> None:
    with pytest.raises(OracleError):
        solve_real(p("x^{x}>1"), x)


def test_the_oracle_refuses_periodic_inequalities() -> None:
    # SymPy 1.14 answers sin x > 1/2 over the reals with (pi/6, 5pi/6) alone
    with pytest.raises(OracleError):
        solve_real(p("\\sin x>\\frac{1}{2}"), x)


# -- the sign certificate --------------------------------------------------------------------
RIGHT = [
    ("x^2-5x+6<0", "2<x<3"),
    ("x^2-5x+6\\le 0", "2\\le x\\le 3"),
    ("x^2-2x-1>0", "x<1-\\sqrt{2} or x>1+\\sqrt{2}"),
    ("\\frac{x-1}{x+2}\\ge 0", "x<-2 or x\\ge 1"),
    ("\\frac{1}{x}<2", "x<0 or x>\\frac{1}{2}"),
    ("|2x-1|<5", "-2<x<3"),
    ("|x-3|\\ge 2", "x\\le 1 or x\\ge 5"),
    ("x^3-2x>0", "-\\sqrt{2}<x<0 or x>\\sqrt{2}"),
    ("x^2\\ne 4", "x\\ne 2 and x\\ne -2"),
    ("-2x+1\\ge 7", "x\\le -3"),
    ("-3<2x+1\\le 7", "-4<2x\\le 6"),
    ("-4<2x\\le 6", "-2<x\\le 3"),
    ("2x<\\ln 5", "x<\\frac{\\ln 5}{2}"),
    ("x^2(x-1)\\ge 0", "x=0 or x\\ge 1"),
    ("2^{x}>8", "x>3"),
    ("\\left(\\frac{1}{2}\\right)^{x}>8", "x<-3"),
    ("e^{x}<5", "x<\\ln 5"),
    ("\\ln x<1", "0<x<e"),
    ("\\log_{2}(x-1)\\le 3", "1<x\\le 9"),
    ("\\sqrt{x-1}<3", "1\\le x<10"),
    ("\\sqrt{x+2}>x", "-2\\le x<2"),
    ("\\sqrt[3]{x}<2", "x<8"),
]

WRONG = [
    ("x^2-5x+6<0", "2\\le x<3"),
    ("x^2-2x-1>0", "x<1-\\sqrt{2} or x>1+\\sqrt{3}"),
    ("\\frac{x-1}{x+2}\\ge 0", "x\\le -2 or x\\ge 1"),
    ("|2x-1|<5", "-2\\le x<3"),
    ("x^2(x-1)\\ge 0", "x\\ge 1"),
    ("-2x+1\\ge 7", "x\\ge -3"),
    ("x^5-x-1>0", "x>1"),
    ("2x<\\ln 5", "x<\\ln 5"),
    ("2^{x}>8", "x\\ge 3"),
    ("\\sqrt{x+2}>x", "-2<x<2"),
    ("\\ln x<1", "x<e"),
]


@pytest.mark.parametrize(("before", "after"), RIGHT, ids=[f"{a} => {b}" for a, b in RIGHT])
def test_right_steps_are_verified(before: str, after: str) -> None:
    a, b = _statement(before), _statement(after)
    assert _sympy_same(a, b)
    assert same_solutions(a, b, x, _compare).status in OK


@pytest.mark.parametrize(("before", "after"), WRONG, ids=[f"{a} => {b}" for a, b in WRONG])
def test_wrong_steps_fail(before: str, after: str) -> None:
    a, b = _statement(before), _statement(after)
    assert not _sympy_same(a, b)
    assert same_solutions(a, b, x, _compare).status is VStatus.FAILED


def test_a_wrong_step_names_where_it_goes_wrong() -> None:
    found = decide(p("x^2-5x+6<0"), _statement("2\\le x<3"), x, _equal)
    assert found is not None and found.status is VStatus.FAILED
    assert "x = 2" in found.method


def test_rational_steps_are_decided_exactly_and_numbers_by_value() -> None:
    exact = decide(p("x^2-2x-1>0"), _statement("x<1-\\sqrt{2} or x>1+\\sqrt{2}"), x, _equal)
    assert exact is not None and exact.status is VStatus.PASSED
    by_value = decide(_statement("x>\\ln 5"), _statement("x>\\ln 5 and x>0"), x, _equal)
    assert by_value is not None and by_value.status is VStatus.NUMERIC
    alone = decide(p("x>\\ln 5"), p("x>\\ln(5)"), x, _equal)
    assert alone is not None and alone.status is VStatus.PASSED


def test_statements_it_does_not_read() -> None:
    assert decide(p("\\sin x<1"), p("x<1"), x, _equal) is None
    assert decide(p("x+y<1"), p("x<1"), x, _equal) is None


def test_a_condition_it_cannot_read_never_makes_a_step_fail() -> None:
    # x < 1 and x < 2 differ for 1 ≤ x < 2, which the condition excludes
    found = decide(p("x<1"), p("x<2"), x, _equal, (p("\\sin x<0"),))
    assert found is None
    found = decide(p("x<1"), p("x<2"), x, _equal, (p("x<1"),))
    assert found is not None and found.status is VStatus.PASSED


def test_equation_steps_keep_their_certificates() -> None:
    # the sign certificate only joins for inequalities: an equation step that
    # drops a denominator stays "no certificate" (ADR-0017 §3)
    found = same_solutions(p("\\frac{x}{x-1}=2"), p("x=2(x-1)"), x, _compare)
    assert found.status is VStatus.UNKNOWN


def _simplest_by_search(lo: Fraction, hi: Fraction) -> Fraction:
    """The number strictly between ``lo`` and ``hi`` with the smallest
    denominator, then the smallest size, found by trying every denominator."""
    q = 1
    while True:
        first = lo * q // 1 + 1  # the smallest numerator above lo·q
        last = -((-hi * q) // 1) - 1  # the largest numerator below hi·q
        if first <= last:
            n = 0 if first <= 0 <= last else first if first > 0 else last
            return Fraction(n, q)
        q += 1


def test_the_simplest_number_between_two_numbers() -> None:
    rng = random.Random(4600)
    cases = [
        (Fraction(-1), Fraction(1)),
        (Fraction(2), Fraction(3)),
        (Fraction(141, 100), Fraction(142, 100)),
    ]
    for _ in range(300):
        a = Fraction(rng.randint(-500, 500), rng.randint(1, 60))
        b = a + Fraction(rng.randint(1, 50), rng.randint(1, 400))
        cases.append((a, b))
    for lo, hi in cases:
        found = simplest(lo, hi)
        assert lo < found < hi
        assert found == _simplest_by_search(lo, hi), (lo, hi)


def test_roots_are_isolated_in_order() -> None:
    p3 = (Fraction(-2), Fraction(0), Fraction(0), Fraction(1))  # x^3 - 2
    p_quad = (Fraction(-2), Fraction(0), Fraction(1))  # x^2 - 2
    assert len(isolate(p3)) == 1
    roots = isolate(p_quad)
    assert len(roots) == 2 and roots[0].hi <= roots[1].lo


# -- random inequalities against SymPy ---------------------------------------------------------
def _random_inequality(rng: random.Random) -> tuple[Expr, Expr | None]:
    """A product of linear factors with small integer roots (some squared),
    perhaps over another, compared with 0; and that denominator."""

    def factors(n: int) -> Expr:
        items: list[Expr] = []
        for _ in range(n):
            factor = Add((x, num(-rng.randint(-4, 4))))
            items.append(Pow(factor, Int(2)) if rng.random() < 0.25 else factor)
        return items[0] if len(items) == 1 else Mul(tuple(items))

    top, den = factors(rng.randint(1, 3)), None
    if rng.random() < 0.4:
        den = factors(1)
        top = Mul((top, Pow(den, Int(-1))))
    relation = rng.choice((Lt, Le, Gt, Ge, Ne))
    return relation(top, Int(0)), den


def _sympy_goal(goal: Expr, den: Expr | None) -> sympy.Set:
    """SymPy's set for a random inequality without the zeros of its
    denominator: SymPy cancels ``(x-2)·(x-2)^{-1}`` to 1 and keeps them."""
    found = _sympy_set(goal)
    if den is None:
        return found
    return sympy.Complement(found, sympy.solveset(to_sympy(den), X, sympy.S.Reals))


def _same_as_goal(goal: Expr, den: Expr | None, answer: Expr) -> bool:
    difference = sympy.SymmetricDifference(_sympy_goal(goal, den), _sympy_set(answer))
    empty = difference.is_empty
    assert empty is not None, (to_latex(goal), to_latex(answer))
    return bool(empty)


def test_random_inequalities_against_sympy() -> None:
    rng = random.Random(4601)
    for _ in range(60):
        goal, den = _random_inequality(rng)
        answer = solve_real(goal, x)
        assert _same_as_goal(goal, den, answer), (to_latex(goal), to_latex(answer))
        found = decide(goal, answer, x, _equal)
        assert found is not None and found.status is VStatus.PASSED, to_latex(goal)


def _moved(answer: Expr, rng: random.Random) -> Expr | None:
    """The answer with one finite end moved by 1 or turned open/closed."""
    assert isinstance(answer, In)
    s = answer.set
    items = list(s.items if isinstance(s, Union) else (s,))
    spots = [i for i, item in enumerate(items) if isinstance(item, Interval)]
    if not spots:
        return None
    i = rng.choice(spots)
    item = items[i]
    assert isinstance(item, Interval)
    if item.lo != NEG_INF and (item.hi == INF or rng.random() < 0.5):
        if rng.random() < 0.5:
            items[i] = Interval(item.lo, item.hi, not item.left_open, item.right_open)
        else:
            items[i] = Interval(Add((item.lo, Int(1))), item.hi, item.left_open, item.right_open)
    elif item.hi != INF:
        items[i] = Interval(item.lo, item.hi, item.left_open, not item.right_open)
    else:
        return None
    return In(x, items[0] if len(items) == 1 else Union(tuple(items)))


def test_random_wrong_answers_fail_against_sympy() -> None:
    rng = random.Random(4602)
    checked = 0
    for _ in range(60):
        goal, den = _random_inequality(rng)
        moved = _moved(solve_real(goal, x), rng)
        if moved is None:
            continue
        found = decide(goal, moved, x, _equal)
        assert found is not None
        if _same_as_goal(goal, den, moved):  # a move that changes nothing
            assert found.status is VStatus.PASSED
        else:
            assert found.status is VStatus.FAILED, (to_latex(goal), to_latex(moved))
            checked += 1
    assert checked > 30


# -- the pipeline ----------------------------------------------------------------------------
def test_an_inequality_is_answered_in_interval_notation() -> None:
    doc = solve("x^2-5x+6<0", "auto")
    assert doc["status"] in ("full_steps", "answer_only")
    answer = doc["answer"]
    assert answer is not None
    assert answer["latex"] == "x \\in \\left(2, 3\\right)"
    assert [a["latex"] for a in answer["alt_forms"]] == ["2 < x < 3"]
    assert doc["verification"]["status"] == "passed"


def test_what_is_not_answered() -> None:
    # SymPy's periodic answer is refused; a quintic has no closed form
    for latex in ("\\sin x>\\frac{1}{2}", "x^5-x-1>0"):
        assert solve(latex, "auto")["status"] == "unsolved"
