r"""Named numerical methods (ADR-0017 §9, P4.8c).

The tasks ``newton``, ``secant``, ``fixed_point`` and ``bisection`` show
every iteration as a step. The steps are recomputed here, independently of
incal's arithmetic: the method's formula with SymPy's derivative, evaluated
by SymPy at 50 digits from the value shown in the step before, rounded to
8 decimal places; bisection's brackets by the sign of ``f`` at the
midpoint. The root is compared with SymPy's ``nsolve`` started at it. The
verifier must reject a wrong value, a wrong rounding, a wrong cell of the
table and a wrong root.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import pytest
import sympy

from incal.core.steps import VStatus
from incal.ir.nodes import (
    And,
    Approx,
    Dec,
    Eq,
    Expr,
    In,
    Int,
    Interval,
    Meta,
    Neg,
    Sym,
    Table,
    Tuple,
)
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.schema import SolutionDoc, StepDoc
from incal.router import RouteError, route
from incal.verify import equivalent
from incal.verify.iteration import value_step
from incal.verify.relations import same_solutions

PLACES = 8
AGREE = 6
X = Sym("x")


def p(source: str) -> Expr:
    return parse_latex(source).expr


def _statuses(steps: list[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["verification"]["status"])
        out.extend(_statuses(s["children"]))
    return out


def _number(e: Expr) -> Fraction:
    if isinstance(e, Neg):
        return -_number(e.arg)
    if isinstance(e, Int):
        return Fraction(e.value)
    assert isinstance(e, Dec), e
    return Fraction(e.text)


def _rounded(v: sympy.Expr, places: int = PLACES) -> Fraction:
    """``v`` (SymPy, at 50 digits) to ``places`` places, halves away from 0."""
    q = Fraction(str(sympy.N(v, 50)))
    scale = 10**places
    n = (abs(q) * scale + Fraction(1, 2)).__floor__()
    return Fraction(n if q >= 0 else -n, scale)


def _items(latex: str) -> list[Expr]:
    e = p(latex)
    return list(e.items) if isinstance(e, Tuple) else [e]


def _f(doc: SolutionDoc) -> sympy.Expr:
    goal = route(p(doc["problem"]["input"]), doc["problem"]["task"]).goal
    assert isinstance(goal, Eq)
    return to_sympy(goal.lhs) - to_sympy(goal.rhs)


def _g(doc: SolutionDoc) -> sympy.Expr:
    goal = route(p(doc["problem"]["input"]), doc["problem"]["task"]).goal
    assert isinstance(goal, Eq)
    side = goal.rhs if goal.lhs == X else goal.lhs
    return to_sympy(side)


def _solved(source: str, task: str) -> SolutionDoc:
    doc = solve(source, task=task)
    assert doc["status"] == "full_steps", (source, doc.get("error_key"))
    statuses = _statuses(doc["steps"])
    assert all(s in {"passed", "numeric"} for s in statuses), (source, statuses)
    return doc


def _iterates(doc: SolutionDoc, rule_id: str) -> list[tuple[Fraction, Fraction]]:
    """(value before, value after) of each iteration step: the last value
    the step uses and the value it states."""
    out = []
    for s in doc["steps"]:
        if s["rule_id"] != rule_id:
            continue
        (used,) = _items(s["explanation"].split(r"\(")[1].split(r"\)")[0])[-1:]
        after = p(s["after"])
        assert isinstance(after, (Eq, Approx)) and isinstance(used, Eq)
        out.append((_number(used.rhs), _number(after.rhs)))
    return out


def _check_rounding(value: Fraction, exact: sympy.Expr) -> None:
    assert value == _rounded(exact), (value, sympy.N(exact, 20))


def _check_root(doc: SolutionDoc, f: sympy.Expr) -> None:
    answer = p(doc["answer"]["latex"])
    assert doc["answer"]["complete"] is False
    xs = sympy.Symbol("x", real=True)
    f = f.subs(sympy.Symbol("x"), xs) if f.has(sympy.Symbol("x")) else f
    fx = f.subs({s: xs for s in f.free_symbols})
    if isinstance(answer, Eq):
        assert sympy.simplify(fx.subs(xs, to_sympy(answer.rhs))) == 0
        return
    assert isinstance(answer, Approx)
    d = _number(answer.rhs)
    places = len(answer.rhs.arg.text.split(".")[1]) if isinstance(answer.rhs, Neg) else 0
    if isinstance(answer.rhs, Dec):
        places = len(answer.rhs.text.split(".")[1])
    root = sympy.nsolve(fx, xs, sympy.Float(float(d)), prec=40)
    assert abs(Fraction(str(root)) - d) <= Fraction(1, 2 * 10**places), (root, d)


# -- Newton's method ------------------------------------------------------------------------
NEWTON = [
    r"x^3-2x-5=0,\ x_0=2",
    r"x=\cos x,\ x_0=1",
    r"e^x=3x,\ x_0=0",
    r"x^2-2=0,\ x_0=1",
    r"\ln x=1,\ x_0=2",
    r"x\sin x=1,\ x_0=1",
    r"x^5+x-1=0",
    r"x^3-2x-5=0",
    r"x=\cos x",
    r"x^3+x+1=0,\ x_0=-1",
    r"\sqrt{x}=\cos x,\ x_0=1",
    r"x^2-4=0,\ x_0=2",
]


@pytest.mark.parametrize("source", NEWTON)
def test_newton_iterations_follow_the_formula(source: str) -> None:
    doc = _solved(source, "newton")
    f = _f(doc)
    x = next(iter(f.free_symbols))
    fp = sympy.diff(f, x)
    iterations = _iterates(doc, "num.newton_step")
    assert iterations or doc["answer"]["latex"].startswith("x =")
    for before, after in iterations:
        v = sympy.Rational(before.numerator, before.denominator)
        _check_rounding(after, v - f.subs(x, v) / fp.subs(x, v))
    _check_root(doc, f)


def test_newton_shows_the_derivative_and_a_table() -> None:
    doc = _solved(r"x^3-2x-5=0,\ x_0=2", "newton")
    rules = [s["rule_id"] for s in doc["steps"]]
    assert rules == [
        "num.derivative",
        *["num.newton_step"] * 4,
        "num.table",
        "num.root",
    ]
    assert doc["steps"][0]["after"] == "3x^{2} - 2"
    assert doc["steps"][1]["before"] == (
        r"x_{1} = 2 - \frac{2^{3} - 2 \cdot 2 - 5}{3 \cdot 2^{2} - 2}"
    )
    assert doc["steps"][1]["after"] == "x_{1} = 2.1"  # exact: a short decimal
    table = doc["steps"][-2]["after"]
    assert table.startswith(r"\begin{array}{c|c} n & x_{n} \\ \hline 0 & 2 \\ 1 & 2.1")
    assert doc["answer"]["latex"] == r"x \approx 2.094551"
    assert doc["answer"]["note_key"] == "answer-method-root"


def test_newton_without_a_start_picks_one_from_a_sign_change() -> None:
    doc = _solved(r"x=\cos x", "newton")
    start = next(s for s in doc["steps"] if s["rule_id"] == "num.start")
    assert start["before"] == r"f(0) = 0 - \cos 0,\ f(1) = 1 - \cos 1"
    # the end with the smaller |f| (SymPy: |f(1)| = 0.46 < |f(0)| = 1)
    assert "x_{0} = 1" in start["explanation"]
    f = sympy.Symbol("x") - sympy.cos(sympy.Symbol("x"))
    assert abs(f.subs("x", 1)) < abs(f.subs("x", 0))


def test_n_iterations_answer_the_last_value() -> None:
    doc = _solved(r"x^3-2x-5=0,\ x_0=2,\ n=2", "newton")
    steps = [s for s in doc["steps"] if s["rule_id"] == "num.newton_step"]
    assert len(steps) == 2
    assert doc["answer"]["latex"] == r"x_{2} \approx 2.09456812"
    assert doc["answer"]["note_key"] == "answer-method-iterate"
    assert not any(s["rule_id"] == "num.root" for s in doc["steps"])


# -- the secant method ------------------------------------------------------------------------
SECANT = [
    r"x^3-2x-5=0,\ x_0=2,\ x_1=3",
    r"x=\cos x,\ x_0=0,\ x_1=1",
    r"e^{-x}=x",
    r"x^2-2=0,\ x_0=1,\ x_1=2",
    r"x^3-x-1=0",
]


@pytest.mark.parametrize("source", SECANT)
def test_secant_iterations_follow_the_formula(source: str) -> None:
    doc = _solved(source, "secant")
    f = _f(doc)
    x = next(iter(f.free_symbols))
    steps = [s for s in doc["steps"] if s["rule_id"] == "num.secant_step"]
    assert steps
    for s in steps:
        used = [i for i in _items(s["explanation"].split(r"\(")[1].split(r"\)")[0])]
        assert len(used) == 2
        a, b = (sympy.Rational(str(_number(u.rhs))) for u in used if isinstance(u, Eq))
        after = p(s["after"])
        assert isinstance(after, (Eq, Approx))
        exact = b - f.subs(x, b) * (b - a) / (f.subs(x, b) - f.subs(x, a))
        _check_rounding(_number(after.rhs), exact)
    _check_root(doc, f)


# -- fixed-point iteration --------------------------------------------------------------------
FIXED_POINT = [
    r"x=\cos x,\ x_0=1",
    r"x=e^{-x},\ x_0=0.5",
    r"x=\sqrt{x+2},\ x_0=1",
    r"x=\frac{1}{2}\left(x+\frac{2}{x}\right),\ x_0=1",
    r"x=1+\frac{1}{x},\ x_0=1",
    r"x=\cos x",
]


@pytest.mark.parametrize("source", FIXED_POINT)
def test_fixed_point_iterations_follow_the_formula(source: str) -> None:
    doc = _solved(source, "fixed_point")
    g = _g(doc)
    (x,) = _f(doc).free_symbols
    for before, after in _iterates(doc, "num.fixed_point_step"):
        v = sympy.Rational(before.numerator, before.denominator)
        _check_rounding(after, g.subs(x, v))
    _check_root(doc, _f(doc))


# -- bisection ------------------------------------------------------------------------------------
BISECTION = [
    r"x^3-2x-5=0,\ 2 \le x \le 3",
    r"x=\cos x,\ 0 \le x \le 1",
    r"x^2=2,\ 1\le x\le 2",
    r"e^x=3x,\ 0 \le x \le 1",
    r"x^3+x-1=0",
    r"x^2-4=0,\ 1 \le x \le 3",
]


@pytest.mark.parametrize("source", BISECTION)
def test_bisection_halves_by_the_sign_of_f(source: str) -> None:
    doc = _solved(source, "bisection")
    f = _f(doc)
    x = next(iter(f.free_symbols))
    steps = [s for s in doc["steps"] if s["rule_id"] == "num.bisection_step"]
    assert steps
    table = doc["steps"][-2] if doc["steps"][-1]["rule_id"] == "num.root" else doc["steps"][-1]
    assert table["rule_id"] == "num.table"
    rows = _rows(table["after"])
    assert len(rows) == len(steps)
    lo, hi = rows[0][1], rows[0][2]
    sign_lo = sympy.sign(f.subs(x, sympy.Rational(str(lo))))
    for k, a, b, m, fm in rows:
        assert (a, b) == (lo, hi), k
        _check_rounding(m, (sympy.Rational(str(a)) + sympy.Rational(str(b))) / 2)
        true = f.subs(x, sympy.Rational(str(m)))
        if fm != 0:
            assert sympy.sign(true) == (1 if fm > 0 else -1)
        if sympy.sign(true) == sign_lo:
            lo = m
        else:
            hi = m
    _check_root(doc, f)


def _rows(latex: str) -> list[tuple[int, Fraction, Fraction, Fraction, Fraction]]:
    body = latex.split(r"\hline")[1].removesuffix(r"\end{array}")
    out = []
    for line in body.split(r"\\"):
        cells = [c.strip() for c in line.split("&")]
        n, *rest = cells
        a, b, m, fm = (_number(p(c)) for c in rest)
        out.append((int(n), a, b, m, fm))
    return out


def test_bisection_with_n_answers_the_last_midpoint() -> None:
    doc = _solved(r"x^3-2x-5=0,\ 2 \le x \le 3,\ n=4", "bisection")
    assert doc["answer"]["latex"] == "m_{4} = 2.0625"
    assert [s["rule_id"] for s in doc["steps"]] == [
        "num.bracket",
        *["num.bisection_step"] * 4,
        "num.table",
    ]


def test_an_exact_root_is_written_exactly() -> None:
    doc = _solved(r"x^2-4=0,\ 1 \le x \le 3", "bisection")
    assert doc["answer"]["latex"] == "x = 2"


# -- refusals -------------------------------------------------------------------------------------
REFUSALS = [
    (r"x^2+1=0,\ x_0=1", "newton", "iteration-derivative-zero"),
    (r"x^2+1=0", "newton", "iteration-no-start"),
    (r"x=2x+1,\ x_0=0", "fixed_point", "iteration-diverges"),
    (r"x=3.5x(1-x),\ x_0=0.5", "fixed_point", "iteration-no-convergence"),
    (r"x^2+1=0,\ 0 \le x \le 1", "bisection", "iteration-bracket-sign"),
    (r"\frac{1}{x}=0,\ -1 \le x \le 1", "bisection", "iteration-bracket-domain"),
    (r"x^2-4x+4=0,\ x_0=1", "newton", "iteration-no-root"),
    (r"x^3-2x-5=0", "secant_typo", "route-unknown-task"),
    (r"x^3-2x-5=0,\ x_0=2", "secant", "route-method-start"),
    (r"x^3-2x-5=0,\ 2 \le x \le 3", "newton", "route-method-start"),
    (r"x^3-2x-5=0,\ x_0=2", "bisection", "route-method-start"),
    (r"x^3-2x-5=0,\ x_0=2,\ x_1=3", "newton", "route-method-start"),
    (r"x^3-2x-5=0,\ x_1=3", "newton", "route-method-start"),
    (r"x^2=\cos x,\ x_0=1", "fixed_point", "route-method-fixed-point"),
    (r"x^3-2x-5=0,\ x_0=2,\ n=0", "newton", "route-method-iterations"),
    (r"x^3-2x-5=0,\ x_0=2,\ n=61", "newton", "route-method-iterations"),
    (r"x^3-2x-5=0,\ x_0=2,\ n=1.5", "newton", "route-method-iterations"),
    (r"x^3-ax=0,\ x_0=1", "newton", "route-method-unknown"),
    (r"x^3-2x-5=0,\ y_0=2", "newton", "route-method-form"),
    (r"x^3-2x-5=0,\ x^2=1", "newton", "route-method-form"),
    (r"x^3-2x-5=0,\ x_0=2", "auto", "route-method-task"),
    (r"x^3-2x-5=0,\ x_0=2", "solve", "route-method-task"),
]


@pytest.mark.parametrize(("source", "task", "key"), REFUSALS)
def test_methods_refuse_with_a_reason(source: str, task: str, key: str) -> None:
    doc = solve(source, task=task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key
    assert doc["error"] and doc["error"] != key  # a message for the reader


def test_the_method_inputs_are_read() -> None:
    problem = route(p(r"t^3-2t-5=0,\ t_0=2,\ n=3"), "newton")
    assert problem.kind == "iteration" and problem.variable == Sym("t")
    assert problem.iteration is not None
    assert problem.iteration.starts == (Fraction(2),)
    assert problem.iteration.count == 3
    problem = route(p(r"x^3-2x-5=0,\ 2 < x < 3"), "bisection")
    assert problem.iteration is not None and problem.iteration.bracket == (2, 3)
    with pytest.raises(RouteError):
        route(p(r"x^3-2x-5=0,\ 3 \le x \le 2"), "bisection")


# -- the verifier -----------------------------------------------------------------------------
X1 = Sym("x_1")
NEWTON_1 = Eq(X1, p(r"2-\frac{2^3-2\cdot 2-5}{3\cdot 2^2-2}"))
COS = Eq(X1, p(r"1-\frac{1-\cos 1}{1+\sin 1}"))  # SymPy: 0.750363867840244...


@pytest.mark.parametrize(
    ("before", "after", "status"),
    [
        (NEWTON_1, Eq(X1, Dec("2.1")), VStatus.PASSED),
        (NEWTON_1, Eq(X1, Dec("2.2")), VStatus.FAILED),
        (NEWTON_1, Approx(X1, Dec("2.10000000")), VStatus.PASSED),
        (NEWTON_1, Approx(X1, Dec("2.10000001")), VStatus.FAILED),
        (COS, Approx(X1, Dec("0.75036387")), VStatus.PASSED),
        (COS, Approx(X1, Dec("0.75036386")), VStatus.FAILED),
        (COS, Approx(X1, Dec("0.7503639")), VStatus.PASSED),
        (COS, Approx(X1, Dec("0.750364")), VStatus.PASSED),
        (COS, Approx(X1, Dec("0.750363")), VStatus.FAILED),
        (COS, Eq(X1, Dec("0.75036387")), None),  # not exact: no certificate
        (Eq(X1, Neg(Dec("1.5"))), Eq(X1, Dec("1.5")), VStatus.FAILED),
    ],
)
def test_a_value_step_is_recomputed(before: Expr, after: Expr, status: VStatus | None) -> None:
    found = value_step(before, after)
    assert (found.status if found else None) == status
    if status is not None:  # SymPy agrees
        exact = to_sympy(before.rhs) if isinstance(before, Eq) else None
        assert exact is not None
        d = to_sympy(after.rhs)  # type: ignore[attr-defined]
        places = after.rhs.text.split(".")[1] if isinstance(after.rhs, Dec) else ""
        close = abs(sympy.N(exact - d, 50)) <= sympy.Rational(1, 2 * 10 ** len(places))
        if isinstance(after, Eq):
            close = sympy.simplify(exact - d) == 0
        assert close == (status is VStatus.PASSED)


def test_a_statement_about_the_unknown_is_left_to_the_equations() -> None:
    assert value_step(Eq(X, p(r"\frac{4}{2}")), Eq(X, Int(2)), (X,)) is None


def test_a_table_lists_the_values_in_order() -> None:
    listed = Tuple(
        (Eq(Sym("x_0"), Int(2)), Eq(X1, Dec("2.1")), Approx(Sym("x_2"), Dec("2.09456812"))),
        Meta(hints=("bare",)),
    )
    rows = ((Int(0), Int(2)), (Int(1), Dec("2.1")), (Int(2), Dec("2.09456812")))
    table = Table((Sym("n"), Sym("x_n")), rows)
    found = value_step(listed, table)
    assert found is not None and found.status is VStatus.PASSED
    wrong = Table((Sym("n"), Sym("x_n")), (*rows[:2], (Int(2), Dec("2.09456813"))))
    found = value_step(listed, wrong)
    assert found is not None and found.status is VStatus.FAILED
    assert to_latex(table).startswith(r"\begin{array}{c|c} n & x_{n} \\ \hline 0 & 2")


@pytest.mark.parametrize(
    ("value", "accepted"),
    [("2.094551", True), ("2.094552", False), ("2.094550", False), ("2.09455", True)],
)
def test_the_root_is_certified_on_its_own(value: str, accepted: bool) -> None:
    goal = p("x^3-2x-5=0")
    d = Fraction(value)
    places = len(value.split(".")[1])
    h = Fraction(1, 2 * 10**places)
    lo, hi = (Dec(str(_decimal(q, places + 1))) for q in (d - h, d + h))
    before = And((goal, In(X, Interval(lo, hi, True, True))))
    found = same_solutions(before, Approx(X, Dec(value)), X, _compare, ())
    assert (found.status in {VStatus.PASSED, VStatus.NUMERIC}) == accepted
    # SymPy's root: 2.0945514815423265...
    root = sympy.nsolve(sympy.Symbol("x") ** 3 - 2 * sympy.Symbol("x") - 5, 2, prec=30)
    assert (abs(Fraction(str(root)) - d) <= h) == accepted


def _decimal(q: Fraction, places: int) -> str:
    n = q * 10**places
    assert n.denominator == 1
    digits = str(n.numerator).rjust(places + 1, "0")
    return f"{digits[:-places]}.{digits[-places:]}"


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Any:
    return equivalent(a, b, None, where)
