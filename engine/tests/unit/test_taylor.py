r"""Taylor series and polynomials (work package P5.5): the verifier's own
coefficients, wrong answers and wrong steps that it has to refuse, functions
without a Taylor series, notes, and the steps. The textbook list with
references is in ``test_taylor_list.py``."""

from __future__ import annotations

import random
from dataclasses import replace
from fractions import Fraction
from typing import Any

import mpmath
import pytest
import sympy

from incal.core.rules import Context
from incal.core.steps import Derivation, Step, VStatus
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Claim,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Pow,
    Sym,
    Table,
    Tuple,
)
from incal.ir.subst import substitute
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.pipeline import solve
from incal.present.messages import load_bundle
from incal.solvers.taylor.parts import coefficients_of
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.solve import solve_polynomial, solve_taylor
from incal.verify import intervals
from incal.verify.constants import logarithm, number_expr, of, power
from incal.verify.evaluate import mp_value
from incal.verify.local import NoSeriesError, coefficients
from incal.verify.taylor import Question, _Checker, _Numbers, verify_taylor

X = Sym("x")
GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def expr(latex: str) -> Expr:
    return parse_latex(latex).expr


def setting(f: str, a: str = "0") -> Setting:
    return Setting(expr(f), X, expr(a), Context(variable=X))


# -- the coefficients of the verifier --------------------------------------------------------------
@pytest.mark.parametrize(
    ("f", "a"),
    [
        (r"e^{\sin x}", "0"),
        (r"\ln(\cos x)", "0"),
        (r"\sqrt{1+\sin x}", "0"),
        (r"\frac{x}{e^x-1}", "0"),
        (r"\frac{\tan x-\sin x}{x^3}", "0"),
        (r"\frac{1}{\sin x}-\frac{1}{x}", "0"),
        (r"\arctan x", "1"),
        (r"\arcsin x", r"\frac{1}{2}"),
        (r"x^x", "1"),
        (r"\sin x", r"\frac{\pi}{3}"),
        (r"\tan x", r"\frac{\pi}{4}"),
        (r"\sqrt[3]{x}", "8"),
        (r"\operatorname{arsinh} x", "0"),
        (r"\tanh x", "0"),
        (r"\ln x", "e"),
        (r"\frac{1}{x^2+2x+5}", "1"),
        (r"(1+x)^{\frac{1}{x}}", "0"),
        (r"\operatorname{erf}(x)", "0"),
    ],
)
def test_the_coefficients_are_those_of_sympy(f: str, a: str) -> None:
    h = sympy.Symbol("h", positive=True)
    moved = to_sympy(expr(f)).subs(sympy.Symbol("x", real=True), to_sympy(expr(a)) + h)
    theirs = sympy.expand(sympy.series(moved, h, 0, 6).removeO())
    ours = coefficients(expr(f), X, expr(a), 5)
    with mpmath.workdps(40):
        for k, c in enumerate(ours):
            wanted = mpmath.mpf(str(theirs.coeff(h, k).evalf(40)))
            assert abs(c.value() - wanted) < mpmath.mpf(10) ** -35 * (1 + abs(wanted)), k


@pytest.mark.parametrize(
    ("f", "a", "reason"),
    [
        (r"\ln x", "0", "undefined"),
        (r"\frac{1}{x}", "0", "undefined"),
        (r"\frac{\cos x}{x^2}", "0", "undefined"),
        (r"\tan x", r"\frac{\pi}{2}", "undefined"),
        (r"\ln x", "-1", "undefined"),
        (r"\sqrt{x}", "-1", "undefined"),
        (r"\arcsin x", "2", "undefined"),
        (r"\sqrt{x}", "0", "not-smooth"),
        (r"|x|", "0", "not-smooth"),
        (r"x^2|x|", "0", "not-smooth"),
        (r"\sqrt[3]{x}", "0", "not-smooth"),
        (r"x^{\frac{7}{2}}", "0", "not-smooth"),
        (r"|\sin x|", r"\pi", "not-smooth"),
        (r"\sqrt{x^2}", "0", "not-smooth"),
        (r"\arcsin x", "1", "not-smooth"),
    ],
)
def test_functions_without_a_taylor_series(f: str, a: str, reason: str) -> None:
    """SymPy: the function has no finite limit there, or one of its derivatives
    has none that is the same from both sides."""
    with pytest.raises(NoSeriesError) as gone:
        coefficients(expr(f), X, expr(a), 5)
    assert gone.value.reason == reason
    source = f if a == "0" else rf"{f},\ x={a}"
    doc = solve(source, task="taylor")
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == f"taylor-{reason}"
    x, here = sympy.Symbol("x", real=True), to_sympy(expr(a))
    g = to_sympy(expr(f))
    orders = [g.diff(x, k) for k in range(5)]
    sides = [[sympy.limit(d, x, here, way) for way in ("-", "+")] for d in orders]
    fine = [p == q and p.is_finite and p.is_real for p, q in sides]
    assert fine[0] is (reason == "not-smooth") or a == "1"
    assert not all(fine)


# -- wrong answers ---------------------------------------------------------------------------------
def answer(f: str, series: str, terms: str, where: str) -> Expr:
    valid = (
        Claim("valid_everywhere", (X,))
        if where == "all"
        else Claim("valid_for", tuple(expr(w) for w in where.split(";")))
    )
    return Tuple((Claim("expansion", (expr(f), expr(series), expr(terms))), valid))


def judged(f: str, a: str, result: Expr, degree: int | None = None) -> VStatus:
    e = expr(f)
    d = Derivation(e, result, (), 1.0)
    return verify_taylor(d, Question(e, X, expr(a), "f", degree))[1].status


LN = (r"\ln(1+x)", "0")
LN_SERIES = r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1} x^n}{n}"
LN_TERMS = r"x-\frac{x^2}{2}+\frac{x^3}{3}-\frac{x^4}{4}"
EXP_TERMS = r"1+x+\frac{x^2}{2}+\frac{x^3}{6}"
GEOMETRIC = (r"\frac{1}{1-x}", "0")
FOLDED = r"-\sum_{n=0}^{\infty} \frac{(n-1)x^n}{n!}"
ROOTED = r"\sum_{n=0}^{\infty} \frac{(n+1)(x-1)^n}{n!}"

RIGHT = [
    (*LN, LN_SERIES, LN_TERMS, r"-1<x\le 1"),
    (r"e^x", "0", r"\sum_{n=0}^{\infty} \frac{x^n}{n!}", EXP_TERMS, "all"),
    (*GEOMETRIC, r"\sum_{n=0}^{\infty} x^n", "1+x+x^2+x^3", "-1<x<1"),
    (
        r"\frac{\sin x}{x}",
        "0",
        r"\sum_{n=0}^{\infty} \frac{(-1)^n x^{2n}}{(2n+1)!}",
        r"1-\frac{x^2}{6}",
        r"x\ne 0",
    ),
    (
        r"\sqrt{x}",
        "1",
        r"\sum_{n=0}^{\infty} \binom{\frac{1}{2}}{n}(x-1)^n",
        r"1+\frac{x-1}{2}",
        r"0\le x\le 2",
    ),
    (
        r"\frac{(x-2)e^x}{x-2}",
        "0",
        r"\sum_{n=0}^{\infty} \frac{x^n}{n!}",
        EXP_TERMS,
        r"x\ne 2",
    ),
]


@pytest.mark.parametrize(("f", "a", "series", "terms", "where"), RIGHT)
def test_a_right_answer_is_confirmed(f: str, a: str, series: str, terms: str, where: str) -> None:
    assert judged(f, a, answer(f, series, terms, where)) in GOOD


@pytest.mark.parametrize(
    ("f", "a", "series", "terms", "where"),
    [
        # the set of the numbers
        (*LN, LN_SERIES, LN_TERMS, r"-1\le x\le 1"),
        (*LN, LN_SERIES, LN_TERMS, r"-1<x<1"),
        (*LN, LN_SERIES, LN_TERMS, r"-2<x\le 1"),
        (*LN, LN_SERIES, LN_TERMS, r"-1<x\le 2"),
        (*LN, LN_SERIES, LN_TERMS, r"0<x\le 1"),
        (*LN, LN_SERIES, LN_TERMS, "all"),
        (*GEOMETRIC, r"\sum_{n=0}^{\infty} x^n", "1+x+x^2+x^3", r"-1\le x<1"),
        (*GEOMETRIC, r"\sum_{n=0}^{\infty} x^n", "1+x+x^2+x^3", r"-1<x\le 1"),
        (r"e^x", "0", r"\sum_{n=0}^{\infty} \frac{x^n}{n!}", EXP_TERMS, "-1<x<1"),
        (
            r"\frac{\sin x}{x}",
            "0",
            r"\sum_{n=0}^{\infty} \frac{(-1)^n x^{2n}}{(2n+1)!}",
            r"1-\frac{x^2}{6}",
            "all",
        ),
        (*RIGHT[4][:4], "0<x<2"),
        (*RIGHT[4][:4], r"-1\le x\le 3"),
        # the series
        (*LN, r"\sum_{n=1}^{\infty} \frac{(-1)^n x^n}{n}", LN_TERMS, r"-1<x\le 1"),
        (*LN, r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1} x^n}{n+1}", LN_TERMS, r"-1<x\le 1"),
        (*LN, r"\sum_{n=1}^{\infty} \frac{(-1)^{n+1} x^{n+1}}{n}", LN_TERMS, r"-1<x\le 1"),
        (*LN, r"\sum_{n=2}^{\infty} \frac{(-1)^{n+1} x^n}{n}", LN_TERMS, r"-1<x\le 1"),
        (*LN, r"\sum_{n=0}^{\infty} \frac{(-1)^{n+1} x^n}{n}", LN_TERMS, r"-1<x\le 1"),
        (*LN, rf"1+{LN_SERIES}", LN_TERMS, r"-1<x\le 1"),
        # equal up to x^{24}: the binomial coefficient is 0 for n < 25
        (*LN, rf"{LN_SERIES}+\sum_{{n=0}}^{{\infty}} \binom{{n}}{{25}} x^n", LN_TERMS, "-1<x<1"),
        (
            *GEOMETRIC,
            r"\sum_{n=0}^{\infty} \left(1+\binom{n}{25}\right) x^n",
            "1+x+x^2+x^3",
            "-1<x<1",
        ),
        # powers of the wrong centre
        (r"e^x", "1", r"\sum_{n=0}^{\infty} \frac{x^n}{n!}", EXP_TERMS, "all"),
        # the function is another one on a part of the set, or has no value there
        (r"e^{|x-1|-1}", "0", r"\sum_{n=0}^{\infty} \frac{(-1)^n x^n}{n!}", r"1-x", "all"),
        (r"|x-1|e^x", "0", FOLDED, r"1-\frac{x^2}{2}-\frac{x^3}{3}", "all"),
        (r"|x-1|e^x", "0", FOLDED, r"1-\frac{x^2}{2}-\frac{x^3}{3}", r"x\le \frac{101}{100}"),
        (r"(\sqrt{x})^2e^{x-1}", "1", ROOTED, r"1+2(x-1)", "all"),
        (r"\frac{(x-2)e^x}{x-2}", "0", r"\sum_{n=0}^{\infty} \frac{x^n}{n!}", EXP_TERMS, "all"),
        # the first terms
        (*LN, LN_SERIES, r"x-\frac{x^2}{2}+\frac{x^3}{3}+\frac{x^4}{4}", r"-1<x\le 1"),
        (*LN, LN_SERIES, r"x+\frac{x^3}{3}", r"-1<x\le 1"),
        (*LN, LN_SERIES, r"x-\frac{x^2}{2}+\frac{x^3}{3}-\frac{x^4}{4}+x^9", r"-1<x\le 1"),
    ],
)
def test_a_wrong_answer_is_not_confirmed(
    f: str, a: str, series: str, terms: str, where: str
) -> None:
    assert judged(f, a, answer(f, series, terms, where)) not in GOOD


@pytest.mark.parametrize(
    ("f", "a", "n", "right", "wrong"),
    [
        (r"\cos x", "0", 3, r"1-\frac{x^2}{2}", r"1+\frac{x^2}{2}"),
        (r"\cos x", "0", 3, r"1-\frac{x^2}{2}", r"1-\frac{x^2}{2}+\frac{x^4}{24}"),
        (r"\cos x", "0", 3, r"1-\frac{x^2}{2}", r"1-\frac{x^2}{2}+\frac{x^3}{10^{40}}"),
        (r"\cos x", "0", 4, r"1-\frac{x^2}{2}+\frac{x^4}{24}", r"1-\frac{x^2}{2}"),
        (r"\cos x", "0", 3, r"1-\frac{x^2}{2}", r"\cos x"),
        (r"\ln x", "1", 2, r"(x-1)-\frac{(x-1)^2}{2}", r"x-\frac{x^2}{2}"),
        (r"\sin x", r"\pi", 3, r"-(x-\pi)+\frac{(x-\pi)^3}{6}", r"-(x-\pi)-\frac{(x-\pi)^3}{6}"),
        (r"\tan x", "0", 5, r"x+\frac{x^3}{3}+\frac{2x^5}{15}", r"x+\frac{x^3}{3}+\frac{x^5}{15}"),
    ],
)
def test_polynomials(f: str, a: str, n: int, right: str, wrong: str) -> None:
    call = Apply(f"T_{n}", (X,))
    assert judged(f, a, Eq(call, expr(right)), n) in GOOD
    assert judged(f, a, Eq(call, expr(wrong)), n) not in GOOD


def changed(e: Expr) -> Expr:
    """The statement with a small mistake."""
    if isinstance(e, Eq):
        return Eq(e.lhs, changed(e.rhs))
    return Add((e, Frac(Pow(X, Int(2)), Int(977))))


@pytest.mark.parametrize(
    ("f", "a", "n"),
    [
        (r"\frac{1}{x^2-5x+6}", "0", None),
        (r"\ln\frac{1+x}{1-x}", "0", None),
        (r"\sin x", r"\frac{\pi}{4}", None),
        (r"\sin^2 x", "0", None),
        (r"\frac{1}{1+x+x^2}", "0", None),
        (r"\cos x", r"\frac{\pi}{3}", 3),
        (r"e^{\sin x}", "0", 5),
        (r"\sin x", "0", 5),
    ],
)
def test_every_step_with_a_mistake_is_refused(f: str, a: str, n: int | None) -> None:
    s = setting(f, a)
    found = solve_taylor(s, n)
    assert found is not None
    q = Question(s.f, X, s.a, "f", n)
    clean, status = verify_taylor(found.d, q)
    assert status.status in GOOD
    looked = 0
    for i, step in enumerate(found.d.steps):
        assert step_status(clean.steps[i]) in GOOD, step.rule_id
        if isinstance(step.after, (Tuple, Claim, Table, And, In)):
            continue
        bad = replace(step, after=changed(step.after))
        steps = (*found.d.steps[:i], bad, *found.d.steps[i + 1 :])
        again = verify_taylor(replace(found.d, steps=steps), q)[0]
        assert step_status(again.steps[i]) not in GOOD, step.rule_id
        looked += 1
    assert looked >= 1


def step_status(s: Step) -> VStatus:
    assert s.verification is not None
    return s.verification.status


# -- documents -------------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "latex", "note"),
    [
        (r"\cos x,\ n=4", r"T_{4}(x) = 1 - \frac{x^{2}}{2} + \frac{x^{4}}{24}", None),
        (r"g(t)=e^{2t},\ t=1,\ n=1", r"T_{1}(t) = e^{2} + 2e^{2}(t - 1)", None),
        (
            r"\tan x",
            r"T_{5}(x) = x + \frac{x^{3}}{3} + \frac{2x^{5}}{15}",
            "taylor-no-general-term",
        ),
        (r"|x|,\ x=2", r"T_{5}(x) = 2 + (x - 2)", "taylor-absolute"),
        (r"\frac{\sin x}{x},\ n=2", r"T_{2}(x) = 1 - \frac{x^{2}}{6}", "taylor-hole"),
        (r"\sin x,\ n=0", r"T_{0}(x) = 0", None),
        (
            r"f(x)=x^3,\ x=1",
            r"x^{3} = 1 + 3(x - 1) + 3(x - 1)^{2} + (x - 1)^{3};\ \text{for all } x",
            None,
        ),
    ],
)
def test_the_answer_and_its_note(source: str, latex: str, note: str | None) -> None:
    doc = solve(source, task="taylor")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == latex
    assert doc["answer"].get("note_key") == note
    if note is not None:
        assert doc["answer"]["note"]


def rules(steps: list[Any]) -> list[str]:
    return [s["rule_id"] for s in steps]


def test_a_polynomial_is_found_from_the_derivatives() -> None:
    doc = solve(r"\ln x,\ x=1,\ n=3", task="taylor")
    assert rules(doc["steps"]) == [
        "taylor.formula",
        "taylor.derivatives",
        "taylor.put_in",
        "taylor.coefficients",
    ]
    table = doc["steps"][1]
    assert [c["rule_id"] for c in table["children"]] == ["taylor.derivative"] * 3
    assert r"f'''(x)" in table["after"]


@pytest.mark.parametrize("source", [r"g(t)=\ln t,\ t=1,\ n=3", r"g(t)=e^t", r"g(t)=\sin t"])
def test_the_texts_use_the_name_of_the_function(source: str) -> None:
    doc = solve(source, task="taylor")
    assert doc["status"] == "full_steps"
    text = " ".join(s["explanation"] + s["after"] for s in doc["steps"])
    assert "g^{(" in text
    assert "f^{(" not in text
    assert "f(" not in text


def test_a_series_is_found_from_a_known_one() -> None:
    doc = solve(r"x e^{-x^2}", task="taylor")
    assert "taylor.known" in rules(doc["steps"])
    assert doc["answer"] is not None
    assert r"\text{for all } x" in doc["answer"]["latex"]


def test_every_message_of_a_solution_has_a_text() -> None:
    bundle = load_bundle("en")
    keys = [k for k in bundle.messages if k.startswith("taylor-") and not k.endswith(".title")]
    assert len(keys) > 40
    texts = [
        r"\frac{x}{1-x-x^2}",
        r"\arctan(2x)",
        r"\ln(x^2+4)",
        r"\sin^3 x",
        r"\sqrt{x},\ x=4",
        r"(1+x)^{\frac{1}{x}}",
    ]
    for source in texts:
        doc = solve(source, task="taylor")
        assert doc["status"] == "full_steps"
        stack = list(doc["steps"])
        while stack:
            s = stack.pop()
            stack += s.get("children") or []
            assert s["title"]
            assert s["explanation"]
            assert "{" not in s["title"]


def test_the_polynomial_of_a_function_without_a_general_term() -> None:
    found = solve_polynomial(setting(r"\sqrt{\cos x}"), 4)
    assert found is not None
    _, status = verify_taylor(found.d, Question(expr(r"\sqrt{\cos x}"), X, Int(0), "f", 4))
    assert status.status in GOOD


# -- numbers used by the verifier ------------------------------------------------------------------
@pytest.mark.parametrize(
    ("fn", "theirs"),
    [
        ("erf", mpmath.erf),
        ("erfc", mpmath.erfc),
        ("erfi", mpmath.erfi),
        ("Si", mpmath.si),
        ("Shi", mpmath.shi),
    ],
)
def test_the_enclosures_of_integral_functions(fn: str, theirs: Any) -> None:
    r = random.Random(17)
    tiny = mpmath.mpf(10) ** -30
    looked = 0
    with mpmath.workdps(60), intervals.precision():
        for _ in range(60):
            a = Fraction(r.randint(-8000, 8000), 1000)
            width = Fraction(r.choice([0, 0, 1, 50, 500]), 1000)
            try:
                found = intervals.enclose(Apply(fn, (X,)), X, intervals.box(a, a + width))
            except intervals.UnsupportedError:
                continue
            low, high = mpmath.mpf(found.a), mpmath.mpf(found.b)
            for part in (Fraction(0), Fraction(1, 3), Fraction(1)):
                v = a + width * part
                value = theirs(mpmath.mpf(v.numerator) / v.denominator)
                room = tiny * mpmath.mpf(10) ** -20 * (1 + abs(value))
                assert low - room <= value <= high + room, (a, width, part)
                looked += 1
    assert looked > 100


def test_powers_and_logarithms_of_square_roots() -> None:
    r = random.Random(3)

    def root() -> Any:
        q = Fraction(r.randint(1, 40), r.randint(1, 9))
        size = Fraction(r.choice([-3, -2, -1, 1, 2, 5]), r.randint(1, 4))
        return power(of(q), Fraction(1, 2)).scaled(size)

    zero = of(Fraction(0))
    with mpmath.workdps(60):
        small = mpmath.mpf(10) ** -50
        for _ in range(150):
            c = root() + root()
            if c == zero:
                continue
            for k in (-3, -2, -1, 2, 3):
                p = power(c, Fraction(k))
                assert abs(p.value() - c.value() ** k) < abs(p.value()) * small
                written = mp_value(number_expr(p), {})
                assert written is not None
                assert abs(written - p.value()) < (1 + abs(p.value())) * small
            if c.value() > 0:
                one = logarithm(c)
                assert abs(one.value() - mpmath.log(c.value())) < small
                assert logarithm(power(c, Fraction(-1))) + one == zero


# -- long functions, part by part ------------------------------------------------------------------
def test_a_long_product_is_expanded_part_by_part() -> None:
    doc = solve(r"\frac{\ln(3-x)}{1-x},\ x=-1,\ n=5", task="taylor")
    assert doc["status"] == "full_steps"
    assert rules(doc["steps"]) == ["taylor.parts", "taylor.combine"]
    parts = doc["steps"][0]["children"]
    assert [p["before"] for p in parts] == [r"g(x) = \frac{1}{1 - x}", r"h(x) = \ln(3 - x)"]
    assert all(p["children"] for p in parts)


@pytest.mark.parametrize("wrong", ["polynomial", "listed", "part"])
def test_a_mistake_in_a_part_is_refused(wrong: str) -> None:
    s = setting(r"\frac{\ln(3-x)}{1-x}", "-1")
    q = Question(s.f, X, s.a, "f", 5)
    found = solve_polynomial(s, 5)
    assert found is not None
    clean = verify_taylor(found.d, q)[0]
    parts, last = found.d.steps
    assert all(step_status(p) in GOOD for p in clean.steps[0].children)
    if wrong == "part":
        first = parts.children[0]
        assert isinstance(first.after, Eq)
        assert isinstance(first.after.rhs, Add)
        less = Add((*first.after.rhs.terms[1:],))
        bad = replace(first, after=Eq(first.after.lhs, less))
        again = replace(parts, children=(bad, *parts.children[1:]))
        checked = verify_taylor(replace(found.d, steps=(again, last)), q)[0]
        assert step_status(checked.steps[0].children[0]) not in GOOD
    elif wrong == "listed":
        assert isinstance(parts.after, Tuple)
        one, two = parts.after.items
        assert isinstance(one, Eq)
        assert isinstance(two, Eq)
        again = replace(parts, after=Tuple((Eq(one.lhs, two.rhs), two), parts.after.meta))
        checked = verify_taylor(replace(found.d, steps=(again, last)), q)[0]
        assert step_status(checked.steps[0]) not in GOOD
    else:
        result = changed(last.after)
        checked, answer_status = verify_taylor(
            replace(found.d, result=result, steps=(parts, replace(last, after=result))), q
        )
        assert step_status(checked.steps[1]) not in GOOD
        assert answer_status.status not in GOOD


@pytest.mark.parametrize(
    ("e", "coefficients_"),
    [
        (r"2-3(x-1)+\frac{(x-1)^3}{6}", ["2", "-3", "0", r"\frac{1}{6}"]),
        (r"-\frac{\pi^3(x-1)^2}{4}", ["0", "0", r"-\frac{\pi^3}{4}", "0"]),
        (r"x-1", ["0", "1", "0", "0"]),
        (r"\ln 2", [r"\ln 2", "0", "0", "0"]),
        (r"(x-1)^4", None),
        (r"(x-1)+(x-1)", None),
    ],
)
def test_reading_a_polynomial(e: str, coefficients_: list[str] | None) -> None:
    power = setting("x", "1").power
    found = coefficients_of(substitute(expr(e), {expr("x-1"): power}), power, 3)
    assert found == (None if coefficients_ is None else tuple(expr(c) for c in coefficients_))


# -- long division, high powers, and what counts as a proof ----------------------------------------
@pytest.mark.parametrize(
    ("f", "a", "n"),
    [
        (r"\frac{1}{1+x+x^3}", "0", 7),
        (r"\frac{x+2}{x^3+x+1}", "1", 3),
        (r"\frac{1}{x^{12}-3x^5+7x-11}", "0", 5),
        (r"\frac{x-1}{x^2-x-3}", "0", 20),
        (r"\frac{1}{1-x-x^2}", "0", 8),
        (r"\frac{x^2}{1+x+x^3}+\frac{1}{2-x^3-x}", "0", 6),
    ],
)
def test_quotients_of_polynomials_by_division(f: str, a: str, n: int) -> None:
    found = solve_polynomial(setting(f, a), n)
    assert found is not None
    assert any(s.rule_id == "taylor.division" for s in found.d.steps)
    d, whole = verify_taylor(found.d, Question(expr(f), X, expr(a), degree=n))
    assert whole.status is VStatus.PASSED
    # T is the only polynomial of degree n or less for which (x-a)^{n+1}
    # divides T q - p, when f = p/q
    x = sympy.Symbol("x", real=True)
    top, below = sympy.fraction(sympy.together(to_sympy(expr(f))))
    assert isinstance(d.result, Eq)
    ours = sympy.Poly(to_sympy(d.result.rhs), x)
    assert ours.degree() <= n
    left = ours * sympy.Poly(below, x) - sympy.Poly(top, x)
    assert left.rem(sympy.Poly((x - to_sympy(expr(a))) ** (n + 1), x)).is_zero


def test_every_line_of_a_division_is_checked_to_its_last_power() -> None:
    f = r"\frac{x-1}{x^2-x-3}"
    found = solve_polynomial(setting(f), 20)
    assert found is not None
    steps = list(found.d.steps)
    at = next(i for i, s in enumerate(steps) if s.rule_id == "taylor.division")
    table = steps[at].after
    assert isinstance(table, Table)
    lines = [*table.header, *(row[0] for row in table.rows)]
    assert len(lines) == 21
    for i in (0, 10, 20):
        line = lines[i]
        assert isinstance(line, Eq)
        assert isinstance(line.rhs, Add)
        last = line.rhs.terms[-1]
        wrong = Eq(line.lhs, Add((*line.rhs.terms[:-1], Add((last, Pow(X, Int(i + 2)))))))
        rows = [*lines[:i], wrong, *lines[i + 1 :]]
        bad = replace(steps[at], after=Table((rows[0],), tuple((r,) for r in rows[1:]), table.meta))
        d = replace(found.d, steps=(*steps[:at], bad, *steps[at + 1 :]))
        checked, _ = verify_taylor(d, Question(expr(f), X, Int(0), degree=20))
        verification = checked.steps[at].verification
        assert verification is not None
        assert verification.status is VStatus.FAILED, i


@pytest.mark.parametrize(
    ("f", "coefficient_of", "is_"),
    [
        (r"(1+x)^{100000}", 3, "166661666700000"),
        (r"\frac{1}{(1-x)^{500}}", 2, "125250"),
        (r"\sqrt[1000]{1+x}", 2, "-999/2000000"),
        (r"(1+x)^{1000}", 5, "8250291250200"),
    ],
)
def test_high_powers(f: str, coefficient_of: int, is_: str) -> None:
    """The numbers are SymPy's ``binomial(r, k)``, up to a sign."""
    ours = coefficients(expr(f), X, Int(0), coefficient_of)[coefficient_of]
    exponents = {
        r"(1+x)^{100000}": sympy.Integer(100000),
        r"\frac{1}{(1-x)^{500}}": sympy.Integer(-500),
        r"\sqrt[1000]{1+x}": sympy.Rational(1, 1000),
        r"(1+x)^{1000}": sympy.Integer(1000),
    }
    theirs = sympy.expand_func(sympy.binomial(exponents[f], coefficient_of))
    assert abs(sympy.nsimplify(theirs)) == abs(sympy.Rational(is_))
    assert ours == of(Fraction(is_))
    assert solve(f, task="taylor")["status"] == "full_steps"


@pytest.mark.parametrize(
    ("source", "latex"),
    [
        (r"\sin(x^{20}0)", "T_{5}(x) = 0"),
        (r"\cos(10\pi 0x)", "T_{5}(x) = 1"),
        (r"x^{0\pi}", "T_{5}(x) = 1"),
        (r"\frac{0}{x}", r"\frac{0}{x} = 0;\ \text{for } x \neq 0"),
    ],
)
def test_factors_that_are_0(source: str, latex: str) -> None:
    doc = solve(source, task="taylor")
    assert doc["answer"] is not None
    assert doc["answer"]["latex"] == latex


def test_a_series_that_begins_late() -> None:
    """The first terms are found, and the coefficients that are compared are
    not only the zeros in front."""
    doc = solve(r"x^{100}\ln(1+x)", task="taylor")
    assert doc["answer"] is not None
    assert r"= x^{101} - \frac{x^{102}}{2} + \frac{x^{103}}{3}" in doc["answer"]["latex"]
    numbers = _Numbers(Question(expr("x^{100}e^x"), X, Int(0)), of(Fraction(0)))
    assert numbers.equal(expr("x^{100}e^x"), expr("x^{101}e^x")).status is VStatus.FAILED
    assert numbers.equal(expr("x^{100}e^x"), expr("x^{100}e^x+x^{105}")).status is VStatus.FAILED


def test_equal_first_coefficients_are_not_a_proof() -> None:
    checker = _Checker(
        Question(expr("e^x"), X, Int(0)),
        _Numbers(Question(expr("e^x"), X, Int(0)), of(Fraction(0))),
    )
    near = checker.statement(Eq(expr("e^x"), expr("e^x+x^{40}e^x")))
    assert near.status is not VStatus.PASSED
    same = checker.statement(Eq(expr("(1+x^{15})(1-x^{15})"), expr("1-x^{30}")))
    assert same.status is VStatus.PASSED
    other = checker.statement(Eq(expr("(1+x^{15})(1-x^{15})"), expr("1-x^{31}")))
    assert other.status is VStatus.FAILED
