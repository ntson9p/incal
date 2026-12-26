"""Reading and printing transforms, step functions, impulses and functions in pieces
(ADR-0021 §1-§3)."""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest

from incal.ir.nodes import Apply, Claim, Int, Piecewise, Sym, Transform
from incal.ir.subst import free_letters, substitute
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.router import RouteError, route
from incal.verify.evaluate import exact_value, mp_value

T, S = Sym("t"), Sym("s")


# -- transforms ----------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "kind", "var", "target"),
    [
        (r"\mathcal{L}\{\sin 2t\}", "laplace", "t", "s"),
        (r"\mathcal{L}\left\{\sin 2t\right\}(s)", "laplace", "t", "s"),
        (r"\mathscr{L}\{t\}(p)", "laplace", "t", "p"),
        (r"\mathcal L\{t\}", "laplace", "t", "s"),
        (r"\mathcal{L}[t]", "laplace", "t", "s"),
        (r"\mathcal{L}(t)", "laplace", "t", "s"),
        (r"\mathcal{L}_{t}\{e^{xt}\}(s)", "laplace", "t", "s"),
        (r"L\{t\}", "laplace", "t", "s"),
        (r"\mathcal{L}\{x^2\}", "laplace", "x", "s"),
        (r"\mathcal{L}\{x''+x\}", "laplace", "t", "s"),
        (r"\mathcal{L}\{s t\}", "laplace", "t", "p"),
        (r"\mathcal{L}^{-1}\left\{\frac{1}{s^2+1}\right\}", "inverse_laplace", "s", "t"),
        (r"\mathcal{L}^{-1}\{\frac{1}{p}\}", "inverse_laplace", "p", "t"),
        (r"\mathcal{L}^{-1}\{\frac{1}{s}\}(x)", "inverse_laplace", "s", "x"),
        (r"L^{-1}\{\frac{1}{s}\}", "inverse_laplace", "s", "t"),
    ],
)
def test_transforms_are_read_with_their_letters(
    source: str, kind: str, var: str, target: str
) -> None:
    e = parse_latex(source).expr
    assert isinstance(e, Transform)
    assert (e.kind, e.var, e.target) == (kind, Sym(var), Sym(target))


ROUND_TRIPS = [
    r"\mathcal{L}\{t^{2}e^{3t}\}",
    r"\mathcal{L}\{\sin t\}(s + 1)",
    r"\mathcal{L}\{t\}(p)",
    r"\mathcal{L}^{-1}\left\{\frac{1}{s^{2} + 4}\right\}",
    r"\mathcal{L}\{(t - 2)u(t - 2)\}",
    r"\mathcal{L}\{u_{2}(t)\sin t\}",
    r"\mathcal{L}\{u_{2\pi}(t)\}",
    r"\mathcal{L}\{u_{c}(t)f(t - c)\}",
    r"\mathcal{L}\{H(t - 1)\}",
    r"\mathcal{L}\{\theta(t - 1)\}",
    r"\mathcal{L}\{\mathcal{U}(t - 1)\}",
    r"\mathcal{L}\{\delta(t - 3)\}",
    r"\mathcal{L}\{\delta''(t)\}",
    r"\mathcal{L}\{\delta^{(4)}(t - 1)\}",
    r"\mathcal{L}\{y'' + 3y' + 2y\}",
    r"\mathcal{L}\{f\}",
    r"\mathcal{L}\{f''(t)\}",
    r"\mathcal{L}^{-1}\{Y(s)\}",
    r"\mathcal{L}\left\{\int_{0}^{t} f(\tau)\,d\tau\right\}",
    r"F(s) = \mathcal{L}\{t\}",
    r"\mathcal{L}\{t^{n}\},\ n > -1",
    r"\mathcal{L}\left\{\begin{cases} t & 0 \le t < 2 \\ 0 & t \ge 2 \end{cases}\right\}",
    r"f(t) = \begin{cases} t & t < 2 \text{ or } t > 5 \\ 5 & \text{otherwise} \end{cases}",
    r"\frac{dy}{dt} + y = 5u_{2}(t)",
]


@pytest.mark.parametrize("source", ROUND_TRIPS)
def test_what_is_printed_is_read_back(source: str) -> None:
    e = parse_latex(source).expr
    assert to_latex(e) == source
    assert parse_latex(to_latex(e)).expr == e


def test_the_letters_inside_a_transform_are_bound() -> None:
    e = parse_latex(r"\mathcal{L}\{\sin at\}").expr
    assert set(free_letters(e)) == {Sym("a"), S}
    assert to_latex(substitute(e, {S: Int(3)})) == r"\mathcal{L}\{\sin(at)\}(3)"
    assert substitute(e, {T: Int(3)}) == e


def test_text_forms() -> None:
    e = parse_latex(r"\mathcal{L}\{\delta'(t-1)+\mathcal{U}(t-2)\}").expr
    assert to_text(e) == "laplace(delta^(1)(t - 1) + U(t - 2), t, s)"
    pieces = parse_latex(r"\begin{cases} t & t<2 \\ 0 & \text{otherwise} \end{cases}").expr
    assert to_text(pieces) == "piecewise(t for t < 2; 0 otherwise)"


# -- step functions and impulses -------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "count"),
    [
        (r"\mathcal{L}\{u(t-2)\}", 1),
        (r"\mathcal{L}\{u(t)-u(t-1)\}", 2),
        (r"\mathcal{L}\{\sin t\,u(t-\pi)\}", 1),
        (r"\mathcal{L}\{\sin t u(t-\pi)\}", 1),
        (r"\mathcal{L}\{u(t-1)^2\}", 1),
        (r"y''+y=u(t-2)", 1),
        (r"y'=u(x-1)", 1),
        (r"y''+y=u_3(t)", 1),
        (r"i''+i=u(t)", 1),
        (r"y''+uy=u(t-1)", 0),  # u is a number here
        (r"u''+u=0", 0),
        (r"u''+u(t)=0", 0),
        (r"y'=u(3-y)", 0),
        (r"y'=H(3-y)", 0),
        (r"5u(t-2)=1", 0),
        (r"\int_0^1 u(t-2)\,dt", 0),
        (r"\mathcal{L}^{-1}\{u(s-1)\}", 0),
        (r"\mathcal{L}\{u\}", 0),
    ],
)
def test_where_a_letter_is_the_unit_step_function(source: str, count: int) -> None:
    parsed = parse_latex(source)
    found = [n for _, n in parsed.expr.walk() if isinstance(n, Apply) and n.fn == "step"]
    assert len(found) == count
    assert ("unit-step" in [a.id for a in parsed.assumptions]) == (count > 0)


@pytest.mark.parametrize(
    ("source", "count"),
    [
        (r"\mathcal{L}\{\delta(t-3)\}", 1),
        (r"\mathcal{L}\{\delta'(t)\}", 1),
        (r"y''+y=\delta(t-\pi)-\delta(t-2\pi)", 2),
        (r"y''+y=\delta'(t)", 1),
        (r"\delta''+\delta=0", 0),
        (r"\delta''(t)+\delta(t)=0", 0),
        (r"y''+2\delta y'=\delta(t)", 0),
    ],
)
def test_where_delta_is_the_unit_impulse(source: str, count: int) -> None:
    e = parse_latex(source).expr
    found = [n for _, n in e.walk() if isinstance(n, Apply) and n.fn == "impulse"]
    assert len(found) == count


def test_the_reading_as_a_product_can_be_chosen() -> None:
    parsed = parse_latex(r"y'+y=u(t-2)", {"unit-step": "product"})
    assert [(a.id, a.chosen) for a in parsed.assumptions] == [("unit-step", "product")]
    assert not any(isinstance(n, Apply) and n.fn == "step" for _, n in parsed.expr.walk())


def test_a_task_makes_the_letters_known() -> None:
    e = parse_latex("t^2u(t-2)", task="laplace").expr
    assert any(isinstance(n, Apply) and n.fn == "step" for _, n in e.walk())
    assert not any(isinstance(n, Apply) for _, n in parse_latex("t^2u(t-2)").expr.walk())


TWO_PIECES = r"\mathcal{L}\left\{\begin{cases} t & t<2 \\ 7 & \text{otherwise}\end{cases}\right\}"


@pytest.mark.parametrize(
    ("source", "at", "value"),
    [
        (r"\mathcal{L}\{u(t-2)\}", 2, 1),
        (r"\mathcal{L}\{u(t-2)\}", 1, 0),
        (r"\mathcal{L}\{(t-1)u(t-2)\}", 5, 4),
        (
            r"\mathcal{L}\left\{\begin{cases} t & t<2 \\ 7 & \text{otherwise}\end{cases}\right\}",
            1,
            1,
        ),
        (
            r"\mathcal{L}\left\{\begin{cases} t & t<2 \\ 7 & \text{otherwise}\end{cases}\right\}",
            2,
            7,
        ),
        (r"\mathcal{L}\left\{\begin{cases} t & t<2 \\ 7 & 3<t<4\end{cases}\right\}", 2, None),
    ],
)
def test_values_of_steps_and_pieces(source: str, at: int, value: int | None) -> None:
    e = parse_latex(source).expr
    assert isinstance(e, Transform)
    exact = exact_value(e.expr, {T: Fraction(at)})
    assert exact == value
    number = mp_value(e.expr, {T: mpmath.mpf(at)})
    assert number == value


# -- functions in pieces -----------------------------------------------------------------
@pytest.mark.parametrize(
    "source",
    [
        r"\begin{cases} t & t<2 \\ 0 & t\ge 2 \end{cases}",
        r"\begin{cases} t, & t<2, \\ 0, & t\ge 2. \end{cases}",
        r"\begin{cases} t, & \text{if } t<2 \\ 0, & \text{if } t\ge 2 \end{cases}",
        r"\begin{cases} t \text{ if } t<2 \\ 0 \text{ if } t\ge 2 \end{cases}",
        r"\begin{cases} t, & \text{for } t<2 \\[4pt] 0, & t\ge 2 \end{cases}",
        r"\begin{dcases} t & t<2 \\ 0 & t\ge 2 \\ \end{dcases}",
        r"\left\{\begin{array}{ll} t, & t<2 \\ 0, & t\ge 2 \end{array}\right.",
        r"\left\{\begin{array}{ll} t, & \mbox{if } t<2 \\ 0, "
        r"& \mbox{if } t\ge 2 \end{array}\right.",
    ],
)
def test_forms_of_functions_in_pieces(source: str) -> None:
    e = parse_latex(source).expr
    assert to_latex(e) == r"\begin{cases} t & t < 2 \\ 0 & t \ge 2 \end{cases}"


@pytest.mark.parametrize("words", ["otherwise", "else", "elsewhere", "for all other } t \\text{ "])
def test_the_last_piece(words: str) -> None:
    e = parse_latex(rf"\begin{{cases}} t & t<2 \\ 0 & \text{{{words}}} \end{{cases}}").expr
    assert isinstance(e, Piecewise)
    assert e.pieces[-1] == (Int(0), Claim("otherwise", ()))


@pytest.mark.parametrize(
    ("source", "key"),
    [
        (r"\mathcal{L}", "parse-transform-form"),
        (r"\mathcal{L}^2\{t\}", "parse-transform-form"),
        (r"\mathcal{L}_2\{t\}", "parse-transform-form"),
        (r"\mathcal{L}\{t", "parse-unclosed-bracket"),
        (r"\mathcal{L}\{\}", "parse-empty-group"),
        (r"\mathcal{F}\{f(t)\}", "parse-unsupported"),
        (r"\mathcal{Z}\{f(t)\}", "parse-unsupported"),
        (r"\mathcal{C}\{t\}", "parse-unknown-command"),
        (r"\mathcal{L}\{\mathcal{U}\}", "parse-missing-operand"),
        (r"\{t\}", "parse-unsupported"),
        (r"1+\begin{cases} x=1 \\ y=2 \end{cases}", "parse-unsupported"),
        (r"\begin{cases} t & t<2 \\ 0 & \text{perhaps } t>2 \end{cases}", "parse-piece-form"),
        (r"\begin{cases} t & t<2 & t>1 \\ 0 & t>2 \end{cases}", "parse-system-cell"),
        (r"\begin{cases} t & \equiv 2 \\ 0 & t>2 \end{cases}", "parse-system-cell"),
    ],
)
def test_malformed_input_is_named(source: str, key: str) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(source)
    assert err.value.key == key


# -- routing -------------------------------------------------------------------------------
@pytest.mark.parametrize(
    ("source", "task", "goal", "lhs"),
    [
        (r"\mathcal{L}\{t\}", "auto", r"\mathcal{L}\{t\}", None),
        (r"\mathcal{L}\{t\}", "laplace", r"\mathcal{L}\{t\}", None),
        (r"F(s)=\mathcal{L}\{t\}", "auto", r"\mathcal{L}\{t\}", "F(s)"),
        (r"t^2", "laplace", r"\mathcal{L}\{t^{2}\}", None),
        (r"f(t)=t^2", "laplace", r"\mathcal{L}\{t^{2}\}", None),
        (r"x^2", "laplace", r"\mathcal{L}\{x^{2}\}", None),
        (r"\frac{1}{s}", "inverse_laplace", r"\mathcal{L}^{-1}\left\{\frac{1}{s}\right\}", None),
        (
            r"Y(s)=\frac{1}{s}",
            "inverse_laplace",
            r"\mathcal{L}^{-1}\left\{\frac{1}{s}\right\}",
            None,
        ),
        (
            r"\mathcal{L}\{y\}=\frac{1}{s}",
            "auto",
            r"\mathcal{L}^{-1}\left\{\frac{1}{s}\right\}",
            "y",
        ),
        (r"\mathcal{L}\{f(t)\},\ f(t)=t^2", "auto", r"\mathcal{L}\{t^{2}\}", None),
        (
            r"\mathcal{L}\{f(t-2)u(t-2)\},\ f(t)=t^2",
            "auto",
            r"\mathcal{L}\{(t - 2)^{2}u(t - 2)\}",
            None,
        ),
    ],
)
def test_what_a_transform_asks_for(source: str, task: str, goal: str, lhs: str | None) -> None:
    p = route(parse_latex(source, task=task).expr, task)
    assert p.kind == "transform"
    assert to_latex(p.goal) == goal
    if lhs is not None:
        assert p.answer_lhs is not None
    assert (p.answer_lhs is None) == (lhs is None)


def test_a_period_and_conditions() -> None:
    p = route(parse_latex(r"\mathcal{L}\{f(t)\},\ f(t)=t,\ f(t+2)=f(t)").expr)
    assert p.period == Int(2)
    q = route(parse_latex(r"\mathcal{L}\{e^{at}\},\ a>0").expr)
    assert [to_latex(c) for c in q.given] == ["a > 0"]


@pytest.mark.parametrize(
    ("source", "task", "key"),
    [
        (r"\mathcal{L}\{t\}+1", "auto", "route-transform-form"),
        (r"\mathcal{L}\{t\},\ x+y", "auto", "route-transform-form"),
        (r"\mathcal{L}\{t\}", "integrate", "route-transform-task"),
        (r"\mathcal{L}\{t\}", "inverse_laplace", "route-transform-twice"),
        (r"\mathcal{L}\{\mathcal{L}\{t\}\}", "auto", "route-transform-inside"),
        (r"\mathcal{L}\{it\}", "auto", "route-transform-real"),
        (r"\mathcal{L}\{tf(t)\},\ f(t)=t,\ f(t+2)=f(t)", "auto", "route-transform-period"),
        (r"\mathcal{L}\{e^{at}\},\ t>0", "auto", "route-conditions-variable"),
        (r"\begin{cases} t & t<2 \\ 0 & t\ge 2 \end{cases}", "auto", "route-pieces-later"),
        (r"\begin{cases} t & t<2 \\ 0 & t\ge 2 \end{cases}", "integrate", "route-pieces-later"),
        (r"\begin{cases} t & t<2 \\ 0 & t\ge 2 \end{cases}", "differentiate", "route-pieces-later"),
        (r"x=1", "laplace", "route-transform-form"),
    ],
)
def test_what_is_refused(source: str, task: str, key: str) -> None:
    with pytest.raises(RouteError) as err:
        route(parse_latex(source, task=task).expr, task)
    assert err.value.key == key
    doc = solve(source, task)
    assert doc["status"] == "unsolved"
    assert doc["error_key"] == key
