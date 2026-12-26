"""The certificate of Laplace transforms (ADR-0021 §4). Expected values come from the
defining integral, computed with mpmath; wrong claims must fail."""

from __future__ import annotations

import mpmath
import pytest

from incal.core.steps import VStatus
from incal.ir.nodes import Expr, Int, Sym, Transform, Tuple
from incal.parse import parse_latex
from incal.verify.evaluate import mp_value
from incal.verify.transform_terms import NotIntegrableError, UnsupportedError, image
from incal.verify.transforms import Answer, Checker, Question, check_answer, growth

T, S = Sym("t"), Sym("s")
GOOD = (VStatus.PASSED, VStatus.NUMERIC)


def read(source: str, task: str = "") -> Expr:
    return parse_latex(source, task=task).expr


def function(source: str) -> Expr:
    e = read(rf"\mathcal{{L}}\{{{source}\}}")
    assert isinstance(e, Transform)
    return e.expr


# -- the own table ---------------------------------------------------------------------
FUNCTIONS = [
    ("1", "0"),
    ("t^3e^{-2t}", "-2"),
    (r"t^2\sin 3t", "0"),
    (r"te^{2t}\cos 3t", "2"),
    (r"\sin^2 t", "0"),
    (r"\cos^3 2t", "0"),
    (r"\sin 2t\cos 3t", "0"),
    (r"\sin(2t+\frac{\pi}{4})", "0"),
    (r"\cosh 2t", "2"),
    (r"e^{-t}\sinh 3t", "2"),
    (r"\sqrt{t}", "0"),
    (r"\frac{1}{\sqrt{t}}", "0"),
    (r"t^{3/2}e^{t}", "1"),
    (r"t^{\sqrt 2}", "0"),
    (r"\frac{\sin t}{t}", "0"),
    (r"\frac{1-\cos t}{t}", "0"),
    (r"\frac{1-\cos t}{t^2}", "0"),
    (r"\frac{\sin^2 t}{t^2}", "0"),
    # sums of 1/t^2 and 1/t: a constant is in the transform
    (r"\frac{\sin t-t\cos t}{t^2}", "0"),
    (r"\frac{e^{-t}-e^{-3t}-2te^{-2t}}{t^2}", "-1"),
    (r"\frac{e^{-t}-1+t}{t^2}", "0"),
    (r"\frac{t-\sin t}{t^3}", "0"),
    (r"\frac{2-2\cos t-t\sin t}{t^3}", "0"),
    (r"\frac{e^{-t}-e^{-3t}}{t}", "-1"),
    (r"\frac{1-e^{-t}}{t^{3/2}}", "0"),
    (r"\frac{\sin t}{\sqrt t}", "0"),
    ("2^t", r"\ln 2"),
    ("(t-2)^2u(t-2)", "0"),
    ("t^2u(t-1)", "0"),
    (r"\sin t\,u(t-\pi)", "0"),
    (r"te^{2t}\sin t\,u(t-1)", "2"),
    ("u(t-1)-u(t-3)", None),
    ("t(u(t-1)-u(t-3))", None),
    ("u(3-t)", None),
    ("e^{t}u(3-t)", None),
    ("|t-1|", "0"),
    (r"e^{-t}+\cos t-\cos t", "-1"),
    (r"\frac{d}{dt}(t\sin t)", "0"),
    ("(e^t+1)^3", "3"),
    (r"\begin{cases} t & t<2 \\ 3 & 2\le t<5 \\ e^{-t} & t\ge 5\end{cases}", "-1"),
    (r"\begin{cases} \sin t & 0\le t<\pi \\ 0 & \text{otherwise}\end{cases}", None),
    (r"\begin{cases} 1 & t<1 \text{ or } t>3 \\ 0 & \text{otherwise}\end{cases}", "0"),
]


def _integral(f: Expr, s: mpmath.mpf) -> mpmath.mpf:
    """The defining integral by quadrature between all places where these functions change."""
    cuts = sorted([mpmath.mpf(k) for k in (0, 1, 2, 3, 5)] + [mpmath.pi])
    cuts += [mpmath.mpf(k) for k in (7, 10, 14, 19, 25, 33, 43, 56)]

    def g(x: mpmath.mpf) -> mpmath.mpf:
        with mpmath.workdps(90):  # terms with 1/t^3 cancel near 0
            return mp_value(f, {T: x}) * mpmath.exp(-s * x)

    return mpmath.quad(g, cuts)


@pytest.mark.parametrize(("source", "above"), FUNCTIONS)
def test_own_transforms_are_the_integral(source: str, above: str | None) -> None:
    f = function(source)
    own = image(f, T, S)
    with mpmath.workdps(20):
        if above is None:
            assert own.above == ()
        else:
            (bound,) = own.above
            assert abs(mp_value(bound, {}) - mp_value(read(above), {})) < 1e-15
        s = mpmath.mpf(17) / 10 + (mp_value(read(above), {}) if above else 0)
        value = mp_value(own.value, {S: s})
        assert abs(value - _integral(f, s)) < 1e-10


@pytest.mark.parametrize(
    ("source", "error"),
    [
        (r"\frac{1}{t}", NotIntegrableError),
        (r"\frac{\cos t}{t}", NotIntegrableError),
        (r"\frac{\sin t}{t^2}", NotIntegrableError),
        (r"\frac{1-e^{-t}}{t^{5/2}}", NotIntegrableError),
        ("e^{t^2}", UnsupportedError),
        (r"\tan t", UnsupportedError),
        (r"\delta(t-1)u(t-1)", UnsupportedError),
        (r"\begin{cases} 1 & 0\le t<1 \\ 1 & t> 2\end{cases}", UnsupportedError),
        (r"\begin{cases} 1 & 0\le t<2 \\ 1 & t> 1\end{cases}", UnsupportedError),
    ],
)
def test_functions_that_are_not_known_terms(source: str, error: type[Exception]) -> None:
    f = function(source)
    with pytest.raises(error):
        image(f, T, S)


# -- answers ----------------------------------------------------------------------------
def verdict(
    goal: str, answer: str, above: tuple[str, ...] = (), needs: tuple[str, ...] = ()
) -> VStatus:
    e = read(goal)
    given: tuple[Expr, ...] = ()
    if isinstance(e, Tuple):
        e, *rest = e.items
        given = tuple(rest)
    assert isinstance(e, Transform)
    task = "laplace" if e.kind == "inverse_laplace" else ""
    said = Answer(read(answer, task), tuple(map(read, above)), tuple(map(read, needs)))
    return check_answer(Question(e, given), said).status


RIGHT = [
    (r"\mathcal{L}\{t^2\}", r"\frac{2}{s^3}", ("0",), ()),
    (r"\mathcal{L}\{\cosh at\}", r"\frac{s}{s^2-a^2}", ("|a|",), ()),
    (r"\mathcal{L}\{\cosh at\}", r"\frac{s}{s^2-a^2}", ("a", "-a"), ()),
    (r"\mathcal{L}\{\cosh at\},\ a>0", r"\frac{s}{s^2-a^2}", ("a",), ()),
    (r"\mathcal{L}\{t^n\}", r"\frac{\Gamma(n+1)}{s^{n+1}}", ("0",), ("n>-1",)),
    (r"\mathcal{L}\{t^n\}", r"\frac{\Gamma(n+1)}{s^{n+1}}", ("0",), ("n>0",)),
    (r"\mathcal{L}\{u(t-a)\}", r"\frac{e^{-as}}{s}", ("0",), (r"a \ge 0",)),
    (r"\mathcal{L}\{\frac{\sin t}{t}\}", r"\arctan\frac{1}{s}", ("0",), ()),
    (r"\mathcal{L}\{\operatorname{erf}\sqrt{t}\}", r"\frac{1}{s\sqrt{s+1}}", ("0",), ()),
    (
        r"\mathcal{L}\{e^{-t^2}\}",
        r"\frac{\sqrt{\pi}}{2}e^{\frac{s^2}{4}}\operatorname{erfc}\frac{s}{2}",
        (),
        (),
    ),
    (r"\mathcal{L}\{\frac{1}{t+1}\}", r"-e^{s}\operatorname{Ei}(-s)", ("0",), ()),
    (r"\mathcal{L}\{\ln(t+1)\}", r"-\frac{e^{s}\operatorname{Ei}(-s)}{s}", ("0",), ()),
    (r"\mathcal{L}\{\delta(t-3)\}", "e^{-3s}", (), ()),
    (r"\mathcal{L}\{\delta'(t)\}", "s", (), ()),
    (r"\mathcal{L}\{t^2\delta(t-3)\}", "9e^{-3s}", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{1}{s^2+4}\}", r"\frac{1}{2}\sin 2t", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{e^{-2s}}{s^2}\}", "(t-2)u(t-2)", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{s-1}{s+1}\}", r"\delta(t)-2e^{-t}", (), ()),
    (r"\mathcal{L}^{-1}\{s\}", r"\delta'(t)", (), ()),
    (
        r"\mathcal{L}^{-1}\{\frac{e^{-\sqrt{s}}}{s}\}",
        r"\operatorname{erfc}\frac{1}{2\sqrt{t}}",
        (),
        (),
    ),
    (r"\mathcal{L}^{-1}\{\ln\frac{s+1}{s-1}\}", r"\frac{e^{t}-e^{-t}}{t}", (), ()),
]

WRONG = [
    (r"\mathcal{L}\{t^2\}", r"\frac{2}{s^3}", ("1",), ()),
    (r"\mathcal{L}\{t^2\}", r"\frac{2}{s^3}", ("-1",), ()),
    (r"\mathcal{L}\{t^2\}", r"\frac{2}{s^3}", (), ()),
    (r"\mathcal{L}\{t^2\}", r"\frac{2}{s^3}+\frac{1}{s^9}", ("0",), ()),
    (r"\mathcal{L}\{u(t-1)-u(t-2)\}", r"\frac{e^{-s}-e^{-2s}}{s}", ("0",), ()),
    (r"\mathcal{L}\{\cosh at\}", r"\frac{s}{s^2-a^2}", ("a",), ()),
    (r"\mathcal{L}\{\frac{\sin t-t\cos t}{t^2}\}", r"-s\arctan\frac{1}{s}", ("0",), ()),
    (r"\mathcal{L}^{-1}\{s\ln\frac{s-1}{s+1}\}", r"\frac{e^t-te^t-e^{-t}-te^{-t}}{t^2}", (), ()),
    (r"\mathcal{L}\{t^n\}", r"\frac{\Gamma(n+1)}{s^{n+1}}", ("0",), ()),
    (r"\mathcal{L}\{t^n\}", r"\frac{\Gamma(n+1)}{s^{n+1}}", ("0",), ("n>-2",)),
    (r"\mathcal{L}\{u(t-a)\}", r"\frac{e^{-as}}{s}", ("0",), ()),
    (r"\mathcal{L}\{\operatorname{erf}\sqrt{t}\}", r"\frac{1}{s\sqrt{s+2}}", ("0",), ()),
    (r"\mathcal{L}\{\ln(t+1)\}", r"-\frac{e^{s}\operatorname{Ei}(-s)}{s}", ("-1",), ()),
    (r"\mathcal{L}^{-1}\{\frac{1}{s^2+4}\}", r"\frac{1}{3}\sin 2t", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{e^{-2s}}{s^2}\}", "(t-2)u(t-1)", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{e^{-2s}}{s^2}\}", "t-2", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{s-1}{s+1}\}", "-2e^{-t}", (), ()),
    (r"\mathcal{L}^{-1}\{\frac{1}{s^2+a^2}\}", r"\sin at", (), ()),
]


@pytest.mark.parametrize(("goal", "answer", "above", "needs"), RIGHT)
def test_right_answers(
    goal: str, answer: str, above: tuple[str, ...], needs: tuple[str, ...]
) -> None:
    assert verdict(goal, answer, above, needs) in GOOD


@pytest.mark.parametrize(("goal", "answer", "above", "needs"), WRONG)
def test_wrong_answers(
    goal: str, answer: str, above: tuple[str, ...], needs: tuple[str, ...]
) -> None:
    assert verdict(goal, answer, above, needs) is VStatus.FAILED


@pytest.mark.parametrize("source", ["e^{t^2}", "e^{t^2-5t}", "te^{t^3}"])
def test_functions_that_grow_too_fast(source: str) -> None:
    f = function(source)
    with pytest.raises(UnsupportedError):
        growth(f, T)


# -- steps ------------------------------------------------------------------------------
def checker() -> Checker:
    names = {"F": "f", "G": "y"}
    return Checker(T, S, names=names, given={"y": (Int(1), Int(0))})


STEPS = [
    (r"\mathcal{L}\{t^2+3\sin 2t\}", r"\mathcal{L}\{t^2\}+3\mathcal{L}\{\sin 2t\}"),
    (r"\mathcal{L}\{t^2\}+1", r"\frac{2}{s^3}+1"),
    (r"\mathcal{L}\{y''\}", "s^2G(s)-s"),
    (r"\mathcal{L}\{y'\}", "sG(s)-1"),
    (r"\mathcal{L}\{f''(t)\}", "s^2F(s)-sf(0)-f'(0)"),
    (r"\mathcal{L}\{tf(t)\}", "-F'(s)"),
    (r"\mathcal{L}\{e^{2t}f(t)\}", "F(s-2)"),
    (r"\mathcal{L}\{f(t-2)u(t-2)\}", "e^{-2s}F(s)"),
    (r"\mathcal{L}\left\{\int_0^t f(\tau)\,d\tau\right\}", r"\frac{F(s)}{s}"),
    (
        r"\mathcal{L}\left\{\int_0^t f(\tau)\sin(t-\tau)\,d\tau\right\}",
        r"\frac{F(s)}{s^2+1}",
    ),
    (
        r"\mathcal{L}^{-1}\{\frac{1}{(s-2)^2+9}\}",
        r"e^{2t}\mathcal{L}^{-1}\{\frac{1}{s^2+9}\}",
    ),
    (
        r"\mathcal{L}^{-1}\{\frac{1}{s}+\frac{1}{s-1}\}",
        r"1+\mathcal{L}^{-1}\{\frac{1}{s-1}\}",
    ),
    (r"\mathcal{L}^{-1}\{e^{-3s}F(s)\}", "f(t-3)u(t-3)"),
    (r"\mathcal{L}^{-1}\{F(s)\}", "f(t)"),
    (r"y''+4y=\sin t", r"s^2G(s)-s+4G(s)=\frac{1}{s^2+1}"),
    (
        r"s^2G(s)-s+4G(s)=\frac{1}{s^2+1}",
        r"G(s)=\frac{s}{s^2+4}+\frac{1}{(s^2+1)(s^2+4)}",
    ),
    (r"G(s)=\frac{1}{s^2+4}", r"y=\frac{\sin 2t}{2}"),
]

BAD_STEPS = [
    (r"\mathcal{L}\{t^2+3\sin 2t\}", r"\mathcal{L}\{t^2\}+2\mathcal{L}\{\sin 2t\}"),
    (r"\mathcal{L}\{y''\}", "s^2G(s)-1"),
    (r"\mathcal{L}\{y''\}", "s^2G(s)"),
    (r"\mathcal{L}\{f''(t)\}", "s^2F(s)-sf(0)"),
    (r"\mathcal{L}\{tf(t)\}", "F'(s)"),
    (r"\mathcal{L}\{e^{2t}f(t)\}", "F(s+2)"),
    (r"\mathcal{L}\{f(t-2)u(t-2)\}", "e^{2s}F(s)"),
    (
        r"\mathcal{L}^{-1}\{\frac{1}{(s-2)^2+9}\}",
        r"e^{-2t}\mathcal{L}^{-1}\{\frac{1}{s^2+9}\}",
    ),
    (r"\mathcal{L}^{-1}\{e^{-3s}F(s)\}", "f(t-3)u(t-2)"),
    (r"y''+4y=\sin t", r"s^2G(s)-s+4G(s)=\frac{2}{s^2+1}"),
    (r"y''+4y=\sin t", r"s^2G(s)+4G(s)=\frac{1}{s^2+1}"),
    (
        r"s^2G(s)-s+4G(s)=\frac{1}{s^2+1}",
        r"G(s)=\frac{s}{s^2+4}+\frac{2}{(s^2+1)(s^2+4)}",
    ),
    (r"G(s)=\frac{1}{s^2+4}", r"y=\frac{\sin 2t}{3}"),
]


def step(a: str, b: str) -> VStatus:
    task = "laplace" if "u(t-" in b else ""
    return checker().holds(read(a), read(b, task)).status


@pytest.mark.parametrize(("a", "b"), STEPS)
def test_right_steps(a: str, b: str) -> None:
    assert step(a, b) in GOOD


@pytest.mark.parametrize(("a", "b"), BAD_STEPS)
def test_wrong_steps(a: str, b: str) -> None:
    assert step(a, b) is VStatus.FAILED
