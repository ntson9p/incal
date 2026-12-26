"""Readers and printers of the subprocess engines (docs/13 §3.2): our own
grammar for Giac, Maxima and FriCAS output, the normalization tables, the
IR → engine printers, and the adapters' interpretation of transcripts.

No engine is run here. The transcripts are recorded engine output (Giac
1.9.0, Maxima 5.46.0, FriCAS 1.3.10; the random marker nonce replaced by
``N``), including every pitfall the adapters handle. Where a reading is
checked by value, the reference is mpmath (an independent numeric oracle).
"""

from __future__ import annotations

import re
import time
from collections.abc import Callable
from typing import cast

import mpmath
import pytest

from incal.ir.build import PI, E, I, sym
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Expr,
    Frac,
    Gt,
    Int,
    Limit,
    Lt,
    Mul,
    Ne,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.oracle.answers import limit_task
from incal.oracle.engine import Candidate, Case, NoAnswer, Task
from incal.oracle.engines import FricasEngine, GiacEngine, MaximaEngine
from incal.oracle.engines import fricas as fricas_mod
from incal.oracle.engines import giac as giac_mod
from incal.oracle.engines import maxima as maxima_mod
from incal.oracle.engines.base import (
    Outcome,
    Printer,
    PrintError,
    ProcessEngine,
    engine_names,
    task_symbols,
)
from incal.oracle.engines.process import (
    CHUNK,
    EngineProcess,
    Markers,
    ProcessTimeoutError,
    payload,
    tagged,
)
from incal.oracle.engines.syntax import (
    MAX_DEPTH,
    MAX_TEXT,
    Binary,
    Call,
    Index,
    ListNode,
    Name,
    Num,
    Postfix,
    Reader,
    ReadError,
    Str,
    Unary,
    parse,
    tokenize,
)
from incal.parse import parse_latex
from incal.present.text import to_text
from incal.verify.evaluate import mp_value

x = sym("x")
a = sym("a", Domain.POSITIVE)
n = sym("n", Domain.INTEGER)
z = sym("z", Domain.COMPLEX)
N = Markers("N")


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


def reader(module: object, symbols: dict[str, Sym] | None = None) -> Reader:
    dialect = module.DIALECT  # type: ignore[attr-defined]
    return Reader(dialect, symbols if symbols is not None else {"incalr0": x})


def value(e: Expr, at: float = 0.3) -> complex:
    with mpmath.workdps(30):
        v = mp_value(e, {x: mpmath.mpf(at)})
    assert v is not None, e
    return complex(v)


def close(e: Expr, expected: complex, at: float = 0.3) -> bool:
    got = value(e, at)
    return abs(got - expected) <= 1e-12 * max(1.0, abs(expected))


# -- tokenizer and parser -----------------------------------------------------------------------
def test_tokens() -> None:
    kinds = [(t.kind, t.text) for t in tokenize('x**2 >= "s" :: 1.5e-3 !! %pi')]
    assert kinds == [
        ("name", "x"),
        ("op", "^"),
        ("num", "2"),
        ("op", ">="),
        ("str", '"s"'),
        ("op", "::"),
        ("num", "1.5e-3"),
        ("op", "!!"),
        ("name", "%pi"),
        ("end", ""),
    ]


@pytest.mark.parametrize(
    ("text", "tree"),
    [
        # Maxima's precedences: -x^2 = -(x^2), -x*y = (-x)*y, a^-b*c = (a^(-b))*c
        ("-x^2", Unary("-", Binary("^", Name("x"), Num("2")))),
        ("-x*y", Binary("*", Unary("-", Name("x")), Name("y"))),
        ("a^-b*c", Binary("*", Binary("^", Name("a"), Unary("-", Name("b"))), Name("c"))),
        ("2^3^2", Binary("^", Num("2"), Binary("^", Num("3"), Num("2")))),
        ("a-b-c", Binary("-", Binary("-", Name("a"), Name("b")), Name("c"))),
        ("a/b/c", Binary("/", Binary("/", Name("a"), Name("b")), Name("c"))),
        ("n!^2", Binary("^", Postfix("!", Name("n")), Num("2"))),
        ("li[2](x)", Call("li", (Name("x"),), (Num("2"),))),
        ("a[1]", Index("a", (Num("1"),))),
        ("'integrate(x,x)", Unary("'", Call("integrate", (Name("x"), Name("x"))))),
        ("f()", Call("f", ())),
        ("[1, x]", ListNode((Num("1"), Name("x")))),
        ("[]", ListNode(())),
        ('"failed"', Str("failed")),
        ("x::Symbol", Binary("::", Name("x"), Name("Symbol"))),
        ("x = 1", Binary("=", Name("x"), Num("1"))),
        ("+x", Unary("+", Name("x"))),
    ],
)
def test_parse(text: str, tree: object) -> None:
    assert parse(text) == tree


@pytest.mark.parametrize(
    "text",
    ["", "   ", "x +", "(x", "f(x,", "x y", "x $ y", "x)", "*x", "[1, 2"],
)
def test_parse_errors_are_unreadable(text: str) -> None:
    with pytest.raises(ReadError) as err:
        parse(text)
    assert err.value.reason == "unreadable"


def test_parse_limits() -> None:
    with pytest.raises(ReadError, match="too long"):
        parse("x+" * (MAX_TEXT // 2) + "x")
    with pytest.raises(ReadError, match="nested too deeply"):
        parse("(" * (MAX_DEPTH + 5) + "x" + ")" * (MAX_DEPTH + 5))


# -- reading: what every dialect shares ---------------------------------------------------------
def test_sums_and_products_are_flat() -> None:
    r = reader(maxima_mod)
    assert r.read("1+incalr0-2+3") == Add((Int(1), x, Neg(Int(2)), Int(3)))
    assert r.read("2*incalr0*3") == Mul((Int(2), x, Int(3)))
    # FriCAS writes a minus sign as a leading (-1)*
    assert r.read("(-1)*incalr0") == Neg(x)
    assert r.read("(-1)*2*incalr0") == Neg(Mul((Int(2), x)))
    assert r.read("-incalr0") == Neg(x)
    assert r.read("+incalr0") == x
    assert r.read("incalr0/2") == Frac(x, Int(2))


def test_rational_exponents() -> None:
    giac, maxima = reader(giac_mod), reader(maxima_mod)
    assert giac.read("incalr0^(1/2)") == Root(x, Int(2))
    assert giac.read("incalr0^(3/2)") == Pow(Root(x, Int(2)), Int(3))
    assert giac.read("incalr0^(-1/2)") == Pow(Root(x, Int(2)), Neg(Int(1)))
    assert giac.read("incalr0^((-1)/2)") == Pow(Root(x, Int(2)), Neg(Int(1)))
    # Giac's x^(1/3) is the principal root; Maxima's (domain: real) the real one
    assert giac.read("incalr0^(1/3)") == Pow(x, Frac(Int(1), Int(3)))
    assert maxima.read("incalr0^(1/3)") == Root(x, Int(3))
    assert maxima.read("incalr0^(4/3)") == Pow(Root(x, Int(3)), Int(4))
    # not a small ratio: an ordinary power
    assert maxima.read("incalr0^(1/incalr0)") == Pow(x, Frac(Int(1), x))
    assert maxima.read("incalr0^(0/3)") == Pow(x, Frac(Int(0), Int(3)))


@pytest.mark.parametrize(
    ("module", "text", "reason", "detail"),
    [
        (giac_mod, "3.14159", "unsupported", "inexact number"),
        (giac_mod, "foo(incalr0)", "unsupported", "unknown giac function foo"),
        (giac_mod, "y+1", "unsupported", "unknown name 'y'"),
        (giac_mod, "integrate(incalr0^incalr0,incalr0)", "unevaluated", "integrate"),
        (giac_mod, "euler_gamma", "unsupported", "Euler"),
        (giac_mod, "when(incalr0>0,1,0)", "unsupported", "piecewise"),
        (giac_mod, "[1,2]", "unsupported", "list"),
        (giac_mod, "incalr0=1", "unsupported", "relation"),
        (maxima_mod, "'integrate(incalr0^incalr0,incalr0)", "unevaluated", "noun form"),
        (maxima_mod, "hypergeometric([1,2,3],[4,5],incalr0)", "unsupported", "only 2F1"),
        (maxima_mod, "hypergeometric([1,2],3,incalr0)", "unsupported", "only 2F1"),
        (maxima_mod, "elliptic_e(incalr0)", "unsupported", "1 argument"),
        (maxima_mod, "%gamma", "unsupported", "Euler"),
        (maxima_mod, "incalr0!", "unsupported", "factorial"),
        (maxima_mod, "psi[0](incalr0,incalr0)", "unsupported", "3 argument"),
        (giac_mod, "igamma(1,incalr0,1)", "unsupported", "3 argument"),
        (giac_mod, "Gamma(1,incalr0,1)", "unsupported", "3 argument"),
        (fricas_mod, "hypergeometricF([1],[2],incalr0)", "unsupported", "only 2F1"),
        (fricas_mod, "ellipticPi(incalr0,1)", "unsupported", "2 argument"),
        (fricas_mod, "weierstrassP(1,2,incalr0)", "unsupported", "unknown fricas function"),
        (maxima_mod, "foo[2](incalr0)", "unsupported", "foo[…]"),
        (maxima_mod, "a[1]", "unsupported", "subscripted"),
        (maxima_mod, "sin(incalr0,incalr0)", "unsupported", "2 argument"),
        (maxima_mod, '"x"', "unevaluated", "answered"),
        (fricas_mod, "integral(incalr0^incalr0,incalr0::Symbol)", "unevaluated", "integral"),
        (fricas_mod, "incalr0::Symbol", "unevaluated", "typed"),
        (fricas_mod, "rootOf(incalr0^5+incalr0+1)", "unsupported", "rootOf"),
        (fricas_mod, "nthRoot(incalr0,incalr0)", "unsupported", "index"),
        (fricas_mod, "nthRoot(incalr0)", "unsupported", "argument"),
        (fricas_mod, "pi(1)", "unsupported", "argument"),
    ],
)
def test_unreadable_answers_say_why(module: object, text: str, reason: str, detail: str) -> None:
    with pytest.raises(ReadError) as err:
        reader(module).read(text)
    assert err.value.reason == reason
    assert detail in err.value.detail


# -- normalization tables, checked by value (mpmath is the reference) -------------------------
T = 0.3


@pytest.mark.parametrize(
    ("module", "text", "expected"),
    [
        # Giac
        (giac_mod, "ln(abs(incalr0))", complex(mpmath.log(T))),
        (giac_mod, "log(incalr0)", complex(mpmath.log(T))),
        (giac_mod, "log10(incalr0)", complex(mpmath.log10(T))),
        (giac_mod, "exp(1)+e+pi", complex(2 * mpmath.e + mpmath.pi)),
        (giac_mod, "i*i", -1),
        (giac_mod, "3*incalr0*surd(incalr0,3)/4", complex(3 * T * mpmath.cbrt(T) / 4)),
        (giac_mod, "surd(-incalr0,3)", complex(-mpmath.cbrt(T))),
        (giac_mod, "sign(incalr0-1)", -1),
        (giac_mod, "Li(incalr0+2)", complex(mpmath.li(T + 2))),
        (giac_mod, "Ei(incalr0)", complex(mpmath.ei(T))),
        (giac_mod, "Si(incalr0)+Ci(incalr0)", complex(mpmath.si(T) + mpmath.ci(T))),
        (giac_mod, "Gamma(incalr0)", complex(mpmath.gamma(T))),
        (giac_mod, "atan(incalr0)+asinh(incalr0)", complex(mpmath.atan(T) + mpmath.asinh(T))),
        (giac_mod, "acoth(incalr0+2)", complex(mpmath.acoth(T + 2))),
        (giac_mod, "asech(incalr0)", complex(mpmath.asech(T))),
        (giac_mod, "acsch(incalr0)", complex(mpmath.acsch(T))),
        (giac_mod, "acot(incalr0)+asec(incalr0+2)", complex(mpmath.acot(T) + mpmath.asec(T + 2))),
        (giac_mod, "erf(incalr0)+erfc(incalr0)", 1),
        # Giac: Gamma(a, x) = ugamma(a, x) is the upper incomplete gamma, igamma the lower
        (giac_mod, "Gamma(1/3,incalr0)", complex(mpmath.gammainc(mpmath.mpf(1) / 3, T))),
        (giac_mod, "ugamma(1/3,incalr0)", complex(mpmath.gammainc(mpmath.mpf(1) / 3, T))),
        (giac_mod, "igamma(1/3,incalr0)", complex(mpmath.gammainc(mpmath.mpf(1) / 3, 0, T))),
        # Psi(x, n) is the n-th polygamma: the order comes last
        (giac_mod, "Psi(incalr0)+Psi(incalr0,2)", complex(mpmath.digamma(T) + mpmath.psi(2, T))),
        # Maxima
        (maxima_mod, "log(abs(incalr0))", complex(mpmath.log(T))),
        (maxima_mod, "%e^incalr0+%pi", complex(mpmath.exp(T) + mpmath.pi)),
        (maxima_mod, "%i^2", -1),
        (maxima_mod, "%phi", complex(mpmath.phi)),
        (maxima_mod, "(-8)^(1/3)", -2),  # domain: real
        (maxima_mod, "signum(incalr0)", 1),
        (maxima_mod, "li[2](incalr0)", complex(mpmath.polylog(2, T))),
        (maxima_mod, "li[3](incalr0)", complex(mpmath.polylog(3, T))),
        (
            maxima_mod,
            "log(1-incalr0)*log(incalr0)+li[2](1-incalr0)",
            complex(mpmath.log(1 - T) * mpmath.log(T) + mpmath.polylog(2, 1 - T)),
        ),
        (maxima_mod, "erfi(incalr0)", complex(mpmath.erfi(T))),
        (maxima_mod, "expintegral_ei(incalr0)", complex(mpmath.ei(T))),
        (maxima_mod, "expintegral_li(incalr0+2)", complex(mpmath.li(T + 2))),
        (
            maxima_mod,
            "expintegral_si(incalr0)+expintegral_ci(incalr0)",
            complex(mpmath.si(T) + mpmath.ci(T)),
        ),
        (
            maxima_mod,
            "expintegral_shi(incalr0)+expintegral_chi(incalr0)",
            complex(mpmath.shi(T) + mpmath.chi(T)),
        ),
        (maxima_mod, "gamma(incalr0)", complex(mpmath.gamma(T))),
        (maxima_mod, "fresnel_s(incalr0)", complex(mpmath.fresnels(T))),
        (maxima_mod, "fresnel_c(incalr0)", complex(mpmath.fresnelc(T))),
        # Maxima: the amplitude φ and the parameter m = k², as in mpmath
        (maxima_mod, "elliptic_f(incalr0,1/2)", complex(mpmath.ellipf(T, 0.5))),
        (maxima_mod, "elliptic_e(incalr0,1/2)", complex(mpmath.ellipe(T, 0.5))),
        (maxima_mod, "elliptic_pi(1/4,incalr0,1/2)", complex(mpmath.ellippi(0.25, T, 0.5))),
        (
            maxima_mod,
            "elliptic_kc(incalr0)+elliptic_ec(incalr0)",
            complex(mpmath.ellipk(T) + mpmath.ellipe(T)),
        ),
        (
            maxima_mod,
            "hypergeometric([1/2,1],[3/2],incalr0)",
            complex(mpmath.hyp2f1(0.5, 1, 1.5, T)),
        ),
        (maxima_mod, "gamma_incomplete(-1,incalr0)", complex(mpmath.gammainc(-1, T))),
        (
            maxima_mod,
            "gamma_incomplete_lower(1/3,incalr0)",
            complex(mpmath.gammainc(mpmath.mpf(1) / 3, 0, T)),
        ),
        (
            maxima_mod,
            "gamma_incomplete_regularized(1/3,incalr0)",
            complex(mpmath.gammainc(mpmath.mpf(1) / 3, T, regularized=True)),
        ),
        (
            maxima_mod,
            "gamma_incomplete_generalized(1/3,incalr0,1)",
            complex(mpmath.gammainc(mpmath.mpf(1) / 3, T, 1)),
        ),
        (
            maxima_mod,
            "bessel_j(2,incalr0)",
            complex(mpmath.besselj(2, T)),
        ),
        (fricas_mod, "besselJ(2,incalr0)", complex(mpmath.besselj(2, T))),
        (
            maxima_mod,
            "expintegral_e(2,incalr0)+expintegral_e1(incalr0)",
            complex(mpmath.expint(2, T) + mpmath.e1(T)),
        ),
        (
            maxima_mod,
            "psi[0](incalr0)+psi[1](incalr0)",
            complex(mpmath.digamma(T) + mpmath.psi(1, T)),
        ),
        # FriCAS
        (fricas_mod, "log(incalr0)", complex(mpmath.log(T))),
        (fricas_mod, "pi()/(3^(1/2))", complex(mpmath.pi / mpmath.sqrt(3))),
        (
            fricas_mod,
            "(erf(incalr0)*pi()^(1/2))/2",
            complex(mpmath.erf(T) * mpmath.sqrt(mpmath.pi) / 2),
        ),
        (fricas_mod, "exp(1)+(-1)", complex(mpmath.e - 1)),
        (fricas_mod, "%e^incalr0", complex(mpmath.exp(T))),
        (fricas_mod, "complex(1,2)", 1 + 2j),
        (fricas_mod, "complex(0,2)", 2j),
        (fricas_mod, "complex(0,1)", 1j),
        (fricas_mod, "complex(3,0)", 3),
        (fricas_mod, "%i*%pi", complex(0, mpmath.pi)),
        (fricas_mod, "nthRoot(incalr0,3)", complex(mpmath.cbrt(T))),
        (fricas_mod, "(-8)^(1/3)", -2),  # FriCAS's algebraic roots: the real branch
        # FriCAS's dilog(z) is Li2(1 - z)
        (fricas_mod, "(-1)*dilog((-1)*incalr0+1)", complex(-mpmath.polylog(2, T))),
        (fricas_mod, "polylog(3,incalr0)", complex(mpmath.polylog(3, T))),
        (
            fricas_mod,
            "fresnelS(incalr0)+fresnelC(incalr0)",
            complex(mpmath.fresnels(T) + mpmath.fresnelc(T)),
        ),
        (fricas_mod, "Shi(incalr0)+Chi(incalr0)", complex(mpmath.shi(T) + mpmath.chi(T))),
        (fricas_mod, "li(incalr0+2)+Ei(incalr0)", complex(mpmath.li(T + 2) + mpmath.ei(T))),
        (fricas_mod, "Gamma(incalr0)+erfi(incalr0)", complex(mpmath.gamma(T) + mpmath.erfi(T))),
        # FriCAS's elliptic integrals take the sine of the amplitude
        (fricas_mod, "ellipticF(incalr0,-1)", complex(mpmath.ellipf(mpmath.asin(T), -1))),
        (fricas_mod, "ellipticE(incalr0,1/2)", complex(mpmath.ellipe(mpmath.asin(T), 0.5))),
        (
            fricas_mod,
            "ellipticPi(incalr0,1/2,1/4)",
            complex(mpmath.ellippi(0.5, mpmath.asin(T), 0.25)),
        ),
        (
            fricas_mod,
            "ellipticK(incalr0)+ellipticE(incalr0)",
            complex(mpmath.ellipk(T) + mpmath.ellipe(T)),
        ),
        (fricas_mod, "Gamma(1/3,incalr0)", complex(mpmath.gammainc(mpmath.mpf(1) / 3, T))),
        (
            fricas_mod,
            "digamma(incalr0)+polygamma(2,incalr0)",
            complex(mpmath.digamma(T) + mpmath.psi(2, T)),
        ),
        (
            fricas_mod,
            "hypergeometricF([1/2,1],[3/2],incalr0)",
            complex(mpmath.hyp2f1(0.5, 1, 1.5, T)),
        ),
    ],
)
def test_normalization_tables_by_value(module: object, text: str, expected: complex) -> None:
    e = reader(module).read(text)
    assert close(e, expected, T), (text, e, value(e, T))


def test_symbols_are_read_back_by_engine_name() -> None:
    task = Task("integral.indefinite", p(r"a x + n"), x)
    names = engine_names(task)
    r = Reader(maxima_mod.DIALECT, {v: k for k, v in names.items()})
    text = "+".join(names[s] for s in sorted(names, key=lambda s: s.name))
    assert r.read(text) == Add(tuple(sorted(names, key=lambda s: s.name)))


# -- symbol names ---------------------------------------------------------------------------------
def test_engine_names_encode_domain_and_position() -> None:
    task = Task("integral.definite", Mul((a, x, n, z)), x, Int(0), a)
    assert task_symbols(task) == (a, n, x, z)
    assert engine_names(task) == {a: "incalp0", n: "incali1", x: "incalr2", z: "incalc3"}
    m = sym("m", Domain.NATURAL)
    assert engine_names(Task("integral.indefinite", m, x)) == {m: "incaln0", x: "incalr1"}


# -- printers -------------------------------------------------------------------------------------
PRINTERS: list[tuple[type[Printer], object]] = [
    (giac_mod.GiacPrinter, giac_mod),
    (maxima_mod.MaximaPrinter, maxima_mod),
    (fricas_mod.FricasPrinter, fricas_mod),
]

ROUND_TRIP = [
    r"\frac{1}{x^4+1}",
    r"x^2 e^x \sin x",
    r"\frac{\arctan x}{x^2}",
    r"\sqrt{1-x^2}",
    r"\sqrt[3]{x^2+1}",
    r"\ln|x| + \log_2 x",
    r"\frac{e^x}{1+e^{2x}}",
    r"\arcsin x + \arccos x + \operatorname{arsinh}(x)",
    r"\sinh x \cosh x \tanh x",
    r"\sec x + \csc x + \cot x",
    r"-x^{-2} + 2.5 x",
    r"\frac{3}{4} x - \pi",
    r"\operatorname{erf}(x)",
    r"\Gamma(x+1)",
    r"\Gamma\left(\frac{1}{3}, x\right) + \psi(x+1)",
    r"\psi^{(2)}(x+1)",
]
SPECIAL_ROUND_TRIP: list[tuple[type[Printer], object, str]] = [
    (maxima_mod.MaximaPrinter, maxima_mod, latex)
    for latex in (
        r"\operatorname{F}(x \mid \frac{1}{2}) + \operatorname{E}(x \mid \frac{1}{2})",
        r"\Pi(\frac{1}{4}; x \mid \frac{1}{2}) + \Pi(\frac{1}{4} \mid x)",
        r"\operatorname{K}(x) + \operatorname{E}(x)",
        r"{}_2F_1(\frac{1}{2}, 1; \frac{3}{2}; x) + E_{2}(x)",
    )
] + [
    (fricas_mod.FricasPrinter, fricas_mod, latex)
    for latex in (
        r"\operatorname{F}(\arcsin x \mid \frac{1}{2})",
        r"\operatorname{E}(\arcsin x \mid \frac{1}{2}) + \operatorname{E}(x)",
        r"\Pi(\frac{1}{4}; \arcsin x \mid \frac{1}{2}) + \operatorname{K}(x)",
    )
]


@pytest.mark.parametrize(("printer", "module", "latex"), SPECIAL_ROUND_TRIP)
def test_special_functions_round_trip_through_readers(
    printer: type[Printer], module: object, latex: str
) -> None:
    e = p(latex)
    task = Task("integral.indefinite", e, x)
    names = engine_names(task)
    text = printer(names).print(e)
    back = Reader(module.DIALECT, {v: k for k, v in names.items()}).read(text)  # type: ignore[attr-defined]
    assert close(back, value(e, 0.3), 0.3), (text, back)


@pytest.mark.parametrize(("printer", "module"), PRINTERS)
@pytest.mark.parametrize("latex", ROUND_TRIP)
def test_printers_round_trip_through_readers(
    printer: type[Printer], module: object, latex: str
) -> None:
    e = p(latex)
    task = Task("integral.indefinite", e, x)
    names = engine_names(task)
    text = printer(names).print(e)
    back = Reader(module.DIALECT, {v: k for k, v in names.items()}).read(text)  # type: ignore[attr-defined]
    for t in (0.3, 1.7):
        assert close(back, value(e, t), t), (text, back)


@pytest.mark.parametrize(
    ("e", "giac", "maxima", "fricas"),
    [
        (Int(-3), "(-3)", "(-3)", "(-3)"),
        (Rat(-3, 4), "(-3/4)", "(-3/4)", "(-3/4)"),
        (Dec("2.50"), "(5/2)", "(5/2)", "(5/2)"),
        (E, "exp(1)", "%e", "%e"),
        (Pow(E, x), "exp(incalr0)", "exp(incalr0)", "exp(incalr0)"),
        (I, "i", "%i", "%i"),
        (Const(ConstKind.INF), "+infinity", "inf", "%plusInfinity"),
        (Neg(Const(ConstKind.INF)), "-infinity", "minf", "%minusInfinity"),
        (Neg(Const(ConstKind.NEG_INF)), "+infinity", "inf", "%plusInfinity"),
        (Root(x, Int(3)), "surd(incalr0,3)", "(incalr0^(1/3))", "(incalr0^(1/3))"),
        (Root(x, Int(4)), "(incalr0^(1/4))", "(incalr0^(1/4))", "(incalr0^(1/4))"),
        (
            Apply("log", (Int(2), x)),
            "(ln(incalr0)/ln(2))",
            "(log(incalr0)/log(2))",
            "(log(incalr0)/log(2))",
        ),
        (Apply("li", (x,)), "Li(incalr0)", "expintegral_li(incalr0)", "li(incalr0)"),
        (Apply("erfc", (x,)), "erfc(incalr0)", "erfc(incalr0)", "(1-erf(incalr0))"),
        (
            Apply("uppergamma", (Int(2), x)),
            "Gamma(2,incalr0)",
            "gamma_incomplete(2,incalr0)",
            "Gamma(2,incalr0)",
        ),
        (Apply("digamma", (x,)), "Psi(incalr0)", "psi[0](incalr0)", "digamma(incalr0)"),
        (
            Apply("polygamma", (Int(1), x)),
            "Psi(incalr0,1)",
            "psi[1](incalr0)",
            "polygamma(1,incalr0)",
        ),
    ],
)
def test_printed_forms(e: Expr, giac: str, maxima: str, fricas: str) -> None:
    names = {x: "incalr0"}
    assert giac_mod.GiacPrinter(names).print(e) == giac
    assert maxima_mod.MaximaPrinter(names).print(e) == maxima
    assert fricas_mod.FricasPrinter(names).print(e) == fricas


def test_bessel_printing() -> None:
    names, e = {x: "incalr0"}, Apply("besselj", (Int(2), x))
    assert maxima_mod.MaximaPrinter(names).print(e) == "bessel_j(2,incalr0)"
    assert fricas_mod.FricasPrinter(names).print(e) == "besselJ(2,incalr0)"


def test_polylog_printing() -> None:
    names = {x: "incalr0"}
    li2 = Apply("polylog", (Int(2), x))
    assert maxima_mod.MaximaPrinter(names).print(li2) == "li[2](incalr0)"
    assert fricas_mod.FricasPrinter(names).print(li2) == "dilog((1-incalr0))"
    assert fricas_mod.FricasPrinter(names).print(Apply("polylog", (Int(3), x))) == (
        "polylog(3,incalr0)"
    )
    with pytest.raises(PrintError):
        giac_mod.GiacPrinter(names).print(li2)
    with pytest.raises(PrintError):
        maxima_mod.MaximaPrinter(names).print(Apply("polylog", (Frac(Int(1), Int(2)), x)))


@pytest.mark.parametrize(
    ("printer", "e"),
    [
        (giac_mod.GiacPrinter, Apply("erfi", (x,))),
        (giac_mod.GiacPrinter, Apply("FresnelS", (x,))),
        (giac_mod.GiacPrinter, Root(x, sym("k"))),
        (maxima_mod.MaximaPrinter, Root(x, sym("k"))),
        (fricas_mod.FricasPrinter, Root(x, sym("k"))),
        (fricas_mod.FricasPrinter, Apply("f", (x,))),
        (maxima_mod.MaximaPrinter, Derivative(x, x)),
        (maxima_mod.MaximaPrinter, sym("y")),
        (maxima_mod.MaximaPrinter, Const(ConstKind.UNDEFINED)),
        (maxima_mod.MaximaPrinter, Apply("polygamma", (sym("k"), x))),
        (fricas_mod.FricasPrinter, Apply("EllipticF", (x, Int(2)))),  # not arcsin(z)
        (fricas_mod.FricasPrinter, Apply("expint", (Int(2), x))),
        (giac_mod.GiacPrinter, Apply("EllipticK", (x,))),
        (giac_mod.GiacPrinter, Apply("besselj", (Int(2), x))),
        (giac_mod.GiacPrinter, Apply("hyp2f1", (x, x, x, x))),
    ],
)
def test_what_an_engine_cannot_take_is_a_print_error(printer: type[Printer], e: Expr) -> None:
    with pytest.raises(PrintError):
        printer({x: "incalr0"}).print(e)


@pytest.mark.parametrize("engine", [GiacEngine, MaximaEngine, FricasEngine])
def test_unprintable_problem_is_unsupported_without_a_process(engine: type[ProcessEngine]) -> None:
    e = engine(argv=("incal-no-such-engine",))
    task = Task("integral.indefinite", Apply("f", (x,)), x)
    out = e.solve(task, 1.0)
    assert isinstance(out, NoAnswer) and out.reason == "unsupported"
    out = e.solve(Task("integral.indefinite", x, x), 1.0)
    assert isinstance(out, NoAnswer) and out.reason == "unavailable"
    assert e.version() is None
    e.close()


# -- request scripts ------------------------------------------------------------------------------
def script(engine: ProcessEngine, task: Task) -> str:
    return engine.request(task, engine_names(task))(N)


def test_giac_request_declares_and_catches() -> None:
    task = Task("integral.definite", Mul((a, x)), x, Int(0), Neg(Const(ConstKind.INF)))
    text = script(GiacEngine(), task)
    assert "assume(incalp0>0):;" in text
    assert "integrate((incalp0*incalr1),incalr1,0,-infinity)" in text
    assert "try {" in text and 'incalsN:="!error"' in text
    assert "<<incal:N:" not in text  # markers are assembled by the engine
    task = Task("integral.indefinite", Mul((n, x)), x)
    assert "assume(incali0,integer):;" in script(GiacEngine(), task)


def test_maxima_request_declares_and_sets_logabs() -> None:
    m = sym("m", Domain.NATURAL)
    task = Task("integral.indefinite", Mul((a, m, n, x, z)), x)
    text = script(MaximaEngine(), task)
    assert "forget(facts())$" in text
    assert "declare(incalp0,real)$" in text and "assume(incalp0>0)$" in text
    assert "declare(incaln1,integer)$" in text and "assume(incaln1>0)$" in text
    assert "declare(incali2,integer)$" in text
    assert "declare(incalr3,real)$" in text
    assert "incalc4" not in text.split("logabs")[0]  # complex symbols: no declaration
    assert "logabs:true$" in text
    task = Task("integral.definite", x, x, Int(0), Int(1))
    assert "logabs:false$" in script(MaximaEngine(), task)
    assert "integrate(incalr0,incalr0,0,1)" in script(MaximaEngine(), task)


def test_fricas_request_retries_potential_poles() -> None:
    task = Task("integral.definite", p(r"\frac{1}{\cos x+2}"), x, Int(0), p(r"2\pi"))
    text = script(FricasEngine(), task)
    assert "integrate((1/(cos(incalr0)+2)), incalr0 = 0..(2*%pi))" in text
    assert '"noPole"' in text
    text = script(FricasEngine(), Task("integral.indefinite", x, x))
    assert "unparse(incalRN::InputForm)" in text


def test_init_scripts_frame_with_split_markers() -> None:
    for engine in (GiacEngine(), MaximaEngine(), FricasEngine()):
        text = engine.init_script(N)
        assert "<<incal:N:begin>>" not in text and "<<incal:N:end>>" not in text
        assert "N:begin>>" in text and "N:end>>" in text
    maxima = MaximaEngine().init_script(N)
    assert maxima.startswith(":lisp (progn") and "(defun retrieve" in maxima.split("\n")[0]


def test_versions_from_startup_transcripts() -> None:
    giac = "\n<<incal:N:version:giac 1.9.0, (c) B. Parisse and R. De Graeve, Institut Fourier:N>>\n"
    assert GiacEngine().read_version(giac, N) == "giac 1.9.0"
    assert GiacEngine().read_version("", N) is None
    assert MaximaEngine().read_version("<<incal:N:version:5.46.0:N>>", N) == "maxima 5.46.0"
    assert MaximaEngine().read_version("", N) is None
    fricas = "FriCAS 1.3.10 compiled at Mon Apr  1 11:26:17 UTC 2024"
    assert FricasEngine().read_version(fricas, N) == "fricas 1.3.10"
    assert FricasEngine().read_version("", N) is None


# -- framing ---------------------------------------------------------------------------------------
def test_markers() -> None:
    a_, b_ = Markers.fresh(), Markers.fresh()
    assert a_ != b_ and len(a_.nonce) == 16
    assert N.begin == N.head + N.tail("begin") == "<<incal:N:begin>>"
    assert N.end == "<<incal:N:end>>"
    assert N.line("a0", "x+1") == "<<incal:N:a0:x+1:N>>"


def test_tagged_and_payload_reassembly() -> None:
    text = "\n".join(
        [
            "echo <<incal:N:a0:not a line of ours",  # incomplete: ignored
            N.line("version", "1.0"),
            "   " + N.line("alen", "5") + "  ",
            N.line("a0", "x+1+y"),
            Markers("OTHER").line("b0", "stale"),
        ]
    )
    assert tagged(N, text) == {"version": "1.0", "alen": "5", "a0": "x+1+y"}
    assert payload(N, text, "a") == "x+1+y"
    assert payload(N, text, "b") is None


def test_payload_in_chunks() -> None:
    answer = "".join(chr(ord("a") + k % 26) for k in range(2 * CHUNK + 7))
    lines = [N.line("alen", str(len(answer)))]
    lines += [N.line(f"a{k}", answer[k : k + CHUNK]) for k in range(0, len(answer), CHUNK)]
    assert payload(N, "\n".join(lines), "a") == answer
    assert payload(N, "\n".join(lines[:-1]), "a") is None  # a chunk is missing
    wrong = [N.line("alen", str(len(answer) + 1)), *lines[1:]]
    assert payload(N, "\n".join(wrong), "a") is None  # the length does not match
    assert payload(N, N.line("alen", "x"), "a") is None


# -- interpreting recorded transcripts -------------------------------------------------------------
def interpret(engine: ProcessEngine, task: Task, transcript: str) -> Outcome:
    names = engine_names(task)
    r = Reader(engine.dialect(), {v: k for k, v in names.items()})
    return engine.interpret(task, N, transcript, r)


def indefinite(latex: str) -> Task:
    return Task("integral.indefinite", p(latex), x)


def definite(latex: str, lo: str, hi: str) -> Task:
    return Task("integral.definite", p(latex), x, p(lo), p(hi))


def giac_transcript(answer: str, message: str = "") -> str:
    """The shape of a Giac transcript: echoed input after prompts, then
    the tagged payload."""
    lines = ["", '"Done"', "// Time 0", '6>> \r<5a068:="!error"; print(incaleN); }:;']
    if message:
        lines.append(message)
    lines += ['"Done"', "// Time 0.01", '7>> \r<":N>>","a",incalsN):;']
    lines += [N.line("alen", str(len(answer))), N.line("a0", answer)]
    lines += ['"Done"', "// Time 0", '8>> print("<<incal:"+"N:end>>"):;', ""]
    return "\n".join(lines)


def test_giac_recorded_transcripts() -> None:
    g = GiacEngine()
    out = interpret(g, indefinite(r"\frac{1}{x}"), giac_transcript("ln(abs(incalr0))"))
    assert out.answer == Apply("ln", (Apply("abs", (x,)),))
    out = interpret(g, definite(r"\frac{1}{x^2}", "-1", "1"), giac_transcript("+infinity"))
    assert out.answer == Const(ConstKind.INF)
    out = interpret(g, definite(r"-\frac{1}{x^2}", "-1", "1"), giac_transcript("-infinity"))
    assert out.answer == Const(ConstKind.NEG_INF)
    out = interpret(g, definite(r"\frac{1}{x}", "-1", "1"), giac_transcript("infinity"))
    assert out.answer is None and out.reason == "divergent"
    # the spike's pitfall: an [exact, numeric] pair after a failed self-check
    pair = giac_transcript(
        "[pi/16+pi/16,3.14158679947]",
        "Error while checking exact value with approximate value, returning both!",
    )
    out = interpret(g, definite(r"\frac{1}{\sqrt{x(1-x)}}", "0", "1"), pair)
    assert out.answer is None and out.reason == "error"
    assert "own numeric check" in out.detail
    # a warning is not an answer and does not stop one
    warned = giac_transcript(
        "+infinity",
        "No checks were made for singular points of antiderivative ln(incalr0) "
        "for definite integration in [1,+infinity]",
    )
    assert interpret(g, definite(r"\frac{1}{x}", "1", r"\infty"), warned).answer == Const(
        ConstKind.INF
    )
    out = interpret(
        g,
        indefinite("x^x"),
        giac_transcript("integrate(exp(ln(incalr0)*incalr0+ln(incalr0))/incalr0,incalr0)"),
    )
    assert out.answer is None and out.reason == "unevaluated"
    out = interpret(g, indefinite(r"\sqrt[3]{x}"), giac_transcript("3*incalr0*surd(incalr0,3)/4"))
    assert out.answer == Frac(Mul((Int(3), x, Root(x, Int(3)))), Int(4))
    errored = giac_transcript("!error", "Bad Argument Type")
    out = interpret(g, indefinite("x"), errored)
    assert out.answer is None and out.reason == "error" and "Bad Argument Type" in out.detail
    out = interpret(g, indefinite("x"), '8>> print("<<incal:"+"N:end>>"):;')
    assert out.answer is None and out.reason == "error"
    out = interpret(g, indefinite("x"), giac_transcript("euler_gamma*incalr0"))
    assert out.answer is None and out.reason == "unsupported"


def maxima_transcript(name: str, text: str, message: str = "") -> str:
    lines = [" "]
    if message:
        lines.append(message)
    lines += [N.line(f"{name}len", str(len(text))) + " ", N.line(f"{name}0", text) + " ", ""]
    return "\n".join(lines)


def test_maxima_recorded_transcripts() -> None:
    m = MaximaEngine()
    out = interpret(m, indefinite(r"\frac{1}{x}"), maxima_transcript("a", "log(abs(incalr0))"))
    assert out.answer == Apply("ln", (Apply("abs", (x,)),))
    divergent = maxima_transcript(
        "e", '["defint: integral is divergent."]', "defint: integral is divergent."
    )
    out = interpret(m, definite(r"\frac{1}{x^2}", "-1", "1"), divergent)
    assert out.answer is None and out.reason == "divergent" and out.recycle
    # the Cauchy principal value of a divergent integral is not its value
    pv = maxima_transcript("a", "0", "Principal Value")
    out = interpret(m, definite(r"\frac{1}{x}", "-1", "1"), pv)
    assert out.answer is None and out.reason == "divergent"
    question = maxima_transcript(
        "e", '["incal: Maxima asks a question"]', "incal: Maxima asks a question"
    )
    out = interpret(m, Task("integral.indefinite", Pow(x, sym("k")), x), question)
    assert out.answer is None and out.reason == "unsupported" and out.recycle
    other = maxima_transcript("e", '["expt: undefined: 0 to a negative exponent."]')
    out = interpret(m, indefinite("x"), other)
    assert out.answer is None and out.reason == "error" and out.recycle
    noun = maxima_transcript("a", "'integrate(incalr0^incalr0,incalr0)")
    out = interpret(m, indefinite("x^x"), noun)
    assert out.answer is None and out.reason == "unevaluated"
    gamma = maxima_transcript("a", "-gamma_incomplete(0,-incalr0)")
    out = interpret(m, indefinite(r"\frac{e^x}{x}"), gamma)
    assert out.answer == Neg(Apply("uppergamma", (Int(0), Neg(x))))
    beta = maxima_transcript("a", "beta(incalr0,2)")
    out = interpret(m, indefinite("x"), beta)
    assert out.answer is None and out.reason == "unsupported"
    for text, kind in (("inf", ConstKind.INF), ("minf", ConstKind.NEG_INF)):
        out = interpret(m, definite("e^x", "0", r"\infty"), maxima_transcript("a", text))
        assert out.answer == Const(kind)
    out = interpret(m, definite("x", "0", "1"), maxima_transcript("a", "infinity"))
    assert out.answer is None and out.reason == "divergent"
    out = interpret(m, definite("x", "0", "1"), maxima_transcript("a", "und"))
    assert out.answer is None and out.reason == "unevaluated"
    out = interpret(m, indefinite(r"\sqrt[3]{x}"), maxima_transcript("a", "(3*incalr0^(4/3))/4"))
    assert out.answer == Frac(Mul((Int(3), Pow(Root(x, Int(3)), Int(4)))), Int(4))
    out = interpret(m, indefinite("x"), " \n")
    assert out.answer is None and out.reason == "error"


# -- Maxima's questions --------------------------------------------------------------------------
def maxima_question(key: str) -> str:
    """A run of integrate that stopped at a question (Maxima 5.46)."""
    return "\n".join(
        [
            " ",
            "incal: Maxima asks a question",
            N.line("qlen", str(len(key))) + " ",
            *(N.line(f"q{k}", key[k : k + CHUNK]) + " " for k in range(0, len(key), CHUNK)),
            N.line("elen", "33") + " ",
            N.line("e0", '["incal: Maxima asks a question"]') + " ",
            "",
        ]
    )


class Recorded:
    """Stands in for a Maxima process: the transcript of each run, by the
    replies the run gives (``("pos", "neg")``); a run it has no transcript
    for times out."""

    def __init__(self, runs: dict[tuple[str, ...], str]) -> None:
        self.runs = runs
        self.scripts: list[str] = []

    def run(
        self, script: Callable[[Markers], str], deadline: float, cancel: object = None
    ) -> tuple[Markers, str]:
        text = script(N)
        self.scripts.append(text)
        line = next(s for s in text.splitlines() if s.startswith("incalanswers:"))
        replies = tuple(re.findall(r",'(\w+)\]", line))
        if replies not in self.runs:
            raise ProcessTimeoutError("no answer before the deadline")
        return N, self.runs[replies]


def search(task: Task, runs: dict[tuple[str, ...], str]) -> tuple[Outcome, Recorded]:
    return exchange(task, Recorded(runs))


def exchange[R: Recorded](task: Task, proc: R) -> tuple[Outcome, R]:
    engine, names = MaximaEngine(), engine_names(task)
    script = engine.request(task, names)
    deadline = time.monotonic() + 60
    fake = cast("EngineProcess", proc)
    return engine.exchange(task, names, script, fake, deadline=deadline, cancel=None), proc


# Maxima 5.46 on ∫dx/(a + b x²) (a = incalr0, b = incalr1, x = incalr2)
AB = '["Is ",incalr0*incalr1," positive or negative?"]'
AB_POSITIVE = "atan((incalr1*incalr2)/sqrt(incalr0*incalr1))/sqrt(incalr0*incalr1)"
AB_NEGATIVE = (
    "log(abs(2*incalr1*incalr2-2*sqrt(-incalr0*incalr1))"
    "/abs(2*incalr1*incalr2+2*sqrt(-incalr0*incalr1)))/(2*sqrt(-incalr0*incalr1))"
)


def test_maxima_questions_are_answered_case_by_case() -> None:
    task = indefinite(r"\frac{1}{a+bx^2}")
    ab = Mul((sym("a"), sym("b")))
    runs = {
        (): maxima_question(AB),
        ("pos",): maxima_transcript("a", AB_POSITIVE),
        ("neg",): maxima_transcript("a", AB_NEGATIVE),
    }
    out, proc = search(task, runs)
    r = reader(maxima_mod, {"incalr0": sym("a"), "incalr1": sym("b"), "incalr2": x})
    assert out.answer == r.read(AB_POSITIVE) and out.conditions == (Gt(ab, Int(0)),)
    assert out.alternatives == (Case(r.read(AB_NEGATIVE), (Lt(ab, Int(0)),)),)
    assert out.recycle  # Maxima's facts may have leaked
    assert out.raw.startswith("Is a*b positive or negative? positive: atan(")
    # the reply is sent back with Maxima's own text of the question
    assert len(proc.scripts) == 3
    sent = '["[\\"Is \\",incalr0*incalr1,\\" positive or negative?\\"]",\'pos]'
    assert f"incalanswers:[{sent}]$" in proc.scripts[1]


# Maxima 5.46 on ∫dx/√(a − b x²): a question about b, then one about a
A = '["Is ",incalr0," positive or negative?"]'
B = '["Is ",incalr1," positive or negative?"]'


def test_nested_questions_give_one_case_per_reply() -> None:
    task = indefinite(r"\frac{1}{\sqrt{a-bx^2}}")
    runs = {
        (): maxima_question(B),
        ("pos",): maxima_question(A),
        ("pos", "pos"): maxima_transcript(
            "a", "asin((sqrt(incalr1)*incalr2)/sqrt(incalr0))/sqrt(incalr1)"
        ),
        ("pos", "neg"): maxima_transcript(
            "a", "-(%i*asinh((sqrt(incalr1)*incalr2)/sqrt(-incalr0)))/sqrt(incalr1)"
        ),
        ("neg",): maxima_question(A),
        ("neg", "pos"): maxima_transcript(
            "a", "-asinh((incalr1*incalr2)/(sqrt(incalr0)*sqrt(-incalr1)))/sqrt(-incalr1)"
        ),
        ("neg", "neg"): maxima_transcript(
            "a",
            "log(2*sqrt(-incalr1)*sqrt(incalr0-incalr1*incalr2^2)-2*incalr1*incalr2)/sqrt(-incalr1)",
        ),
    }
    out, proc = search(task, runs)
    a_, b_ = sym("a"), sym("b")
    signs = [
        [(type(c).__name__, c.lhs) for c in case.conditions]
        for case in (Case(out.answer or x, out.conditions), *out.alternatives)
    ]
    assert signs == [
        [("Gt", b_), ("Gt", a_)],
        [("Gt", b_), ("Lt", a_)],
        [("Lt", b_), ("Gt", a_)],
        [("Lt", b_), ("Lt", a_)],
    ]
    assert len(proc.scripts) == 7 == maxima_mod.MAX_CASES + 3


def test_maxima_equal_to_questions_get_no() -> None:
    task = Task("integral.indefinite", Pow(x, sym("n")), x)  # n = incalr0, x = incalr1
    runs = {
        (): maxima_question('["Is ",incalr0," equal to ",-1,"?"]'),
        ("no",): maxima_transcript("a", "incalr1^(incalr0+1)/(incalr0+1)"),
    }
    out, _ = search(task, runs)
    assert out.answer is not None and out.conditions == (Ne(sym("n"), Neg(Int(1))),)


def test_search_bounds_and_dead_ends() -> None:
    task = indefinite(r"\frac{1}{a+bx^2}")
    # a case is kept when a later run times out (the process is then gone)
    runs = {(): maxima_question(AB), ("pos",): maxima_transcript("a", AB_POSITIVE)}
    out, proc = search(task, runs)
    assert out.answer is not None and out.alternatives == () and len(proc.scripts) == 3
    # a timeout before any case is a timeout
    with pytest.raises(ProcessTimeoutError):
        search(task, {(): maxima_question(AB)})
    # a reply that leads to no answer: the first dead end, with the replies
    # given (Maxima 5.46 on ∫√(a + a csc x) dx, a = incalr0, x = incalr1)
    noun = maxima_transcript("a", "'integrate(sqrt(incalr0*csc(incalr1)+incalr0),incalr1)")
    runs = {(): maxima_question('["Is ",incalr0," zero or nonzero?"]'), ("nonzero",): noun}
    out, _ = search(indefinite(r"\sqrt{a+a\csc x}"), runs)
    assert out.answer is None and out.reason == "unevaluated" and out.recycle
    assert out.detail.endswith("(after: Is a zero or nonzero? nonzero)")
    # a question incal does not answer ends the search (Maxima's askinteger)
    even = '["Is ",incalr0," an ",even," ",number,"?"]'
    out, proc = search(task, {(): maxima_question(even)})
    assert out.answer is None and out.reason == "unsupported" and len(proc.scripts) == 1
    assert out.detail == f"maxima asks for a property of a parameter: {even}"

    # questions without end: at most MAX_QUESTIONS nested, MAX_ROUNDS runs
    class Endless(Recorded):
        def run(
            self, script: Callable[[Markers], str], deadline: float, cancel: object = None
        ) -> tuple[Markers, str]:
            depth = len(re.findall(r",'(\w+)\]", script(N)))
            self.scripts.append("")
            return N, maxima_question(f'["Is ",incalr0+{depth}," zero or nonzero?"]')

    out, endless = exchange(task, Endless({}))
    assert out.answer is None and out.reason == "unsupported"
    assert len(endless.scripts) == maxima_mod.MAX_QUESTIONS + 1 <= maxima_mod.MAX_ROUNDS
    # definite integrals are not searched
    out, proc = search(definite(r"\frac{1}{a+bx^2}", "0", "1"), {(): maxima_question(AB)})
    assert out.answer is None and len(proc.scripts) == 1
    assert out.detail == "maxima asks for a property of a parameter: Is a*b positive or negative?"


@pytest.mark.parametrize(
    ("key", "text", "replies"),
    [
        (AB, "Is a*b positive or negative?", ["pos a*b > 0", "neg a*b < 0"]),
        (
            '["Is ",4*incalr0*incalr2-incalr1^2," positive, negative or zero?"]',
            "Is 4*a*x - b^2 positive, negative or zero?",
            [],  # x is the variable here
        ),
        ('["Is ",incalr0," zero or nonzero?"]', "Is a zero or nonzero?", ["nonzero a != 0"]),
        (
            '["Is ",4*incalr1^2+4*incalr0^2," positive or zero?"]',
            "Is 4*b^2 + 4*a^2 positive or zero?",
            ["pos 4*b^2 + 4*a^2 > 0"],
        ),
        ('["Is ",incalr1," negative or zero?"]', "Is b negative or zero?", ["neg b < 0"]),
        (
            '["Is ",incalr1/incalr0," equal to ",-1,"?"]',
            "Is b/a equal to -1?",
            ["no b/a != -1"],
        ),
        ('["Is ",incalr0," an ",integer,"?"]', "Is a an integer?", ["no -"]),
        ('["Is ",incalr0," an ",even," ",number,"?"]', None, []),
        ('["Is ",foo(incalr0)," positive or negative?"]', None, []),
        ('["Is ",2," positive or negative?"]', "Is 2 positive or negative?", []),
        ('"Answer 1, 2, 3 or 4 : "', None, []),
        ('["Is ",incalr0', None, []),
    ],
)
def test_maxima_questions_are_read(key: str, text: str | None, replies: list[str]) -> None:
    r = reader(maxima_mod, {"incalr0": sym("a"), "incalr1": sym("b"), "incalr2": x})
    q = maxima_mod.read_question(key, r, x)
    assert q.key == key and q.text == (text or key)
    found = [f"{r.word} {'-' if r.condition is None else to_text(r.condition)}" for r in q.replies]
    assert found == replies


def test_path_conditions_say_each_thing_once() -> None:
    r = reader(maxima_mod, {"incalr0": sym("a"), "incalr1": sym("b"), "incalr2": x})
    zero = maxima_mod.read_question('["Is ",incalr0," zero or nonzero?"]', r, x)
    sign = maxima_mod.read_question(A, r, x)
    other = maxima_mod.read_question('["Is ",incalr1," zero or nonzero?"]', r, x)
    path = ((zero, zero.replies[0]), (sign, sign.replies[1]), (other, other.replies[0]))
    texts = [to_text(c) for c in maxima_mod.path_conditions((*path, path[1]))]
    assert texts == ["a < 0", "b != 0"]  # a != 0 says less than a < 0


def fricas_transcript(name: str, text: str, before: str = "") -> str:
    lines = ["", "(7) -> ", "(8) -> "]
    if before:
        lines.append(before)
    lines.append("(10) ->    " + N.line(f"{name}len", str(len(text))))
    lines += ["   " + N.line(f"{name}{k}", text[k : k + CHUNK]) for k in range(0, len(text), CHUNK)]
    lines.append("(11) ->    ")
    return "\n".join(lines)


# FriCAS 1.3.10 on ∫dx/(a + b x²) (a = incalr0, b = incalr1, x = incalr2):
# a log form, real for ab < 0, and an atan form, real for ab > 0.
CASES = (
    "[log(((incalr1*incalr2^2+(-1)*incalr0)*((-1)*incalr0*incalr1)^(1/2)"
    "+2*incalr0*incalr1*incalr2)/(incalr1*incalr2^2+incalr0))"
    "/(2*((-1)*incalr0*incalr1)^(1/2)),"
    "atan((incalr2*(incalr0*incalr1)^(1/2))/incalr0)/((incalr0*incalr1)^(1/2))]"
)


def test_fricas_cases_on_the_parameters() -> None:
    f = FricasEngine()
    task = indefinite(r"\frac{1}{a+bx^2}")
    out = interpret(f, task, fricas_transcript("a", CASES))
    assert out.answer is not None and len(out.alternatives) == 1
    assert {n.fn for _, n in out.answer.walk() if isinstance(n, Apply)} == {"ln"}
    alternative = out.alternatives[0]
    assert alternative.conditions == ()  # FriCAS does not say which case is which
    assert {n.fn for _, n in alternative.answer.walk() if isinstance(n, Apply)} == {"arctan"}
    # a case without an IR form is left out; with none left there is no answer
    out = interpret(f, task, fricas_transcript("a", "[rootOf(incalr2^5+1),log(incalr2)]"))
    assert out.answer == Apply("ln", (x,)) and out.alternatives == ()
    out = interpret(f, task, fricas_transcript("a", "[rootOf(incalr2^5+1)]"))
    assert out.answer is None and out.reason == "unsupported" and "no case of 1" in out.detail


POLE_ERROR = (
    "   >> Error detected within library code:\n   integrate: pole in path of integration\n\n"
    "(8) ->  \n   case is only used for Unions and the object on the left-hand side "
    "does not belong to a union."
)


def test_fricas_recorded_transcripts() -> None:
    f = FricasEngine()
    out = interpret(f, indefinite(r"\frac{1}{x}"), fricas_transcript("a", "log(incalr0)"))
    assert out.answer == Apply("ln", (x,))
    # the spike's pitfall: "noPole" gives a wrong value; it is read (and the
    # portfolio's verifier rejects it)
    cos2 = definite(r"\frac{1}{\cos x+2}", "0", r"2\pi")
    out = interpret(f, cos2, fricas_transcript("s", "nopole:value:pi()/(3^(1/2))"))
    assert out.answer == Frac(PI, Root(Int(3), Int(2)))
    out = interpret(f, cos2, fricas_transcript("s", "nopole:failed"))
    assert out.answer is None and out.reason == "unevaluated"
    out = interpret(f, cos2, fricas_transcript("s", "pole"))
    assert out.answer is None and out.reason == "unevaluated" and "pole" in out.detail
    pole = fricas_transcript("s", "error", POLE_ERROR)
    out = interpret(f, definite(r"\frac{1}{x^2}", "-1", "1"), pole)
    assert out.answer is None and out.reason == "unevaluated"
    assert out.detail == "fricas: pole in path of integration"
    # integrate failed, so incalR was never assigned and unparse printed its name
    incomplete = fricas_transcript(
        "a",
        "incalRN",
        "   >> Error detected within library code:\n"
        "   integrate: implementation incomplete (constant residues)",
    )
    out = interpret(f, indefinite(r"\frac{\sqrt{\ln x}}{x^3}"), incomplete)
    assert out.answer is None and out.reason == "unevaluated"
    assert "implementation incomplete" in out.detail
    out = interpret(f, cos2, fricas_transcript("s", "error", "   >> System error: boom"))
    assert out.answer is None and out.reason == "error" and "boom" in out.detail
    out = interpret(f, cos2, fricas_transcript("s", "value:plusInfinity()"))
    assert out.answer == Const(ConstKind.INF)
    out = interpret(f, cos2, fricas_transcript("s", "value:minusInfinity()"))
    assert out.answer == Const(ConstKind.NEG_INF)
    out = interpret(f, cos2, fricas_transcript("s", "failed"))
    assert out.answer is None and out.reason == "unevaluated"
    out = interpret(f, cos2, fricas_transcript("s", "list"))
    assert out.answer is None and out.reason == "unsupported"
    out = interpret(f, cos2, fricas_transcript("s", "value:rootOf(incalr0^5+1)"))
    assert out.answer is None and out.reason == "unsupported"
    noeval = fricas_transcript("a", "integral(incalr0^incalr0,incalr0::Symbol)")
    out = interpret(f, indefinite("x^x"), noeval)
    assert out.answer is None and out.reason == "unevaluated"
    dilog = fricas_transcript("a", "(-1)*dilog((-1)*incalr0+1)")
    out = interpret(f, indefinite(r"\frac{\ln(1-x)}{x}"), dilog)
    assert out.answer is not None and close(out.answer, complex(-mpmath.polylog(2, 0.3)))
    cases = fricas_transcript("a", "[incalr0, incalr0^2]")
    out = interpret(f, indefinite("x"), cases)  # every case is read (and verified later)
    assert out.answer == x and out.alternatives == (Case(Pow(x, Int(2))),)
    out = interpret(f, indefinite("x"), fricas_transcript("a", "!error", "   >> Error: boom"))
    assert out.answer is None and out.reason == "error"
    for task in (indefinite("x"), cos2):
        out = interpret(f, task, "(9) -> ")
        assert out.answer is None and out.reason == "error"


# -- limits: requests and recorded transcripts ----------------------------------------------------
def limit_of(latex: str) -> Task:
    lim = p(latex)
    assert isinstance(lim, Limit)
    return limit_task(lim.expr, lim.var, lim.point, lim.side)


def limit_line(engine: ProcessEngine, task: Task) -> str:
    """The line of the request script that asks for the limit."""
    return next(ln for ln in script(engine, task).splitlines() if "limit(" in ln)


def test_limit_requests() -> None:
    g, m, f = GiacEngine(), MaximaEngine(), FricasEngine()
    two = limit_of(r"\lim_{x\to 0}\frac{|x|}{x}")
    assert "limit((abs(incalr0)/incalr0),incalr0,0);" in limit_line(g, two)
    assert "errcatch(limit((abs(incalr0)/incalr0),incalr0,0))$" in limit_line(m, two)
    assert "limit(((abs(incalr0)/incalr0))::Expression(Integer), incalr0 = 0)" in limit_line(f, two)
    left = limit_of(r"\lim_{x\to 0^{-}}\frac{1}{x}")
    assert "limit((1/incalr0),incalr0,0,-1);" in limit_line(g, left)
    assert "limit((1/incalr0),incalr0,0,minus))$" in limit_line(m, left)
    assert 'limit(((1/incalr0))::Expression(Integer), incalr0 = 0, "left")' in limit_line(f, left)
    right = limit_of(r"\lim_{x\to 0^{+}}x\ln x")
    assert "limit((incalr0*ln(incalr0)),incalr0,0,1);" in limit_line(g, right)
    assert "limit((incalr0*log(incalr0)),incalr0,0,plus))$" in limit_line(m, right)
    assert 'incalr0 = 0, "right")' in limit_line(f, right)
    # towards ±∞ there is no side; a root with a symbolic index is the
    # principal power
    root = limit_of(r"\lim_{x\to\infty}\sqrt[x]{x}")
    assert "limit((incalr0^(1/incalr0)),incalr0,+infinity);" in limit_line(g, root)
    assert "limit((incalr0^(1/incalr0)),incalr0,inf))$" in limit_line(m, root)
    assert "incalr0 = %plusInfinity)" in limit_line(f, root)
    # n → ∞ is the limit of a sequence: n is declared a whole number
    whole = limit_of(r"\lim_{n\to\infty}\sqrt[n]{n}")
    assert "limit((incali0^(1/incali0)),incali0,+infinity);" in limit_line(g, whole)
    assert "limit((incali0^(1/incali0)),incali0,inf))$" in limit_line(m, whole)
    assert "declare(incali0,integer)$" in script(m, whole)
    below = limit_of(r"\lim_{x\to -\infty}e^{x}")
    assert "limit(exp(incalr0),incalr0,-infinity);" in limit_line(g, below)
    assert "limit(exp(incalr0),incalr0,minf))$" in limit_line(m, below)
    assert "incalr0 = %minusInfinity)" in limit_line(f, below)
    # Maxima: the problem's symbols are declared, as for integrals
    with_a = limit_of(r"\lim_{x\to 0}\frac{\sin(ax)}{x}")
    text = script(m, with_a)
    assert "declare(incalr0,real)$" in text and "declare(incalr1,real)$" in text


# Giac 1.9.0, Maxima 5.46.0 and FriCAS 1.3.10 on limits (recorded):
GIAC_SIDES = "incaleN:Unidirectional limits are distinct -1,1 Error: Bad Argument Value"
FRICAS_DIVISION = (
    "   >> Error detected within library code:\n   catdef: division by zero\n\n(9) ->  \n"
    "   case is only used for Unions and the object on the left-hand side "
    "does not belong to a union."
)


def test_giac_limit_transcripts() -> None:
    g = GiacEngine()
    sin_x = limit_of(r"\lim_{x\to 0}\frac{\sin x}{x}")
    assert interpret(g, sin_x, giac_transcript("1")).answer == Int(1)
    e = interpret(g, sin_x, giac_transcript("exp(-1/6)")).answer
    assert e is not None and close(e, complex(mpmath.exp(mpmath.mpf(-1) / 6)))
    assert interpret(g, sin_x, giac_transcript("+infinity")).answer == Const(ConstKind.INF)
    assert interpret(g, sin_x, giac_transcript("-infinity")).answer == Const(ConstKind.NEG_INF)
    out = interpret(g, sin_x, giac_transcript("infinity"))  # 1/x at 0: no sign
    assert out.answer is None and out.reason == "divergent"
    for text in ("undef", "bounded_function(1)", "bounded_function(2)"):  # e^{1/x}, sin(1/x)
        out = interpret(g, sin_x, giac_transcript(text))
        assert out.answer is None and out.reason == "no_limit" and text in out.detail
    out = interpret(g, sin_x, giac_transcript("!error", GIAC_SIDES))  # |x|/x at 0
    assert out.answer is None and out.reason == "sides_differ"
    assert "Unidirectional limits are distinct" in out.detail
    # 1/(1+e^{1/x}) at 0 (Giac's spelling)
    french = "incaleN:Unidirectional limits are distincts 1,0 Error: Bad Argument Value"
    assert interpret(g, sin_x, giac_transcript("!error", french)).reason == "sides_differ"
    other = "incaleN:Try unidirectional series Error: Bad Argument Value"  # ln x at 0
    out = interpret(g, sin_x, giac_transcript("!error", other))
    assert out.answer is None and out.reason == "error" and "Try unidirectional" in out.detail
    # an integral's caught error keeps its message too
    errored = giac_transcript("!error", "incaleN:Bad Argument Type")
    out = interpret(g, indefinite("x"), errored)
    assert out.reason == "error" and out.detail.endswith("Bad Argument Type")


def test_maxima_limit_transcripts() -> None:
    m = MaximaEngine()
    sin_x = limit_of(r"\lim_{x\to 0}\frac{\sin x}{x}")
    assert interpret(m, sin_x, maxima_transcript("a", "1")).answer == Int(1)
    out = interpret(m, sin_x, maxima_transcript("a", "%e^-(1/6)"))
    assert out.answer is not None and close(out.answer, complex(mpmath.exp(mpmath.mpf(-1) / 6)))
    assert interpret(m, sin_x, maxima_transcript("a", "inf")).answer == Const(ConstKind.INF)
    assert interpret(m, sin_x, maxima_transcript("a", "minf")).answer == Const(ConstKind.NEG_INF)
    out = interpret(m, sin_x, maxima_transcript("a", "infinity"))  # complex infinity
    assert out.answer is None and out.reason == "divergent"
    for text in ("und", "ind"):  # |x|/x at 0; sin(1/x) at 0
        out = interpret(m, sin_x, maxima_transcript("a", text))
        assert out.answer is None and out.reason == "no_limit" and text in out.detail
    with_a = limit_of(r"\lim_{x\to 0}\frac{\sin(ax)}{x}")
    out = interpret(m, with_a, maxima_transcript("a", "incalr0"))
    assert out.answer == sym("a")
    # a "divergent" error is not a divergent limit
    divergent = maxima_transcript("e", '["defint: integral is divergent."]')
    assert interpret(m, sin_x, divergent).reason == "error"


def test_fricas_limit_transcripts() -> None:
    f = FricasEngine()
    sin_x = limit_of(r"\lim_{x\to 0}\frac{\sin x}{x}")
    assert interpret(f, sin_x, fricas_transcript("a", "value:1")).answer == Int(1)
    out = interpret(f, sin_x, fricas_transcript("a", "value:exp(1)"))
    assert out.answer is not None and close(out.answer, complex(mpmath.e))
    out = interpret(f, sin_x, fricas_transcript("a", "value:1/exp(1/6)"))
    assert out.answer is not None and close(out.answer, complex(mpmath.exp(mpmath.mpf(-1) / 6)))
    out = interpret(f, sin_x, fricas_transcript("a", "value:plusInfinity()"))
    assert out.answer == Const(ConstKind.INF)
    out = interpret(f, sin_x, fricas_transcript("a", "value:minusInfinity()"))
    assert out.answer == Const(ConstKind.NEG_INF)
    out = interpret(f, sin_x, fricas_transcript("a", "failed"))  # sin(1/x) at 0
    assert out.answer is None and out.reason == "no_limit"
    out = interpret(f, sin_x, fricas_transcript("a", "sides"))  # 1/x at 0
    assert out.answer is None and out.reason == "sides_differ"
    out = interpret(f, sin_x, fricas_transcript("a", "!error", FRICAS_DIVISION))  # |x|/x
    assert out.answer is None and out.reason == "error" and "division by zero" in out.detail
    out = interpret(f, sin_x, fricas_transcript("a", "incalRN"))  # never assigned
    assert out.answer is None and out.reason == "error"
    out = interpret(f, sin_x, "(9) -> ")
    assert out.answer is None and out.reason == "error"


def test_candidates_carry_the_engine_and_raw_text() -> None:
    c = Candidate("giac", x, raw="incalr0")
    assert c.engine == "giac" and c.raw == "incalr0"
