"""The answer engines, live (docs/13 §3; skipped where an engine is not
installed). CI installs Giac, Maxima and FriCAS for these.

Expected answers are never written here: every engine answer is checked
by our verifier (derivative or quadrature), by the SymPy oracle, or both,
and the spike's known wrong answers must be rejected (docs/13 §9).
"""

from __future__ import annotations

import re
import shutil
import subprocess
from collections.abc import Iterator

import mpmath
import pytest

from incal import oracle
from incal.core.steps import VStatus
from incal.ir.build import INF, E, sym
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Integral,
    Limit,
    Mul,
    Ne,
    Neg,
    Pow,
)
from incal.oracle.answers import limit_task
from incal.oracle.engine import Candidate, NoAnswer, Task
from incal.oracle.engines import FricasEngine, GiacEngine, MaximaEngine, Portfolio, SympyEngine
from incal.oracle.engines.base import ProcessEngine
from incal.oracle.engines.checks import abs_logs
from incal.oracle.engines.fricas import DIALECT as FRICAS_DIALECT
from incal.oracle.engines.giac import DIALECT as GIAC_DIALECT
from incal.oracle.engines.maxima import DIALECT as MAXIMA_DIALECT
from incal.oracle.engines.syntax import Reader
from incal.parse import parse_latex
from incal.verify import antiderivative, equivalent
from incal.verify.evaluate import mp_value

x = sym("x")
OK = (VStatus.PASSED, VStatus.NUMERIC)
SECONDS = 20.0

ENGINES: dict[str, type[ProcessEngine]] = {
    "giac": GiacEngine,
    "maxima": MaximaEngine,
    "fricas": FricasEngine,
}


def p(latex: str) -> Expr:
    return parse_latex(latex).expr


@pytest.fixture(scope="module")
def giac() -> Iterator[ProcessEngine]:
    if shutil.which("giac") is None:
        pytest.skip("giac is not installed")
    e = GiacEngine()
    yield e
    e.close()


@pytest.fixture(scope="module")
def maxima() -> Iterator[ProcessEngine]:
    if shutil.which("maxima") is None:
        pytest.skip("maxima is not installed")
    e = MaximaEngine()
    yield e
    e.close()


@pytest.fixture(scope="module")
def fricas() -> Iterator[ProcessEngine]:
    if shutil.which("fricas") is None:
        pytest.skip("fricas is not installed")
    e = FricasEngine()
    yield e
    e.close()


@pytest.fixture(params=sorted(ENGINES))
def engine(request: pytest.FixtureRequest) -> ProcessEngine:
    e: ProcessEngine = request.getfixturevalue(request.param)
    return e


def indefinite(latex: str) -> Task:
    return Task("integral.indefinite", p(latex), x)


def definite(latex: str, lo: str, hi: str) -> Task:
    return Task("integral.definite", p(latex), x, p(lo), p(hi))


def verified_antiderivative(task: Task, out: Candidate | NoAnswer) -> bool:
    assert isinstance(out, Candidate), out
    v = antiderivative(task.expr, out.answer, task.var)
    if v.status not in OK and "not real" in v.method:
        v = antiderivative(task.expr, abs_logs(out.answer, task.var), task.var)
    return v.status in OK


# -- every engine ------------------------------------------------------------------------------
def test_version(engine: ProcessEngine) -> None:
    version = engine.version()
    assert version is not None and version.startswith(engine.name + " ")


@pytest.mark.parametrize(
    "integrand",
    [
        r"x e^{x}",
        r"\frac{1}{x^4+1}",
        r"\sqrt{\tan x}",
        r"x^3\sqrt{1-x^2}",
        r"\frac{1}{x\sqrt{x^2-1}}",
        r"\sqrt[3]{x}",
        r"\frac{1}{x}",
        r"\frac{1}{(\cos x)^5}",
    ],
)
def test_antiderivatives_verify(engine: ProcessEngine, integrand: str) -> None:
    task = indefinite(integrand)
    assert verified_antiderivative(task, engine.solve(task, SECONDS))


@pytest.mark.parametrize(
    ("integrand", "lo", "hi"),
    [
        ("x^2", "0", "1"),
        (r"\frac{1}{1+x^2}", r"-\infty", r"\infty"),
        (r"\frac{\ln x}{1+x}", "0", "1"),
        (r"\sqrt{x}e^{-x}", "0", r"\infty"),
    ],
)
def test_definite_values_verify_by_quadrature(
    engine: ProcessEngine, integrand: str, lo: str, hi: str
) -> None:
    # (SymPy 1.14 is no reference here: it answers -π²/12 + 2πi ln 2 for
    # the third integral, which the portfolio rejects)
    task = definite(integrand, lo, hi)
    out = engine.solve(task, SECONDS)
    if isinstance(out, NoAnswer):
        assert out.reason == "unevaluated"  # allowed; a wrong value is not
        return
    assert task.lower is not None and task.upper is not None
    integral = Integral(task.expr, x, task.lower, task.upper)
    assert equivalent(integral, out.answer).status in OK


def test_positive_parameters_are_declared(engine: ProcessEngine) -> None:
    a = sym("a", Domain.POSITIVE)
    task = Task("integral.definite", Pow(E, Neg(Mul((a, x)))), x, Int(0), INF)
    out = engine.solve(task, SECONDS)
    if engine.name == "fricas":  # FriCAS has no assumptions: it cannot use a > 0
        assert isinstance(out, NoAnswer) and out.reason == "unevaluated"
        return
    assert isinstance(out, Candidate), out
    assert equivalent(out.answer, Frac(Int(1), a)).status in OK  # ∫_0^∞ e^{-ax}dx = 1/a


def test_unevaluated(engine: ProcessEngine) -> None:
    out = engine.solve(indefinite("x^x"), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == "unevaluated"


def test_processes_are_recycled() -> None:
    names = [n for n in sorted(ENGINES) if shutil.which(n) is not None]
    if not names:
        pytest.skip("no engine is installed")
    for name in names:
        e = ENGINES[name](max_problems=2)
        try:
            for k in range(1, 6):
                task = indefinite(f"x^{k}")
                assert verified_antiderivative(task, e.solve(task, SECONDS))
        finally:
            e.close()


# -- normalization tables, live: special-function answers verify -------------------------------
SPECIAL: list[tuple[str, str]] = [
    ("giac", r"\frac{e^x}{x}"),  # Ei
    ("giac", r"\frac{\sin x}{x}"),  # Si
    ("giac", r"\frac{1}{\ln x}"),  # Li = li
    ("giac", r"e^{-x^2}"),  # erf
    ("maxima", r"e^{x^2}"),  # erfi
    ("maxima", r"\frac{\cos x}{x}"),  # expintegral_ci
    ("maxima", r"\sin\left(\frac{\pi x^2}{2}\right)"),  # fresnel_s
    ("maxima", r"\frac{\ln(1-x)}{x}"),  # li[2]
    ("fricas", r"\frac{e^x}{x}"),  # Ei
    ("fricas", r"\frac{\ln(1-x)}{x}"),  # dilog(z) = Li2(1 - z)
    ("fricas", r"\sin\left(\frac{\pi x^2}{2}\right)"),  # fresnelS
    ("fricas", r"\cos\left(\frac{\pi x^2}{2}\right)"),  # fresnelC
    ("fricas", r"e^{x^2}"),  # erfi
    ("fricas", r"\frac{\sinh x}{x}"),  # Shi
    ("fricas", r"\frac{\cosh x}{x}"),  # Chi
    ("fricas", r"\frac{1}{\ln x}"),  # li
]


@pytest.mark.parametrize(("name", "integrand"), SPECIAL)
def test_special_function_answers_verify(
    request: pytest.FixtureRequest, name: str, integrand: str
) -> None:
    e: ProcessEngine = request.getfixturevalue(name)
    task = indefinite(integrand)
    out = e.solve(task, SECONDS)
    if isinstance(out, NoAnswer):
        # a name without an IR form is refused, never guessed
        assert out.reason in ("unsupported", "unevaluated"), out
        return
    assert verified_antiderivative(task, out), out


# Maxima answers these with gamma_incomplete(0, -u), which is complex where
# u > 0 (Γ(0, −u) = −Ei(u) − iπ there, mpmath's and Maxima's principal
# branch): the answer is read as it is meant and rejected as not real.
COMPLEX_ANSWERS: list[tuple[str, str]] = [
    ("maxima", r"\frac{\sinh x}{x}"),
    ("maxima", r"\frac{1}{\ln x}"),
]


@pytest.mark.parametrize(("name", "integrand"), COMPLEX_ANSWERS)
def test_complex_special_function_answers_are_rejected(
    request: pytest.FixtureRequest, name: str, integrand: str
) -> None:
    e: ProcessEngine = request.getfixturevalue(name)
    task = indefinite(integrand)
    out = e.solve(task, SECONDS)
    assert isinstance(out, Candidate), out
    assert "uppergamma" in _functions(out.answer), out.answer
    assert not verified_antiderivative(task, out)
    v = antiderivative(task.expr, out.answer, task.var)
    assert v.status is VStatus.FAILED and "not real" in v.method, v


def _functions(e: Expr) -> set[str]:
    found = {e.fn} if isinstance(e, Apply) else set()
    for child in e.children():
        found |= _functions(child)
    return found


# the answer must use the function (read in the engine's convention) and verify
SPECIAL_ANSWERS: list[tuple[str, str, str]] = [
    ("fricas", r"\frac{1}{\sqrt{1-x^4}}", "EllipticF"),  # ellipticF(x, -1)
    ("fricas", r"\frac{1}{(1+x^2)\sqrt{1-x^4}}", "EllipticE"),  # ellipticE(x, -1)
    ("fricas", r"x^{1/3}e^{-x}", "uppergamma"),  # Gamma(1/3, x)
    ("maxima", r"x^{1/3}e^{-x}", "uppergamma"),  # gamma_incomplete(4/3, x)
    ("maxima", r"\frac{e^{-x}}{x^{3/2}}", "uppergamma"),  # gamma_incomplete(-1/2, x)
    ("maxima", r"e^{-x}\ln x", "uppergamma"),  # gamma_incomplete(0, x)
    ("giac", r"x^{1/3}e^{-x}", "uppergamma"),  # igamma(4/3, x)
]


@pytest.mark.parametrize(("name", "integrand", "fn"), SPECIAL_ANSWERS)
def test_special_function_conventions_in_answers(
    request: pytest.FixtureRequest, name: str, integrand: str, fn: str
) -> None:
    e: ProcessEngine = request.getfixturevalue(name)
    task = indefinite(integrand)
    out = e.solve(task, SECONDS)
    assert isinstance(out, Candidate), out
    assert fn in _functions(out.answer), out.answer
    assert verified_antiderivative(task, out), out


# The engines' own floating-point values of the special functions, against
# mpmath's values of our reading of the same exact call (the normalization
# table): this pins each engine's convention (amplitude or its sine, the
# parameter m = k², argument order). FriCAS evaluates only calls with Float
# arguments, so its calls come twice. FriCAS's floats of ellipticE for m > 1
# and of ellipticPi for m < 0 are wrong (not used: only symbolic answers are).
CONVENTIONS: dict[str, list[tuple[str, str]]] = {
    "fricas": [
        ("ellipticF(3/10,1/2)", "ellipticF(0.3::Float,0.5::Float)"),
        ("ellipticF(1/2,-1)", "ellipticF(0.5::Float,-1.0::Float)"),
        ("ellipticE(3/10,1/2)", "ellipticE(0.3::Float,0.5::Float)"),
        ("ellipticPi(3/10,1/2,1/4)", "ellipticPi(0.3::Float,0.5::Float,0.25::Float)"),
        ("ellipticK(1/2)", "ellipticK(0.5::Float)"),
        ("ellipticE(1/2)", "ellipticE(0.5::Float)"),
        ("digamma(17/10)", "digamma(1.7::Float)"),
        ("polygamma(1,17/10)", "polygamma(1,1.7::Float)"),
    ],
    "maxima": [
        ("elliptic_f(3/10,1/2)", ""),
        ("elliptic_f(2,1/2)", ""),  # an amplitude past π/2
        ("elliptic_e(3/10,1/2)", ""),
        ("elliptic_pi(1/4,3/10,1/2)", ""),
        ("elliptic_kc(1/2)", ""),
        ("elliptic_ec(1/2)", ""),
        ("hypergeometric([1/2,1],[3/2],3/10)", ""),
        ("gamma_incomplete(1/3,1/2)", ""),
        ("gamma_incomplete(-1,1/2)", ""),
        ("gamma_incomplete_lower(1/3,1/2)", ""),
        ("expintegral_e(2,1/2)", ""),
        ("expintegral_e1(1/2)", ""),
        ("psi[0](17/10)", ""),
        ("psi[1](17/10)", ""),
    ],
    "giac": [
        ("Gamma(1/3,1/2)", ""),
        ("ugamma(1/3,1/2)", ""),
        ("igamma(1/3,1/2)", ""),
        ("Psi(17/10)", ""),
        ("Psi(17/10,1)", ""),
    ],
}


def _engine_floats(name: str, calls: list[str]) -> list[float]:
    """The engine's double-precision values of ``calls``, in one batch run."""
    if name == "fricas":
        lines = [")set output algebra off"]
        lines += [f'output("incal:", unparse(({c})::DoubleFloat::InputForm))' for c in calls]
        argv, stdin = ["fricas", "-nosman"], "\n".join([*lines, ")quit", ""])
    elif name == "maxima":
        batch = "display2d:false$ " + " ".join(f'print("incal:", float({c}))$' for c in calls)
        argv, stdin = ["maxima", "--very-quiet", f"--batch-string={batch}"], ""
    else:
        argv, stdin = ["giac"], "".join(f'print("incal:"+string(evalf({c})));\n' for c in calls)
    done = subprocess.run(
        argv, input=stdin, capture_output=True, text=True, timeout=120, check=False
    )
    found = re.findall(r'incal:\s*"?(-?[0-9.]+(?:[eE][-+]?[0-9]+)?)', done.stdout + done.stderr)
    assert len(found) == len(calls), done.stdout + done.stderr
    return [float(v) for v in found]


@pytest.mark.parametrize("name", sorted(CONVENTIONS))
def test_special_function_conventions_numerically(name: str) -> None:
    if shutil.which(name) is None:
        pytest.skip(f"{name} is not installed")
    dialect = {"fricas": FRICAS_DIALECT, "maxima": MAXIMA_DIALECT, "giac": GIAC_DIALECT}[name]
    exact = [text for text, _ in CONVENTIONS[name]]
    floats = _engine_floats(name, [f or text for text, f in CONVENTIONS[name]])
    for text, value in zip(exact, floats, strict=True):
        ir = Reader(dialect, {}).read(text)
        with mpmath.workdps(30):
            expected = mp_value(ir, {})
            assert expected is not None and mpmath.im(expected) == 0, text
            assert mpmath.almosteq(value, mpmath.re(expected), 1e-9), (text, value, expected)


# -- pitfalls -----------------------------------------------------------------------------------
def test_giac_pair_is_no_answer(giac: ProcessEngine) -> None:
    # the spike's ∫_0^1 dx/√(x(1-x)): Giac 1.9 answers [π/16+π/16, 3.14158…]
    f = Pow(Mul((x, Add((Int(1), Neg(x))))), Neg(Frac(Int(1), Int(2))))
    task = Task("integral.definite", f, x, Int(0), Int(1))
    out = giac.solve(task, SECONDS)
    if isinstance(out, Candidate):  # a later Giac: its value must then be right
        assert equivalent(Integral(f, x, Int(0), Int(1)), out.answer).status in OK
    else:
        assert out.reason == "error" and "own numeric check" in out.detail


def test_maxima_questions_and_principal_values(maxima: ProcessEngine) -> None:
    k = sym("k")
    out = maxima.solve(Task("integral.definite", Pow(x, k), x, Int(1), Int(2)), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == "unsupported"  # "Is k equal to -1?"
    # definite integrals are not answered by cases: the question is reported
    assert out.detail.startswith("maxima asks for a property of a parameter: Is ")
    task = indefinite("x^2")
    assert verified_antiderivative(task, maxima.solve(task, SECONDS))  # the next one works
    out = maxima.solve(definite(r"\frac{1}{x-1}", "0", "3"), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == "divergent"  # "Principal Value"
    out = maxima.solve(definite(r"\frac{1}{x^2}", "-1", "1"), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == "divergent"
    out = maxima.solve(indefinite(r"\frac{1}{x}"), SECONDS)
    assert isinstance(out, Candidate) and out.answer == p(r"\ln|x|")  # logabs: true


def test_maxima_answers_by_cases_verify_under_their_conditions(maxima: ProcessEngine) -> None:
    # "Is a*b positive or negative?": one case per reply, each with its condition
    task = indefinite(r"\frac{1}{a+bx^2}")
    out = maxima.solve(task, SECONDS)
    assert isinstance(out, Candidate) and len(out.cases) == 2
    for case in out.cases:
        assert [type(c).__name__ for c in case.conditions] in (["Gt"], ["Lt"])
        v = antiderivative(task.expr, case.answer, x, None, case.conditions)
        assert v.status in OK, (case, v)
    # "Is k equal to -1?": no
    k = sym("k")
    out = maxima.solve(Task("integral.indefinite", Pow(x, k), x), SECONDS)
    assert isinstance(out, Candidate) and out.conditions == (Ne(k, Neg(Int(1))),)
    assert antiderivative(Pow(x, k), out.answer, x).status in OK
    # the portfolio keeps the case for positive parameters
    pf = Portfolio([MaximaEngine()], seconds=SECONDS)
    try:
        r = pf.run(task, complete=True)
    finally:
        pf.close()
    assert r.chosen is not None and r.chosen.engine == "maxima"
    assert [str(type(c).__name__) for c in r.chosen.conditions] == ["Gt"]


@pytest.mark.parametrize(
    ("f", "lower", "upper"), [(r"\frac{1}{x}", "-1", "1"), (r"\tan x", "0", r"\pi")]
)
def test_silent_principal_values_are_never_accepted(f: str, lower: str, upper: str) -> None:
    # Maxima 5.46 announces "Principal Value" here; 5.49 answers 0 and iπ silently.
    # Both integrals diverge: no finite value may be chosen, Maxima's least of all.
    pf = portfolio("maxima")
    try:
        r = pf.run(definite(f, lower, upper), complete=True)
        assert r.chosen is None or _infinite(r.chosen.answer), r
        assert all(v.engine != "maxima" or _infinite(v.answer) for v in r.verified), r
    finally:
        pf.close()


def _infinite(e: Expr) -> bool:
    return e in (Const(ConstKind.INF), Const(ConstKind.NEG_INF))


def test_fricas_poles(fricas: ProcessEngine) -> None:
    out = fricas.solve(definite(r"\frac{1}{x^2}", "-1", "1"), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == "unevaluated"
    out = fricas.solve(definite(r"\frac{1}{x}", "1", r"\infty"), SECONDS)
    assert isinstance(out, Candidate) and out.answer == Const(ConstKind.INF)


def portfolio(*names: str) -> Portfolio:
    engines = [ENGINES[n]() for n in names if shutil.which(n) is not None]
    if len(engines) < len(names):
        pytest.skip("needs " + ", ".join(names))
    return Portfolio([*engines, SympyEngine()], seconds=SECONDS)


@pytest.mark.slow
def test_spike_wrong_fricas_value_is_rejected() -> None:
    pf = portfolio("fricas", "giac")
    try:
        task = definite(r"\frac{1}{\cos x+2}", "0", r"2\pi")
        r = pf.run(task, complete=True)
        assert "fricas" in [j.engine for j in r.rejected]  # π/√3 (with "noPole")
        assert r.chosen is not None
        reference = oracle.integrate_definite(task.expr, x, Int(0), p(r"2\pi"))
        assert equivalent(r.chosen.answer, reference).status in OK
    finally:
        pf.close()


@pytest.mark.slow
def test_principal_values_are_not_answers() -> None:
    pf = portfolio("giac", "maxima", "fricas")
    try:
        for task in (definite(r"\tan x", "0", r"\pi"), definite(r"\frac{1}{x}", "-1", "1")):
            r = pf.run(task, complete=True)
            assert r.chosen is None and r.divergent, r
        r = pf.run(definite(r"\frac{1}{x}", "1", r"\infty"), complete=True)
        assert r.divergent and r.chosen is not None and r.chosen.answer == INF
    finally:
        pf.close()


@pytest.mark.slow
def test_complete_mode_is_deterministic() -> None:
    pf = portfolio("giac", "maxima", "fricas")
    try:
        tasks = [
            indefinite(r"\frac{1}{x\sqrt{x^2-1}}"),
            indefinite(r"\frac{1}{2+\sin x}"),
            definite(r"\frac{\sin x}{x}", "0", r"\infty"),
        ]
        first = [pf.run(t, complete=True) for t in tasks]
        second = [pf.run(t, complete=True) for t in tasks]
        for a, b in zip(first, second, strict=True):
            assert a.chosen is not None and b.chosen is not None
            assert repr(a.chosen.answer) == repr(b.chosen.answer)
            assert [v.engine for v in a.verified] == [v.engine for v in b.verified]
        # every answer to ∫dx/(x√(x²−1)) shown is real and right for x < −1 too
        assert first[0].chosen is not None
        assert antiderivative(tasks[0].expr, first[0].chosen.answer, x).status in OK
    finally:
        pf.close()


# -- limits (P3.2) ------------------------------------------------------------------------------
# Every value is compared with SymPy's (``oracle.limit``); where SymPy says
# there is no limit, no engine may give a value.
def limit_of(latex: str) -> Task:
    lim = p(latex)
    assert isinstance(lim, Limit)
    return limit_task(lim.expr, lim.var, lim.point, lim.side)


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to 0}\frac{\sin x}{x}",
        r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^{x}",
        r"\lim_{x\to 0}(1-x)^{\frac{1}{6x}}",
        r"\lim_{x\to 0^{+}}x\ln x",
        r"\lim_{x\to 0}\frac{\sin(ax)}{x}",
        r"\lim_{x\to\infty}x^2",
        r"\lim_{x\to 0^{-}}\frac{1}{x}",
        r"\lim_{x\to -\infty}e^{-x}",
    ],
)
def test_limit_values_agree_with_sympy(engine: ProcessEngine, latex: str) -> None:
    task = limit_of(latex)
    assert task.point is not None
    reference = oracle.limit(task.expr, task.var, task.point, task.side)
    out = engine.solve(task, SECONDS)
    assert isinstance(out, Candidate), out
    assert equivalent(out.answer, reference).status in OK, (out.answer, reference)


@pytest.mark.parametrize(
    "latex",
    [
        r"\lim_{x\to 0}\sin\frac{1}{x}",
        r"\lim_{x\to\infty}\sin x",
        r"\lim_{x\to 0}\frac{1}{x}",
        r"\lim_{x\to 0}\frac{|x|}{x}",
        r"\lim_{x\to 0}e^{\frac{1}{x}}",
    ],
)
def test_no_limit_is_not_a_value(engine: ProcessEngine, latex: str) -> None:
    task = limit_of(latex)
    sympy_says = SympyEngine().solve(task, SECONDS)
    assert isinstance(sympy_says, NoAnswer) and sympy_says.reason == "no_limit", sympy_says
    out = engine.solve(task, SECONDS)
    assert isinstance(out, NoAnswer), out
    assert out.reason in ("no_limit", "sides_differ", "divergent", "error"), out


# Each engine's own way of saying there is no value (docs/13 §3.8).
LIMIT_CONVENTIONS: list[tuple[str, str, str]] = [
    ("giac", r"\lim_{x\to 0}\frac{1}{x}", "divergent"),  # infinity (unsigned)
    ("maxima", r"\lim_{x\to 0}\frac{1}{x}", "divergent"),  # infinity (complex)
    ("fricas", r"\lim_{x\to 0}\frac{1}{x}", "sides_differ"),  # a record of two sides
    ("giac", r"\lim_{x\to 0}\frac{|x|}{x}", "sides_differ"),  # "Unidirectional limits …"
    ("maxima", r"\lim_{x\to 0}\frac{|x|}{x}", "no_limit"),  # und
    ("giac", r"\lim_{x\to 0}\sin\frac{1}{x}", "no_limit"),  # bounded_function(…)
    ("maxima", r"\lim_{x\to 0}\sin\frac{1}{x}", "no_limit"),  # ind
    ("fricas", r"\lim_{x\to 0}\sin\frac{1}{x}", "no_limit"),  # "failed"
    ("giac", r"\lim_{x\to 0}e^{\frac{1}{x}}", "no_limit"),  # undef
]


@pytest.mark.parametrize(("name", "latex", "reason"), LIMIT_CONVENTIONS)
def test_limit_conventions(
    request: pytest.FixtureRequest, name: str, latex: str, reason: str
) -> None:
    engine: ProcessEngine = request.getfixturevalue(name)
    out = engine.solve(limit_of(latex), SECONDS)
    assert isinstance(out, NoAnswer) and out.reason == reason, out


def test_engines_agree_where_the_numeric_check_cannot_decide() -> None:
    # ln(-ln x)/ln x → 0 too slowly for the numeric evaluation of the limit
    pf = portfolio("giac", "maxima", "fricas")
    try:
        task = limit_of(r"\lim_{x\to 0^{+}}\frac{\ln(-\ln x)}{\ln x}")
        assert task.point is not None
        reference = oracle.limit(task.expr, task.var, task.point, task.side)
        lim = Limit(task.expr, task.var, task.point, task.side)
        assert equivalent(lim, reference).status is VStatus.UNKNOWN
        r = pf.run(task, complete=True)
        assert r.chosen is not None and r.chosen.engine == "sympy"
        assert equivalent(r.chosen.answer, reference).status in OK
        assert r.chosen.agreed == ("giac", "maxima", "fricas")
        # SymPy's value alone is not accepted
        r = Portfolio([SympyEngine()], seconds=SECONDS).run(task, complete=True)
        assert r.chosen is None
    finally:
        pf.close()
