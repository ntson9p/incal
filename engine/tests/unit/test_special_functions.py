"""The special functions of Phase 2.5 (ADR-0016): elliptic integrals,
``{}_2F_1``, ``Γ(a, x)``, ``E_n``, ``ψ`` and ``ψ^{(n)}``; and the zeta function
(ADR-0022 §7).

Expected numbers come from mpmath (the IR's reference, docs/03) or from
SymPy, never from here; expected derivatives from the SymPy oracle.
"""

from __future__ import annotations

from fractions import Fraction

import mpmath
import pytest

from incal import oracle
from incal.core.rules import Context
from incal.core.steps import Derivation, VStatus
from incal.ir.build import add, deriv, mul, power, sym
from incal.ir.nodes import Apply, Derivative, Domain, Expr, Frac, Int, Neg, Sym
from incal.oracle.sympy_adapter import from_sympy, to_sympy
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.present.text import to_text
from incal.solvers.derivative import solve_derivative
from incal.verify import equivalent, verify_derivation, worst_status
from incal.verify.evaluate import mp_value

x, m, n, a = sym("x"), sym("m"), sym("n"), sym("a")
WHOLE = Sym("n", Domain.INTEGER)  # the index in ``J_n(x)``
HALF, THIRD = Frac(Int(1), Int(2)), Frac(Int(1), Int(3))
INNER = add(power(x, 2), Int(1))


def ap(fn: str, *args: Expr) -> Apply:
    return Apply(fn, args)


@pytest.mark.parametrize(
    ("fn", "count"),
    [
        ("EllipticF", 1),
        ("EllipticF", 3),
        ("EllipticE", 3),
        ("EllipticPi", 1),
        ("EllipticK", 2),
        ("hyp2f1", 3),
        ("uppergamma", 1),
        ("expint", 1),
        ("besselj", 1),
        ("digamma", 2),
        ("polygamma", 1),
        ("zeta", 2),
    ],
)
def test_arity_is_checked(fn: str, count: int) -> None:
    with pytest.raises(ValueError, match=fn):
        Apply(fn, (x,) * count)


# -- values: mpmath's conventions (parameter m = k^2, principal branches) ----------------
T = mpmath.mpf(3) / 10  # x = 3/10 below
VALUES: list[tuple[Expr, object]] = [
    (ap("li", Int(0)), lambda: mpmath.li(0)),  # 0, the end of its domain
    (ap("EllipticF", x, HALF), lambda: mpmath.ellipf(T, 0.5)),
    (ap("EllipticE", x, HALF), lambda: mpmath.ellipe(T, 0.5)),
    (ap("EllipticE", x), lambda: mpmath.ellipe(T)),
    (ap("EllipticK", x), lambda: mpmath.ellipk(T)),
    (ap("EllipticPi", HALF, x, THIRD), lambda: mpmath.ellippi(0.5, T, mpmath.mpf(1) / 3)),
    (ap("EllipticPi", x, THIRD), lambda: mpmath.ellippi(T, mpmath.mpf(1) / 3)),
    (ap("hyp2f1", HALF, THIRD, Int(2), x), lambda: mpmath.hyp2f1(0.5, mpmath.mpf(1) / 3, 2, T)),
    (ap("uppergamma", HALF, x), lambda: mpmath.gammainc(0.5, T)),
    (ap("expint", Int(3), x), lambda: mpmath.expint(3, T)),
    (ap("besselj", Int(0), x), lambda: mpmath.besselj(0, T)),
    (ap("besselj", THIRD, x), lambda: mpmath.besselj(mpmath.mpf(1) / 3, T)),
    (ap("digamma", x), lambda: mpmath.digamma(T)),
    (ap("polygamma", Int(2), x), lambda: mpmath.psi(2, T)),
    (ap("zeta", x), lambda: mpmath.zeta(T)),
    (ap("zeta", Neg(x)), lambda: mpmath.zeta(-T)),
    (ap("zeta", add(x, Int(2))), lambda: mpmath.zeta(T + 2)),
]


@pytest.mark.parametrize(("e", "expected"), VALUES, ids=lambda v: getattr(v, "fn", ""))
def test_values_are_mpmaths(e: Expr, expected: object) -> None:
    with mpmath.workdps(30):
        assert callable(expected)
        assert mpmath.almosteq(mp_value(e, {x: T}), expected(), 1e-25)


def test_quasi_periodic_amplitude() -> None:
    # F(φ + π|m) = F(φ|m) + 2K(m), as mpmath and Mathematica extend it
    with mpmath.workdps(30):
        phi = mpmath.mpf(4)
        for fn, complete in (("EllipticF", mpmath.ellipk), ("EllipticE", mpmath.ellipe)):
            value = mp_value(ap(fn, x, HALF), {x: phi})
            assert mpmath.almosteq(
                value, mp_value(ap(fn, x, HALF), {x: phi - mpmath.pi}) + 2 * complete(0.5)
            )
        pi_value = mp_value(ap("EllipticPi", THIRD, x, HALF), {x: phi})
        assert mpmath.almosteq(pi_value, mpmath.ellippi(mpmath.mpf(1) / 3, phi, 0.5))


@pytest.mark.parametrize(
    "e",
    [
        ap("EllipticK", Int(1)),  # logarithmic singularity
        ap("digamma", Neg(Int(2))),  # pole
        ap("zeta", Int(1)),  # pole
        ap("uppergamma", Int(0), Int(0)),
        ap("expint", Int(1), Int(0)),
        ap("hyp2f1", Int(1), Int(1), Neg(Int(2)), x),  # c a non-positive integer
    ],
)
def test_no_value_at_singularities(e: Expr) -> None:
    assert mp_value(e, {x: T}) is None


def test_hyp2f1_parameters_that_are_integers_up_to_rounding() -> None:
    # at n = -1/3, 1/n is -3 only up to the rounding of the sample point
    inverse = Frac(Int(1), n)
    with mpmath.workdps(50):
        env = {n: mpmath.mpf(-1) / 3, x: T}
        # c = 1 + 1/n = -2 is a pole that b = 1/n = -3 does not cut short
        pole = ap("hyp2f1", Int(1), inverse, add(Int(1), inverse), x)
        assert mp_value(pole, env) is None
        assert mp_value(Derivative(pole, x), env) is None
        # a = c = 1/n = -3: the series ends first, a polynomial
        ends = mp_value(ap("hyp2f1", inverse, Int(1), inverse, x), env)
        assert mpmath.almosteq(ends, mpmath.hyp2f1(-3, 1, -3, T), 1e-40)


# -- SymPy, both ways ---------------------------------------------------------------------
SYMPY: list[Expr] = [
    ap("EllipticF", x, m),
    ap("EllipticE", x, m),
    ap("EllipticE", m),
    ap("EllipticK", m),
    ap("EllipticPi", n, x, m),
    ap("EllipticPi", n, m),
    ap("hyp2f1", HALF, a, Int(3), x),  # SymPy orders a and b (2F1 is symmetric in them)
    ap("uppergamma", a, x),
    ap("expint", n, x),
    ap("besselj", n, x),
    ap("digamma", x),
    ap("polygamma", Int(2), x),
]


@pytest.mark.parametrize("e", SYMPY, ids=lambda e: e.fn)
def test_sympy_round_trip(e: Apply) -> None:
    assert from_sympy(to_sympy(e)) == e


@pytest.mark.parametrize("e", SYMPY, ids=lambda e: e.fn)
def test_sympy_agrees_with_mpmath(e: Apply) -> None:
    point = {x: Fraction(3, 10), m: Fraction(1, 3), n: Fraction(1, 5), a: Fraction(3, 2)}
    s = to_sympy(e)
    subs = {
        to_sympy(k): to_sympy(Frac(Int(v.numerator), Int(v.denominator))) for k, v in point.items()
    }
    theirs = complex(s.subs(subs).evalf(30))
    with mpmath.workdps(30):
        ours = mp_value(e, {k: mpmath.mpf(v.numerator) / v.denominator for k, v in point.items()})
        assert mpmath.almosteq(ours, theirs, 1e-14)


def test_sympy_lowergamma_is_gamma_minus_uppergamma() -> None:
    import sympy  # noqa: PLC0415 - SymPy only to build the oracle's own form

    e = from_sympy(sympy.lowergamma(sympy.Rational(1, 3), sympy.Symbol("x", real=True)))
    with mpmath.workdps(30):
        assert mpmath.almosteq(mp_value(e, {x: T}), mpmath.gammainc(mpmath.mpf(1) / 3, 0, T))


# -- derivatives ------------------------------------------------------------------------------
CTX = Context(variable=x)

DERIVATIVES: list[tuple[Expr, str]] = [
    (ap("EllipticF", x, m), "diff.elliptic_f"),
    (ap("EllipticE", x, m), "diff.elliptic_e"),
    (ap("EllipticPi", HALF, x, THIRD), "diff.elliptic_pi"),
    (ap("EllipticK", x), "diff.elliptic_k"),
    (ap("EllipticE", x), "diff.elliptic_e_complete"),
    (ap("hyp2f1", HALF, Int(2), Int(3), x), "diff.hyp2f1"),
    (ap("uppergamma", a, x), "diff.uppergamma"),
    (ap("expint", Int(1), x), "diff.expint"),
    (ap("expint", n, x), "diff.expint"),
    (ap("besselj", Int(0), x), "diff.besselj"),
    (ap("besselj", Int(3), x), "diff.besselj"),
    (ap("besselj", n, x), "diff.besselj"),
    (ap("digamma", x), "diff.digamma"),
    (ap("polygamma", Int(2), x), "diff.polygamma"),
    (ap("Gamma", x), "diff.gamma"),
]


def _checked(p: Derivative) -> Derivation:
    d = solve_derivative(p, CTX)
    assert d is not None, f"no derivation for {p}"
    d = verify_derivation(d, oracle.symbolic_equal)
    assert worst_status(d.steps) in (VStatus.PASSED, VStatus.NUMERIC)
    expected = oracle.differentiate(p.expr, p.var, p.order)
    agree = equivalent(d.result, expected, oracle.symbolic_equal)
    assert agree.status in (VStatus.PASSED, VStatus.NUMERIC), agree.method
    return d


@pytest.mark.parametrize(("f", "rule"), DERIVATIVES, ids=lambda v: getattr(v, "fn", v))
def test_derivative_by_the_table(f: Expr, rule: str) -> None:
    assert _checked(deriv(f, x)).rule_ids()[0] == rule


@pytest.mark.parametrize(("f", "rule"), DERIVATIVES, ids=lambda v: getattr(v, "fn", v))
def test_derivative_with_the_chain_rule(f: Apply, rule: str) -> None:
    i = next(k for k, arg in enumerate(f.args) if arg == x)
    inner = f.replace_at((i,), INNER)
    d = _checked(deriv(inner, x))
    assert d.rule_ids()[0] == "diff.chain"
    assert rule not in d.rule_ids()


def test_amplitude_of_an_engine_answer() -> None:
    # FriCAS's ellipticF(x, -1) is read as F(arcsin x | -1)
    _checked(deriv(ap("EllipticF", ap("arcsin", x), Neg(Int(1))), x))


def test_no_table_entry_when_two_arguments_move() -> None:
    d = solve_derivative(deriv(ap("EllipticF", x, x), x), CTX)
    assert d is None or not any(r.startswith("diff.elliptic") for r in d.rule_ids())


# -- LaTeX in and out ----------------------------------------------------------------------
LATEX: list[tuple[str, Expr]] = [
    ("\\operatorname{F}(x \\mid m)", ap("EllipticF", x, m)),
    ("\\operatorname{E}(x \\mid m)", ap("EllipticE", x, m)),
    ("\\operatorname{E}(m)", ap("EllipticE", m)),
    ("\\operatorname{K}(1 - m)", ap("EllipticK", add(Int(1), Neg(m)))),
    ("\\Pi(n; x \\mid m)", ap("EllipticPi", n, x, m)),
    ("\\Pi(n \\mid m)", ap("EllipticPi", n, m)),
    (
        "{}_{2}F_{1}\\left(\\frac{1}{2}, 1; \\frac{3}{2}; x^{2}\\right)",
        ap("hyp2f1", HALF, Int(1), Frac(Int(3), Int(2)), power(x, 2)),
    ),
    ("\\Gamma\\left(\\frac{1}{3}, x\\right)", ap("uppergamma", THIRD, x)),
    ("E_{2}(x)", ap("expint", Int(2), x)),
    ("E_{n + 1}(2x)", ap("expint", add(n, Int(1)), mul(Int(2), x))),
    ("\\psi(x)", ap("digamma", x)),
    ("\\psi^{(1)}(x + 1)", ap("polygamma", Int(1), add(x, Int(1)))),
    # the bare argument of \sin ends at a function name, but not at \psi
    ("\\sin x\\operatorname{K}(x)", mul(ap("sin", x), ap("EllipticK", x))),
    ("\\sin x{}_{2}F_{1}(a, a; a; x)", mul(ap("sin", x), ap("hyp2f1", a, a, a, x))),
    ("\\sin(x)\\psi(x)", mul(ap("sin", x), ap("digamma", x))),
    ("\\psi \\cdot (x + 1)", mul(sym("psi"), add(x, Int(1)))),
    ("\\psi^{2} \\cdot (x + 1)", mul(power(sym("psi"), 2), add(x, Int(1)))),
    ("\\psi(x)^{2}", power(ap("digamma", x), 2)),
    ("\\zeta(x)^{2}", power(ap("zeta", x), 2)),
    ("\\zeta(x)", ap("zeta", x)),
    ("\\Gamma(x)\\zeta(x + 1)", mul(ap("Gamma", x), ap("zeta", add(x, Int(1))))),
    ("\\zeta \\cdot (x + 1)", mul(sym("zeta"), add(x, Int(1)))),
    ("J_{0}(x)", ap("besselj", Int(0), x)),
    ("J_{n + 1}(2x)", ap("besselj", add(WHOLE, Int(1)), mul(Int(2), x))),
    ("xJ_{1}(x)^{2}", mul(x, power(ap("besselj", Int(1), x), 2))),
    ("2E_{1}(x)", mul(Int(2), ap("expint", Int(1), x))),
    (
        "\\operatorname{F}(\\operatorname{F}(x \\mid m) \\mid m)",
        ap("EllipticF", ap("EllipticF", x, m), m),
    ),
]


@pytest.mark.parametrize(("source", "e"), LATEX, ids=[s for s, _ in LATEX])
def test_latex_round_trip(source: str, e: Expr) -> None:
    assert to_latex(e) == source
    assert parse_latex(source).expr == e


@pytest.mark.parametrize(
    ("source", "e"),
    [
        ("F(\\varphi \\mid m)", ap("EllipticF", sym("varphi"), m)),
        ("E(\\varphi \\mid m)", ap("EllipticE", sym("varphi"), m)),
        ("{}_2F_1(a, b; c; z)", ap("hyp2f1", a, sym("b"), sym("c"), sym("z"))),
        ("E_n(x)", ap("expint", n, x)),
        ("J_n(x)", ap("besselj", WHOLE, x)),
        ("J_0^2(x)", power(ap("besselj", Int(0), x), 2)),
        ("J_1 x", mul(sym("J_1"), x)),
        # a letter in the whole problem when it stands alone somewhere
        ("J_1(x+1)+J_1", add(mul(sym("J_1"), add(x, Int(1))), sym("J_1"))),
        ("\\Gamma(a, x)", ap("uppergamma", a, x)),
        ("\\psi^{(n)}(x)", ap("polygamma", n, x)),
        ("\\operatorname{polygamma}(1, x)", ap("polygamma", Int(1), x)),
        ("\\operatorname{digamma}(x)", ap("digamma", x)),
        ("\\operatorname{zeta}(x)", ap("zeta", x)),
        ("\\zeta x", mul(sym("zeta"), x)),
        ("\\zeta^2(x+1)", mul(power(sym("zeta"), 2), add(x, Int(1)))),
        # a damping ratio stays a letter in the whole problem
        (
            "2\\zeta n x + \\zeta(x+1)",
            add(mul(Int(2), sym("zeta"), n, x), mul(sym("zeta"), add(x, Int(1)))),
        ),
    ],
)
def test_other_spellings(source: str, e: Expr) -> None:
    assert parse_latex(source).expr == e


def test_psi_call_is_an_assumption() -> None:
    result = parse_latex("\\psi(x + 1)")
    assert result.expr == ap("digamma", add(x, Int(1)))
    (assumption,) = result.assumptions
    assert (assumption.id, assumption.chosen, assumption.alternatives) == (
        "fn-call",
        "call",
        ("product",),
    )
    product = parse_latex("\\psi(x + 1)", overrides={"fn-call": "product"}).expr
    assert product == mul(sym("psi"), add(x, Int(1)))


def test_italic_k_is_a_product() -> None:
    # K(m) and E(m) are products: only \operatorname{K} and \operatorname{E} are calls
    assert parse_latex("K(m)").expr == mul(sym("K"), m)


@pytest.mark.parametrize(
    ("source", "key"),
    [
        ("(x; y)", "parse-misplaced-separator"),
        ("f(x \\mid y)", "parse-misplaced-separator"),
        ("\\sin(x; y)", "parse-function-arity"),
        ("\\Gamma(a; x)", "parse-function-arity"),
        ("\\operatorname{F}(x, m)", "parse-function-arity"),
        ("\\operatorname{K}(x \\mid m)", "parse-function-arity"),
        ("\\Pi(x)", "parse-function-arity"),
        ("\\Pi(n, x, m)", "parse-function-arity"),
        ("{}_2F_1(a, b, c, z)", "parse-function-arity"),
        ("{}_2F_1(x)", "parse-function-arity"),
        ("E_{2}(x \\mid y)", "parse-function-arity"),
    ],
)
def test_latex_errors(source: str, key: str) -> None:
    with pytest.raises(ParseError) as err:
        parse_latex(source)
    assert err.value.key == key, err.value.message


def test_text_names() -> None:
    assert to_text(ap("uppergamma", a, x)) == "gamma(a, x)"
    assert to_text(ap("EllipticF", x, m)) == "EllipticF(x, m)"
