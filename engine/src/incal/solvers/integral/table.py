"""The table of standard antiderivatives (docs/06 §2.1, tier T0).

:func:`table_entry` recognises an integrand ``F(u)`` from the table, where
``u`` is the variable ``x`` or a linear expression ``ax + b``, and returns the
antiderivative ``\\frac{1}{a} G(u)``. Entries:

* powers ``u^n`` (``n ≠ -1``), ``\\frac{1}{u}`` (``\\ln|u|``), roots;
* ``e^u``, ``b^u``;
* the six trigonometric and six hyperbolic functions, ``\\sec^2``, ``\\csc^2``,
  ``\\sec\\tan``, ``\\csc\\cot`` and their hyperbolic twins;
* ``\\frac{1}{u^2 + a^2}``, ``\\frac{1}{a^2 - u^2}``, ``\\frac{1}{u^2 - a^2}``,
  ``\\frac{1}{\\sqrt{a^2 - u^2}}``, ``\\frac{1}{\\sqrt{u^2 \\pm a^2}}`` with
  ``a`` a positive number, a square ``s^2`` or a parameter (with the
  condition that it is positive).

Every antiderivative is **real wherever the integrand is real** (logarithms
of absolute values), as the verifier requires (docs/13 §3.5).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction

from incal.algebra.terms import Term, is_positive, read_sum, write_sum
from incal.algebra.values import Surd, surd_expr, times_sqrt
from incal.ir.build import E, add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Meta,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.solvers.integral.common import depends, linear_parts, rational, tidy
from incal.verify.given import sign_given

_FN_POWER = Meta(hints=("fn_power",))


def fn(name: str, u: Expr) -> Expr:
    """``name(u)``."""
    return Apply(name, (u,))


def ln_abs(u: Expr) -> Expr:
    """``\\ln|u|``."""
    return fn("ln", fn("abs", u))


def squared(name: str, u: Expr) -> Expr:
    """``\\sec^2 u`` in function-power form."""
    return Pow(fn(name, u), Int(2), _FN_POWER)


@dataclass(frozen=True)
class Entry:
    """A table antiderivative of the integrand."""

    result: Expr
    """``\\frac{1}{a} G(u)``, tidied."""
    kind: str
    """The table entry (message suffix): ``power``, ``sin``, ``arctan``, …"""
    formula: Eq
    """The entry for the variable itself: ``\\int \\cos x\\,dx = \\sin x``."""
    inner: Expr
    """``u``: the variable, or the linear argument ``ax + b``."""
    slope: Expr
    """``a``: 1 when ``u`` is the variable."""
    conditions: tuple[Expr, ...] = ()

    @property
    def linear(self) -> bool:
        """True when the argument is ``ax + b`` rather than the variable."""
        return rational(self.slope) != 1 or not isinstance(self.inner, Sym)


Builder = Callable[[Expr], Expr]

_FUNCTIONS: dict[str, Builder] = {
    "sin": lambda u: Neg(fn("cos", u)),
    "cos": lambda u: fn("sin", u),
    "tan": lambda u: Neg(ln_abs(fn("cos", u))),
    "cot": lambda u: ln_abs(fn("sin", u)),
    "sec": lambda u: ln_abs(add(fn("sec", u), fn("tan", u))),
    "csc": lambda u: Neg(ln_abs(add(fn("csc", u), fn("cot", u)))),
    "sinh": lambda u: fn("cosh", u),
    "cosh": lambda u: fn("sinh", u),
    "tanh": lambda u: fn("ln", fn("cosh", u)),
    "coth": lambda u: ln_abs(fn("sinh", u)),
    "sech": lambda u: fn("arctan", fn("sinh", u)),
    "csch": lambda u: ln_abs(fn("tanh", tidy(Frac(u, Int(2))))),
    "exp": lambda u: Pow(E, u),
}
"""``∫ F(u) du`` for single functions."""

_SQUARES: dict[str, Builder] = {
    "sec": lambda u: fn("tan", u),
    "csc": lambda u: Neg(fn("cot", u)),
    "sech": lambda u: fn("tanh", u),
    "csch": lambda u: Neg(fn("coth", u)),
}
"""``∫ F(u)^2 du``."""

_PAIRS: dict[tuple[str, str], tuple[str, Builder]] = {
    ("sec", "tan"): ("sec_tan", lambda u: fn("sec", u)),
    ("csc", "cot"): ("csc_cot", lambda u: Neg(fn("csc", u))),
    ("sech", "tanh"): ("sech_tanh", lambda u: Neg(fn("sech", u))),
    ("csch", "coth"): ("csch_coth", lambda u: Neg(fn("csch", u))),
}
"""``∫ F(u) G(u) du`` for the derivative pairs."""

_RECIPROCAL_SQUARES: dict[str, tuple[str, Builder]] = {
    "cos": ("sec", lambda u: fn("tan", u)),
    "sin": ("csc", lambda u: Neg(fn("cot", u))),
    "cosh": ("sech", lambda u: fn("tanh", u)),
    "sinh": ("csch", lambda u: Neg(fn("coth", u))),
}
"""``∫ \\frac{du}{\\cos^2 u} = \\tan u`` and friends."""

_RECIPROCALS = {"tan": "cot", "cot": "tan"}
"""``∫ \\frac{du}{\\tan u} = \\ln|\\sin u|``"""


def table_entry(f: Expr, x: Sym, given: tuple[Expr, ...] = ()) -> Entry | None:
    """The table antiderivative of ``f``, or ``None``."""
    quadratic = _nonzero_slope(_quadratic(f, x, given))
    for found in (_power(f, x), _of_absolute(f, x), _exponential(f, x), _function(f, x), quadratic):
        if found is not None:
            return found
    return None


def _entry(  # noqa: PLR0917 - the parts of one table entry
    kind: str,
    u: Expr,
    x: Sym,
    build: Builder,
    integrand: Builder,
    conditions: tuple[Expr, ...] = (),
) -> Entry | None:
    """The entry for ``∫ integrand(u) dx`` with antiderivative ``build(u)``,
    or ``None`` if ``u`` is not linear in ``x``."""
    parts = linear_parts(u, x)
    if parts is None:
        return None
    a, _b = parts
    g = build(u)
    result = tidy(g if rational(a) == 1 else mul(Frac(Int(1), a), g))
    formula = Eq(Integral(integrand(x), x), build(x))
    return Entry(result, kind, formula, u, a, conditions)


# -- powers ---------------------------------------------------------------------------------
def _power(f: Expr, x: Sym) -> Entry | None:
    if f == x:
        return _power_entry(x, Int(1), x)
    if isinstance(f, Pow) and isinstance(f.base, Root) and not depends(f.exp, x):
        k, m = rational(f.base.index), rational(f.exp)
        if k is None or m is None or k.denominator != 1 or m.denominator != 1:
            return None
        return _root_entry(f.base.radicand, int(k), Int(int(m)), x)
    if isinstance(f, Pow) and depends(f.base, x) and not depends(f.exp, x):
        return _power_entry(f.base, f.exp, x)
    if isinstance(f, Root) and depends(f.radicand, x):
        parts = _radical(f)
        return None if parts is None else _root_entry(parts[0], parts[1], Int(parts[2]), x)
    if isinstance(f, Frac) and f.num == Int(1) and depends(f.den, x):
        den = f.den
        if isinstance(den, Pow) and not depends(den.exp, x):
            return _power_entry(den.base, _negated(den.exp), x)
        if isinstance(den, Root):
            parts = _radical(den)
            return None if parts is None else _root_entry(parts[0], parts[1], Int(-parts[2]), x)
        if linear_parts(den, x) is not None and not _scaled_variable(den, x):
            return _entry("reciprocal", den, x, ln_abs, lambda v: Frac(Int(1), v))
    return None


def _of_absolute(f: Expr, x: Sym) -> Entry | None:
    """``\\int |u|^r\\,du = \\frac{u|u|^r}{r + 1}`` and ``\\int u|u|^r\\,du =
    \\frac{|u|^{r+2}}{r + 2}``, also for ``\\sqrt{|u|}`` and ``\\frac{u^3}{|u|}``. An even power
    of ``u`` is one of ``|u|``."""
    bars = {n for _, n in f.walk() if isinstance(n, Apply) and n.fn == "abs" and depends(n, x)}
    if len(bars) != 1:
        return None
    (bar,) = bars
    assert isinstance(bar, Apply)
    u = bar.args[0]
    powers = _powers_of(f, u, bar)
    if powers is None or powers[0].denominator != 1:
        return None
    n, r = powers
    size = n - n % 2 + r  # what is left for |u|, next to u or alone

    def integrand(v: Expr) -> Expr:
        power = _absolute_power(v, size)
        return power if n % 2 == 0 else mul(v, power) if size else v

    def build(v: Expr) -> Expr:
        if n % 2 == 0:
            if size == -1:
                return Frac(mul(v, ln_abs(v)), fn("abs", v))
            return tidy(Frac(mul(v, _absolute_power(v, size)), num(size + 1)))
        if size == -2:
            return ln_abs(v)
        return tidy(Frac(_absolute_power(v, size + 2), num(size + 2)))

    return _entry("absolute", u, x, build, integrand)


def _absolute_power(v: Expr, r: Fraction) -> Expr:
    if r == 0:
        return Int(1)
    if r < 0:
        return Frac(Int(1), _absolute_power(v, -r))
    base = fn("abs", v)
    if r.denominator == 2:
        root = Root(base, Int(2))
        whole = r - Fraction(1, 2)
        return root if whole == 0 else Pow(base, num(r))
    return base if r == 1 else Pow(base, num(r))


def _powers_of(e: Expr, u: Expr, bar: Expr) -> tuple[Fraction, Fraction] | None:
    """``(n, r)`` for ``u^n|u|^r``"""
    if e == bar:
        return Fraction(0), Fraction(1)
    if e == u:
        return Fraction(1), Fraction(0)
    if e == Int(1):
        return Fraction(0), Fraction(0)
    if isinstance(e, (Pow, Root)):
        inner = _powers_of(e.children()[0], u, bar)
        k = rational(e.children()[1])
        if inner is None or not k or (isinstance(e, Root) and inner[0]):
            return None
        k = 1 / k if isinstance(e, Root) else k
        return (inner[0] * k, inner[1] * k) if k.denominator == 1 or not inner[0] else None
    if isinstance(e, (Mul, Frac)):
        parts = [_powers_of(k, u, bar) for k in e.children()]
        known = [p for p in parts if p is not None]
        if len(known) != len(parts):
            return None
        signs = [1, -1] if isinstance(e, Frac) else [1] * len(known)
        n = sum((s * p[0] for s, p in zip(signs, known, strict=True)), Fraction(0))
        r = sum((s * p[1] for s, p in zip(signs, known, strict=True)), Fraction(0))
        return n, r
    return None


def _negated(n: Expr) -> Expr:
    v = rational(n)
    return num(-v) if v is not None else tidy(Neg(n))


def _power_entry(base: Expr, n: Expr, x: Sym) -> Entry | None:
    if _scaled_variable(base, x):
        return None  # (2x)^n, \\frac{1}{2x}: the constant comes out first
    value = rational(n)
    if value == -1:
        return _entry("reciprocal", base, x, ln_abs, lambda v: Frac(Int(1), v))
    if value is not None:
        m = num(value + 1)
        conditions: tuple[Expr, ...] = ()
    else:
        m = tidy(add(n, Int(1)))
        conditions = (Ne(n, Neg(Int(1))),)
    return _entry(
        "power",
        base,
        x,
        lambda v: Frac(Pow(v, m), m),
        lambda v: v if value == 1 else Pow(v, n),
        conditions,
    )


def _scaled_variable(u: Expr, x: Sym) -> bool:
    """``u = ax`` with ``a ≠ 1`` (no constant term)."""
    parts = linear_parts(u, x)
    return parts is not None and rational(parts[1]) == 0 and rational(parts[0]) != 1


def _root_entry(u: Expr, k: int, m: Expr, x: Sym) -> Entry | None:
    """``∫ (\\sqrt[k]{u})^m dx``. Odd roots stay roots (the real root of a
    negative number); even roots are principal powers ``u^{m/k}``."""
    p = rational(m)
    if p is None or p.denominator != 1:
        return None
    exponent = Fraction(int(p), k)
    if exponent == -1:
        return None
    new = exponent + 1  # ∫ u^{m/k} = u^{m/k + 1} / (m/k + 1)
    if k % 2 == 0:
        return _entry(
            "power",
            u,
            x,
            lambda v: _times(
                1 / new, Root(v, Int(2)) if new == Fraction(1, 2) else Pow(v, num(new))
            ),
            lambda v: _root_power(v, k, int(p)),
        )
    # odd k: (\\sqrt[k]{u})^{m+k} · \\frac{k}{m+k}
    return _entry(
        "power",
        u,
        x,
        lambda v: _times(1 / new, _root_power(v, k, int(p) + k)),
        lambda v: _root_power(v, k, int(p)),
    )


def _times(c: Fraction, e: Expr) -> Expr:
    """``c·e`` as written in a formula: ``\\frac{3}{4}\\sqrt[3]{x^4}``,
    ``-\\frac{3}{\\sqrt[3]{x}}``."""
    if isinstance(e, Frac) and e.num == Int(1):
        shown: Expr = Frac(num(abs(c)), e.den)
    else:
        shown = mul(num(abs(c)), e)
    return Neg(shown) if c < 0 else shown


def _radical(r: Root) -> tuple[Expr, int, int] | None:
    """``\\sqrt[k]{u^m}`` as ``(u, k, m)``, meaning ``(\\sqrt[k]{u})^m``: a plain
    root has ``m = 1``; a root of an integer power splits for odd ``k`` (real
    odd roots are multiplicative: ``\\sqrt[3]{x^2} = (\\sqrt[3]{x})^2``)."""
    k = rational(r.index)
    if k is None or k.denominator != 1 or k < 2:
        return None
    inner = r.radicand
    if isinstance(inner, Pow) and k % 2 == 1:
        m = rational(inner.exp)
        if m is not None and m.denominator == 1:
            return inner.base, int(k), int(m)
    return inner, int(k), 1


def _root_power(v: Expr, k: int, m: int) -> Expr:
    """``(\\sqrt[k]{v})^m`` as it is written: ``\\sqrt[k]{v^m}``, or
    ``\\frac{1}{\\sqrt[k]{v^{-m}}}`` for negative ``m``."""
    root = Root(v if abs(m) == 1 else Pow(v, Int(abs(m))), Int(k))
    return root if m > 0 else Frac(Int(1), root)


# -- exponentials --------------------------------------------------------------------------------
def _exponential(f: Expr, x: Sym) -> Entry | None:
    if isinstance(f, Apply) and f.fn == "exp" and len(f.args) == 1:
        return _entry("exp", f.args[0], x, lambda v: Pow(E, v), lambda v: Pow(E, v))
    if not (isinstance(f, Pow) and depends(f.exp, x) and not depends(f.base, x)):
        return None
    base = f.base
    if isinstance(base, Const) and base.kind is ConstKind.E:
        return _entry("exp", f.exp, x, lambda v: Pow(E, v), lambda v: Pow(E, v))
    value = rational(base)
    if value is not None and (value <= 0 or value == 1):
        return None
    conditions: tuple[Expr, ...] = ()
    if value is None:
        conditions = (Gt(base, Int(0)), Ne(base, Int(1)))
    return _entry(
        "exp_base",
        f.exp,
        x,
        lambda v: Frac(Pow(base, v), fn("ln", base)),
        lambda v: Pow(base, v),
        conditions,
    )


# -- trigonometric and hyperbolic functions ----------------------------------------
def _function(f: Expr, x: Sym) -> Entry | None:
    if isinstance(f, Apply) and len(f.args) == 1 and f.fn in _FUNCTIONS and f.fn != "exp":
        name = f.fn
        return _entry(name, f.args[0], x, _FUNCTIONS[name], lambda v: fn(name, v))
    if (
        isinstance(f, Pow)
        and rational(f.exp) == 2
        and isinstance(f.base, Apply)
        and f.base.fn in _SQUARES
        and len(f.base.args) == 1
    ):
        name = f.base.fn
        return _entry(f"{name}2", f.base.args[0], x, _SQUARES[name], lambda v: squared(name, v))
    if isinstance(f, Mul) and len(f.factors) == 2:
        a, b = f.factors
        for first, second in ((a, b), (b, a)):
            if not (isinstance(first, Apply) and isinstance(second, Apply)):
                continue
            pair = _PAIRS.get((first.fn, second.fn))
            if pair is None or first.args != second.args or len(first.args) != 1:
                continue
            kind, build = pair
            return _entry(kind, first.args[0], x, build, _pair(first.fn, second.fn))
    if isinstance(f, Frac) and f.num == Int(1):
        den = f.den
        if isinstance(den, Apply) and den.fn in _RECIPROCALS and len(den.args) == 1:
            kind = _RECIPROCALS[den.fn]
            name = den.fn
            return _entry(
                kind, den.args[0], x, _FUNCTIONS[kind], lambda v: Frac(Int(1), fn(name, v))
            )
        if (
            isinstance(den, Pow)
            and rational(den.exp) == 2
            and isinstance(den.base, Apply)
            and den.base.fn in _RECIPROCAL_SQUARES
            and len(den.base.args) == 1
        ):
            name = den.base.fn
            kind, build = _RECIPROCAL_SQUARES[name]
            return _entry(
                f"{kind}2",
                den.base.args[0],
                x,
                build,
                lambda v: Frac(Int(1), squared(name, v)),
            )
    return None


def _pair(a: str, b: str) -> Builder:
    def integrand(v: Expr) -> Expr:
        return Mul((fn(a, v), fn(b, v)))

    return integrand


# -- quadratic forms ------------------------------------------------------------
def _quadratic(f: Expr, x: Sym, given: tuple[Expr, ...] = ()) -> Entry | None:
    """``\\frac{1}{u^2 + c}``, ``\\frac{1}{c - u^2}``, ``\\frac{1}{\\sqrt{c - u^2}}``,
    ``\\frac{1}{\\sqrt{u^2 + c}}`` with ``u`` linear (leading coefficient 1)."""
    if not (isinstance(f, Frac) and f.num == Int(1)):
        return None
    den = f.den
    if isinstance(den, Root) and rational(den.index) == 2:
        radicand = den.radicand
        split = _square_plus_constant(radicand, x, given)
        if split is None:
            return None
        u, sign, c = split
        if not _leading_negative(radicand, x):
            # \\frac{1}{\\sqrt{u^2 \\pm c}}: \\ln|u + \\sqrt{u^2 \\pm c}|
            plus = sign > 0

            def inside(v: Expr) -> Expr:
                return add(Pow(v, Int(2)), c if plus else Neg(c))

            return _entry(
                "ln_sqrt",
                u,
                x,
                lambda v: ln_abs(add(v, Root(inside(v), Int(2)))),
                lambda v: Frac(Int(1), Root(inside(v), Int(2))),
            )
        a = positive_root(c)  # \\frac{1}{\\sqrt{a^2 - u^2}} = (\\arcsin\\frac{u}{a})', a > 0
        if a is None:
            return None
        root, conditions = a
        return _entry(
            "arcsin",
            u,
            x,
            lambda v: fn("arcsin", _over(v, root)),
            lambda v: Frac(Int(1), Root(add(c, Neg(Pow(v, Int(2)))), Int(2))),
            conditions,
        )
    split = _square_plus_constant(den, x, given)
    if split is None:
        return None
    u, sign, c = split
    a = _square_root(c)
    if a is None:
        return None
    root, conditions = a
    if sign > 0:  # \\frac{1}{u^2 + a^2} = (\\frac{1}{a} \\arctan\\frac{u}{a})'
        return _entry(
            "arctan",
            u,
            x,
            lambda v: _scaled(root, fn("arctan", _over(v, root))),
            lambda v: Frac(Int(1), add(Pow(v, Int(2)), c)),
            conditions,
        )
    # \\frac{1}{u^2 - a^2} = (\\frac{1}{2a} \\ln|\\frac{u - a}{u + a}|)';
    # \\frac{1}{a^2 - u^2} is minus it
    flipped = sign < 0 and _leading_negative(den, x)
    return _entry(
        "ln_quotient_minus" if flipped else "ln_quotient",
        u,
        x,
        lambda v: _scaled(
            mul(Int(2), root),
            ln_abs(Frac(add(v, Neg(root)), add(v, root))),
            negative=flipped,
        ),
        lambda v: Frac(
            Int(1), add(c, Neg(Pow(v, Int(2)))) if flipped else add(Pow(v, Int(2)), Neg(c))
        ),
        conditions,
    )


def _square_plus_constant(
    e: Expr, x: Sym, given: tuple[Expr, ...] = ()
) -> tuple[Expr, int, Expr] | None:
    """``e = ±(u^2) + c`` or ``c ± u^2`` with ``u`` linear in ``x``, ``c`` (one term or
    more) free of ``x`` (and not zero): ``(u, s, |c|)`` where ``s`` is ``+1`` for
    ``u^2 + c`` (``c > 0``), ``-1`` for ``u^2 - c`` or ``c - u^2``. A
    coefficient of the square is taken into ``u``: ``4x^2 = (2x)^2``,
    ``2x^2 = (\\sqrt{2}x)^2``. The sign of ``u^2`` is recorded by
    :func:`_leading_negative`. With conditions of the question in ``given``,
    ``u^2 + c`` is ``u^2 - (-c)`` for ``c < 0``."""
    if not isinstance(e, Add):
        return None
    square: Expr | None = None
    constants: list[Expr] = []
    negative_square = False
    for t in e.terms:
        core, neg = (t.arg, True) if isinstance(t, Neg) else (t, False)
        if not depends(t, x):
            constants.append(t)
            continue
        found = _square_of(core, x)
        if found is None or square is not None:
            return None
        square, flip = found
        negative_square = neg != flip
    if square is None or not constants:
        return None
    constant = constants[0] if len(constants) == 1 else Add(tuple(constants))
    c_value = rational(constant)
    c_negative = c_value is not None and c_value < 0
    if isinstance(constant, Neg):
        c_negative, constant = True, constant.arg
    elif c_negative:
        assert c_value is not None
        constant = num(-c_value)
    if c_value == 0:
        return None
    if constant.free_symbols() and sign_given(constant, given) < 0:
        c_negative, constant = not c_negative, opposite(constant)
    if not negative_square and not c_negative:
        return square, 1, constant
    if negative_square != c_negative:
        return square, -1, constant
    return None  # -(u^2) - c: no real values


def opposite(e: Expr) -> Expr:
    """``b^2 - 4c`` for ``4c - b^2``, a positive term first."""
    terms = [Term(-t.coef, t.factors) for t in read_sum(e)]
    return write_sum(sorted(terms, key=lambda t: t.coef < 0))


def _square_of(t: Expr, x: Sym) -> tuple[Expr, bool] | None:
    """``t = ±u^2`` with ``u`` linear in ``x``: ``(u, negative)``."""
    if isinstance(t, Pow) and rational(t.exp) == 2:
        base, coef = t.base, Fraction(1)
    else:
        terms = read_sum(t)
        if len(terms) != 1 or not terms[0].factors:
            return None
        if len(terms[0].factors) > 1:
            found = _square_of_product(terms[0].factors, x)
            if found is None:
                return None
            base, coef = found, terms[0].coef
        else:
            (base, exp), coef = terms[0].factors[0], terms[0].coef
            if not isinstance(exp, Fraction) or exp != 2:
                return None
    if linear_parts(base, x) is None:
        return None
    if coef in (1, -1):
        return base, coef < 0
    return tidy(mul(surd_expr(sqrt_rational(abs(coef))), base)), coef < 0


def _square_of_product(factors: tuple[tuple[Expr, object], ...], x: Sym) -> Expr | None:
    """``a^2 x^2 = (ax)^2``: the base of a product of even powers of
    constants and ``x^2``."""
    halves: list[Expr] = []
    for base, exp in factors:
        if not isinstance(exp, Fraction) or exp.denominator != 1 or exp % 2 != 0:
            return None
        if depends(base, x) and (base != x or exp != 2):
            return None
        half = exp / 2
        halves.append(base if half == 1 else Pow(base, num(half)))
    return mul(*halves)


def _nonzero_slope(entry: Entry | None) -> Entry | None:
    """``entry`` with the condition ``a ≠ 0`` for a coefficient ``a`` of
    ``x`` that is not a number (``\\frac{1}{a}\\arctan(ax)``)."""
    if entry is None or rational(entry.slope) is not None:
        return entry
    slope = is_not_zero(entry.slope)
    return replace(entry, conditions=tuple(dict.fromkeys((*entry.conditions, *slope))))


def is_not_zero(e: Expr) -> tuple[Expr, ...]:
    """The condition ``a \\ne 0`` for ``-2a``, ``\\sqrt{3}a`` or ``a^2``; none for ``\\sqrt 2``."""
    terms = read_sum(e)
    if len(terms) == 1 and terms[0].coef:
        whole = tuple(
            (base, Fraction(1) if isinstance(exp, Fraction) and exp > 0 else exp)
            for base, exp in terms[0].factors
            if base.free_symbols()
        )
        e = write_sum([Term(Fraction(1), whole)])
    return _stated(Ne(e, Int(0)))


def _stated(condition: Ne | Gt) -> tuple[Expr, ...]:
    """``a ≠ 0`` and ``a > 0`` are said for letters, not for ``\\sqrt 2`` or ``1 + a^2``."""
    a = condition.lhs
    return () if is_positive(a) else (condition,)


def sqrt_rational(v: Fraction) -> Surd:
    """``\\sqrt{v}`` for ``v > 0`` as ``c\\sqrt{n}``
    (``\\sqrt{\\frac{3}{4}} = \\frac{1}{2}\\sqrt{3}``)."""
    return times_sqrt(Fraction(1, v.denominator), 1, v.numerator * v.denominator)


def _leading_negative(e: Expr, x: Sym) -> bool:
    assert isinstance(e, Add)
    return any(isinstance(t, Neg) and depends(t, x) for t in e.terms)


def _square_root(c: Expr) -> tuple[Expr, tuple[Expr, ...]] | None:
    """``a`` with ``a^2 = c`` and ``a > 0``: from a positive number (``\\sqrt{c}``
    simplified), a square ``s^2`` (``s``, with ``s ≠ 0``), or a parameter
    or ``π`` (``\\sqrt{c}`` with the condition ``c > 0`` for letters)."""
    value = rational(c)
    if value is not None:
        if value <= 0:
            return None
        return surd_expr(sqrt_rational(value)), ()
    base = whole_root(c)
    if base is not None:
        return base, is_not_zero(base)
    if isinstance(c, (Sym, Mul, Frac)) or (
        is_positive(c) if isinstance(c, (Const, Neg)) else isinstance(c, Add) and c.free_symbols()
    ):
        return _root(c), _stated(Gt(_without_number(c), Int(0)))
    return None


def _root(c: Expr) -> Expr:
    """``2\\sqrt{a}`` for ``\\sqrt{4a}``"""
    terms = read_sum(c)
    if len(terms) == 1 and terms[0].coef > 0:
        number, inside = sqrt_rational(terms[0].coef)
        if number != 1:
            root = Root(write_sum([Term(Fraction(inside), terms[0].factors)]), Int(2))
            return tidy(mul(num(number), root))
    return Root(c, Int(2))


def whole_root(c: Expr) -> Expr | None:
    """``a`` for ``a^2``, ``2ab`` for ``4a^2b^2``, and ``\\sqrt{3}a`` for ``3a^2``"""
    if isinstance(c, Pow) and rational(c.exp) == 2:
        return c.base
    terms = read_sum(c)
    if len(terms) != 1 or not terms[0].factors or terms[0].coef <= 0:
        return None
    halves: list[Expr] = []
    for base, exp in terms[0].factors:
        if not isinstance(exp, Fraction) or exp <= 0 or exp % 2 != 0:
            return None
        halves.append(base if exp == 2 else Pow(base, num(exp / 2)))
    return tidy(mul(surd_expr(sqrt_rational(terms[0].coef)), *halves))


def _without_number(e: Expr) -> Expr:
    """``a`` for ``2a``: they are 0 together, and positive together."""
    terms = read_sum(e)
    if len(terms) != 1 or not terms[0].factors or terms[0].coef <= 0:
        return e
    return write_sum([Term(Fraction(1), terms[0].factors)])


def positive_root(c: Expr) -> tuple[Expr, tuple[Expr, ...]] | None:
    """Like :func:`_square_root`, but ``|s|`` for a square ``s^2`` whose sign
    is not known (``\\sqrt{a^2} = |a|``), for the formulas that need the root
    to be positive (``\\arcsin\\frac{u}{a}``, ``u = a\\sin θ``)."""
    found = _square_root(c)
    if found is None:
        return None
    root, conditions = found
    if whole_root(c) is not None and not is_positive(root):
        return _size(root), conditions
    return found


def _size(e: Expr) -> Expr:
    """``\\sqrt{3}|a|`` for ``|\\sqrt{3}a|``"""
    terms = read_sum(e)
    if len(terms) != 1:
        return fn("abs", e)
    numbers = tuple(f for f in terms[0].factors if not f[0].free_symbols())
    letters = tuple(f for f in terms[0].factors if f[0].free_symbols())
    if terms[0].coef < 0 or not is_positive(write_sum([Term(Fraction(1), numbers)])):
        return fn("abs", e)
    rest = fn("abs", write_sum([Term(Fraction(1), letters)]))
    return tidy(mul(write_sum([Term(terms[0].coef, numbers)]), rest))


def _over(v: Expr, a: Expr) -> Expr:
    return v if rational(a) == 1 else Frac(v, a)


def _scaled(a: Expr, g: Expr, *, negative: bool = False) -> Expr:
    body = g if rational(a) == 1 else mul(Frac(Int(1), a), g)
    return Neg(body) if negative else body


TABLE_KINDS: tuple[str, ...] = (
    "power",
    "reciprocal",
    "absolute",
    "exp",
    "exp_base",
    *(k for k in _FUNCTIONS if k != "exp"),
    *(f"{k}2" for k in _SQUARES),
    *(kind for kind, _ in _PAIRS.values()),
    "arctan",
    "arcsin",
    "ln_sqrt",
    "ln_quotient",
    "ln_quotient_minus",
)
"""Message suffixes of the table entries (``int-table-sin``, …)."""
