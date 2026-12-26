"""Products and sums in a normal form (docs/05 §4.1, Phase 1).

A **term** is ``c · b₁^e₁ · b₂^e₂ ⋯``: an exact rational coefficient ``c``
and powers of bases that are not numbers. Exponents are exact rationals or,
for ``e^{2x}``, normalized expressions. Reading a term

* multiplies the numbers (``3·2x → 6x``) and folds numeric sub-expressions;
* merges powers of equal bases (``x·x^2 → x^3``, ``\\frac{x}{x^3} → x^{-2}``);
* applies the power laws only where they hold for real values:
  ``(ab)^n = a^n b^n`` and ``(b^a)^n = b^{an}`` for integer ``n``, and for any
  exponent when the base is positive (``e^u``, positive numbers). ``\\sqrt{x^2}``
  therefore stays ``\\sqrt{x^2}`` (it is ``|x|``, not ``x``);
* reads an even root ``\\sqrt[2k]{u}`` as ``u^{1/2k}`` (the same principal
  value) and keeps an odd root ``\\sqrt[3]{u}`` as a base of its own (it is real
  for negative ``u``, where ``u^{1/3}`` is not).

Writing a term back gives the **display form**: the number first, then
constants, variables (alphabetical), brackets, exponentials and functions;
negative exponents as a fraction (``-\\frac{2}{x^{3}}``); ``u^{1/2}`` as
``\\sqrt{u}``.

A **sum** is a list of terms. :class:`Options` switches on the operations of
the later simplification stages (factor out common factors, expand, combine
like terms), so that each stage can be shown and verified as its own step
(:mod:`incal.algebra.simplify`). Nothing here calls SymPy.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from math import gcd, lcm
from typing import cast

from incal.algebra import poly
from incal.core.work import charge
from incal.ir.build import num
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    Apply,
    At,
    BigOperator,
    Bounds,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Integral,
    Le,
    Limit,
    Lt,
    Meta,
    Mul,
    Ne,
    Neg,
    Piecewise,
    Pow,
    Rat,
    Root,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.normal import canonical_key, rational_value

Exponent = Fraction | Expr
"""An exponent: an exact rational, or a normalized non-numeric expression."""

MAX_EXPANDED_TERMS = 16
"""Products of sums are expanded only when the result has at most this many
terms (before like terms are combined)."""

_MAX_NUMERIC_EXPONENT = 64
_MAX_FOLDED_BITS = 4096
"""The largest numerator or denominator (in bits, about 1233 digits) a power
of a number is worked out to; larger powers stay written as powers."""
_MAX_PASSES = 4
_E = Const(ConstKind.E)


@dataclass(frozen=True)
class Options:
    """Which simplification operations are on (each stage adds one)."""

    factor: bool = False
    """Factor common factors that are not plain monomials out of a sum
    (``e^x\\sin x + e^x\\cos x → e^x(\\sin x + \\cos x)``) and pull the
    rational content out of a sum that is a factor (``\\frac{1}{2} - \\frac{x}{2}
    → \\frac{1}{2}(1 - x)``)."""
    expand: bool = False
    """Distribute products over sums inside a sum of several terms."""
    combine: bool = False
    """Combine like terms and put polynomial terms in descending degree."""
    decimal: bool = False
    """Show coefficients as decimals (the input used decimals)."""
    cancel: bool = False
    """Cancel common factors of a numerator and a denominator
    (``\\frac{x^2 + x}{x^3} → \\frac{x + 1}{x^2}``, polynomial GCDs)."""
    identities: bool = False
    """Use the Pythagorean and quotient identities of trigonometric and
    hyperbolic functions (``\\sin^2 x + \\cos^2 x → 1``,
    ``\\frac{\\sin x}{\\cos x} → \\tan x``)."""


@dataclass(frozen=True)
class Term:
    """``coef · Π base^exp`` (bases in first-occurrence order)."""

    coef: Fraction
    factors: tuple[tuple[Expr, Exponent], ...] = ()

    def key(self) -> str:
        """Like-term key: equal for terms that differ only in the coefficient
        or in the order of their factors."""
        parts = sorted(f"{canonical_key(b)}^{_exp_key(e)}" for b, e in self.factors)
        return "*".join(parts)

    def times(self, other: Term) -> Term:
        """The product of two terms (powers of equal bases merged)."""
        acc = _Acc()
        acc.coef = self.coef * other.coef
        for b, e in (*self.factors, *other.factors):
            acc.mul_power(b, e)
        return acc.term()


# ---------------------------------------------------------------------------
# Public entry points
# ---------------------------------------------------------------------------
def normalize(expr: Expr, opts: Options | None = None) -> Expr:
    """The display normal form of ``expr`` under ``opts`` (idempotent).

    Unevaluated calculus nodes (``Derivative``, ``Integral``, …) are left
    untouched; equations and lists are normalized side by side.
    """
    o = opts or Options()
    if not o.decimal and any(isinstance(n, Dec) for _, n in expr.walk()):
        o = replace(o, decimal=True)
    out = _normalize(expr, o)
    for _ in range(_MAX_PASSES):
        # A sub-expression can simplify to a number only once its parent was
        # read (\sqrt{x - x}); repeat until nothing changes.
        again = _normalize(out, o)
        if again == out:
            break
        out = again
    return out


def read_sum(expr: Expr, opts: Options | None = None) -> list[Term]:
    """``expr`` as a list of normalized terms."""
    return _sum_terms(expr, opts or Options(), in_product=False)


def write_sum(terms: Sequence[Term], opts: Options | None = None) -> Expr:
    """The display form of a list of terms."""
    return _display_sum(terms, opts or Options())


def expand(expr: Expr, opts: Options | None = None) -> Expr:
    """``expr`` multiplied out: every term distributed over its sums (and
    small whole powers of sums), like terms combined. A fraction whose
    denominator is a monomial is split term by term
    (``\\frac{x^2 + 1}{x} → x + \\frac{1}{x}``)."""
    o = opts or Options(combine=True)
    terms = _expand(_sum_terms(expr, o, in_product=False), o, powers=True)
    return _display_sum(_order_terms(_combine_like_terms(terms)), o)


def is_positive(e: Expr) -> bool:
    """A cheap, sound test for ``e > 0`` at every real point: positive
    numbers, ``π``, ``e``, ``e^u``, letters given as positive and
    products/quotients/powers of those."""
    v = rational_value(e)
    if v is not None:
        return v > 0
    if isinstance(e, Sym):
        return e.domain is Domain.POSITIVE
    if isinstance(e, Neg):
        return _is_negative(e.arg)
    if isinstance(e, Const):
        return e.kind in (ConstKind.E, ConstKind.PI, ConstKind.EULER)
    if isinstance(e, Apply) and e.fn == "exp":
        return True
    if isinstance(e, Pow):
        if is_positive(e.base) and _is_real_valued(e.exp):
            return True
        q = rational_value(e.exp)
        return q is not None and q.denominator == 1 and q.numerator % 2 == 0 and _nonzero(e.base)
    if isinstance(e, Root):
        return is_positive(e.radicand)
    if isinstance(e, Mul):
        return _has_sign(e.factors, 1)
    if isinstance(e, Add):
        # x^2 + 1: nonnegative terms, one of them positive
        return all(is_nonnegative(c) for c in e.terms) and any(is_positive(c) for c in e.terms)
    if isinstance(e, Frac):
        return _has_sign((e.num, e.den), 1)
    return False


def _is_negative(e: Expr) -> bool:
    """The same for ``e < 0``: a letter given as negative, and what has its sign."""
    v = rational_value(e)
    if v is not None:
        return v < 0
    if isinstance(e, Sym):
        return e.domain is Domain.NEGATIVE
    if isinstance(e, Neg):
        return is_positive(e.arg)
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        return q is not None and q.denominator == 1 and q % 2 == 1 and _is_negative(e.base)
    if isinstance(e, Mul):
        return _has_sign(e.factors, -1)
    if isinstance(e, Frac):
        return _has_sign((e.num, e.den), -1)
    if isinstance(e, Add):
        minus = [t.arg if isinstance(t, Neg) else Neg(t) for t in e.terms]
        return all(is_nonnegative(t) for t in minus) and any(is_positive(t) for t in minus)
    return False


def _has_sign(factors: Sequence[Expr], sign: int) -> bool:
    """The product of the factors is known to have the sign."""
    for f in factors:
        if is_positive(f):
            continue
        if not _is_negative(f):
            return False
        sign = -sign
    return sign > 0


def sign_of(e: Expr) -> int:
    """``1`` or ``-1`` for an expression with a known sign, else 0."""
    return 1 if is_positive(e) else -1 if _is_negative(e) else 0


def is_nonnegative(e: Expr) -> bool:
    """A cheap, sound test for ``e ≥ 0`` wherever ``e`` is defined: also even
    powers, absolute values and even roots."""
    if is_positive(e):
        return True
    v = rational_value(e)
    if v is not None:
        return v >= 0
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        if q is not None and q.denominator == 1 and q.numerator % 2 == 0:
            return _is_real_valued(e.base)
        return is_nonnegative(e.base) and _is_real_valued(e.exp)
    if isinstance(e, Apply) and e.fn == "abs":
        return True
    if isinstance(e, Root):
        index = rational_value(e.index)
        return (index is not None and index % 2 == 0) or is_nonnegative(e.radicand)
    if isinstance(e, (Mul, Add)):
        return all(is_nonnegative(c) for c in e.children())
    if isinstance(e, Frac):
        return is_nonnegative(e.num) and is_positive(e.den)
    return False


def _nonzero(e: Expr) -> bool:
    """``e`` is a nonzero number or has a sign (so an even power is positive)."""
    v = rational_value(e)
    return (v is not None and v != 0) or sign_of(e) != 0


# ---------------------------------------------------------------------------
# Normalization
# ---------------------------------------------------------------------------
_UNTOUCHED = (Derivative, Integral, Limit, At, Bounds, BigOperator, Transform, Piecewise)
_SIDE_BY_SIDE = (Eq, Ne, Lt, Le, Gt, Ge, Tuple)


def _normalize(e: Expr, o: Options) -> Expr:
    if isinstance(e, _UNTOUCHED):
        return e
    if isinstance(e, _SIDE_BY_SIDE):
        return e.rebuild(tuple(_normalize(c, o) for c in e.children()))
    return _display_sum(_sum_terms(e, o, in_product=False), o)


def _sum_terms(e: Expr, o: Options, *, in_product: bool) -> list[Term]:
    """Read a sum (or a single term) and apply the operations of ``o``."""
    terms: list[Term] = []
    summands = _summands(e)
    for summand in summands:
        t = _read_term(summand, o)
        if o.identities:
            t = _trig_quotients(t)
        if o.cancel:
            t = _cancel(t, o)
        if t.coef == 0:
            continue
        # (a + b) inside a sum is just a + b, and -(a + b) is -a - b next to
        # other terms (alone, the minus sign stays outside the bracket).
        sign_ok = t.coef == 1 or (t.coef == -1 and len(summands) > 1)
        if sign_ok and len(t.factors) == 1 and isinstance(t.factors[0][0], Add):
            base, exp = t.factors[0]
            if exp == 1:
                inner = _sum_terms(base, o, in_product=False)
                terms.extend(u if t.coef == 1 else replace(u, coef=-u.coef) for u in inner)
                continue
        terms.append(t)
    if o.factor and len(terms) >= 2:
        factored = _factor_common(terms, o, clear=in_product)
        if factored is not None:
            return [factored] if factored.coef != 0 else []
    if o.expand and len(terms) >= 2:
        plain = _expand(terms, o)
        powers = _expand(terms, o, powers=True)
        # (a + b)^2 - (a - b)^2: expand the powers too when the result is
        # smaller once like terms are combined.
        smaller = powers != plain and _size(powers, o) < _size(plain, o)
        terms = powers if smaller else plain
    if o.combine:
        terms = _combine_like_terms(terms)
        if o.identities:
            terms = _combine_like_terms(_pythagorean(terms))
        terms = _order_terms(terms)
    if o.factor and len(terms) >= 2 and (o.expand or o.combine):
        # Expanding and combining can leave a common factor (e^x x + e^x).
        factored = _factor_common(terms, o, clear=in_product)
        if factored is not None:
            return [factored] if factored.coef != 0 else []
    if o.factor and in_product and len(terms) >= 2:
        terms = _pull_content(terms, o)
    return terms


def _summands(e: Expr) -> list[Expr]:
    """The summands of nested sums (``(a + b) + c`` is ``a + b + c``)."""
    if isinstance(e, Add):
        out: list[Expr] = []
        for t in e.terms:
            out.extend(_summands(t))
        return out
    return [e]


def _read_term(e: Expr, o: Options) -> Term:
    acc = _Acc()
    _collect(e, Fraction(1), acc, o)
    return acc.term()


class _Acc:
    """Accumulates a product: coefficient and merged powers."""

    def __init__(self) -> None:
        self.coef = Fraction(1)
        self.order: list[str] = []
        self.bases: dict[str, Expr] = {}
        self.exps: dict[str, Exponent] = {}

    def mul_power(self, base: Expr, exp: Exponent) -> None:
        key = canonical_key(base)
        if key in self.exps:
            self.exps[key] = _add_exponents(self.exps[key], exp)
        else:
            self.order.append(key)
            self.bases[key] = base
            self.exps[key] = exp

    def term(self) -> Term:
        self._odd_roots()
        self._abs_powers()
        coef = self.coef
        factors: list[tuple[Expr, Exponent]] = []
        if coef == 0:
            return Term(Fraction(0))
        for key in self.order:
            base, exp = self.bases[key], self.exps[key]
            if _is_zero_exponent(exp):
                continue  # b^0 = 1 (b ≠ 0)
            value = rational_value(base)
            if value is not None and isinstance(exp, Fraction):
                folded = _rational_power(value, exp)
                if folded is not None:
                    coef *= folded
                    continue
            factors.append((base, exp))
        return Term(coef, tuple(factors))

    def _abs_powers(self) -> None:
        """``u^{2m} |u|^a = |u|^{2m + a}`` for real ``u`` and odd ``a``:
        ``\\frac{x^2}{|x|} = |x|``."""
        for key in list(self.order):
            base, exp = self.bases.get(key), self.exps.get(key)
            if not (isinstance(base, Apply) and base.fn == "abs" and len(base.args) == 1):
                continue
            if not (isinstance(exp, Fraction) and exp.denominator == 1 and exp.numerator % 2):
                continue
            inner = canonical_key(base.args[0])
            even = self.exps.get(inner)
            if (
                isinstance(even, Fraction)
                and even.denominator == 1
                and even.numerator % 2 == 0
                and _real_everywhere(base.args[0])
            ):
                self.exps[key] = exp + even
                self.exps[inner] = Fraction(0)

    def _odd_roots(self) -> None:
        """``S^a (\\sqrt[n]{S})^b = (\\sqrt[n]{S})^{na + b}`` for integers ``a``,
        ``b``; then whole powers come out of the root: ``(\\sqrt[3]{x})^{8} =
        x^2 (\\sqrt[3]{x})^2`` (also for principal even roots:
        ``(\\sqrt{u})^2 = u``)."""
        for key in list(self.order):
            base, exp = self.bases.get(key), self.exps.get(key)
            n = _root_index(base)
            if n is None or not (isinstance(exp, Fraction) and exp.denominator == 1):
                continue
            assert isinstance(base, Root)
            inner = canonical_key(base.radicand)
            outer = self.exps.get(inner)
            if isinstance(outer, Fraction) and outer.denominator == 1:
                exp += n * outer
                self.exps[inner] = Fraction(0)
            q = int(exp / n)  # toward zero: x^{-4/3} is x^{-1} (\\sqrt[3]{x})^{-1}
            self.exps[key] = exp - q * n
            if not q:
                continue
            if isinstance(base.radicand, (Sym, Add, Apply)):
                self.mul_power(base.radicand, Fraction(q))
            else:  # \\sqrt{-x}\\sqrt{-x} = -x
                t = _read_term(base.radicand, Options())
                if not t.coef and q < 0:  # \\frac{1}{\\sqrt{x - x}^2} has no value
                    self.exps[key] = exp
                    continue
                self.coef *= t.coef**q
                for b, x in t.factors:
                    self.mul_power(
                        b,
                        x * q
                        if isinstance(x, Fraction)
                        else _scale_exponent(x, Fraction(q), Options()),
                    )


def _odd_root(base: Expr) -> bool:
    return (_root_index(base) or 2) % 2 == 1


def _root_index(base: Expr | None) -> int | None:
    """The index ``n`` of a root ``\\sqrt[n]{u}``."""
    if not isinstance(base, Root):
        return None
    index = rational_value(base.index)
    if index is None or index.denominator != 1 or index < 2:
        return None
    return int(index)


def _collect(e: Expr, k: Fraction, acc: _Acc, o: Options) -> None:
    """Multiply ``acc`` by ``e^k`` (``k`` an exact rational)."""
    charge()  # the unit of algebra work (incal.core.work)
    integer = k.denominator == 1

    value = _literal_value(e)
    if value is not None:
        if integer:
            folded = _rational_power(value, k)
            if folded is not None:
                acc.coef *= folded
                return
        elif value > 0:
            acc.mul_power(num(value), k)
            return
        acc.mul_power(_opaque(e, o), k)
        return

    if isinstance(e, Neg):
        if integer:
            if k.numerator % 2:
                acc.coef = -acc.coef
            _collect(e.arg, k, acc, o)
        else:
            acc.mul_power(_opaque(e, o), k)
        return

    if isinstance(e, Mul):
        if integer or all(is_positive(f) for f in e.factors):
            for f in e.factors:
                _collect(f, k, acc, o)
        else:
            acc.mul_power(_opaque(e, o), k)
        return

    if isinstance(e, Frac):
        den = rational_value(e.den)
        if den == 0 or not (integer or is_positive(e.den)):
            acc.mul_power(_opaque(e, o), k)
            return
        _collect(e.num, k, acc, o)
        _collect(e.den, -k, acc, o)
        return

    if isinstance(e, Pow):
        _collect_pow(e, k, acc, o)
        return

    if isinstance(e, Root):
        _collect_root(e, k, acc, o)
        return

    if isinstance(e, Apply) and e.fn == "exp":
        log = _log_power(e.args[0])
        if log is not None:
            _collect_log_power(log, k, acc, o)
            return
        acc.mul_power(_E, _scale_exponent(_exponent_of(e.args[0], o), k, o))
        return

    if (
        isinstance(e, Apply)
        and e.fn == "abs"
        and integer
        and k.numerator % 2 == 0
        and _real_everywhere(e.args[0])
    ):
        _collect(e.args[0], k, acc, o)  # |u|^2 = u^2 for real u
        return

    if isinstance(e, Const) and e.kind is ConstKind.E:
        acc.mul_power(_E, k)
        return

    if isinstance(e, Add):
        _collect_sum(e, k, acc, o)
        return

    if isinstance(e, Apply) and len(e.args) == 1 and e.fn in _PARITY:
        arg = _normalize(e.args[0], o)
        if isinstance(arg, Neg) and (k.denominator == 1 or not _PARITY[e.fn]):
            # sin(-u) = -sin u, cos(-u) = cos u
            if _PARITY[e.fn] and k.numerator % 2:
                acc.coef = -acc.coef
            acc.mul_power(_opaque(Apply(e.fn, (arg.arg,), e.meta), o), k)
            return
        # the argument is normalized already: _opaque would do it again, and
        # nested functions (sin(sin(…))) would cost 2^depth
        acc.mul_power(e.rebuild((arg,)), k)
        return

    acc.mul_power(_opaque(e, o), k)


_PARITY: dict[str, bool] = {
    **dict.fromkeys(
        (
            "sin",
            "tan",
            "cot",
            "csc",
            "sinh",
            "tanh",
            "coth",
            "csch",
            "arcsin",
            "arctan",
            "arccsc",
            "arsinh",
            "artanh",
            "erf",
            "erfi",
            "Si",
            "Shi",
        ),
        True,
    ),
    **dict.fromkeys(("cos", "sec", "cosh", "sech", "abs"), False),
}
"""Odd (``True``) and even (``False``) functions: ``f(-u) = ∓f(u)``."""


def _collect_pow(e: Pow, k: Fraction, acc: _Acc, o: Options) -> None:
    q = rational_value(e.exp)
    if q is not None:
        # (b^q)^k = b^{qk}: always for integer k; for other k only if b > 0.
        if (k.denominator == 1 or is_positive(e.base)) and (
            q.denominator == 1 or _base_allows_fraction(e.base)
        ):
            _collect(e.base, q * k, acc, o)
            return
        acc.mul_power(_opaque(e, o), k)
        return
    # Symbolic exponent: b^x.
    base = e.base
    if rational_value(base) == 1:
        return  # 1^x = 1 for every real x
    if k > 0 and _is_zero_number(base, o) and _is_positive_number(e.exp):
        acc.coef = Fraction(0)  # 0^{\\sqrt{2}} = 0
        return
    if isinstance(base, Const) and base.kind is ConstKind.E:
        log = _log_power(e.exp)
        if log is not None:
            _collect_log_power(log, k, acc, o)
            return
    if isinstance(base, Pow) and (is_positive(base.base) or k.denominator == 1):
        inner_q = rational_value(base.exp)
        if inner_q is not None and inner_q.denominator == 1 and is_positive(base.base):
            # (a^n)^x = a^{nx} for a > 0
            exp = _exponent_of(Mul((num(inner_q), e.exp)), o)
            acc.mul_power(_normalize(base.base, o), _scale_exponent(exp, k, o))
            return
    if isinstance(base, Apply) and base.fn == "exp":
        exp = _exponent_of(Mul((base.args[0], e.exp)), o)
        acc.mul_power(_E, _scale_exponent(exp, k, o))
        return
    if k.denominator == 1 or is_positive(base):
        exp = _exponent_of(e.exp, o)
        nb = _E if isinstance(base, Const) and base.kind is ConstKind.E else _normalize(base, o)
        acc.mul_power(nb, _scale_exponent(exp, k, o))
        return
    acc.mul_power(_opaque(e, o), k)


def _is_zero_number(e: Expr, o: Options) -> bool:
    return not e.free_symbols() and rational_value(_normalize(e, o)) == 0


def _is_positive_number(e: Expr) -> bool:
    if isinstance(e, Apply) and e.fn == "ln":
        v = rational_value(e.args[0])
        return v is not None and v > 1
    return not e.free_symbols() and is_positive(e)


def _log_power(u: Expr) -> tuple[Expr, Expr] | None:
    """``(w, R)`` if ``u = R \\ln w``, so that ``e^u = w^R`` (the principal
    power is defined that way; for ``w > 0`` it is the real power)."""
    if isinstance(u, Apply) and u.fn == "ln" and len(u.args) == 1:
        return u.args[0], Int(1)
    if isinstance(u, Neg):
        inner = _log_power(u.arg)
        return None if inner is None else (inner[0], Neg(inner[1]))
    if isinstance(u, Mul):
        logs = [f for f in u.factors if isinstance(f, Apply) and f.fn == "ln" and len(f.args) == 1]
        if len(logs) != 1:
            return None
        rest = tuple(f for f in u.factors if f is not logs[0])
        return logs[0].args[0], rest[0] if len(rest) == 1 else Mul(rest)
    return None


def _collect_log_power(log: tuple[Expr, Expr], k: Fraction, acc: _Acc, o: Options) -> None:
    w, r = log
    if rational_value(r) == 1:
        _collect(w, k, acc, o)  # e^{\\ln w} = w
    else:
        _collect(Pow(w, r), k, acc, o)  # e^{x \\ln 2} = 2^x


_REAL_FUNCTIONS = frozenset(
    {"sin", "cos", "tan", "cot", "sec", "csc", "exp", "abs", "arctan", "arccot"}
    | {"sinh", "cosh", "tanh", "coth", "sech", "csch", "arsinh"}
)


def _real_everywhere(e: Expr) -> bool:
    """``e`` is real at every real point where it is defined: no logs, even
    roots or fractional powers of values that may be negative, no ``i``."""
    for _, n in e.walk():
        if isinstance(n, Const) and n.kind is ConstKind.I:
            return False
        if isinstance(n, Sym) and n.domain is Domain.COMPLEX:
            return False
        if isinstance(n, Apply) and n.fn not in _REAL_FUNCTIONS and "dependent" not in n.hints():
            return False
        if isinstance(n, Root) and not _odd_root(n) and not is_nonnegative(n.radicand):
            return False
        if isinstance(n, Pow):
            q = rational_value(n.exp)
            if (q is None or q.denominator != 1) and not is_positive(n.base):
                return False
        if isinstance(n, _UNTOUCHED):
            return False
    return True


def _base_allows_fraction(base: Expr) -> bool:
    """``b^{p/q}`` may be read as ``(b)^{p/q}`` factor by factor: true unless
    ``b`` is a product or quotient that could be negative (``(xy)^{1/2}`` is
    not ``x^{1/2}y^{1/2}`` for negative ``x``, ``y``)."""
    if isinstance(base, Mul):
        return is_positive(base)
    if isinstance(base, Frac):
        return is_positive(base.den)
    if isinstance(base, Neg):
        return is_positive(base)
    if isinstance(base, Pow):
        q = rational_value(base.exp)
        return is_positive(base.base) or (q is not None and q == 1)
    return not isinstance(base, Root)


def _collect_root(e: Root, k: Fraction, acc: _Acc, o: Options) -> None:
    index = rational_value(e.index)
    if index is None or index.denominator != 1 or index < 2:
        acc.mul_power(_opaque(e, o), k)
        return
    n = int(index)
    value = _literal_value(e.radicand)
    if value is not None:
        exact = _rational_root(value, n)
        if exact is not None:
            folded = _rational_power(exact, k) if k.denominator == 1 else None
            if folded is not None:
                acc.coef *= folded
                return
    if n % 2 == 0:
        # \sqrt[n]{u} = u^{1/n} (principal values agree)
        if (k.denominator == 1 or is_positive(e.radicand)) and _base_allows_fraction(e.radicand):
            _collect(e.radicand, Fraction(k, n), acc, o)
            return
        acc.mul_power(_opaque(e, o), k)
        return
    # Odd root: a base of its own (real for negative radicands). A root of
    # a power or a quotient splits, since real odd roots are multiplicative:
    # \sqrt[3]{x^2} is (\sqrt[3]{x})^2, so \sqrt[3]{x}\sqrt[3]{x^2} = x.
    if k.denominator != 1:
        acc.mul_power(_opaque(e, o), k)
        return
    rad = _normalize(e.radicand, o)
    parts = _odd_root_parts(rad, n, o)
    if parts is None:
        acc.mul_power(Root(rad, Int(n)), k)
        return
    coef, factors = parts
    acc.coef *= coef ** int(k)
    for b, x in factors:
        acc.mul_power(Root(b, Int(n)), x * k)


def _odd_root_parts(
    rad: Expr, n: int, o: Options
) -> tuple[Fraction, list[tuple[Expr, Fraction]]] | None:
    """``\\sqrt[n]{c Π b^m}`` as ``\\sqrt[n]{c}`` (rational) and the ``(b, m)``,
    for odd ``n`` and integer ``m``; ``None`` if the radicand is a sum or
    ``c`` has no rational root."""
    if isinstance(rad, Add):
        return None
    t = _read_term(rad, o)
    root = _rational_root(t.coef, n)
    if root is None or t.coef == 0:
        return None
    factors: list[tuple[Expr, Fraction]] = []
    for b, x in t.factors:
        if not (isinstance(x, Fraction) and x.denominator == 1) or isinstance(b, Root):
            return None
        factors.append((b, x))
    return root, factors


def _collect_sum(e: Add, k: Fraction, acc: _Acc, o: Options) -> None:
    terms = _sum_terms(e, o, in_product=True)
    if not terms:
        acc.coef *= Fraction(0) if k > 0 else Fraction(1)
        if k <= 0:
            acc.mul_power(e, k)  # 0^{-n}: leave as written
        return
    if len(terms) == 1 and k.denominator == 1:
        (t,) = terms
        power = _rational_power(t.coef, k)
        if power is not None:
            acc.coef *= power
            for b, x in t.factors:
                acc.mul_power(b, _scale_exponent(x, k, o))
            return
    if len(terms) == 1 and terms[0].coef > 0 and len(terms[0].factors) == 1:
        # \sqrt{\frac{9 - x^2}{9}} = \frac{\sqrt{9 - x^2}}{3}: (cS)^k = c^k S^k for c > 0
        (t,) = terms
        base, x = t.factors[0]
        if x == 1:
            power = _rational_power(t.coef, k)
            if power is not None:
                acc.coef *= power
            else:
                acc.mul_power(num(t.coef), k)
            acc.mul_power(base, k)
            return
    acc.mul_power(_display_sum(terms, o), k)


def _opaque(e: Expr, o: Options) -> Expr:
    """``e`` as a base of its own, with its insides normalized."""
    if isinstance(e, _UNTOUCHED):
        return e
    if isinstance(e, Add):
        return _display_sum(_sum_terms(e, o, in_product=True), o)
    if isinstance(e, (Apply, Root, Pow, Frac, Mul, Neg)):
        kids = tuple(_normalize(c, o) for c in e.children())
        return e.rebuild(kids)
    return e


def _literal_value(e: Expr) -> Fraction | None:
    """The value of a purely numeric rational sub-tree."""
    if isinstance(e, (Int, Rat, Dec)):
        return rational_value(e)
    if isinstance(e, (Neg, Frac, Mul, Add, Pow, Apply)) and not e.free_symbols():
        if any(_not_rational(n) for _, n in e.walk()):
            return None
        return rational_value(e)
    return None


def _not_rational(n: Expr) -> bool:
    """``π``, a root or a function (other than ``5!`` and ``\\binom{5}{2}``)."""
    return isinstance(n, (Const, Root)) or (isinstance(n, Apply) and n.fn not in COMBINATORIAL)


# ---------------------------------------------------------------------------
# Exponent arithmetic
# ---------------------------------------------------------------------------
def _exponent_of(e: Expr, o: Options) -> Exponent:
    v = rational_value(e)
    if v is not None:
        return v
    n = _normalize(e, o)
    v = rational_value(n)
    return v if v is not None else n


def _as_expr(x: Exponent) -> Expr:
    return num(x) if isinstance(x, Fraction) else x


def _add_exponents(a: Exponent, b: Exponent) -> Exponent:
    if isinstance(a, Fraction) and isinstance(b, Fraction):
        return a + b
    total = _normalize(Add((_as_expr(a), _as_expr(b))), Options(expand=True, combine=True))
    v = rational_value(total)
    return v if v is not None else total


def _scale_exponent(x: Exponent, k: Fraction, o: Options) -> Exponent:
    if k == 1:
        return x
    if isinstance(x, Fraction):
        return x * k
    scaled = _normalize(Mul((num(k), x)), o)
    v = rational_value(scaled)
    return v if v is not None else scaled


def _is_zero_exponent(x: Exponent) -> bool:
    return isinstance(x, Fraction) and x == 0


def _exp_key(x: Exponent) -> str:
    return f"q{x}" if isinstance(x, Fraction) else canonical_key(x)


def _rational_power(v: Fraction, k: Fraction) -> Fraction | None:
    """``v^k`` if it is rational and of moderate size, else ``None``."""
    if v == 1:
        return v
    if abs(k.numerator) > _MAX_NUMERIC_EXPONENT:
        return None
    size = max(v.numerator.bit_length(), v.denominator.bit_length())
    if size * abs(k.numerator) > _MAX_FOLDED_BITS * k.denominator:
        return None
    if v == 0:
        return Fraction(0) if k > 0 else None
    if k.denominator == 1:
        return v ** int(k)
    if v < 0:
        return None
    root = _rational_root(v, k.denominator)
    if root is None:
        return None
    return root**k.numerator


def _rational_root(v: Fraction, n: int) -> Fraction | None:
    """The exact real ``n``-th root of ``v``, if rational."""
    if v < 0:
        if n % 2 == 0:
            return None
        r = _rational_root(-v, n)
        return None if r is None else -r
    p, q = _int_root(v.numerator, n), _int_root(v.denominator, n)
    if p is None or q is None:
        return None
    return Fraction(p, q)


def _int_root(m: int, n: int) -> int | None:
    """The exact integer ``n``-th root of ``m ≥ 0``, if there is one (exact
    integer arithmetic: no floating-point overflow for huge ``m``)."""
    if m < 2:
        return m
    if m.bit_length() <= n:  # m < 2^n; and 2^n can be a very long number
        return None
    lo, hi = 1, 1 << (m.bit_length() // n + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**n <= m:
            lo = mid
        else:
            hi = mid - 1
    return lo if lo**n == m else None


def _is_real_valued(e: Expr) -> bool:
    """True if ``e`` is real at every real point where it is defined, as far
    as this cheap check can tell (no ``i``, no even roots or logs of
    possibly negative values are ruled out — exponents of a positive base)."""
    return not any(isinstance(n, Const) and n.kind is ConstKind.I for _, n in e.walk())


# ---------------------------------------------------------------------------
# Stage operations on lists of terms
# ---------------------------------------------------------------------------
def _expand(terms: list[Term], o: Options, *, powers: bool = False) -> list[Term]:
    """Distribute every term over its sum factors with exponent 1 (with
    ``powers``, also over small whole powers of sums: ``(a + b)^2``)."""
    out: list[Term] = []
    for t in terms:
        out.extend(_expand_term(t, o, powers=powers))
    return out


def _expand_term(t: Term, o: Options, *, powers: bool = False) -> list[Term]:
    def times(e: Exponent) -> int:
        if e == 1:
            return 1
        if powers and isinstance(e, Fraction) and e.denominator == 1 and 2 <= e <= 4:
            return int(e)
        return 0

    sums = [i for i, (b, e) in enumerate(t.factors) if isinstance(b, Add) and times(e)]
    if not sums:
        return [t]
    rest = Term(t.coef, tuple(f for i, f in enumerate(t.factors) if i not in sums))
    product = [rest]
    for i in sums:
        parts = _sum_terms(t.factors[i][0], o, in_product=False)
        power = parts
        for _ in range(times(t.factors[i][1]) - 1):
            # (x - 1)^2 = x^2 - 2x + 1: a power is shown with its like terms combined
            if len(power) * len(parts) > MAX_EXPANDED_TERMS:
                return [t]
            power = _combine_like_terms([p.times(q) for p in power for q in parts])
        if len(product) * len(power) > MAX_EXPANDED_TERMS:
            return [t]
        product = [p.times(q) for p in product for q in power]
    return [p for p in product if p.coef != 0]


# -- cancelling ---------------------------------------------------------------
_PLAIN = Options(combine=True)


def _cancel(t: Term, o: Options) -> Term:
    """Cancel what the numerator and the denominator of ``t`` share: a power
    common to every term of a sum (``\\frac{x - 2x\\ln x}{x^4} →
    \\frac{1 - 2\\ln x}{x^3}``), then common polynomial factors
    (``\\frac{x^3 - 3x^2 + 4}{(x - 2)^2} → x + 1``). The result equals ``t``
    wherever ``t`` is defined."""
    if not any(isinstance(e, Fraction) and e < 0 for _, e in t.factors):
        return t
    out = _cancel_content(t, o, sign=1)
    out = _cancel_content(out, o, sign=-1)
    return _cancel_polynomials(out, o)


def _cancel_content(t: Term, o: Options, *, sign: int) -> Term:
    """Divide each sum on one side (``sign`` 1: numerator) by the powers its
    terms share with a base on the other side."""
    factors = list(t.factors)
    changed = False
    for i, (s_base, s_exp) in enumerate(factors):
        if not (isinstance(s_base, Add) and s_exp == sign):
            continue
        parts = _sum_terms(s_base, _PLAIN, in_product=False)
        if not parts:
            continue  # x - x: nothing to share, and no value when it divides
        for j, (b, e) in enumerate(factors):
            if not (isinstance(e, Fraction) and e * sign < 0) or j == i:
                continue
            key = canonical_key(b)
            shared = min(_numeric_exponent_in(u, key) for u in parts)
            cut = min(shared, abs(e))
            if cut <= 0:
                continue
            parts = [u.times(Term(Fraction(1), ((b, -cut),))) for u in parts]
            factors[j] = (b, e + sign * cut)
            changed = True
        if changed:
            factors[i] = (_as_sum_base(parts, o), s_exp)
    if not changed:
        return t
    return _rebuild(t.coef, factors)


def _as_sum_base(parts: list[Term], o: Options) -> Expr:
    return _normalize(write_sum(parts, o), o)


def _rebuild(coef: Fraction, factors: list[tuple[Expr, Exponent]]) -> Term:
    acc = _Acc()
    acc.coef = coef
    for b, e in factors:
        if isinstance(e, Fraction) and e.denominator == 1:
            # a base may have become a number or a product: read it again
            u = _read_term(b, _PLAIN)
            power = _rational_power(u.coef, e)
            if power is not None:
                acc.coef *= power
                for ub, ue in u.factors:
                    acc.mul_power(
                        ub, ue * e if isinstance(ue, Fraction) else _scale_exponent(ue, e, _PLAIN)
                    )
                continue
        acc.mul_power(b, e)
    return acc.term()


@dataclass(frozen=True)
class _PolyFactor:
    """A factor ``p(v)^exp`` of a term (``exp < 0``: in the denominator)."""

    p: poly.Poly
    exp: int
    key: str
    var: Expr
    original: tuple[Expr, Exponent] | None = None


def _cancel_polynomials(t: Term, o: Options) -> Term:
    """Cancel greatest common divisors of polynomial factors (in one variable,
    which may be ``\\sin x``) of the numerator and the denominator."""
    items: list[_PolyFactor] = []
    keep: list[tuple[Expr, Exponent]] = []
    for b, e in t.factors:
        as_poly = _as_poly(b) if isinstance(e, Fraction) and e.denominator == 1 else None
        if as_poly is None or not isinstance(e, Fraction):
            keep.append((b, e))
        else:
            key, var, p = as_poly
            items.append(_PolyFactor(p, int(e), key, var, (b, e)))
    changed = False
    while (pair := _common_divisor(items)) is not None:
        i, j, g = pair
        n, d = items[i], items[j]
        m = min(n.exp, -d.exp)
        new = [
            _PolyFactor(poly.divide(n.p, g)[0], n.exp, n.key, n.var),
            _PolyFactor(poly.divide(d.p, g)[0], d.exp, d.key, d.var),
            _PolyFactor(g, n.exp - m, n.key, n.var),
            _PolyFactor(g, d.exp + m, d.key, d.var),
        ]
        items = [it for k, it in enumerate(items) if k not in (i, j)]
        items.extend(it for it in new if it.exp != 0 and it.p != (Fraction(1),))
        changed = True
    if not changed:
        return t
    coef = t.coef
    factors = list(keep)
    for it in items:
        if it.original is not None:
            factors.append(it.original)
            continue
        c, base = _poly_base(it.p, it.var)
        coef *= c**it.exp
        if base is not None:
            factors.append((base, Fraction(it.exp)))
    return _rebuild(coef, factors)


def _common_divisor(items: list[_PolyFactor]) -> tuple[int, int, poly.Poly] | None:
    for i, n in enumerate(items):
        if n.exp <= 0:
            continue
        for j, d in enumerate(items):
            if d.exp >= 0 or d.key != n.key:
                continue
            g = poly.gcd(n.p, d.p)
            if poly.degree(g) >= 1:
                return i, j, g
    return None


def _as_poly(b: Expr) -> tuple[str, Expr, poly.Poly] | None:
    """``b`` as a polynomial in one variable (a symbol, ``\\sin x``, …):
    ``(key, variable, coefficients)``, or ``None``."""
    if rational_value(b) is not None or isinstance(b, (Frac, Neg, Mul, Pow, Root)):
        return None
    if not isinstance(b, Add):
        if not b.free_symbols():
            return None
        return canonical_key(b), b, (Fraction(0), Fraction(1))
    var: Expr | None = None
    coefficients: dict[int, Fraction] = {}
    for u in _sum_terms(b, _PLAIN, in_product=False):
        if not u.factors:
            coefficients[0] = coefficients.get(0, Fraction(0)) + u.coef
            continue
        if len(u.factors) != 1:
            return None
        base, e = u.factors[0]
        if not (isinstance(e, Fraction) and e.denominator == 1 and 0 < e <= poly.MAX_DEGREE):
            return None
        if isinstance(base, Add) or not base.free_symbols():
            return None
        if var is None:
            var = base
        elif canonical_key(base) != canonical_key(var):
            return None
        coefficients[int(e)] = coefficients.get(int(e), Fraction(0)) + u.coef
    if var is None or len(coefficients) > MAX_EXPANDED_TERMS:
        return None
    top = max(coefficients)
    return (
        canonical_key(var),
        var,
        poly.trim([coefficients.get(i, Fraction(0)) for i in range(top + 1)]),
    )


def _poly_base(p: poly.Poly, var: Expr) -> tuple[Fraction, Expr | None]:
    """``p`` as ``c · base`` with ``base`` a sum with integer coefficients and a
    positive leading coefficient (``None`` for a constant)."""
    if poly.degree(p) <= 0:
        return (p[0] if p else Fraction(0)), None
    content = Fraction(_gcd_all(c.numerator for c in p), lcm(*(c.denominator for c in p)))
    if p[-1] < 0:
        content = -content
    terms = [
        Term(c / content, ((var, Fraction(i)),) if i else ())
        for i, c in reversed(list(enumerate(p)))
        if c != 0
    ]
    return content, (
        _display_sum(terms, _PLAIN) if len(terms) > 1 else _display_term(terms[0], _PLAIN)
    )


# -- identities -----------------------------------------------------------------
_PYTHAGOREAN = (
    ("sin", "cos", 1),
    ("sec", "tan", -1),
    ("csc", "cot", -1),
    ("cosh", "sinh", -1),
    ("tanh", "sech", 1),
    ("coth", "csch", -1),
)
"""``A^2 + s B^2 = 1``."""

_SIN_COS = {
    "sin": (1, 0),
    "cos": (0, 1),
    "tan": (1, -1),
    "cot": (-1, 1),
    "sec": (0, -1),
    "csc": (-1, 0),
}
_SINH_COSH = {
    "sinh": (1, 0),
    "cosh": (0, 1),
    "tanh": (1, -1),
    "coth": (-1, 1),
    "sech": (0, -1),
    "csch": (-1, 0),
}


_RECIPROCAL = {"sin": "csc", "cos": "sec", "sinh": "csch", "cosh": "sech"}


def _pythagorean(terms: list[Term]) -> list[Term]:
    """Combine two terms by ``\\sin^2 u + \\cos^2 u = 1`` and its relatives
    (``c A^2 R + s c B^2 R → c R``, ``c A^2 R - c R → -s c B^2 R``, …)."""
    for _ in range(len(terms)):
        for a, b, s in _PYTHAGOREAN:
            out = _pythagorean_pair(terms, a, b, s)
            if out is not None:
                terms = out
                break
        else:
            return terms
    return terms


def _squares(t: Term, fn: str) -> list[tuple[str, Expr, tuple[tuple[Expr, Exponent], ...]]]:
    """Each ``fn(u)^2`` factor of ``t``: (key of ``u``, ``fn(u)``, the other factors)."""
    out = []
    for i, (b, e) in enumerate(t.factors):
        if isinstance(b, Apply) and b.fn == fn and len(b.args) == 1 and e == 2:
            out.append((canonical_key(b.args[0]), b.args[0], t.factors[:i] + t.factors[i + 1 :]))
    return out


def _rest_key(rest: tuple[tuple[Expr, Exponent], ...]) -> str:
    return Term(Fraction(1), rest).key()


def _pythagorean_pair(terms: list[Term], a: str, b: str, s: int) -> list[Term] | None:
    def replace_pair(i: int, j: int, new: Term) -> list[Term]:
        out = [new if k == i else u for k, u in enumerate(terms) if k != j]
        return out

    for i, ti in enumerate(terms):
        for key, u, rest in _squares(ti, a):
            for j, tj in enumerate(terms):
                if j == i:
                    continue
                # c A^2 R + s c B^2 R = c R
                for key2, _u2, rest2 in _squares(tj, b):
                    if (
                        key2 == key
                        and tj.coef == s * ti.coef
                        and _rest_key(rest2) == _rest_key(rest)
                    ):
                        return replace_pair(i, j, Term(ti.coef, rest))
                # c A^2 R - c R = -s c B^2 R
                if tj.key() == _rest_key(rest) and tj.coef == -ti.coef:
                    square = (Apply(b, (u,)), Fraction(2))
                    return replace_pair(i, j, Term(-s * ti.coef, (*rest, square)))
    for j, tj in enumerate(terms):
        for _key, u, rest in _squares(tj, b):
            c = s * tj.coef  # tj = s c B^2 R
            for k, tk in enumerate(terms):
                # s c B^2 R - c R = -c A^2 R
                if k != j and tk.key() == _rest_key(rest) and tk.coef == -c:
                    square = (Apply(a, (u,)), Fraction(2))
                    return replace_pair(j, k, Term(-c, (*rest, square)))
    return None


def _trig_quotients(t: Term) -> Term:
    """Merge trigonometric (or hyperbolic) factors of one argument when they
    make a single function: ``\\frac{\\sin x}{\\cos x} = \\tan x``,
    ``\\cos x\\tan x = \\sin x``, ``\\sec x\\cos x = 1``."""
    for table in (_SIN_COS, _SINH_COSH):
        groups: dict[str, list[int]] = {}
        for i, (b, e) in enumerate(t.factors):
            if (
                isinstance(b, Apply)
                and b.fn in table
                and len(b.args) == 1
                and isinstance(e, Fraction)
                and e.denominator == 1
            ):
                groups.setdefault(canonical_key(b.args[0]), []).append(i)
        for indices in groups.values():
            if len(indices) == 1:
                # a lone reciprocal: \\frac{1}{\\cos^2 x} = \\sec^2 x
                b, e = t.factors[indices[0]]
                assert isinstance(b, Apply) and isinstance(e, Fraction)
                flipped = _RECIPROCAL.get(b.fn)
                if flipped is None or e > 0:
                    continue
                rest = tuple(f for i, f in enumerate(t.factors) if i != indices[0])
                return _trig_quotients(Term(t.coef, (*rest, (Apply(flipped, b.args), -e))))
            p = q = 0
            for i in indices:
                b, e = t.factors[i]
                assert isinstance(b, Apply) and isinstance(e, Fraction)
                ps, qs = table[b.fn]
                p, q = p + ps * int(e), q + qs * int(e)
            merged = _single_function(p, q, table)
            if merged is None:
                continue
            u = cast(Apply, t.factors[indices[0]][0]).args[0]
            rest = tuple(f for i, f in enumerate(t.factors) if i not in indices)
            if merged[0] is not None:
                rest = (*rest, (Apply(merged[0], (u,)), Fraction(merged[1])))
            return _trig_quotients(Term(t.coef, rest))
    return t


def _single_function(
    p: int, q: int, table: dict[str, tuple[int, int]]
) -> tuple[str | None, int] | None:
    """``sin^p cos^q`` as one function to a positive power (``None`` name for 1)."""
    names = {v: k for k, v in table.items()}
    if p == 0 and q == 0:
        return None, 0
    for (ps, qs), name in names.items():
        for n in range(1, 9):
            if (ps * n, qs * n) == (p, q):
                return name, n
    return None


def _size(terms: list[Term], o: Options) -> int:
    """The number of nodes of the sum once like terms are combined."""
    shown = _display_sum(_order_terms(_combine_like_terms(terms)), o)
    return sum(1 for _ in shown.walk())


def _combine_like_terms(terms: list[Term]) -> list[Term]:
    order: list[str] = []
    total: dict[str, Fraction] = {}
    shape: dict[str, tuple[tuple[Expr, Exponent], ...]] = {}
    for t in terms:
        key = t.key()
        if key not in total:
            order.append(key)
            total[key] = Fraction(0)
            shape[key] = t.factors
        total[key] += t.coef
    return [Term(total[k], shape[k]) for k in order if total[k] != 0]


def _order_terms(terms: list[Term]) -> list[Term]:
    """Polynomials in descending degree (``x^2 + 3x + 1``); anything else in
    the order found. Two terms ``-a + b`` are written ``b - a``."""
    if all(_monomial_degrees(t) is not None for t in terms):
        names = sorted({n for t in terms for n in _monomial_degrees(t) or {}})

        def key(t: Term) -> tuple[Fraction, tuple[Fraction, ...]]:
            deg = _monomial_degrees(t) or {}
            return (-sum(deg.values(), Fraction(0)), tuple(-deg.get(n, Fraction(0)) for n in names))

        terms = sorted(terms, key=key)
    if len(terms) == 2 and terms[0].coef < 0 < terms[1].coef:
        terms = [terms[1], terms[0]]
    return terms


def _monomial_degrees(t: Term) -> dict[str, Fraction] | None:
    """Exponents of the variables of a monomial ``c x^a y^b``, or ``None``
    if ``t`` is not one."""
    out: dict[str, Fraction] = {}
    for b, e in t.factors:
        if not (isinstance(e, Fraction) and e.denominator == 1 and e > 0):
            return None
        name = _variable_name(b)
        if name is None:
            return None
        out[name] = e
    return out


def _variable_name(b: Expr) -> str | None:
    if isinstance(b, Sym):
        return b.name
    if isinstance(b, Apply) and not b.is_known and "dependent" in b.hints():
        return b.fn
    return None


def _factor_common(terms: list[Term], o: Options, *, clear: bool = False) -> Term | None:
    """``Σ c·tᵢ → c·Σ tᵢ`` for the factors common to every term, when one of
    them is more than a monomial (a bracket, an exponential, a function).

    With ``clear`` (a sum that is itself a factor, such as the numerator of a
    fraction) the lowest negative power of every base is taken out too, so
    no fraction is left inside the sum: ``\\frac{1}{\\sqrt{x}} - \\sqrt{x}
    → \\frac{1}{\\sqrt{x}}(1 - x)``."""
    first = terms[0]
    common: list[tuple[Expr, Exponent]] = []
    for base, _exp in first.factors:
        key = canonical_key(base)
        exps: list[Exponent] = []
        for t in terms:
            found = next((x for b, x in t.factors if canonical_key(b) == key), None)
            if found is None:
                break
            exps.append(found)
        else:
            shared = _shared_exponent(exps)
            if shared is not None:
                common.append((base, shared))
    worth = any(_is_structural(b, e) for b, e in common)
    if clear:
        # Taking out a negative power clears a fraction inside the bracket
        # (\frac{1}{y} - \frac{x}{y^2} → \frac{1}{y^2}(y - x)).
        worth = worth or any(isinstance(e, Fraction) and e < 0 for _, e in common)
        seen = {canonical_key(b) for b, _ in common}
        for t in terms:
            for base, exp in t.factors:
                key = canonical_key(base)
                if key in seen or not (isinstance(exp, Fraction) and exp < 0):
                    continue
                seen.add(key)
                lowest = min(_numeric_exponent_in(u, key) for u in terms)
                common.append((base, lowest))
                worth = True
    if not worth:
        return None
    inv = Term(Fraction(1), tuple((b, _negate(e)) for b, e in common))
    rest = [t.times(inv) for t in terms]
    inner = _sum_terms(write_sum(rest, o), o, in_product=True)
    acc = _Acc()
    for b, e in common:
        acc.mul_power(b, e)
    out = acc.term()
    if len(inner) == 1:
        return out.times(inner[0])
    return out.times(Term(Fraction(1), ((_display_sum(inner, o), Fraction(1)),)))


def _numeric_exponent_in(t: Term, key: str) -> Fraction:
    """The rational exponent of the base with canonical key ``key`` in ``t``
    (0 if absent, 0 for a symbolic exponent)."""
    for b, x in t.factors:
        if canonical_key(b) == key:
            return x if isinstance(x, Fraction) else Fraction(0)
    return Fraction(0)


def _shared_exponent(exps: list[Exponent]) -> Exponent | None:
    if all(isinstance(x, Fraction) for x in exps):
        fr = [x for x in exps if isinstance(x, Fraction)]
        if all(x > 0 for x in fr) or all(x < 0 for x in fr):
            return min(fr)  # the lowest power (most negative for denominators)
        return None
    keys = {_exp_key(x) for x in exps}
    return exps[0] if len(keys) == 1 else None


def _is_structural(base: Expr, exp: Exponent) -> bool:
    """A common factor worth taking out: not a plain number or variable."""
    if not isinstance(exp, Fraction):
        return True  # e^{u}, 2^{x}
    if isinstance(base, (Sym, Const)) or _variable_name(base) is not None:
        return False
    return rational_value(base) is None


def _negate(x: Exponent) -> Exponent:
    if isinstance(x, Fraction):
        return -x
    v = rational_value(x)
    return -v if v is not None else _normalize(Neg(x), Options(combine=True))


def _pull_content(terms: list[Term], o: Options) -> list[Term]:
    """Make the coefficients of a sum that is a factor integers with no
    common divisor (``\\frac{1}{2} - \\frac{x}{2} → \\frac{1}{2}(1 - x)``), and
    positive when they are all negative. The content is returned as a
    one-term list holding the bracket."""
    nums = [t.coef.numerator for t in terms]
    dens = [t.coef.denominator for t in terms]
    content = Fraction(_gcd_all(nums), lcm(*dens))
    if all(t.coef < 0 for t in terms):
        content = -content
    if content == 1:
        return terms
    inner = [Term(t.coef / content, t.factors) for t in terms]
    return [Term(content, ((_display_sum(inner, o), Fraction(1)),))]


def _gcd_all(values: Iterable[int]) -> int:
    g = 0
    for v in values:
        g = gcd(g, v)
    return g or 1


# ---------------------------------------------------------------------------
# Display
# ---------------------------------------------------------------------------
def _display_sum(terms: Sequence[Term], o: Options) -> Expr:
    shown: list[Expr] = []
    for t in terms:
        d = _display_term(t, o)
        shown.extend(d.terms if isinstance(d, Add) else (d,))  # no sum inside a sum
    if not shown:
        return Int(0)
    if len(shown) == 1:
        return shown[0]
    return Add(tuple(shown))


def _display_term(t: Term, o: Options) -> Expr:
    factors = sorted(_under_one_root(t.factors), key=_rank)
    numer: list[Expr] = []
    denom: list[Expr] = []
    for base, exp in factors:
        if isinstance(exp, Fraction) and exp < 0:
            denom.append(_display_power(base, -exp))
        else:
            numer.append(_display_power(base, exp))
    magnitude = abs(t.coef)
    if o.decimal and _is_finite_decimal(magnitude):
        lead = [_decimal(magnitude)] if magnitude != 1 or not numer else []
        body: Expr = _mul(*lead, *numer)
        if denom:
            body = Frac(body, _mul(*denom))
    else:
        p, q = magnitude.numerator, magnitude.denominator
        lead = [Int(p)] if p != 1 or not numer else []
        top = _mul(*lead, *numer)
        if q == 1 and not denom:
            body = top
        else:
            bottom = _mul(*([Int(q)] if q != 1 else []), *denom)
            body = Frac(top, bottom)
    return Neg(body) if t.coef < 0 else body


_HALF = Fraction(1, 2)


def _under_one_root(factors: Sequence[tuple[Expr, Exponent]]) -> list[tuple[Expr, Exponent]]:
    """``\\sqrt{\\frac{gm}{k}}`` for ``\\frac{\\sqrt{g}\\sqrt{m}}{\\sqrt{k}}``, for letters given as
    positive. Next to them numbers go along: ``\\sqrt{2a}``, ``\\sqrt{\\frac{\\pi}{a}}``."""
    roots = [f for f in factors if f[1] in (_HALF, -_HALF) and _is_letter_or_number(f[0])]
    if len(roots) < 2 or not any(isinstance(b, Sym) for b, _ in roots):
        return list(factors)
    roots.sort(key=lambda f: (not isinstance(f[0], Int), _rank(f)))
    above = [b for b, x in roots if x == _HALF]
    below = [b for b, x in roots if x == -_HALF]
    if above and all(isinstance(b, Int) for b in above):  # \\frac{\\sqrt{2}}{2\\sqrt{a}} stays
        roots = [f for f in roots if f[1] == -_HALF]
        above = []
        if len(roots) < 2:
            return list(factors)
    rest = [f for f in factors if f not in roots]
    if not above:
        return [(Root(_mul(*below), Int(2)), Fraction(-1)), *rest]
    top = _mul(*above)
    return [(Root(Frac(top, _mul(*below)) if below else top, Int(2)), Fraction(1)), *rest]


def _is_letter_or_number(e: Expr) -> bool:
    """A letter given as positive, a positive integer or ``\\pi``"""
    if isinstance(e, Sym):
        return e.domain is Domain.POSITIVE
    return (isinstance(e, Int) and e.value > 0) or e == Const(ConstKind.PI)


def _display_power(base: Expr, exp: Exponent) -> Expr:
    if isinstance(exp, Fraction):
        if exp == 1:
            return base
        if exp.numerator == 1 and exp.denominator % 2 == 0:
            return Root(base, Int(exp.denominator))
        if isinstance(base, Root) and exp.denominator == 1 and exp > 1 and _odd_root(base):
            # (\\sqrt[3]{x})^{2} = \\sqrt[3]{x^{2}} for real x; not for even roots:
            # (\\sqrt[4]{u})^3 is not \\sqrt[4]{u^3} for u < 0
            return Root(Pow(base.radicand, Int(exp.numerator)), base.index)
        if (
            isinstance(base, Apply)
            and base.is_known
            and len(base.args) == 1
            and exp.denominator == 1
            and exp > 0
        ):
            return Pow(base, Int(exp.numerator), Meta(hints=("fn_power",)))
        return Pow(base, num(exp))
    return Pow(base, exp)


def place_of(name: str) -> str:
    """The alphabetical place of a letter in a product: ``aT`` and ``nT``, not ``Ta``"""
    return "tT" if name == "T" else name


def _rank(f: tuple[Expr, Exponent]) -> tuple[int, str]:
    """Display order of factors: constants, variables (alphabetical),
    exponentials, brackets and roots, functions, the rest
    (``2\\pi x^{2}e^{x}(x + 1)\\sin x``)."""
    base, exp = f
    if not isinstance(exp, Fraction):
        return (3, "")  # exponentials e^{u}, 2^{x}
    if not base.free_symbols() and not isinstance(base, (Apply, Derivative)):
        return (1, "")  # π, e, \sqrt{2}
    name = _variable_name(base)
    if name is not None:
        return (2, place_of(name))
    if isinstance(base, (Add, Root)):
        return (4, "")
    if isinstance(base, Apply):
        return (5, "")
    return (6, "")


def _mul(*factors: Expr) -> Expr:
    if not factors:
        return Int(1)
    if len(factors) == 1:
        return factors[0]
    return Mul(tuple(factors))


def _is_finite_decimal(v: Fraction) -> bool:
    d = v.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    return d == 1 and len(str(v.numerator)) <= 12


def _decimal(v: Fraction) -> Expr:
    if v.denominator == 1:
        return Int(v.numerator)
    d = v.denominator
    places = 0
    while d != 1:
        d //= 2 if d % 2 == 0 else 5
        places += 1
    places = max(places, 1)
    scaled = v * 10**places
    digits = str(scaled.numerator).rjust(places + 1, "0")
    text = f"{digits[:-places]}.{digits[-places:]}".rstrip("0").rstrip(".")
    return Dec(text) if "." in text else Int(int(text))
