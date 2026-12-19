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

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Const,
    ConstKind,
    Dec,
    Derivative,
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
    Pow,
    Rat,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import canonical_key, rational_value

Exponent = Fraction | Expr
"""An exponent: an exact rational, or a normalized non-numeric expression."""

MAX_EXPANDED_TERMS = 16
"""Products of sums are expanded only when the result has at most this many
terms (before like terms are combined)."""

_MAX_NUMERIC_EXPONENT = 64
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


def is_positive(e: Expr) -> bool:
    """A cheap, sound test for ``e > 0`` at every real point: positive
    numbers, ``π``, ``e``, ``e^u`` and products/quotients/powers of those."""
    v = rational_value(e)
    if v is not None:
        return v > 0
    if isinstance(e, Const):
        return e.kind in (ConstKind.E, ConstKind.PI)
    if isinstance(e, Apply) and e.fn == "exp":
        return True
    if isinstance(e, Pow):
        return is_positive(e.base) and _is_real_valued(e.exp)
    if isinstance(e, Root):
        return is_positive(e.radicand)
    if isinstance(e, (Mul, Add)):
        return all(is_positive(c) for c in e.children())
    if isinstance(e, Frac):
        return is_positive(e.num) and is_positive(e.den)
    return False


# ---------------------------------------------------------------------------
# Normalization
# ---------------------------------------------------------------------------
_UNTOUCHED = (Derivative, Integral, Limit, At)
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
        terms = _expand(terms, o)
    if o.combine:
        terms = _combine_like_terms(terms)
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


def _collect(e: Expr, k: Fraction, acc: _Acc, o: Options) -> None:
    """Multiply ``acc`` by ``e^k`` (``k`` an exact rational)."""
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
        if den == 0 or not (integer or (is_positive(e.num) and is_positive(e.den))):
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
        acc.mul_power(_E, _scale_exponent(_exponent_of(e.args[0], o), k, o))
        return

    if isinstance(e, Const) and e.kind is ConstKind.E:
        acc.mul_power(_E, k)
        return

    if isinstance(e, Add):
        _collect_sum(e, k, acc, o)
        return

    acc.mul_power(_opaque(e, o), k)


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


def _base_allows_fraction(base: Expr) -> bool:
    """``b^{p/q}`` may be read as ``(b)^{p/q}`` factor by factor: true unless
    ``b`` is a product or quotient that could be negative (``(xy)^{1/2}`` is
    not ``x^{1/2}y^{1/2}`` for negative ``x``, ``y``)."""
    if isinstance(base, (Mul, Frac, Neg)):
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
    # Odd root: a base of its own (real for negative radicands).
    rad = _normalize(e.radicand, o)
    if k.denominator == 1:
        acc.mul_power(Root(rad, Int(n)), k)
    else:
        acc.mul_power(_opaque(e, o), k)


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
    if isinstance(e, (Neg, Frac, Mul, Add, Pow)) and not e.free_symbols():
        if any(isinstance(n, (Const, Apply, Root)) for _, n in e.walk()):
            return None
        return rational_value(e)
    return None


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
    if abs(k.numerator) > _MAX_NUMERIC_EXPONENT:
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
def _expand(terms: list[Term], o: Options) -> list[Term]:
    """Distribute every term over its sum factors with exponent 1."""
    out: list[Term] = []
    for t in terms:
        out.extend(_expand_term(t, o))
    return out


def _expand_term(t: Term, o: Options) -> list[Term]:
    sums = [i for i, (b, e) in enumerate(t.factors) if isinstance(b, Add) and e == 1]
    if not sums:
        return [t]
    rest = Term(t.coef, tuple(f for i, f in enumerate(t.factors) if i not in sums))
    product = [rest]
    for i in sums:
        parts = _sum_terms(t.factors[i][0], o, in_product=False)
        if len(product) * len(parts) > MAX_EXPANDED_TERMS:
            return [t]
        product = [p.times(q) for p in product for q in parts]
    return [p for p in product if p.coef != 0]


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
    factors = sorted(t.factors, key=_rank)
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


def _display_power(base: Expr, exp: Exponent) -> Expr:
    if isinstance(exp, Fraction):
        if exp == 1:
            return base
        if exp.numerator == 1 and exp.denominator % 2 == 0:
            return Root(base, Int(exp.denominator))
        if isinstance(base, Root) and exp.denominator == 1 and exp > 1:
            # (\\sqrt[3]{x})^{2} = \\sqrt[3]{x^{2}} for real x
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
        return (2, name)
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
