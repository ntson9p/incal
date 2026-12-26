"""Exact values of elementary functions at special points (docs/05 §4).

``\\sin\\frac{\\pi}{4} = \\frac{\\sqrt{2}}{2}``, ``\\arctan 1 = \\frac{\\pi}{4}``,
``\\ln e = 1``, ``\\cosh 0 = 1``, … Each is one step with the value it uses.
Values are exact: trigonometric functions at multiples of ``\\frac{\\pi}{6}`` and
``\\frac{\\pi}{4}``, inverse trigonometric functions at the matching values,
logarithms of powers of their base. Inverse functions use the principal
branch the verifier and the oracles use (``\\operatorname{arccot}(-1) =
-\\frac{\\pi}{4}``).

Numbers of the form ``c√n`` (``c`` rational, ``n`` = 1, 2, 3, 6) are
*surds* here, written ``(c, n)``.

:data:`evaluate` works out a numeric expression: normal form, exact values,
normal form again, until nothing changes.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from math import gcd, isqrt, lcm

from incal.algebra.simplify import simplify
from incal.algebra.terms import Term, is_positive, read_sum, sign_of, write_sum
from incal.core.rules import Context, RewriteRule, RuleRegistry
from incal.core.steps import Level, Param
from incal.core.strategy import Strategy, attempt, first_rule, label, repeat, seq, somewhere
from incal.ir.build import mul, neg, num
from incal.ir.match import Bindings, get_expr
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Wild,
)
from incal.ir.normal import rational_value

registry = RuleRegistry()

PI = Const(ConstKind.PI)
E = Const(ConstKind.E)

Surd = tuple[Fraction, int]
"""``c√n``: a rational ``c`` and a square-free ``n``."""

_a = Wild("a")


# -- surds ---------------------------------------------------------------------
def surd_of(e: Expr) -> Surd | None:
    """``e`` as ``c√n`` if it is such a number (``\\frac{\\sqrt{3}}{3}``,
    ``-\\frac{1}{2}``, ``\\frac{2}{\\sqrt{3}}``), else ``None``."""
    v = rational_value(e)
    if v is not None:
        return (v, 1)
    if e.free_symbols() or any(isinstance(n, (Apply, Const)) for _, n in e.walk()):
        return None
    terms = read_sum(e)
    if len(terms) != 1:
        return None
    t = terms[0]
    c, n = t.coef, 1
    for base, exp in t.factors:
        k = rational_value(base)
        if (
            k is None
            or k.denominator != 1
            or k <= 0
            or exp not in (Fraction(1, 2), Fraction(-1, 2))
        ):
            return None
        # n^{-1/2} = √n / n
        if exp == Fraction(-1, 2):
            c /= int(k)
        c, n = times_sqrt(c, n, int(k))
    return (c, n)


SQUARE_TRIAL_LIMIT = 10**5
"""Trial divisors tried by :func:`square_part`: every number below
``10^{10}`` is reduced completely."""


def square_part(n: int) -> tuple[int, int]:
    """``n = k^2 m`` (``n ≥ 1``) with ``m`` free of the squares of primes up
    to :data:`SQUARE_TRIAL_LIMIT`, and ``m = 1`` when the rest is a square:
    square-free for every ``n < 10^{10}``. Larger numbers may keep the
    square of a large prime inside ``m``, which is still correct, only not
    the simplest form; factoring them would take too long."""
    k, m, d = 1, n, 2
    while d * d <= m and d <= SQUARE_TRIAL_LIMIT:
        while m % (d * d) == 0:
            m //= d * d
            k *= d
        d += 1
    r = isqrt(m)
    if m > 1 and r * r == m:
        return k * r, 1
    return k, m


def times_sqrt(c: Fraction, n: int, m: int) -> Surd:
    """``c√n · √m`` with the square part of ``n·m`` taken out."""
    k, p = square_part(n * m)
    return (c * k, p)


def surd_expr(s: Surd) -> Expr:
    """The display form of ``c√n``: ``\\frac{\\sqrt{2}}{2}``, ``-\\sqrt{3}``, ``\\frac{1}{2}``."""
    c, n = s
    if n == 1 or c == 0:
        return num(c)
    root: Expr = Root(Int(n), Int(2))
    p, q = abs(c.numerator), c.denominator
    top = root if p == 1 else mul(Int(p), root)
    body = top if q == 1 else Frac(top, Int(q))
    return Neg(body) if c < 0 else body


def _surd_div(a: Surd, b: Surd) -> Surd | None:
    """``a / b`` (``None`` if ``b = 0``)."""
    if b[0] == 0:
        return None
    # c1√n1 / (c2√n2) = c1/(c2 n2) · √(n1 n2)
    return times_sqrt(a[0] / (b[0] * b[1]), a[1], b[1])


# -- trigonometric functions at multiples of π/6 and π/4 -----------------------------
_SIN_REF: dict[Fraction, Surd] = {
    Fraction(0): (Fraction(0), 1),
    Fraction(1, 6): (Fraction(1, 2), 1),
    Fraction(1, 4): (Fraction(1, 2), 2),
    Fraction(1, 3): (Fraction(1, 2), 3),
    Fraction(1, 2): (Fraction(1), 1),
}


def pi_multiple(e: Expr) -> Fraction | None:
    """``k`` if ``e`` is ``kπ`` for a rational ``k``."""
    v = rational_value(e)
    if v is not None:
        return v if v == 0 else None
    if not any(n == PI for _, n in e.walk()) or e.free_symbols():
        return None
    terms = read_sum(e)
    if len(terms) == 1 and terms[0].factors == ((PI, Fraction(1)),):
        return terms[0].coef
    return None


def _sin_cos(k: Fraction) -> tuple[Surd, Surd] | None:
    """``(sin kπ, cos kπ)`` when ``k`` is a multiple of 1/6 or 1/4."""
    k = k - 2 * (k // 2)  # into [0, 2)
    half = Fraction(1, 2)

    def s(r: Fraction) -> Surd | None:
        return _SIN_REF.get(r)

    def neg(v: Surd | None) -> Surd | None:
        return None if v is None else (-v[0], v[1])

    if k <= half:
        sin, cos = s(k), s(half - k)
    elif k <= 1:
        sin, cos = s(1 - k), neg(s(k - half))
    elif k <= 1 + half:
        sin, cos = neg(s(k - 1)), neg(s(1 + half - k))
    else:
        sin, cos = neg(s(2 - k)), s(k - 1 - half)
    if sin is None or cos is None:
        return None
    return sin, cos


_ONE: Surd = (Fraction(1), 1)

_TRIG: dict[str, Callable[[Surd, Surd], Surd | None]] = {
    "sin": lambda s, c: s,
    "cos": lambda s, c: c,
    "tan": _surd_div,
    "cot": lambda s, c: _surd_div(c, s),
    "sec": lambda s, c: _surd_div(_ONE, c),
    "csc": lambda s, c: _surd_div(_ONE, s),
}


def _trig_value(e: Expr) -> Expr | None:
    if not (isinstance(e, Apply) and e.fn in _TRIG and len(e.args) == 1):
        return None
    k = pi_multiple(e.args[0])
    if k is None:
        return None
    sc = _sin_cos(k)
    if sc is None:
        return None
    v = _TRIG[e.fn](*sc)
    return None if v is None else surd_expr(v)


# -- inverse trigonometric functions --------------------------------------------------
_ARCSIN: dict[Surd, Fraction] = {v: k for k, v in _SIN_REF.items()}
_ARCTAN: dict[Surd, Fraction] = {
    (Fraction(0), 1): Fraction(0),
    (Fraction(1, 3), 3): Fraction(1, 6),
    (Fraction(1), 1): Fraction(1, 4),
    (Fraction(1), 3): Fraction(1, 3),
}


def _odd(table: dict[Surd, Fraction], v: Surd) -> Fraction | None:
    if v[0] < 0:
        k = table.get((-v[0], v[1]))
        return None if k is None else -k
    return table.get(v)


def _arcsin(v: Surd) -> Fraction | None:
    return _odd(_ARCSIN, v)


def _arccos(v: Surd) -> Fraction | None:
    k = _arcsin(v)
    return None if k is None else Fraction(1, 2) - k


def _arctan(v: Surd) -> Fraction | None:
    return _odd(_ARCTAN, v)


def _arccot(v: Surd) -> Fraction | None:
    # The principal value in (-π/2, π/2]: arccot v = arctan(1/v), arccot 0 = π/2.
    if v[0] == 0:
        return Fraction(1, 2)
    inv = _surd_div(_ONE, v)
    return None if inv is None else _arctan(inv)


def _via_reciprocal(f: Callable[[Surd], Fraction | None]) -> Callable[[Surd], Fraction | None]:
    def g(v: Surd) -> Fraction | None:
        inv = _surd_div(_ONE, v)
        return None if inv is None else f(inv)

    return g


_INVERSE: dict[str, Callable[[Surd], Fraction | None]] = {
    "arcsin": _arcsin,
    "arccos": _arccos,
    "arctan": _arctan,
    "arccot": _arccot,
    "arcsec": _via_reciprocal(_arccos),
    "arccsc": _via_reciprocal(_arcsin),
}


def _pi_times(k: Fraction) -> Expr:
    if k == 0:
        return Int(0)
    p, q = abs(k.numerator), k.denominator
    top = PI if p == 1 else mul(Int(p), PI)
    body = top if q == 1 else Frac(top, Int(q))
    return Neg(body) if k < 0 else body


def _inverse_trig_value(e: Expr) -> Expr | None:
    if not (isinstance(e, Apply) and e.fn in _INVERSE and len(e.args) == 1):
        return None
    v = surd_of(e.args[0])
    if v is None:
        return None
    k = _INVERSE[e.fn](v)
    return None if k is None else _pi_times(k)


# -- logarithms and exponentials ---------------------------------------------------------
def _log_value(e: Expr) -> Expr | None:
    """``\\ln 1 = 0``, ``\\ln e = 1``, ``\\ln e^u = u``, ``\\ln \\frac{1}{e^u} = -u``;
    ``\\log_b 1 = 0``, ``\\log_b b = 1``, ``\\log_b b^u = u``, ``\\log_2 8 = 3``."""
    if not isinstance(e, Apply):
        return None
    if e.fn == "ln" and len(e.args) == 1:
        base: Expr = E
        arg = e.args[0]
    elif e.fn == "log" and len(e.args) == 2:
        base, arg = e.args
        if base.free_symbols():
            return None
    else:
        return None
    if rational_value(arg) == 1:
        return Int(0)
    if arg == base:
        return Int(1)
    if isinstance(arg, Pow) and arg.base == base:
        return arg.exp
    if isinstance(arg, Frac) and rational_value(arg.num) == 1:
        if arg.den == base:
            return Int(-1)  # \\ln \\frac{1}{e} = -1
        if isinstance(arg.den, Pow) and arg.den.base == base:
            return neg(arg.den.exp)
    k = _integer_log(rational_value(base), rational_value(arg))
    return None if k is None else Int(k)


def _integer_log(b: Fraction | None, a: Fraction | None) -> int | None:
    """``k`` with ``b^k = a`` for rational ``b > 0, b ≠ 1`` (``\\log_2 8 = 3``,
    ``\\log_{10} 0.01 = -2``)."""
    if b is None or a is None or b <= 0 or b == 1 or a <= 0:
        return None
    for k in range(-64, 65):
        if b**k == a:
            return k
    return None


def _log_number(e: Expr) -> Expr | None:
    """``\\ln c = k\\ln r`` for a positive number ``c = r^k`` with ``r > 1``
    as small as possible: ``\\ln\\frac{1}{2} = -\\ln 2``, ``\\ln 8 = 3\\ln 2``,
    ``\\ln\\frac{\\sqrt{2}}{2} = -\\frac{1}{2}\\ln 2``, ``\\ln\\frac{2}{3} = -\\ln\\frac{3}{2}``."""
    if not (isinstance(e, Apply) and e.fn == "ln" and len(e.args) == 1):
        return None
    s = surd_of(e.args[0])
    if s is None or s[0] <= 0:
        return None
    c, n = s
    exponents: dict[int, Fraction] = {}
    for m, sign in ((c.numerator, 1), (c.denominator, -1)):
        found = _factor(m)
        if found is None:
            return None
        for p, k in found.items():
            exponents[p] = exponents.get(p, Fraction(0)) + sign * k
    for p, k in (_factor(n) or {}).items():
        exponents[p] = exponents.get(p, Fraction(0)) + Fraction(k, 2)
    exponents = {p: k for p, k in exponents.items() if k != 0}
    if not exponents:
        return None
    g = Fraction(0)  # the gcd of the exponents
    for e_p in exponents.values():
        g = Fraction(
            gcd(g.numerator * e_p.denominator, e_p.numerator * g.denominator),
            g.denominator * e_p.denominator,
        )
    r = Fraction(1)
    for prime, e_p in exponents.items():
        r *= Fraction(prime) ** int(e_p / g)
    if r < 1:
        r, g = 1 / r, -g
    if g == 1 and n == 1:
        return None  # \\ln c with c > 1 is already simplest
    log_r = Apply("ln", (num(r),))
    magnitude = log_r if abs(g) == 1 else mul(num(abs(g)), log_r)
    return Neg(magnitude) if g < 0 else magnitude


def _factor(m: int) -> dict[int, int] | None:
    """The prime factorization of ``m ≥ 1`` (``None`` when too large)."""
    if m > MAX_FACTOR:
        return None
    out: dict[int, int] = {}
    p = 2
    while p * p <= m:
        while m % p == 0:
            out[p] = out.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        out[m] = out.get(m, 0) + 1
    return out


MAX_FACTOR = 10**12


def prime_exponents(v: Fraction) -> dict[int, int] | None:
    """``v > 0`` as ``Π p^{e_p}`` (negative ``e_p`` for the denominator), in
    increasing order of ``p``; ``None`` when a part is too large to factor."""
    top, bottom = _factor(v.numerator), _factor(v.denominator)
    if top is None or bottom is None:
        return None
    out = dict(top)
    for p, e in bottom.items():
        out[p] = out.get(p, 0) - e
    return {p: out[p] for p in sorted(out) if out[p]}


def log_ratio(a: Fraction, b: Fraction) -> Fraction | None:
    """``r`` with ``a = b^r`` for positive ``a`` and ``b ≠ 1`` (``4 = 2^2``,
    ``\\frac{1}{8} = 4^{-3/2}``), or ``None``."""
    if a <= 0 or b <= 0 or b == 1:
        return None
    pa, pb = prime_exponents(a), prime_exponents(b)
    if pa is None or pb is None:
        return None
    first = next(iter(pb))
    r = Fraction(pa.get(first, 0), pb[first])
    if set(pa) - set(pb) or any(pa.get(p, 0) != r * e for p, e in pb.items()):
        return None
    return r


def _exp_log_value(e: Expr) -> Expr | None:
    """``e^{\\ln a} = a`` for a positive number ``a``."""
    if isinstance(e, Pow) and e.base == E and isinstance(e.exp, Apply) and e.exp.fn == "ln":
        a = e.exp.args[0]
        v = rational_value(a)
        if v is not None and v > 0:
            return a
    return None


_AT_ZERO: dict[str, Expr] = {
    "sinh": Int(0),
    "cosh": Int(1),
    "tanh": Int(0),
    "sech": Int(1),
    "arsinh": Int(0),
    "artanh": Int(0),
}


def _hyperbolic_value(e: Expr) -> Expr | None:
    if isinstance(e, Apply) and len(e.args) == 1:
        v = rational_value(e.args[0])
        if v == 0 and e.fn in _AT_ZERO:
            return _AT_ZERO[e.fn]
        if v == 1 and e.fn == "arcosh":
            return Int(0)
        inner = e.args[0]
        if e.fn == "cosh" and isinstance(inner, Apply) and inner.fn == "arsinh":
            a = rational_value(inner.args[0])  # cosh² u = 1 + sinh² u
            return None if a is None else Root(num(1 + a * a), Int(2))
    return None


def _abs_value(e: Expr) -> Expr | None:
    """``|c√n| = |c|√n``, and ``|kπ| = |k|π``."""
    if not (isinstance(e, Apply) and e.fn == "abs"):
        return None
    s = surd_of(e.args[0])
    if s is not None:
        return surd_expr((abs(s[0]), s[1]))
    k = pi_multiple(e.args[0])
    return None if k is None else _pi_times(abs(k))


def _abs_positive(e: Expr) -> Expr | None:
    """``|c| = c`` for a number ``c`` shown to be positive: ``|e| = e``,
    ``|\\sqrt{2} + 1| = \\sqrt{2} + 1`` (the numbers :data:`ABS` does not
    cover)."""
    inside = _abs_argument(e)
    return inside if inside is not None and constant_sign(inside) == 1 else None


def _abs_negative(e: Expr) -> Expr | None:
    """``|c| = -c`` for a number ``c`` shown to be negative:
    ``|1 - \\sqrt{2}| = \\sqrt{2} - 1`` (each term's sign changed)."""
    inside = _abs_argument(e)
    if inside is None or constant_sign(inside) != -1:
        return None
    terms = read_sum(inside)
    return write_sum([Term(-t.coef, t.factors) for t in terms]) if terms else None


def _abs_given_positive(e: Expr) -> Expr | None:
    """``|x| = x`` where the question gives ``x > 0`` (a letter with a sign)."""
    if not (isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1):
        return None
    return e.args[0] if _has_given_letters(e) and sign_of(e.args[0]) > 0 else None


def _abs_given_negative(e: Expr) -> Expr | None:
    """``|x| = -x`` where the question gives ``x < 0``."""
    if not (isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1):
        return None
    if not _has_given_letters(e) or sign_of(e.args[0]) >= 0:
        return None
    return write_sum([Term(-t.coef, t.factors) for t in read_sum(e.args[0])])


def _has_given_letters(e: Expr) -> bool:
    return any(s.domain in (Domain.POSITIVE, Domain.NEGATIVE) for s in e.free_symbols())


def _abs_argument(e: Expr) -> Expr | None:
    if not (isinstance(e, Apply) and e.fn == "abs" and len(e.args) == 1):
        return None
    inside = e.args[0]
    if inside.free_symbols() or _abs_value(e) is not None:
        return None
    return inside


def constant_sign(e: Expr) -> int | None:
    """The sign of the number ``e`` when an exact argument shows it (never
    by evaluating): positive numbers, ``π``, ``e`` and their products,
    quotients, powers and sums (:func:`incal.algebra.terms.is_positive`), their
    negatives, and ``a + b\\sqrt{n}`` with rational ``a``, ``b``. ``None``
    otherwise."""
    if e.free_symbols():
        return None
    if is_positive(e):
        return 1
    if isinstance(e, Neg) and is_positive(e.arg):
        return -1
    return _surd_sum_sign(e)


def _surd_sum_sign(e: Expr) -> int | None:
    """The sign of ``a + b\\sqrt{n}``: exact, as ``a^2`` and ``b^2 n`` differ
    unless both are 0 (``n`` is square-free)."""
    a, b, n = Fraction(0), Fraction(0), 1
    for term in read_sum(e):
        s = surd_of(write_sum([term]))
        if s is None:
            return None
        c, m = s
        if m == 1:
            a += c
        elif n in (1, m):
            b, n = b + c, m
        else:
            return None  # two different roots
    sa, sb = (a > 0) - (a < 0), (b > 0) - (b < 0)
    if sb in (0, sa):
        return sa  # no root, or both parts of one sign
    if sa == 0:
        return sb
    return sa if a * a > b * b * n else sb


_SPECIAL_AT_ZERO: dict[str, Expr] = {
    "erf": Int(0),
    "erfi": Int(0),
    "Si": Int(0),
    "Shi": Int(0),
}


def _special_value(e: Expr) -> Expr | None:
    """``\\operatorname{erf} 0 = 0``, ``\\operatorname{Si} 0 = 0``, …: the
    special functions defined by an integral from 0 to the argument."""
    if isinstance(e, Apply) and len(e.args) == 1 and e.fn in _SPECIAL_AT_ZERO:
        return _SPECIAL_AT_ZERO[e.fn] if rational_value(e.args[0]) == 0 else None
    return None


_AMPLITUDE = {("EllipticF", 2): 0, ("EllipticE", 2): 0, ("EllipticPi", 3): 1}
"""The position of the amplitude φ in the incomplete elliptic integrals."""


def _elliptic_value(e: Expr) -> Expr | None:
    """``F(0 | m) = E(0 | m) = Π(n; 0 | m) = 0``: integrals from 0 to the
    amplitude (for every parameter: the integrand is finite at θ = 0)."""
    if not isinstance(e, Apply):
        return None
    k = _AMPLITUDE.get((e.fn, len(e.args)))
    if k is None or rational_value(e.args[k]) != 0:
        return None
    return Int(0)


def _surd_value(e: Expr) -> Expr | None:
    """``a^{p/n}`` for a whole number ``a > 1`` and ``p/n > 1`` or ``p > 1``,
    with the whole powers taken out of the root (``3^{3/2} = 3\\sqrt{3}``,
    ``2^{2/3} = \\sqrt[3]{4}``)."""
    if not isinstance(e, Pow):
        return None
    a, q = rational_value(e.base), rational_value(e.exp)
    if a is None or q is None or a.denominator != 1 or a <= 1 or q.denominator == 1 or q < 0:
        return None
    whole, rest = q.numerator // q.denominator, q - q.numerator // q.denominator
    if whole == 0 and rest.numerator == 1:
        return None  # \\sqrt{3}, \\sqrt[3]{2}: already a root
    base = int(a)
    inside = base**rest.numerator
    if inside > 10**12:
        return None
    root: Expr = Root(Int(inside), Int(rest.denominator))
    return root if whole == 0 else mul(Int(base**whole), root)


MAX_SURD_POWER = 6
"""``(a + b\\sqrt{m})^n`` is multiplied out up to this ``n``."""


def _surd_power_value(e: Expr) -> Expr | None:
    """``(a + b\\sqrt{m})^n`` for rational ``a``, ``b`` and a whole ``n``
    from 2 to :data:`MAX_SURD_POWER`, multiplied out
    (``(2 - \\sqrt{2})^2 = 6 - 4\\sqrt{2}``)."""
    if not isinstance(e, Pow) or not isinstance(e.base, Add):
        return None
    n = rational_value(e.exp)
    if n is None or n.denominator != 1 or not 2 <= n <= MAX_SURD_POWER:
        return None
    a, b, m = Fraction(0), Fraction(0), 0
    for t in e.base.terms:
        s = surd_of(t)
        if s is None:
            return None
        if s[1] == 1:
            a += s[0]
        elif m in (0, s[1]):
            m, b = s[1], b + s[0]
        else:
            return None
    if m == 0 or b == 0:
        return None
    top, root = Fraction(1), Fraction(0)  # (a + b√m)^k = top + root·√m
    for _ in range(int(n)):
        top, root = top * a + root * b * m, top * b + root * a
    return _surd_sum([(top, 1), (root, m)])


def _surd_sum(parts: list[Surd]) -> Expr:
    """``c_1\\sqrt{m_1} + …`` with like roots collected, in the order they
    come, terms that are 0 left out."""
    collected: dict[int, Fraction] = {}
    for c, m in parts:
        collected[m] = collected.get(m, Fraction(0)) + c
    terms = [surd_expr((c, m)) for m, c in collected.items() if c != 0]
    if not terms:
        return num(0)
    return terms[0] if len(terms) == 1 else Add(tuple(terms))


def _surd_product_value(e: Expr) -> Expr | None:
    """A product or quotient of rational numbers and square roots of
    positive rational numbers, as one ``c\\sqrt{m}`` with ``m`` square-free
    (``\\frac{\\sqrt{2}\\sqrt{\\frac{1}{2}}}{2} = \\frac{1}{2}``,
    ``\\sqrt{\\frac{1}{2}} = \\frac{\\sqrt{2}}{2}``): ``\\sqrt{p/q} = \\sqrt{pq}/q``."""
    if not isinstance(e, (Mul, Frac, Neg, Root)) or e.free_symbols():
        return None
    if any(isinstance(n, (Apply, Const)) for _, n in e.walk()):
        return None
    if not any(isinstance(n, Root) for _, n in e.walk()):
        return None
    terms = read_sum(e)
    if len(terms) != 1:
        return None
    c, n = terms[0].coef, 1
    for base, exp in terms[0].factors:
        k = rational_value(base)
        if k is None or k <= 0 or exp not in (Fraction(1, 2), Fraction(-1, 2)):
            return None
        if exp == Fraction(-1, 2):
            k = 1 / k
        c /= k.denominator
        c, n = times_sqrt(c, n, k.numerator * k.denominator)
    out = surd_expr((c, n))
    return None if out == e else out


def _like_surds_value(e: Expr) -> Expr | None:
    """A sum of numbers ``c\\sqrt{m}`` with two like roots, collected
    (``3\\sqrt{3} - 9\\sqrt{3} = -6\\sqrt{3}``)."""
    if not isinstance(e, Add):
        return None
    parts: list[Surd] = []
    for t in e.terms:
        found = surd_of(t)
        if found is None:
            return None
        parts.append(found)
    if len({m for _, m in parts}) == len(parts):
        return None
    return _surd_sum(parts)


Quadratic = tuple[Fraction, Fraction, int]
"""``p + q\\sqrt{m}`` (``m = 0`` when ``q = 0``)."""


def _quadratic(e: Expr) -> Quadratic | None:
    """``e`` as ``p + q\\sqrt{m}`` with rational ``p``, ``q`` and one ``m``,
    exactly (a quotient divided out), or ``None``."""
    one = surd_of(e)
    if one is not None:
        c, n = one
        return (c, Fraction(0), 0) if n == 1 else (Fraction(0), c, n)
    if isinstance(e, Neg):
        inner = _quadratic(e.arg)
        return None if inner is None else (-inner[0], -inner[1], inner[2])
    if isinstance(e, Add):
        total: Quadratic = (Fraction(0), Fraction(0), 0)
        for t in e.terms:
            part = _quadratic(t)
            if part is None:
                return None
            found = _plus(total, part)
            if found is None:
                return None
            total = found
        return total
    if isinstance(e, Mul):
        product: Quadratic = (Fraction(1), Fraction(0), 0)
        for f in e.factors:
            part = _quadratic(f)
            if part is None:
                return None
            found = _times(product, part)
            if found is None:
                return None
            product = found
        return product
    if isinstance(e, Frac):
        top, bottom = _quadratic(e.num), _quadratic(e.den)
        if top is None or bottom is None:
            return None
        c, d, m = bottom
        norm = c * c - d * d * m
        if norm == 0:
            return None
        return _times(top, (c / norm, -d / norm, m))
    return None


def _same_root(a: Quadratic, b: Quadratic) -> int | None:
    if a[1] and b[1] and a[2] != b[2]:
        return None
    return a[2] if a[1] else b[2]


def _plus(a: Quadratic, b: Quadratic) -> Quadratic | None:
    m = _same_root(a, b)
    if m is None:
        return None
    q = a[1] + b[1]
    return (a[0] + b[0], q, m if q else 0)


def _times(a: Quadratic, b: Quadratic) -> Quadratic | None:
    m = _same_root(a, b)
    if m is None:
        return None
    p = a[0] * b[0] + a[1] * b[1] * m
    q = a[0] * b[1] + a[1] * b[0]
    return (p, q, m if q else 0)


def one_root(e: Expr) -> Expr | None:
    """A number with one square root in it as one fraction with a whole number below:
    ``\\frac{4 + 7\\sqrt{2}}{8}`` for ``\\frac{7 + 2\\sqrt{2}}{4\\sqrt{2}}``, also from
    ``2^{\\frac{3}{2}}``. ``None`` for other expressions."""
    if e.free_symbols():
        return None
    found = _quadratic(_with_roots(e))
    if found is None:
        return None
    p, q, m = found
    if not p or not q:
        return surd_expr((q, m) if q else (p, 1))
    below = lcm(p.denominator, q.denominator)
    sign = -1 if p < 0 and q < 0 else 1
    parts = [((sign * p * below), 1), ((sign * q * below), m)]
    parts.sort(key=lambda s: s[0] < 0)  # the positive term first: \\sqrt{3} - 1
    top: Expr = Add(tuple(surd_expr(s) for s in parts))
    out = top if below == 1 else Frac(top, Int(below))
    return Neg(out) if sign < 0 else out


def _with_roots(e: Expr) -> Expr:
    """``2\\sqrt{2}`` for ``2^{\\frac{3}{2}}``"""
    if isinstance(e, Pow):
        base, n = rational_value(e.base), rational_value(e.exp)
        if base is not None and base > 0 and n is not None and n.denominator == 2:
            whole = base ** ((n.numerator - 1) // 2)
            return surd_expr(
                times_sqrt(whole / base.denominator, 1, base.numerator * base.denominator)
            )
    if not isinstance(e, (Add, Mul, Neg, Frac)):
        return e
    return e.rebuild(tuple(_with_roots(c) for c in e.children()))


def _rationalized_value(e: Expr) -> Expr | None:
    """A quotient of numbers with a square root in the denominator, as
    ``p + q\\sqrt{m}`` (``-\\frac{2(2 - \\sqrt{2})}{\\sqrt{2}} = 2 - 2\\sqrt{2}``)."""
    inner = e.arg if isinstance(e, Neg) else e
    if not isinstance(inner, Frac) or e.free_symbols() or _quadratic(inner.den) is None:
        return None
    if _quadratic(inner.den) == (rational_value(inner.den), Fraction(0), 0):
        return None  # a rational denominator: nothing to clear
    found = _quadratic(e)
    if found is None:
        return None
    p, q, m = found
    if not q:
        return num(p)
    if p < 0 < q:  # the positive term first: \\sqrt{3} - 1
        return Add((surd_expr((q, m)), num(p)))
    return _surd_sum([(p, 1), (q, m)])


def _negated_sum_value(e: Expr) -> Expr | None:
    """``-(a - b)`` for numbers, the minus taken inside, positive terms
    first (``-(2 - \\sqrt{2}) = \\sqrt{2} - 2``)."""
    if not (isinstance(e, Neg) and isinstance(e.arg, Add)) or e.free_symbols():
        return None
    terms = [_minus(t) for t in e.arg.terms]
    terms.sort(key=_negative)
    return Add(tuple(terms))


def _minus(t: Expr) -> Expr:
    if isinstance(t, Neg):
        return t.arg
    v = rational_value(t)
    return Neg(t) if v is None else num(-v)


def _negative(t: Expr) -> bool:
    v = rational_value(t)
    return isinstance(t, Neg) or (v is not None and v < 0)


# -- rules --------------------------------------------------------------------------
def _value_rule(
    rule_id: str, message: str, value: Callable[[Expr], Expr | None], cost: float = 0.5
) -> RewriteRule:
    def guard(b: Bindings, _ctx: Context) -> bool:
        return value(get_expr(b, "a")) is not None

    def build(b: Bindings, _ctx: Context) -> Expr | None:
        return value(get_expr(b, "a"))

    def params(b: Bindings, _ctx: Context) -> dict[str, Param]:
        a = get_expr(b, "a")
        v = value(a)
        return {"formula": Eq(a, v if v is not None else a)}

    return registry.add(
        RewriteRule(
            id=rule_id,
            pattern=_a,
            guard=guard,
            build=build,
            message=message,
            params=params,
            cost=cost,
            level=Level.MINOR,
            curriculum="precalc",
        )
    )


TRIG = _value_rule("val.trig", "val-trig", _trig_value)
INVERSE_TRIG = _value_rule("val.inverse_trig", "val-inverse-trig", _inverse_trig_value)
LOG = _value_rule("val.log", "val-log", _log_value)
LOG_NUMBER = _value_rule("val.log_number", "val-log-number", _log_number)
EXP_LOG = _value_rule("val.exp_log", "val-exp-log", _exp_log_value)
HYPERBOLIC = _value_rule("val.hyperbolic", "val-hyperbolic", _hyperbolic_value)
ABS = _value_rule("val.abs", "val-abs", _abs_value)
ABS_POSITIVE = _value_rule("val.abs_positive", "val-abs-positive", _abs_positive)
ABS_NEGATIVE = _value_rule("val.abs_negative", "val-abs-negative", _abs_negative)
ABS_GIVEN_POSITIVE = _value_rule(
    "val.abs_given_positive", "val-abs-given-positive", _abs_given_positive
)
ABS_GIVEN_NEGATIVE = _value_rule(
    "val.abs_given_negative", "val-abs-given-negative", _abs_given_negative
)
SPECIAL = _value_rule("val.special", "val-special", _special_value)
ELLIPTIC = _value_rule("val.elliptic", "val-elliptic", _elliptic_value)
SURD = _value_rule("val.surd", "val-surd", _surd_value)
"""Not one of :data:`VALUE_RULES`: a last tidy of a value for the eye
(:data:`tidy_surds`), which ``simplify`` would undo."""
SURD_POWER = _value_rule("val.surd_power", "val-surd-power", _surd_power_value)
NEGATED_SUM = _value_rule("val.negated_sum", "val-negated-sum", _negated_sum_value)
LIKE_SURDS = _value_rule("val.like_surds", "val-like-surds", _like_surds_value)
RATIONALIZE = _value_rule("val.rationalize", "val-rationalize", _rationalized_value)
SURD_PRODUCT = _value_rule("val.surd_product", "val-surd-product", _surd_product_value)
"""With :data:`SURD`, tidies of values for the eye (:data:`tidy_surds`)."""

VALUE_RULES: tuple[RewriteRule, ...] = (
    TRIG,
    INVERSE_TRIG,
    LOG,
    LOG_NUMBER,
    EXP_LOG,
    HYPERBOLIC,
    ABS,
    ABS_POSITIVE,
    ABS_NEGATIVE,
    ABS_GIVEN_POSITIVE,
    ABS_GIVEN_NEGATIVE,
    SPECIAL,
    ELLIPTIC,
)

_some_value = somewhere(first_rule(*VALUE_RULES))

exact_values: Strategy = seq(_some_value, repeat(_some_value, limit=500))
"""Every exact value that occurs in an expression put in, and nothing else."""

_given_sign = somewhere(first_rule(ABS_GIVEN_POSITIVE, ABS_GIVEN_NEGATIVE))

known_signs: Strategy = seq(_given_sign, repeat(_given_sign), attempt(simplify))
"""``|x| = x`` for a letter that the question gives as positive, wherever it occurs."""

evaluate: Strategy = label(
    "evaluate",
    seq(
        attempt(simplify),
        repeat(seq(_some_value, repeat(_some_value), attempt(simplify)), limit=20),
    ),
)
"""Work out a numeric expression: tidy it, then put in every exact value
and tidy again, while exact values apply."""

tidy_surds: Strategy = label(
    "tidy-surds",
    seq(
        repeat(somewhere(first_rule(RATIONALIZE)), limit=10),
        repeat(somewhere(first_rule(SURD_POWER, NEGATED_SUM)), limit=10),
        repeat(somewhere(first_rule(SURD)), limit=10),
        repeat(somewhere(first_rule(SURD_PRODUCT)), limit=10),
        repeat(somewhere(first_rule(LIKE_SURDS)), limit=10),
    ),
)
"""Once a value is worked out: square roots cleared from denominators,
powers of sums with square roots multiplied out, minus signs taken into
sums, whole powers taken out of roots, products of square roots
multiplied, then like roots collected."""


__all__ = [
    "LIKE_SURDS",
    "NEGATED_SUM",
    "RATIONALIZE",
    "SURD",
    "SURD_POWER",
    "SURD_PRODUCT",
    "VALUE_RULES",
    "constant_sign",
    "evaluate",
    "exact_values",
    "known_signs",
    "log_ratio",
    "one_root",
    "pi_multiple",
    "prime_exponents",
    "registry",
    "surd_expr",
    "surd_of",
    "tidy_surds",
]
