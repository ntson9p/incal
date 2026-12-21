r"""Exponential equations (docs/06 §4): the unknown in an exponent, as in
``2^x = 32``, ``e^{x+1} = 5``, ``4^x = 2^{x+3}`` or
``9^x - 4 \cdot 3^x + 3 = 0``. A base is a positive number other than 1
or ``e``; a power ``a^t`` of such a base takes each positive value exactly
once, which every step below rests on.

1. Two powers, one on each side (``a^u = b^v``): write both with a common
   base when ``a`` and ``b`` are powers of one number (``eq.same_base``),
   then equate the exponents (``eq.equate_exponents``).
2. One power, isolated as ``a^u = k`` for a number ``k`` (``eq.isolate``,
   ``eq.divide``):

   * ``k \leq 0``: no solution (``eq.exp_positive``);
   * ``k = a^m`` for a rational ``m``: write ``k`` as ``a^m``
     (``eq.same_base``) and equate the exponents;
   * otherwise take the logarithm to base ``a`` (``eq.take_log``):
     ``u = \log_a k``.

3. A polynomial in one power ``t = c^w`` (every term a number times
   ``t^k``, as ``9^x = (3^x)^2`` and ``2^{x+1} = 2 \\cdot 2^x``): write
   each power with ``t`` (``eq.power_polynomial``) and collect the terms
   (``eq.collect_power``). Of degree 1 it is then case 2; of a higher
   degree it is factored over the rationals (``eq.factor_power``) and
   split by the zero product, each factor ``t = r`` being case 2.

The equation left for the exponents is solved by the other methods
(:func:`incal.solvers.equation.solve_equation`).
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra import poly
from incal.core.rules import Context
from incal.core.steps import Derivation, Param
from incal.ir.build import E, mul, num
from incal.ir.nodes import EMPTY_SET, Add, Eq, Expr, Gt, In, Int, Mul, Neg, Or, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.common import Steps, is_solved, polynomial
from incal.solvers.equation.conditions import Solver, alone, isolate_term
from incal.solvers.equation.isolate import solve_constant
from incal.solvers.equation.polynomial import solve_each
from incal.solvers.equation.values import integer_root
from incal.solvers.integral.common import as_poly
from incal.verify.relations import any_power, exponential_parts, holds_at, log_of

MAX_POWER = 4
"""Polynomials in ``a^x`` of a higher degree are left to other methods."""

MAX_SHIFT = 12
"""``a^{u + m} = a^m a^u`` is used for whole ``|m|`` up to this."""


def solve_exponential(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Steps for an exponential equation, or ``None``."""
    left, right = exponential_parts(goal.lhs, x), exponential_parts(goal.rhs, x)
    if left is not None or right is not None:
        left, right = left or any_power(goal.lhs), right or any_power(goal.rhs)
        if left is not None and right is not None:
            equal = _two_powers(goal, left, right, x=x, ctx=ctx, solve=solve)
            if equal is not None:
                return equal
    constant = alone(goal, x, lambda e: exponential_parts(e, x), "power")
    if constant is not None:
        return _power_is_constant(*constant, x=x, ctx=ctx, solve=solve)
    s = Steps(goal)
    found = isolate_term(s, goal, x, lambda e: exponential_parts(e, x) is not None, "power")
    if found is not None and poly.degree(found[1]) <= 0:
        power, b = found
        parts = exponential_parts(power, x)
        assert parts is not None
        k = b[0] if b else Fraction(0)
        return _power_is(s, parts, k, x=x, ctx=ctx, solve=solve)
    return _polynomial_in_power(goal, x, ctx, solve)


# -- a^u = k ----------------------------------------------------------------------------------
def _power_is(
    s: Steps, parts: tuple[Expr, Expr], k: Fraction, *, x: Sym, ctx: Context, solve: Solver
) -> Derivation | None:
    base, u = parts
    power = Pow(base, u)
    if k <= 0:
        s.go(In(x, EMPTY_SET), "eq.exp_positive", "eq-exp-positive", {"value": num(k)})
        return s.derivation()
    m = exponent_of(base, k)
    if m is not None:
        written = Pow(base, num(m))
        params: dict[str, Param] = {"value": num(k), "power": written}
        s.go(Eq(power, written), "eq.same_base", "eq-write-as-power", params)
        s.go(Eq(u, num(m)), "eq.equate_exponents", "eq-equate-exponents", {"base": base})
    else:
        key = "eq-take-ln" if base == E else "eq-take-log"
        s.go(Eq(u, log_of(base, num(k))), "eq.take_log", key, {"base": base})
    return solve_rest(s, x, ctx, solve)


def _power_is_constant(
    s: Steps, parts: tuple[Expr, Expr], k: Expr, *, x: Sym, ctx: Context, solve: Solver
) -> Derivation | None:
    """``a^u = K`` for a constant ``K`` that is not rational: ``\\sqrt[n]{q}``
    with ``q`` a power of ``a`` is ``a^{m/n}``; otherwise a logarithm."""
    base, u = parts
    if isinstance(k, Root):
        n, q = rational_value(k.index), rational_value(k.radicand)
        m = exponent_of(base, q) if q is not None else None
        if n is not None and m is not None:
            written = Pow(base, num(m / n))
            params: dict[str, Param] = {"value": k, "power": written}
            s.go(Eq(Pow(base, u), written), "eq.same_base", "eq-write-as-power", params)
            s.go(Eq(u, num(m / n)), "eq.equate_exponents", "eq-equate-exponents", {"base": base})
            return solve_rest(s, x, ctx, solve)
    positive = holds_at(Gt(k, Int(0)), x, Int(0))
    if positive is None:
        return None
    if not positive:
        s.go(In(x, EMPTY_SET), "eq.exp_positive", "eq-exp-positive", {"value": k})
        return s.derivation()
    key = "eq-take-ln" if base == E else "eq-take-log"
    s.go(Eq(u, log_of(base, k)), "eq.take_log", key, {"base": base})
    return solve_rest(s, x, ctx, solve)


def solve_rest(s: Steps, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    """Solve the equation that ``s`` reached (of the exponents, or of the
    arguments of logarithms), also when a side is a constant such as
    ``\\ln 5``."""
    current = s.current
    if not isinstance(current, Eq) or is_solved(current, x):
        return s.derivation()
    inner = solve(current, x, ctx) or solve_constant(current, x, ctx)
    if inner is None:
        return None
    s.steps.extend(inner.steps)
    s.current = inner.result
    return s.derivation()


# -- a^u = b^v ----------------------------------------------------------------------------------
def _two_powers(
    goal: Eq,
    left: tuple[Expr, Expr],
    right: tuple[Expr, Expr],
    *,
    x: Sym,
    ctx: Context,
    solve: Solver,
) -> Derivation | None:
    s = Steps(goal)
    (a, u), (b, v) = left, right
    if a != b:
        qa, qb = rational_value(a), rational_value(b)
        if qa is None or qb is None:
            return None
        ra, rb = perfect_power(qa), perfect_power(qb)
        if ra[0] != rb[0]:
            return None  # no common base: logarithms would give irrational coefficients
        c = num(ra[0])
        u, v = _times(ra[1], u), _times(rb[1], v)
        s.go(Eq(Pow(c, u), Pow(c, v)), "eq.same_base", "eq-same-base", {"base": c})
        a = c
    s.go(Eq(u, v), "eq.equate_exponents", "eq-equate-exponents", {"base": a})
    return solve_rest(s, x, ctx, solve)


def _times(i: int, u: Expr) -> Expr:
    if i == 1:
        return u
    if i == -1:
        return Neg(u)
    return mul(num(i), u)


def perfect_power(q: Fraction) -> tuple[Fraction, int]:
    """``(r, e)`` with ``q = r^e``, ``r > 1`` not a perfect power and ``e``
    a nonzero integer (``q > 0``, ``q ≠ 1``): ``8`` gives ``(2, 3)``,
    ``\\frac{1}{9}`` gives ``(3, -2)``."""
    sign = 1
    if q < 1:
        q, sign = 1 / q, -1
    n, d = q.numerator, q.denominator
    for e in range(max(n.bit_length(), 1), 0, -1):
        rn, rd = integer_root(n, e), integer_root(d, e)
        if rn is not None and rd is not None:
            return Fraction(rn, rd), sign * e
    return q, sign  # not reached: e = 1 always works


def exponent_of(base: Expr, k: Fraction) -> Fraction | None:
    """``m`` with ``base^m = k``, rational, or ``None``."""
    if k == 1:
        return Fraction(0)
    q = rational_value(base)
    if q is None or k <= 0:
        return None
    rb, eb = perfect_power(q)
    rk, ek = perfect_power(k)
    if rb != rk:
        return None
    return Fraction(ek, eb)


# -- a polynomial in c^w ------------------------------------------------------------------------
Scaled = tuple[int, Fraction]
"""A power ``a^u`` as ``f (c^w)^k``: ``(k, f)``."""


def _polynomial_in_power(goal: Eq, x: Sym, ctx: Context, solve: Solver) -> Derivation | None:
    read: list[tuple[Fraction, Expr, Expr] | Fraction] = []
    for sign, term in signed_terms(goal):
        found = _term(term, x)
        if found is None:
            return None
        if isinstance(found, Fraction):
            read.append(sign * found)
        else:
            c, base, u = found
            read.append((sign * c, base, u))
    powers = [r for r in read if not isinstance(r, Fraction)]
    if len(powers) < 2:
        return None
    common = _common([(b, u) for _, b, u in powers], x)
    if common is None:
        return None
    t, scaled = common
    coefficients: dict[int, Fraction] = {}
    for r in read:
        if isinstance(r, Fraction):
            coefficients[0] = coefficients.get(0, Fraction(0)) + r
        else:
            c, base, u = r
            k, f = scaled[(base, u)]
            coefficients[k] = coefficients.get(k, Fraction(0)) + c * f
    p = poly.trim([coefficients.get(i, Fraction(0)) for i in range(max(coefficients) + 1)])
    if not 1 <= poly.degree(p) <= MAX_POWER:
        return None
    s = Steps(goal)
    rewritten = Eq(_in_t(goal.lhs, t, scaled, x), _in_t(goal.rhs, t, scaled, x))
    if rewritten != goal:
        s.go(rewritten, "eq.power_polynomial", "eq-power-polynomial", {"t": t})
    if poly.degree(p) == 1:
        collected = Eq(_times_t(p[1], t), num(-p[0]))
        if collected != s.current:
            s.go(collected, "eq.collect_power", "eq-collect-power-one", {"t": t})
        return solve_rest(s, x, ctx, solve)
    factors = _linear_factors(p)
    if factors is None:
        return None
    as_t = Eq(substitute(polynomial(p, x), {x: t}), Int(0))
    if as_t != s.current:
        s.go(as_t, "eq.collect_power", "eq-collect-power", {"t": t})
    q = tuple(Fraction(c) for c in poly.integer_coefficients(p))
    c = p[-1] / q[-1]
    if c != 1:
        message, params = (
            ("eq-divide", {"c": num(c)})
            if c.denominator == 1
            else (
                "eq-multiply",
                {"c": num(1 / c)},
            )
        )
        s.go(Eq(substitute(polynomial(q, x), {x: t}), Int(0)), "eq.divide", message, params)
    product = mul(*(_factor_expr(f, k, t, x) for f, k in factors))
    s.go(Eq(product, Int(0)), "eq.factor_power", "eq-factor-power", {"t": t})
    items = tuple(Eq(substitute(polynomial(f, x), {x: t}), Int(0)) for f, _ in factors)
    if len(items) == 1:
        s.go(items[0], "eq.zero_product", "eq-zero-power")
    else:
        s.go(Or(items), "eq.zero_product", "eq-zero-product")
    if not solve_each(s, x, ctx, solve):
        return None
    return s.derivation()


def _in_t(side: Expr, t: Expr, scaled: dict[tuple[Expr, Expr], Scaled], x: Sym) -> Expr:
    """``side`` with each power ``a^u`` written as ``f t^k``, in place."""

    def term(e: Expr) -> Expr:
        if isinstance(e, Neg):
            return Neg(term(e.arg))
        found = _term(e, x)
        if found is None or isinstance(found, Fraction):
            return e
        c, base, u = found
        k, f = scaled[(base, u)]
        power = t if k == 1 else Pow(t, Int(k))
        return _times_t(c * f, power)

    if isinstance(side, Add):
        return Add(tuple(term(e) for e in side.terms))
    return term(side)


def _times_t(c: Fraction, t: Expr) -> Expr:
    """``c t`` as it is written: ``t``, ``-t``, ``3t``, ``-3t``."""
    if c == 1:
        return t
    if c < 0:
        return Neg(_times_t(-c, t))
    return mul(num(c), t)


def signed_terms(goal: Eq) -> list[tuple[int, Expr]]:
    """The terms of ``lhs - rhs``, each with its sign (``+1`` or ``-1``)."""
    out: list[tuple[int, Expr]] = []
    for sign, side in ((1, goal.lhs), (-1, goal.rhs)):
        for t in side.terms if isinstance(side, Add) else (side,):
            if isinstance(t, Neg):
                out.append((-sign, t.arg))
            else:
                out.append((sign, t))
    return out


def _term(t: Expr, x: Sym) -> tuple[Fraction, Expr, Expr] | Fraction | None:
    """A number, or ``c a^u`` as ``(c, a, u)``."""
    q = rational_value(t)
    if q is not None:
        return q
    c = Fraction(1)
    if isinstance(t, Mul) and len(t.factors) == 2:
        k = rational_value(t.factors[0])
        if k is None:
            return None
        c, t = k, t.factors[1]
    parts = exponential_parts(t, x)
    if parts is None:
        return None
    return c, parts[0], parts[1]


def _common(
    powers: list[tuple[Expr, Expr]], x: Sym
) -> tuple[Expr, dict[tuple[Expr, Expr], Scaled]] | None:
    """A power ``t = c^w`` (``w`` without a constant term) with each power
    ``a^u = f t^k`` for a whole ``k \\geq 1`` and a rational ``f = c^m``
    (``m`` whole; ``m = 0`` for ``c = e``): ``2^{x+1} = 2 \\cdot 2^x``,
    ``9^x = (3^x)^2``."""
    bases = [b for b, _ in powers]
    exponents: list[poly.Poly] = []
    root: Fraction | None = None
    if all(b == E for b in bases):
        base: Expr = E
        for _, u in powers:
            p = as_poly(u, x)
            if p is None:
                return None
            exponents.append(p)
    else:
        found = [perfect_power(q) if (q := rational_value(b)) is not None else None for b in bases]
        if any(f is None for f in found):
            return None
        roots = {f[0] for f in found if f is not None}
        if len(roots) != 1:
            return None
        root = roots.pop()
        base = num(root)
        for (_, u), f in zip(powers, found, strict=True):
            p = as_poly(u, x)
            if p is None or f is None:
                return None
            exponents.append(poly.scale(p, Fraction(f[1])))
    smallest = min(exponents, key=lambda p: abs(p[-1]) if p else Fraction(0))
    if not smallest or poly.degree(smallest) < 1:
        return None
    w = poly.trim([Fraction(0), *smallest[1:]])
    scaled: dict[tuple[Expr, Expr], Scaled] = {}
    for power, p in zip(powers, exponents, strict=True):
        if len(p) != len(w):
            return None
        ratio = p[-1] / w[-1]
        rest = poly.sub(p, poly.scale(w, ratio))
        m = rest[0] if rest else Fraction(0)
        if ratio.denominator != 1 or ratio < 1 or poly.degree(rest) > 0:
            return None
        if m and (root is None or m.denominator != 1 or abs(m) > MAX_SHIFT):
            return None
        scaled[power] = (int(ratio), root ** int(m) if root is not None else Fraction(1))
    return Pow(base, polynomial(w, x)), scaled


def _linear_factors(p: poly.Poly) -> list[tuple[poly.Poly, int]] | None:
    """``p`` as a product of linear factors over the rationals (primitive,
    positive leading coefficient), or ``None``."""
    q = tuple(Fraction(c) for c in poly.integer_coefficients(p))
    roots = poly.rational_roots(q)
    if not roots:
        return None
    out: list[tuple[poly.Poly, int]] = []
    rest = q
    for r in roots:
        linear = (Fraction(-r.numerator), Fraction(r.denominator))
        k = 0
        while True:
            quotient, remainder = poly.divide(rest, linear)
            if remainder:
                break
            rest, k = quotient, k + 1
        out.append((linear, k))
    if poly.degree(rest) != 0:
        return None
    return out


def _factor_expr(f: poly.Poly, k: int, t: Expr, x: Sym) -> Expr:
    base = substitute(polynomial(f, x), {x: t})
    return base if k == 1 else Pow(base, Int(k))
