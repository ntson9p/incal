r"""Finite products (P5.1): ``\prod_{k=1}^{n} \frac{k+1}{k} = n + 1``.

The factor is written as a product of simple pieces, and the product is
split into one product for each:

* a piece without the index: ``c^n``;
* a power ``r^{f(k)}``: ``r^{\sum f(k)}``, by the methods for sums;
* a quotient ``\frac{g(k+s)}{g(k)}``, which telescopes;
* ``k + c``: a factorial (``\prod_{k=1}^{n} k = n!``), and ``2k + c`` with
  an odd ``c``: ``\frac{(2n)!}{2^n n!}``; also ``(3k-2)(3k-1)``.

Pieces such as ``k + \frac{1}{3}`` or ``k^2 + 1`` that nothing cancels have no
value in these terms, and neither has their product.
"""

from __future__ import annotations

from collections.abc import Callable
from fractions import Fraction
from itertools import islice
from math import lcm
from typing import Final

import mpmath

from incal.algebra.closed_form import closed_form, read_form
from incal.algebra.factorials import (
    absorb_factors,
    cancel_factorials,
    difference,
    fact,
    is_factorial,
    shifted,
    work_out_factorials,
)
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import add, mul, num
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
    Ne,
    Neg,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import linear_parts
from incal.solvers.sums.common import (
    Chain,
    at_least,
    count,
    few_indices,
    not_one,
    term_at,
    written_count,
)
from incal.solvers.sums.forms import (
    LONG,
    combined,
    gentle,
    is_long,
    positive_first,
    size,
    unworked,
    whole_number,
)
from incal.solvers.sums.geometric import ratio_of
from incal.solvers.sums.telescope import Family, group, moved, normal
from incal.solvers.sums.writing import is_negative, neat, powers_below
from incal.verify.evaluate import exact_value, mp_value

MAX_WRITTEN: Final = 6
"""A product of at most this many factors is written out."""
MAX_DIGITS: Final = 100
"""A longer value stays as it is: ``2^{500} \\cdot 500!``."""
LOOKED_AT: Final = 60
"""The factors that are compared with 0."""

AddUp = Callable[[Sum], Derivation | None]
"""The solver for the sums in exponents."""


def product_value(
    op: Product, ctx: Context, add_up: AddUp, *, numbers: bool = True
) -> Derivation | None:
    """``op`` without the product, or ``None``. Without ``numbers``, a value
    such as ``100!`` is not worked out."""
    lower, upper = whole_number(op.lower), whole_number(op.upper)
    chain = Chain(op)
    if (difference(op.upper, op.lower) or 0) < 0:
        chain.go(Int(1), "prod.empty", "prod-empty")
        return chain.derivation()
    if (few := few_indices(op, MAX_WRITTEN)) is not None:
        return _written_out(op, few, ctx)
    if (zero := _zero_factor(op, lower, upper)) is not None:
        needed = at_least(op.upper, zero)
        chain.go(
            Int(0),
            "prod.zero_factor",
            "prod-zero-factor",
            {"index": op.var, "value": zero},
            conditions=() if needed is None else (needed,),
        )
        return chain.derivation()
    if (sines := _sines_around(op)) is not None:
        value, stated = sines
        chain.go(value, "prod.sines", "prod-sines", {"top": op.upper}, conditions=stated)
        _finish(chain, ctx)
        return chain.derivation()
    if _worked_out(chain, op, add_up):
        if numbers or chain.current.free_symbols():
            _finish(chain, ctx)
        return chain.derivation()
    return _multiplied_up(op)


def _sines_around(op: Product) -> tuple[Expr, tuple[Expr, ...]] | None:
    r"""``\prod_{k=1}^{n-1} \sin\frac{k\pi}{n} = \frac{n}{2^{n-1}}``: the
    distances from 1 to the other corners of a regular polygon."""
    t, k, n = op.expr, op.var, shifted(op.upper, 1)
    if not (isinstance(t, Apply) and t.fn == "sin" and op.lower == Int(1)):
        return None
    if tidy(Frac(Mul((t.args[0], n)), Mul((Const(ConstKind.PI), k)))) != Int(1):
        return None
    needed = at_least(op.upper, op.lower)
    return Frac(n, Pow(Int(2), op.upper)), () if needed is None else (needed,)


def _worked_out(chain: Chain, op: Product, add_up: AddUp) -> bool:
    k = op.var
    doubled = _doubling(op)
    if doubled is not None:
        identity, conditions = doubled
        chain.go(
            Product(identity.rhs, k, op.lower, op.upper),
            "prod.doubling",
            _doubling_message(op.expr),
            {"identity": identity},
            conditions=conditions,
        )
    found = _pieces(doubled[0].rhs if doubled else op.expr, k)
    if found is None:
        return False
    factored, parts = found
    written = factored if len(parts) > 1 else parts[0]
    changed = canonical_key(written) != canonical_key(op.expr) or isinstance(written, Mul)
    if doubled is None and changed and written != op.expr:
        chain.go(
            Product(written, k, op.lower, op.upper),
            "prod.factor",
            "prod-factor",
            {"identity": Eq(op.expr, written)},
        )
    if len(parts) > 1:
        split = tuple(Product(p, k, op.lower, op.upper) for p in parts)
        chain.go(Mul(split), "prod.split", "prod-split")
    while (place := _first_product(chain.current)) is not None:
        path, inner = place
        d = _simple(inner, add_up)
        if d is None:
            return False
        chain.inside(path, d)
    return True


def _first_product(e: Expr) -> tuple[tuple[int, ...], Product] | None:
    return next(((p, n) for p, n in e.walk() if isinstance(n, Product)), None)


# -- a few factors ----------------------------------------------------------------------------
def _written_out(op: Product, indices: list[Expr], ctx: Context) -> Derivation:
    """``\\prod_{k=1}^{3} (2k-1) = 1 \\cdot 3 \\cdot 5 = 15``."""
    chain = Chain(op)
    factors = [tidy(normal(term_at(op, i))) for i in indices]
    chain.go(mul(*factors), "prod.write_out", "prod-write-out", {"count": len(factors)})
    _finish(chain, ctx)
    return chain.derivation()


def _multiplied_up(op: Product) -> Derivation | None:
    """A product of numbers without a formula, worked out exactly."""
    v = exact_value(op, {})
    if v is None or max(abs(v.numerator), v.denominator) >= 10**LONG:
        return None
    chain = Chain(op)
    chain.go(num(v), "prod.multiply_up", "prod-multiply-up", {"count": count(op)})
    return chain.derivation()


def _zero_factor(op: Product, lower: int | None, upper: int | None) -> Expr | None:
    """The first index with the factor 0, or a bound with letters."""
    for end in (op.lower, op.upper):
        if end.free_symbols() and _factor_at(op, end) == 0:
            return end
    if lower is None:
        return None
    last = lower + LOOKED_AT - 1 if upper is None else min(upper, lower + LOOKED_AT - 1)
    for i in range(lower, last + 1):
        if _factor_at(op, num(Fraction(i))) == 0:
            return num(Fraction(i))
    return None


def _factor_at(op: Product, i: Expr) -> Fraction | None:
    return rational_value(tidy(normal(term_at(op, i))))


# -- the pieces of a factor -------------------------------------------------------------------
def _pieces(t: Expr, k: Sym) -> tuple[Expr, list[Expr]] | None:
    """``t`` factored, and the simple pieces it is a product of."""
    t = _plain_logarithms(cancel_factorials(t), k)
    factored = closed_form(t) if read_form(t) is not None else _factors_formed(t)
    whole = _one_term(factored)
    constant: list[tuple[Expr, Fraction | Expr]] = []
    powers: list[Expr] = []
    moving: list[tuple[Expr, Fraction]] = []
    towers = False
    for base, exp in _single_bases(whole, k):
        if base.free_of(k) and (isinstance(exp, Fraction) or exp.free_of(k)):
            constant.append((base, exp))
        elif isinstance(exp, Fraction):
            moving.append((base, exp))
        elif base.free_of(k):
            powers.append(Pow(base, exp))
        elif (tower := _tower(base, exp, k)) is not None:
            moving += tower
            towers = True
        else:
            return None
    parts: list[Expr] = []
    c = write_sum([Term(whole.coef, tuple(constant))])
    if c != Int(1):
        parts.append(c)
    parts += powers
    runs, moving = _runs(moving, k)
    parts += runs
    for family in group(moving, k):
        parts += [neat(_positive_first(p)) for p in _of_family(family, k)]
    if towers and len(parts) > 1:
        factored = Mul(tuple(parts))  # it shows where (k+1)^{k+1} comes from
    return factored, parts or [Int(1)]


def _positive_first(e: Expr) -> Expr:
    """``n - k + 1`` for ``-k + n + 1``."""
    if isinstance(e, Frac):
        return Frac(_positive_first(e.num), _positive_first(e.den))
    return add(*positive_first(e.terms)) if isinstance(e, Add) else e


def _single_bases(t: Term, k: Sym) -> list[tuple[Expr, Fraction | Expr]]:
    """The factors of ``t``, with ``(\\frac{k}{k+1})^k`` as ``k^k
    (k+1)^{-k}``."""
    out: list[tuple[Expr, Fraction | Expr]] = []
    for base, exp in t.factors:
        if isinstance(exp, Fraction) or base.free_of(k) or read_form(base) is None:
            out.append((base, exp))
            continue
        inner = _one_term(closed_form(base))
        if inner.coef != 1:
            out.append((num(inner.coef), exp))
        for b, e in inner.factors:
            out.append((b, combined(expand(mul(num(e), exp))) if isinstance(e, Fraction) else exp))
    return out


def _plain_logarithms(e: Expr, k: Sym) -> Expr:
    """``\\log_k(k+1)`` as ``\\frac{\\ln(k+1)}{\\ln k}``."""
    if isinstance(e, Apply):
        if e.fn == "log" and not e.args[0].free_of(k):
            return Frac(Apply("ln", (e.args[1],)), Apply("ln", (e.args[0],)))
        return e
    kids = e.children()
    new = tuple(_plain_logarithms(c, k) for c in kids)
    return e if new == kids else e.rebuild(new)


def _tower(base: Expr, exp: Expr, k: Sym) -> list[tuple[Expr, Fraction]] | None:
    """``(k+1)^k`` as ``(k+1)^{k+1} \\cdot (k+1)^{-1}``: powers of functions
    that telescope with ``k^k``."""
    shift = difference(base, k)
    linear = linear_parts(expand(exp), k)
    slope = None if linear is None else whole_number(linear[0])
    if shift is None or linear is None or not slope:
        return None
    rest = whole_number(add(linear[1], num(Fraction(-slope * shift))))
    if rest is None:
        return None
    own = (Pow(base, base), Fraction(slope))
    return [own, (base, Fraction(rest))] if rest else [own]


def _doubling_message(t: Expr) -> str:
    if isinstance(t, Apply):
        return "prod-doubling-cos"
    return "prod-doubling-cosines" if Neg(Int(1)) in t.children() else "prod-doubling"


def _doubling(op: Product) -> tuple[Eq, tuple[Expr, ...]] | None:
    r"""``1 + x^{2^k} = \frac{1 - x^{2^{k+1}}}{1 - x^{2^k}}`` and ``\cos(2^k
    x) = \frac{\sin(2^{k+1} x)}{2 \sin(2^k x)}``: quotients of neighbours."""
    k, t = op.var, op.expr
    if isinstance(t, Apply) and t.fn == "cos":
        s = _doubles(t.args[0], k)
        if s is None:
            return None
        sine = Apply("sin", t.args)
        after = Apply("sin", (moved(t.args[0], k, s),))
        needed = () if _no_zero(t.args[0], op, s) else (Ne(neat(_sine_at(sine, op, s)), Int(0)),)
        return Eq(t, Frac(neat(after), Mul((Int(2), sine)))), needed
    cosines = _doubled_cosine(op)
    if cosines is not None:
        return cosines
    y = next((u for u in t.terms if u != Int(1)), None) if isinstance(t, Add) else None
    if y is None or not isinstance(t, Add) or len(t.terms) != 2 or Int(1) not in t.terms:
        return None
    terms = read_sum(y, Options())
    if len(terms) != 1 or terms[0].coef != 1:
        return None
    s = None
    for base, exp in terms[0].factors:  # the square of y is y one place on
        s = _doubles(exp, k) if isinstance(exp, Expr) and base.free_of(k) else None
        if s is None:
            return None
    if s is None:
        return None
    first = tidy(normal(substitute(y, {k: op.lower if s == 1 else op.upper})))
    if rational_value(first) == 1:
        return None
    apart: tuple[Expr, ...] = () if rational_value(first) is not None else (not_one(first),)
    return Eq(t, Frac(add(moved(y, k, s), Neg(Int(1))), add(y, Neg(Int(1))))), apart


def _doubled_cosine(op: Product) -> tuple[Eq, tuple[Expr, ...]] | None:
    r"""``2\cos u - 1 = \frac{2\cos 2u + 1}{2\cos u + 1}``."""
    t = op.expr
    if not (isinstance(t, Add) and len(t.terms) == 2 and Neg(Int(1)) in t.terms):
        return None
    twice = next(u for u in t.terms if u != Neg(Int(1)))
    if not (isinstance(twice, Mul) and len(twice.factors) == 2 and twice.factors[0] == Int(2)):
        return None
    cosine = twice.factors[1]
    if not (isinstance(cosine, Apply) and cosine.fn == "cos"):
        return None
    s = _doubles(cosine.args[0], op.var)
    if s is None:
        return None

    def above(angle: Expr) -> Expr:
        return add(Mul((Int(2), Apply("cos", (angle,)))), Int(1))

    first = _sine_at(above(cosine.args[0]), op, s)
    after = moved(cosine.args[0], op.var, s)
    return Eq(t, Frac(above(after), above(cosine.args[0]))), (Ne(neat(first), Int(0)),)


def _sine_at(sine: Expr, op: Product, s: int) -> Expr:
    """The sine that is left in the denominator."""
    return tidy(normal(substitute(sine, {op.var: op.lower if s == 1 else op.upper})))


def _no_zero(u: Expr, op: Product, s: int) -> bool:
    """The sine of ``u`` is not 0 for any index: angles that are halved
    again and again from one between 0 and ``\\pi``, or one fixed angle."""
    v = mp_value(substitute(u, {op.var: op.lower}), {})
    if v is None or mpmath.im(v) != 0:
        return False
    if s == -1:
        return bool(0 < abs(v) < mpmath.pi)
    return bool(abs(mpmath.sin(v)) > SMALL)


SMALL: Final = mpmath.mpf(10) ** -12


def _doubles(u: Expr, k: Sym) -> int | None:
    """The ``s`` = ±1 with ``u(k+s) = 2 u(k)``: 1 for ``2^k x``."""
    q = ratio_of(u, k)
    value = None if q is None else rational_value(q)
    return {Fraction(2): 1, Fraction(1, 2): -1}.get(value) if value is not None else None


def _one_term(t: Expr) -> Term:
    """``t`` as a product; ``k + 2`` is one factor."""
    terms = read_sum(t, Options())
    return terms[0] if len(terms) == 1 else Term(Fraction(1), ((t, Fraction(1)),))


def _factors_formed(t: Expr) -> Expr:
    """``\\frac{(k^2 - 1) \\ln(k+1)}{\\ln k}`` with its polynomials factored."""
    whole = _one_term(t)
    plain = [(b, e) for b, e in whole.factors if _has_form(b, e)]
    others = [(b, e) for b, e in whole.factors if not _has_form(b, e)]
    value = closed_form(write_sum([Term(whole.coef, tuple(plain))]))
    return tidy(mul(value, write_sum([Term(Fraction(1), tuple(others))])))


def _of_family(family: Family, k: Sym) -> list[Expr]:
    """The quotients ``\\frac{g(k+s)}{g(k+r)}`` of a family, and the power of
    ``g(k+s)`` that is left over; roots of these for ``\\sqrt{k}``."""
    root = lcm(*(e.denominator for e in family.shifts.values()))
    if root > 1:
        whole = Family(family.g, {s: e * root for s, e in family.shifts.items()})
        return [Root(p, Int(root)) for p in _of_family(whole, k)]
    above = [s for s, e in sorted(family.shifts.items()) for _ in range(_whole(e))]
    below = [s for s, e in sorted(family.shifts.items()) for _ in range(_whole(-e))]
    pairs = min(len(above), len(below))
    left = above[pairs:] or below[pairs:]
    out: list[Expr] = [
        Frac(moved(family.g, k, s), moved(family.g, k, r))
        for s, r in zip(above[:pairs], below[:pairs], strict=True)
    ]
    for s in dict.fromkeys(left):
        g, times = moved(family.g, k, s), left.count(s)
        power = g if times == 1 else Pow(g, Int(times))
        out.append(power if len(above) > len(below) else Frac(Int(1), power))
    return out


def _whole(e: Fraction) -> int:
    return max(0, int(e))


# -- one piece --------------------------------------------------------------------------------
def _simple(op: Product, add_up: AddUp) -> Derivation | None:
    k, t = op.var, op.expr
    chain = Chain(op)
    if t.free_of(k):
        n = count(op)
        params = {"count": n, "factor": t, "written": written_count(op)}
        chain.go(_nth_power(t, n), "prod.constant", "prod-constant", params)
        return chain.derivation()
    if isinstance(t, Root) and not t.index.free_of(k):  # \\sqrt[2^k]{3}
        if not t.radicand.free_of(k):
            return None
        t = Pow(t.radicand, Frac(Int(1), t.index))
    if isinstance(t, Pow) and not t.exp.free_of(k):
        if not t.base.free_of(k):
            return None
        inner = Sum(t.exp, k, op.lower, op.upper)
        chain.go(Pow(t.base, inner), "prod.power", "prod-power", {"base": t.base})
        d = add_up(inner)
        if d is None:
            return None
        chain.inside((1,), d)
        odd = whole_number(d.result) if t.base == Neg(Int(1)) else None
        if odd is not None:
            sign = Neg(Int(1)) if odd % 2 else Int(1)
            chain.go(sign, "prod.number", "sum-number", level=Level.MINOR)
        return chain.derivation()
    if isinstance(t, Frac) and t.num == Int(1):
        return _through(chain, op, t.den, lambda v: Frac(Int(1), v))
    if isinstance(t, Pow):
        power = t.exp
        return _through(chain, op, t.base, lambda v: Pow(v, power))
    if isinstance(t, Root):
        index = t.index
        return _through(chain, op, t.radicand, lambda v: Root(v, index))
    if isinstance(t, Frac) and (found := _telescoped(op, t)) is not None:
        return found
    return _factorial(op) or _odd(op) or _run(op)


def _nth_power(t: Expr, n: Expr) -> Expr:
    """``t^n``: ``\\frac{1}{3^n}`` for a quotient, ``(-1)^n x^n`` for ``-x``,
    ``e^{nx}`` for ``e^x``."""
    v = rational_value(t)
    if v is not None and v < 0:
        return Pow(t, n)
    if isinstance(t, Pow) and t.exp.free_symbols():
        return Pow(t.base, tidy(mul(t.exp, n)))
    if isinstance(t, Frac):
        return Frac(_nth_power(t.num, n), _nth_power(t.den, n))
    if isinstance(t, Neg) and t.arg != Int(1):
        return Mul((Pow(Neg(Int(1)), n), Pow(t.arg, n)))
    return t if t == Int(1) else Pow(t, n)


def _through(
    chain: Chain, op: Product, inner: Expr, outer: Callable[[Expr], Expr]
) -> Derivation | None:
    """``\\prod g^2 = (\\prod g)^2``, with the value of ``\\prod g`` put in at
    once."""
    k = op.var
    piece = Product(inner, k, op.lower, op.upper)
    d = _simple(piece, lambda _: None)
    if d is None or len(d.steps) != 1:
        return None
    (step,) = d.steps
    assert step.explanation is not None
    chain.go(
        outer(d.result),
        step.rule_id,
        step.explanation.key,
        dict(step.explanation.params),
        conditions=step.conditions_added,
    )
    return chain.derivation()


def _telescoped(op: Product, t: Frac) -> Derivation | None:
    """``\\prod \\frac{k+1}{k} = \\frac{2}{1} \\cdot \\frac{3}{2} \\cdots
    \\frac{n+1}{n} = n + 1``."""
    k = op.var
    (family, *others) = group([(t.num, Fraction(1)), (t.den, Fraction(-1))], k)
    if others or not family.telescopes:
        return None
    (up, down) = (next(s for s, e in family.shifts.items() if e == c) for c in (1, -1))
    distance = abs(up - down)
    start = min(up, down)

    def at(bound: Expr, i: int) -> Expr:
        value = substitute(family.g, {k: combined(add(bound, num(Fraction(i))))})
        return gentle(normal(value))

    high = mul(*(at(op.upper, start + i) for i in range(1, distance + 1)))
    low = mul(*(at(op.lower, start + i) for i in range(distance)))
    chain = Chain(op)
    second = combined(add(op.lower, Int(1)))
    params: dict[str, Param] = {
        "one": _shown(t, k, op.lower),
        "two": _shown(t, k, second),
        "last": _shown(t, k, op.upper),
    }
    after = neat(gentle(Frac(high, low) if up > down else Frac(low, high)))
    chain.go(after, "prod.telescope", "prod-telescope", params, cost=1.5)
    return chain.derivation()


def _shown(t: Frac, k: Sym, at: Expr) -> Expr:
    """One factor, not reduced: ``\\frac{4}{2}`` shows what cancels."""
    top, below = (neat(gentle(normal(substitute(p, {k: at})))) for p in (t.num, t.den))
    return Frac(top, below)


def _factorial(op: Product) -> Derivation | None:
    """``\\prod_{k=a}^{n} (k+c) = \\frac{(n+c)!}{(a+c-1)!}`` and
    ``\\prod_{k=a}^{n} (u-k) = \\frac{(u-a)!}{(u-n-1)!}``."""
    linear = linear_parts(op.expr, op.var)
    if linear is None or rational_value(linear[0]) not in (1, -1) or not _is_whole(linear[1]):
        return None
    up = rational_value(linear[0]) == 1
    first = tidy(normal(term_at(op, op.lower)))
    last = tidy(normal(term_at(op, op.upper)))
    top, least = (last, first) if up else (first, last)
    start = rational_value(least)
    if start is not None and start < 1:
        return None
    missing = combined(add(least, Neg(Int(1))))
    if isinstance(missing, Add):
        missing = add(*positive_first(missing.terms))
    needed = at_least(least, Int(1))
    chain = Chain(op)
    params: dict[str, Param] = {"first": first, "last": last, "top": fact(top)}
    if rational_value(missing) in (0, 1):
        chain.go(fact(top), "prod.factorial", "prod-factorial", params)
        return chain.derivation()
    params["missing"] = fact(missing)
    chain.go(
        Frac(fact(top), fact(missing)),
        "prod.factorial",
        "prod-factorial-part",
        params,
        conditions=() if needed is None else (needed,),
    )
    return chain.derivation()


def _is_whole(e: Expr) -> bool:
    """Whole for whole values of its letters."""
    return all(s.domain is Domain.INTEGER for s in e.free_symbols()) and all(
        t.coef.denominator == 1 and all(isinstance(b, Sym) for b, _ in t.factors)
        for t in read_sum(e, Options(expand=True, combine=True))
    )


def _odd(op: Product) -> Derivation | None:
    """``\\prod_{k=1}^{n} (2k-1) = \\frac{(2n)!}{2^n n!}``: the even numbers
    filled in."""
    linear = linear_parts(op.expr, op.var)
    if linear is None or rational_value(linear[0]) != 2:
        return None
    b = whole_number(linear[1])
    if b is None or b % 2 == 0:
        return None
    before = whole_number(add(op.lower, num(Fraction(b - 1, 2))))
    if before is None or before < 0:  # the odd numbers below the first one
        return None
    n = combined(add(op.upper, num(Fraction(b + 1, 2))))
    last_odd = shifted(n, -1)
    if isinstance(n, Add) and not isinstance(last_odd, Add):
        n, extra = (
            last_odd,
            1,
        )  # \\frac{(2n+1)!}{2^n n!} rather than \\frac{(2n+2)!}{2^{n+1} (n+1)!}
    else:
        extra = 0
    double = combined(expand(add(mul(Int(2), n), num(Fraction(extra)))))
    value: Expr = Frac(fact(double), Mul((Pow(Int(2), n), fact(n))))
    left = Fraction(1)
    for i in range(before):
        left *= 2 * i + 1
    params: dict[str, Param] = {
        "first": tidy(normal(term_at(op, op.lower))),
        "last": gentle(normal(term_at(op, op.upper))),
        "double": fact(double),
        "even": Eq(_even(n), Mul((Pow(Int(2), n), fact(n)))),
    }
    key = "prod-odd"
    if left != 1:
        value = Frac(value.children()[0], Mul((num(left), Pow(Int(2), n), fact(n))))
        params["left"] = num(left)
        key = "prod-odd-part"
    chain = Chain(op)
    chain.go(value, "prod.odd", key, params, cost=1.5)
    return chain.derivation()


# -- (3k-2)(3k-1) -----------------------------------------------------------------------------
RUNS: Final = {3: 3, 4: 2, 5: 5, 7: 7}
"""Factors ``ak + b`` for every ``b`` that has no factor ``d`` in common with ``a``
are all the numbers but the multiples of ``d``: ``a`` and ``d``."""


def _runs(
    moving: list[tuple[Expr, Fraction]], k: Sym
) -> tuple[list[Expr], list[tuple[Expr, Fraction]]]:
    """``(3k-2)(3k-1)`` as one piece, with its power, and the other factors."""
    kept: list[tuple[Expr, Fraction]] = []
    found: dict[tuple[int, Fraction], dict[int, tuple[Expr, Fraction]]] = {}
    for base, e in moving:
        linear = linear_parts(base, k)
        a = None if linear is None else whole_number(linear[0])
        b = None if linear is None else whole_number(linear[1])
        if a not in RUNS or b is None or b in found.get((a, e), {}):
            kept.append((base, e))
        else:
            found.setdefault((a, e), {})[b] = (base, e)
    pieces: list[Expr] = []
    for (a, e), group_ in found.items():
        first = min(group_) // a * a
        run = [first + r for r in range(1, a) if r % RUNS[a]]
        if sorted(group_) != run or e.denominator != 1:
            kept += group_.values()
            continue
        piece = mul(*(group_[b][0] for b in run))
        piece = piece if abs(e) == 1 else Pow(piece, Int(abs(int(e))))
        pieces.append(piece if e > 0 else Frac(Int(1), piece))
    return pieces, kept


def _run(op: Product) -> Derivation | None:
    r"""``\prod_{k=1}^{n} (3k-2)(3k-1) = \frac{(3n)!}{3^n n!}``: the multiples of 3
    filled in."""
    k = op.var
    factors = op.expr.factors if isinstance(op.expr, Mul) else ()
    linear = [linear_parts(f, k) for f in factors]
    if not linear or None in linear:
        return None
    a = whole_number(linear[0][0]) if linear[0] is not None else None
    bs = [whole_number(b[1]) for b in linear if b is not None]
    if a not in RUNS or None in bs:
        return None
    d = RUNS[a]
    start = min(b for b in bs if b is not None) // a
    if sorted(b for b in bs if b is not None) != [start * a + r for r in range(1, a) if r % d]:
        return None
    before = whole_number(add(op.lower, num(Fraction(start))))  # so many runs come first
    if before is None or before < 0:
        return None
    n = combined(add(op.upper, num(Fraction(start + 1))))
    top = combined(expand(mul(Int(a), n)))
    many = combined(expand(mul(num(Fraction(a, d)), n)))
    left = 1
    for i in range(1, before * a + 1):
        left *= i if i % d else 1
    params: dict[str, Param] = {
        "last": gentle(normal(substitute(factors[-1], {k: op.upper}))),
        "all": fact(top),
        "step": Int(d),
        "multiples": Mul((Pow(Int(d), many), fact(many))),
    }
    below: list[Expr] = [Pow(Int(d), many), fact(many)]
    key = "prod-run"
    if left != 1:
        below.insert(0, Int(left))
        params["left"] = Int(left)
        key = "prod-run-part"
    chain = Chain(op)
    chain.go(Frac(fact(top), Mul(tuple(below))), "prod.run", key, params, cost=1.5)
    return chain.derivation()


def _even(n: Expr) -> Expr:
    k = Sym("j", Domain.INTEGER)
    return Product(Mul((Int(2), k)), k, Int(1), n)


# -- the value --------------------------------------------------------------------------------
def _finish(chain: Chain, ctx: Context) -> None:
    """A number, or the factorials and powers put together."""
    e = chain.current
    only = isinstance(e, Pow) and isinstance(chain.start, Product) and chain.start.expr == e.base
    if only and e.free_symbols():
        return  # (-\\frac{1}{2})^n
    if not e.free_symbols():
        v = exact_value(e, {})
        if v is not None and max(abs(v.numerator), v.denominator) >= 10**MAX_DIGITS:
            chain.go(unworked(e), "prod.collect", "sum-collect", level=Level.MINOR)
            return  # 2^{500} \\cdot 500!
        for way in (work_out_factorials, exact_values):
            for d in islice(way.run(chain.current, ctx), 1):
                if not is_long(d.result) or v is not None:
                    chain.follow(d)
        value = tidy(chain.current)
        if v is None and is_long(value):
            value = unworked(chain.current)
        chain.go(value, "prod.number", "sum-number", level=Level.MINOR)
        return
    for d in islice(exact_values.run(chain.current, ctx), 1):  # \\sin\\frac{\\pi}{2}
        chain.follow(d)
    e = chain.current
    value = _sign_inside(collected(e))
    if isinstance(e, Pow) and isinstance(e.exp, Add) and size(value) >= size(e):
        return  # 2^{1 - \\frac{1}{2^n}}
    if is_long(value):  # \\frac{300!}{(m-1)!}
        value = min(e, unworked(e), key=size)
    if canonical_key(value) != canonical_key(e) or not is_tidy(e):
        chain.go(value, "prod.collect", "sum-collect", level=Level.MINOR)


def _sign_inside(e: Expr) -> Expr:
    """``-\\frac{n - x}{x}`` as ``\\frac{x - n}{x}``."""
    if not isinstance(e, Neg):
        return e
    top = e.arg.num if isinstance(e.arg, Frac) else e.arg
    if not isinstance(top, Add) or not any(isinstance(t, Neg) for t in top.terms):
        return e
    flipped = add(*positive_first([t.arg if isinstance(t, Neg) else Neg(t) for t in top.terms]))
    return Frac(flipped, e.arg.den) if isinstance(e.arg, Frac) else flipped


def is_tidy(e: Expr) -> bool:
    return tidy(e) == e


def collected(e: Expr) -> Expr:
    """``\\frac{n(n+1) \\cdot n!}{2 \\cdot n!}``: factorials cancelled, the
    rational part factored, and ``(n+1) \\cdot n!`` written ``(n+1)!``."""
    terms = read_sum(cancel_factorials(e), Options())
    if len(terms) != 1:
        return closed_form(e)
    t = terms[0]
    plain = tuple((b, x) for b, x in t.factors if _has_form(b, x))
    others = tuple((b, x) for b, x in t.factors if not _has_form(b, x))
    value = closed_form(write_sum([Term(t.coef, plain)]))
    if not others:
        return value
    out = tidy(mul(value, write_sum([Term(Fraction(1), others)])))
    return neat(powers_below(_as_binomial(_one_less(absorb_factors(out)))))


def _one_less(e: Expr) -> Expr:
    """``\\frac{(n+1)!}{(n+1)^{n+1}}`` as ``\\frac{n!}{(n+1)^n}``."""
    terms = read_sum(e, Options())
    if len(terms) != 1:
        return e
    factors = list(terms[0].factors)
    for i, (f, x) in enumerate(factors):
        if not is_factorial(f) or x not in (1, -1):
            continue
        u = f.children()[0]
        for j, (b, y) in enumerate(factors):
            if isinstance(y, Expr) and difference(b, u) == 0 and is_negative(y) == (x == 1):
                factors[i] = (fact(shifted(u, -1)), x)
                factors[j] = (b, combined(expand(add(y, num(Fraction(x))))))
                return write_sum([Term(terms[0].coef, tuple(factors))])
    return e


def _as_binomial(e: Expr) -> Expr:
    """``\\frac{n!}{m!(n-m)!}`` as ``\\binom{n}{m}``, when nothing else is
    there."""
    terms = read_sum(e, Options())
    if len(terms) != 1 or terms[0].coef != 1 or len(terms[0].factors) != 3:
        return e
    if not all(is_factorial(b) for b, _ in terms[0].factors):
        return e
    top = [b.children()[0] for b, x in terms[0].factors if x == 1]
    low = [b.children()[0] for b, x in terms[0].factors if x == -1]
    if len(top) != 1 or len(low) != 2 or difference(top[0], combined(add(*low))) != 0:
        return e
    shorter = next((u for u in low if isinstance(u, Sym)), low[0])
    return Apply("binomial", (top[0], shorter))


def _has_form(base: Expr, exp: Fraction | Expr) -> bool:
    power = Pow(base, num(exp) if isinstance(exp, Fraction) else exp)
    return read_form(power) is not None


__all__ = ["collected", "product_value"]
