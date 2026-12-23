r"""The solver of finite sums and products (P5.1): an expression with sums
and products to an equal one without them.

The operators are worked out one at a time, from the inside out. Each
method is one or more rewrite steps of the operator, checked by the
verifier's induction (:mod:`incal.verify.sums`); when no method applies to
some operator, the whole problem has no steps here.

The order for a sum: an empty sum; a few terms with numbers as bounds,
written out; a term without the index; a geometric sum; a polynomial times
a geometric term; a row of Pascal's triangle (:mod:`.binomials`); a
polynomial (split, then the formulas for ``\sum k^p``); a sum of such terms;
a telescoping sum (:mod:`.telescope`), after its other terms are split off;
logarithms, as the logarithm of a product (:mod:`.products`); each term
apart; a long sum of numbers, added up.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace
from itertools import chain as chain_of
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import (
    CANCEL_FACTORIALS,
    has_combinatorial,
    polynomial_binomial,
    work_out_factorials,
)
from incal.algebra.simplify import tidy
from incal.algebra.terms import expand, normalize, read_sum, write_sum
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level
from incal.core.strategy import attempt, rule
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    BigOperator,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Path,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import constant_coefficients, split_constant
from incal.solvers.sums.binomials import binomial_sum, from_factorials, with_reciprocal
from incal.solvers.sums.common import (
    Chain,
    conditions,
    count,
    finish,
    has_operator,
    term_at,
    with_conditions,
    written_count,
)
from incal.solvers.sums.differences import mixed, shift_and_subtract
from incal.solvers.sums.forms import COMBINED, gathered, whole_number
from incal.solvers.sums.geometric import geometric_sum, ratio_of
from incal.solvers.sums.powers import MAX_POWER, power_sum
from incal.solvers.sums.products import product_value
from incal.solvers.sums.telescope import Rewriting, collapse, normal, rewritings, telescopes
from incal.verify.evaluate import exact_value

MAX_OPERATORS: Final = 12
"""Sums and products worked out in one problem."""
MAX_DEPTH: Final = 6
MAX_WRITTEN: Final = 6
"""A sum of at most this many terms is written out."""
MAX_BEFORE: Final = 6
"""A sum from ``-5`` has its terms up to ``k = 0`` written out first."""


def solve_sums(goal: Expr, ctx: Context) -> Derivation | None:
    """``goal`` without its sums and products, or ``None``. A goal with
    factorials or binomials only is worked out or simplified."""
    chain = Chain(goal)
    if not has_operator(goal):
        return _without_operators(chain, ctx)
    for _ in range(MAX_OPERATORS):
        place = _innermost(chain.current)
        if place is None:
            break
        path, op = place
        d = _operator(op, ctx, MAX_DEPTH)
        if d is None:
            return None
        chain.inside(path, _without_bound(d, chain.current, path))
    if has_operator(chain.current):
        return None
    if not isinstance(goal, BigOperator):
        finish(chain)  # the value of the operator is in its final form already
    return chain.derivation()


def _without_operators(chain: Chain, ctx: Context) -> Derivation | None:
    """``\\frac{(n+1)!}{n!} = n + 1``, ``\\binom{n}{2} = \\frac{n(n-1)}{2}``."""
    for way in (work_out_factorials, attempt(rule(CANCEL_FACTORIALS))):
        for d in islice(way.run(chain.current, ctx), 1):
            chain.follow(d)
    products = {n: polynomial_binomial(n) for _, n in chain.current.walk()}
    known = {n: value for n, value in products.items() if value is not None}
    if known:
        after = substitute(chain.current, known)
        chain.go(after, "alg.binomial_product", "alg-binomial-product")
    finish(chain)
    return chain.derivation() if chain.steps else None


def _innermost(e: Expr) -> tuple[Path, BigOperator] | None:
    """The first sum or product with none inside it."""
    return next(
        (
            (path, n)
            for path, n in e.walk()
            if isinstance(n, BigOperator) and not any(has_operator(c) for c in n.children())
        ),
        None,
    )


def _without_bound(d: Derivation, root: Expr, path: Path) -> Derivation:
    """``d`` without the conditions on an index of a sum around it: there
    ``i \\ge 1`` holds by itself."""
    bound = set()
    at = root
    for i in path:
        if isinstance(at, BigOperator):
            bound.add(at.var)
        at = at.children()[i]
    if not bound:
        return d
    steps = tuple(
        replace(
            s,
            conditions_added=tuple(
                c for c in s.conditions_added if not bound & set(c.free_symbols())
            ),
        )
        for s in d.steps
    )
    return replace(d, steps=steps)


def _operator(op: BigOperator, ctx: Context, depth: int) -> Derivation | None:
    if op.is_infinite or depth <= 0:
        return None
    if isinstance(op, Product):
        d = product_value(op, ctx, lambda s: _sum(s, ctx, depth - 1))
    else:
        assert isinstance(op, Sum)
        d = _sum(op, ctx, depth)
    return None if d is None else with_conditions(d, conditions(op))


def _sum(op: Sum, ctx: Context, depth: int, *, last: bool = True) -> Derivation | None:
    """The value of a sum. ``last`` is false for a part of a larger sum,
    whose value is only simplified together with the others."""
    lower, upper = whole_number(op.lower), whole_number(op.upper)
    if lower is not None and upper is not None:
        if upper < lower:
            chain = Chain(op)
            chain.go(Int(0), "sum.empty", "sum-empty")
            return chain.derivation()
        if upper - lower < MAX_WRITTEN:
            return _written_out(op, lower, upper, ctx)
    signs = _with_signs(op)
    if signs is not None:
        return _continued(signs, ctx, depth, last=last)
    if op.expr.free_of(op.var):
        chain = _constant(op)
    else:
        found = geometric_sum(op)
        if found is None:
            return _harder(op, ctx, depth, last=last)
        chain = found
    _close(chain, last=last)
    return chain.derivation()


def _continued(chain: Chain, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """``chain``, which reached another sum, to the end."""
    if not isinstance(chain.current, Sum):
        _close(chain, last=last)
        return chain.derivation()
    d = _sum(chain.current, ctx, depth - 1, last=last)
    if d is None:
        return None
    chain.follow(d)
    return chain.derivation()


def _with_signs(op: Sum) -> Chain | None:
    r"""``\cos(k\pi) = (-1)^k`` and ``\sin(k\pi) = 0`` for whole ``k``."""
    found: dict[Expr, Expr] = {}
    for _, n in op.expr.walk():
        if isinstance(n, Apply) and n.fn in ("sin", "cos") and not n.free_of(op.var):
            value = _at_whole_turns(n)
            if value is not None:
                found.setdefault(n, value)
    if not found:
        return None
    first = next(iter(found))
    term = tidy(substitute(op.expr, found))
    chain = Chain(op)
    chain.go(
        Int(0) if rational_value(term) == 0 else Sum(term, op.var, op.lower, op.upper),
        "sum.whole_turns",
        "sum-whole-turns",
        {"identity": Eq(first, found[first]), "index": op.var},
    )
    return chain


def _at_whole_turns(e: Apply) -> Expr | None:
    """The value of ``\\cos(m\\pi)`` or ``\\sin(m\\pi)``, ``m`` whole for every
    whole value of its letters."""
    m = tidy(Frac(e.args[0], Const(ConstKind.PI)))
    slopes: list[tuple[Expr, int]] = []
    for t in read_sum(m, COMBINED):
        if t.coef.denominator != 1 or len(t.factors) > 1:
            return None
        if t.factors:
            s, power = t.factors[0]
            if not (isinstance(s, Sym) and s.domain is Domain.INTEGER and power == 1):
                return None
            slopes.append((s, int(t.coef)))
        else:
            slopes.append((Int(1), int(t.coef)))
    if e.fn == "sin":
        return Int(0)
    odd = add(*(s for s, c in slopes if c % 2))
    if rational_value(odd) is not None:
        return Neg(Int(1)) if whole_number(odd) else Int(1)
    return Pow(Neg(Int(1)), odd)


def _harder(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A sum that takes several methods; the first that reaches a value."""
    if depth <= 0:
        return None
    methods = (
        _products,
        _binomials,
        _by_terms,
        _known_apart,
        _telescoping,
        _logarithms,
        _each_apart,
    )
    for method in methods:
        d = method(op, ctx, depth, last=last)
        if d is not None:
            return d
    return _added_up(op)


def _products(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A polynomial times a geometric term."""
    chain = shift_and_subtract(op)
    if chain is None or not _rest(chain, ctx, depth):
        return None
    if last and (value := gathered(chain.current)) is not None:
        chain.go(value, "sum.one_fraction", "sum-one-fraction", level=Level.MINOR)
        return chain.derivation()
    _close(chain, last=last)
    return chain.derivation()


def _binomials(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A sum over a row of Pascal's triangle."""
    if not has_combinatorial(op.expr):
        return None
    rewritten = (
        (from_factorials(op), "sum.as_binomial", "sum-as-binomial"),
        (with_reciprocal(op), "sum.binomial_reciprocal", "sum-binomial-reciprocal"),
    )
    for found, rule_id, message in rewritten:
        if found is not None:
            chain = Chain(op)
            chain.go(found[0], rule_id, message, found[1])
            if not _rest(chain, ctx, depth):
                return None
            _close(chain, last=last)
            return chain.derivation()
    known = binomial_sum(op)
    if known is None:
        return None
    _close(known, last=last)
    return known.derivation()


def _logarithms(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum \ln k = \ln \prod k = \ln(n!)``."""
    c, log = split_constant(op.expr, op.var) or (Int(1), op.expr)
    if not (isinstance(log, Apply) and log.fn in ("ln", "log")):
        return None
    if any(not base.free_of(op.var) for base in log.args[:-1]):
        return None
    product = Product(log.args[-1], op.var, op.lower, op.upper)
    joined = Apply(log.fn, (*log.args[:-1], product))
    chain = Chain(op)
    chain.go(joined if c == Int(1) else mul(c, joined), "sum.log_of_product", "sum-log-of-product")
    d = product_value(product, ctx, lambda s: _sum(s, ctx, depth - 1), numbers=False)
    if d is None:
        return None
    path = next(p for p, n in chain.current.walk() if n == product)
    chain.inside(path, d)
    return chain.derivation()


def _each_apart(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """One sum for each term, when each of them has a value."""
    terms = _terms(op.expr)
    if len(terms) == 1:
        terms = _terms(tidy(expand(op.expr)))
    if len(terms) == 1:
        return None
    chain = Chain(op)
    chain.go(
        Sum(add(*terms), op.var, op.lower, op.upper),
        "sum.expand_term",
        "sum-expand-term",
        {"term": op.expr, "expanded": add(*terms)},
    )
    parts = [_with_sign(t, lambda u: Sum(u, op.var, op.lower, op.upper)) for t in terms]
    chain.go(add(*parts), "sum.split", "sum-split")
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _with_sign(t: Expr, wrap: Callable[[Expr], Expr]) -> Expr:
    return Neg(wrap(t.arg)) if isinstance(t, Neg) else wrap(t)


def _telescoping(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A term that is a difference of neighbours, or can be written as one;
    terms of a known kind next to it are split off."""
    k = op.var
    own = Rewriting(op.expr, "", "")
    for way in chain_of((own,), rewritings(op)):
        chain = Chain(op)
        if way.rule:
            inner = Sum(way.after, k, op.lower, op.upper)
            chain.go(
                inner if way.factor is None else Mul((way.factor, inner)),
                way.rule,
                way.message,
                way.params,
                conditions=way.conditions,
            )
        if _collapsed(chain, ctx, depth):
            _close(chain, last=last)
            return chain.derivation()
    return None


def _known_apart(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """The terms of a known kind split off, and both sums worked out."""
    split = _split_known(op)
    if split is None:
        return None
    chain = Chain(op)
    chain.go(split, "sum.split", "sum-split")
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _split_known(op: Sum) -> Expr | None:
    """``\\sum (k + t) = \\sum t + \\sum k`` for a ``t`` of no known kind."""
    known: list[Expr] = []
    rest: list[Expr] = []
    for t in _terms(op.expr):
        parts = _parts(t, op.var)
        easy = parts is not None and all(_known(g, op.var) for _, g in parts)
        (known if easy else rest).append(t)
    if not known or not rest:
        return None
    return add(
        Sum(add(*rest), op.var, op.lower, op.upper), Sum(add(*known), op.var, op.lower, op.upper)
    )


def _collapsed(chain: Chain, ctx: Context, depth: int) -> bool:
    """The sum in ``chain`` split into known terms and a telescoping rest."""
    place = _innermost(chain.current)
    assert place is not None
    path, op = place
    assert isinstance(op, Sum)
    found = collapse(op)
    if found is not None:
        chain.inside(path, found.derivation())
        return True
    split = _split_known(op)
    if split is None:
        return False
    unknown = split.children()[0]
    assert isinstance(unknown, Sum)
    if not telescopes(unknown.expr, op.var):
        return False
    inner = Chain(op)
    inner.go(split, "sum.split", "sum-split")
    first = collapse(unknown)
    assert first is not None
    inner.inside((0,), first.derivation())
    if not _rest(inner, ctx, depth):
        return False
    chain.inside(path, inner.derivation())
    return True


MAX_DIGITS: Final = 100
MAX_FRACTION_DIGITS: Final = 40
"""A whole number or a fraction with more digits is not written out: the
answer is then its decimal value."""


def _added_up(op: Sum) -> Derivation | None:
    """A long sum of numbers without a formula, added up exactly."""
    v = exact_value(op, {})
    if v is None:
        return None
    digits = MAX_DIGITS if v.denominator == 1 else MAX_FRACTION_DIGITS
    if max(abs(v.numerator), v.denominator) >= 10**digits:
        return None
    chain = Chain(op)
    chain.go(num(v), "sum.add_up", "sum-add-up", {"count": count(op)})
    return chain.derivation()


def _close(chain: Chain, *, last: bool) -> None:
    """The final form of the value; a number is always worked out."""
    if last or not chain.current.free_symbols():
        finish(chain)


def _rest(chain: Chain, ctx: Context, depth: int) -> bool:
    """Works out the sums that are left, one at a time."""
    while (place := _innermost(chain.current)) is not None:
        path, inner = place
        assert isinstance(inner, Sum)
        d = _sum(inner, ctx, depth - 1, last=False)
        if d is None:
            return False
        chain.inside(path, d)
    return True


# -- a few terms --------------------------------------------------------------------------------
def _written_out(op: Sum, lower: int, upper: int, ctx: Context) -> Derivation:
    """``\\sum_{k=1}^{4} k^2 = 1^2 + 2^2 + 3^2 + 4^2 = 30``."""
    chain = Chain(op)
    terms = [term_at(op, _int(i)) for i in range(lower, upper + 1)]
    chain.go(add(*terms), "sum.write_out", "sum-write-out", {"count": len(terms)})
    if not chain.current.free_symbols():
        for d in islice(work_out_factorials.run(chain.current, ctx), 1):
            chain.follow(d)
        for d in islice(exact_values.run(chain.current, ctx), 1):
            chain.follow(d)
        chain.go(tidy(chain.current), "sum.terms", "sum-terms", level=Level.MINOR)
        finish(chain)
        return chain.derivation()
    value = tidy(add(*(normal(t) for t in terms)))
    together = normalize(value, COMBINED)
    chain.go(value, "sum.terms", "sum-terms", level=Level.MINOR)
    if len(_terms(together)) < len(_terms(value)):
        chain.go(closed_form(value), "sum.collect", "sum-collect", level=Level.MINOR)
    return chain.derivation()


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


def _int(i: int) -> Expr:
    return Int(i) if i >= 0 else Neg(Int(-i))


# -- a term without the index ---------------------------------------------------------------------
def _constant(op: Sum) -> Chain:
    chain = Chain(op)
    n = count(op)
    params = {"count": n, "term": op.expr, "written": written_count(op)}
    numbers_first = (n, op.expr) if rational_value(op.expr) is None else (op.expr, n)
    after = n if op.expr == Int(1) else Mul(numbers_first if rational_value(n) else (op.expr, n))
    chain.go(after, "sum.constant", "sum-constant", params)
    return chain


# -- polynomials and sums of known terms ----------------------------------------------------------
def _by_terms(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """The sum split into sums of single terms, each of a known kind."""
    parts = _parts(op.expr, op.var)
    if parts == []:  # the terms cancel each other: 0
        chain = Chain(op)
        chain.go(Int(0), "sum.zero_terms", "sum-zero-terms", {"term": op.expr})
        return chain.derivation()
    if parts is None or not all(_known(g, op.var) for _, g in parts):
        return None
    powers = [p for _, g in parts if (p := _power_of(g, op.var))]
    if powers:
        moved = _from_one(op, ctx, depth, last=last)
        if moved is not None:
            return moved
    if len(parts) == 1 and parts[0][0] == Int(1):
        return _single(op, parts[0][1], last=last)
    chain = Chain(op)
    written = _joined(parts, lambda g: g)
    factored = split_constant(op.expr, op.var) == parts[0]
    if not factored and not _is_split(op.expr, len(parts)):
        chain.go(
            Sum(written, op.var, op.lower, op.upper),
            "sum.expand_term",
            "sum-expand-term",
            {"term": op.expr, "expanded": written},
        )
    split = _joined(parts, lambda g: Sum(g, op.var, op.lower, op.upper))
    key = "sum-constant-factor" if len(parts) == 1 else "sum-split"
    chain.go(split, f"sum.{key[4:].replace('-', '_')}", key)
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


Part = tuple[Expr, Expr]
"""A constant factor and the rest, which contains the index (or is 1)."""


def _parts(t: Expr, k: Sym) -> list[Part] | None:
    """``t`` as a sum of constants times powers of ``k`` or other terms."""
    split = split_constant(t, k)
    if split is not None and (_power_of(split[1], k) or ratio_of(split[1], k)):
        return [split]
    coefficients = constant_coefficients(t, k)
    if coefficients is not None:
        return [
            (closed_form(c), _k_power(k, i))
            for i, c in reversed(list(enumerate(coefficients)))
            if rational_value(c) != 0
        ]
    out: list[Part] = []
    for term in read_sum(expand(t), COMBINED):
        fixed = [f for f in term.factors if f[0].free_of(k) and _free(f[1], k)]
        moving = [f for f in term.factors if f not in fixed]
        c = write_sum([type(term)(term.coef, tuple(fixed))])
        g = write_sum([type(term)(type(term.coef)(1), tuple(moving))]) if moving else Int(1)
        out.append((c, g))
    return _collected(out)


def _collected(parts: list[Part]) -> list[Part]:
    """Parts with the same rest put together."""
    out: dict[Expr, list[Expr]] = {}
    for c, g in parts:
        out.setdefault(g, []).append(c)
    return [(tidy(add(*cs)), g) for g, cs in out.items()]


def _free(e: object, k: Sym) -> bool:
    return not isinstance(e, Expr) or e.free_of(k)


def _k_power(k: Sym, i: int) -> Expr:
    if i == 0:
        return Int(1)
    return k if i == 1 else Pow(k, Int(i))


def _power_of(g: Expr, k: Sym) -> int | None:
    """``p`` for ``g = k^p`` with ``p \\ge 1``."""
    if g == k:
        return 1
    if isinstance(g, Pow) and g.base == k:
        return whole_number(g.exp)
    return None


def _known(g: Expr, k: Sym) -> bool:
    if g == Int(1):
        return True
    p = _power_of(g, k)
    if p is not None:
        return 1 <= p <= MAX_POWER
    return ratio_of(g, k) is not None or mixed(g, k) is not None


def _is_split(t: Expr, parts: int) -> bool:
    """``t`` is written as that many terms already."""
    return len(_terms(t)) == parts and not any(
        isinstance(n, Add) and not isinstance(t, Add) for _, n in t.walk()
    )


def _joined(parts: list[Part], wrap: Callable[[Expr], Expr]) -> Expr:
    """``\\sum c_i g_i`` with each ``g_i`` wrapped."""
    out: list[Expr] = []
    for c, g in parts:
        negative = isinstance(c, Neg)
        size = c.arg if isinstance(c, Neg) else c
        inner = wrap(g)
        if size == Int(1):
            body = inner
        elif inner == Int(1):
            body = size
        else:
            body = mul(size, inner)
        out.append(Neg(body) if negative else body)
    return add(*out)


def _single(op: Sum, g: Expr, *, last: bool) -> Derivation | None:
    p = _power_of(g, op.var)
    chain = Chain(op)
    if op.expr != g:
        chain.go(
            Sum(g, op.var, op.lower, op.upper),
            "sum.expand_term",
            "sum-expand-term",
            {"term": op.expr, "expanded": g},
        )
        op = Sum(g, op.var, op.lower, op.upper)
    if p is None and geometric_sum(op) is None:
        return None
    solved = power_sum(op, p) if p is not None else geometric_sum(op)
    if solved is None:
        return None
    chain.follow(solved.derivation())
    _close(chain, last=last)
    return chain.derivation()


# -- another first index --------------------------------------------------------------------------
def _from_one(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A sum of powers that starts elsewhere than at 0 or 1: the terms before
    it taken away from the sum that starts at 1, or its first terms written
    out; ``None`` when it starts at 0 or 1."""
    lower = whole_number(op.lower)
    if lower in (0, 1):
        return None
    chain = Chain(op)
    k = op.var
    if lower is None or lower > 1:
        before = _minus_one(op.lower)
        whole = Sum(op.expr, k, Int(1), op.upper)
        rest = Sum(op.expr, k, Int(1), before)
        extra = conditions(Sum(op.expr, k, Int(0), before))  # it may be empty
        chain.go(
            add(whole, Neg(rest)),
            "sum.start_at_one",
            "sum-start-at-one",
            {"index": k, "before": before},
            conditions=extra,
        )
    elif (top := whole_number(op.upper)) is not None and top < 0:
        chain.go(
            Sum(_mirrored(op), k, Int(-top), Int(-lower)),
            "sum.mirror",
            "sum-mirror",
            {"index": k, "minus": Neg(k)},
        )
    elif lower > -MAX_BEFORE:
        firsts = [term_at(op, _int(i)) for i in range(lower, 1)]
        chain.go(
            add(*firsts, Sum(op.expr, k, Int(1), op.upper)),
            "sum.first_terms",
            "sum-first-terms",
            {"first": op.lower},
        )
    else:
        zero = tidy(term_at(op, Int(0)))
        middle = () if rational_value(zero) == 0 else (zero,)
        chain.go(
            add(
                Sum(_mirrored(op), k, Int(1), Int(-lower)),
                *middle,
                Sum(op.expr, k, Int(1), op.upper),
            ),
            "sum.negative_terms",
            "sum-negative-terms",
            {"index": k, "minus": Neg(k), "first": op.lower, "zero": zero},
        )
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _mirrored(op: Sum) -> Expr:
    """The term at ``-k``."""
    return tidy(term_at(op, Neg(op.var)))


def _minus_one(e: Expr) -> Expr:
    return normalize(add(e, Neg(Int(1))), COMBINED)


__all__ = ["solve_sums"]
