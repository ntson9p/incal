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

from collections.abc import Callable, Collection
from dataclasses import replace
from itertools import chain as chain_of
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import (
    CANCEL_FACTORIALS,
    difference,
    has_combinatorial,
    polynomial_binomial,
    work_out_factorials,
)
from incal.algebra.simplify import tidy
from incal.algebra.terms import expand, normalize, read_sum, write_sum
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.core.strategy import attempt, rule
from incal.ir.build import add, mul, num, sub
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
    Ge,
    Int,
    Le,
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
from incal.solvers.sums.binomials import (
    binomial_sum,
    from_factorials,
    simple_term,
    with_reciprocal,
)
from incal.solvers.sums.common import (
    Chain,
    Failures,
    at_least,
    below_zero,
    conditions,
    count,
    few_indices,
    finish,
    has_operator,
    term_at,
    with_conditions,
    written_count,
)
from incal.solvers.sums.differences import mixed, shift_and_subtract
from incal.solvers.sums.forms import COMBINED, combined, gathered, whole_number
from incal.solvers.sums.geometric import geometric_sum, ratio_of
from incal.solvers.sums.gosper import has_no_formula
from incal.solvers.sums.pascal import parts_of_rows
from incal.solvers.sums.powers import MAX_POWER, power_sum
from incal.solvers.sums.products import product_value
from incal.solvers.sums.ranges import cut_at_a_zero, exchanged, written_out
from incal.solvers.sums.readable import with_binomials
from incal.solvers.sums.row_powers import difference_of_powers
from incal.solvers.sums.telescope import (
    Rewriting,
    collapse,
    is_difference,
    normal,
    rewritings,
    telescopes,
)
from incal.solvers.sums.terms_apart import fractions_apart, last_change, simpler_terms
from incal.solvers.sums.waves import as_waves, trigonometric
from incal.verify.evaluate import exact_value
from incal.verify.sum_ranges import not_negative
from incal.verify.sum_terms import undefined_term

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
    kept: set[Expr] = set()
    """``x(x+1)\\cdots(x+n)`` and ``\\sum_{k=1}^{n} \\frac{1}{k}`` in the value of a sum
    have no shorter form."""
    turned: set[Expr] = set()
    parts = False
    for _ in range(MAX_OPERATORS):
        place = _innermost(chain.current, kept)
        if place is None:
            break
        path, op = place
        d = _operator(op, ctx, MAX_DEPTH)
        if d is None or not _for_every_index(d, chain.current, path, op):
            if not _around(chain, path, turned):
                return None
            parts = True
            continue
        if op == goal and d.steps[-1].rule_id == "sum.recurrence":
            kept = {n for _, n in d.result.walk() if isinstance(n, BigOperator)}
        chain.inside(path, _without_bound(d, chain.current, path))
    if _innermost(chain.current, kept) is not None:
        return None
    if not isinstance(goal, BigOperator) or parts:
        finish(chain)  # otherwise the value of the operator is in its final form already
    return chain.derivation()


def _around(chain: Chain, path: Path, turned: set[Expr]) -> bool:
    r"""The sum around one without a formula, written out or with both sums
    exchanged: ``\sum_{i=1}^{4} \sum_{j=1}^{i} \frac{i}{j}``."""
    around = [
        p for p in (path[:i] for i in range(len(path))) if isinstance(chain.current.at(p), Sum)
    ]
    if not around:
        return False
    outer = chain.current.at(around[-1])
    assert isinstance(outer, Sum)
    found = written_out(outer)
    if found is None and outer not in turned:
        found = exchanged(outer)
        if found is not None:
            turned.add(found.current)
    d = _added_up(outer) if found is None else found.derivation()
    if d is None:
        return False
    chain.inside(around[-1], d)
    return True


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


def _innermost(e: Expr, kept: Collection[Expr] = ()) -> tuple[Path, BigOperator] | None:
    """The first sum or product with none inside it that is not ``kept``."""
    return next(
        (
            (path, n)
            for path, n in e.walk()
            if isinstance(n, BigOperator)
            and n not in kept
            and not any(has_operator(c) for c in n.children())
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


def _for_every_index(d: Derivation, root: Expr, path: Path, op: BigOperator) -> bool:
    r"""The conditions of ``d`` on an index of a sum around it hold for all its
    values: ``n \ge i`` in ``\sum_{i=1}^{n}``, not in ``\sum_{i=1}^{2n}``."""
    around = [e for i in range(len(path)) if isinstance(e := root.at(path[:i]), BigOperator)]
    bound = {e.var for e in around}
    known = [c for e in around for c in (*conditions(e), Ge(e.var, e.lower), Le(e.var, e.upper))]
    stated = {c for s in d.steps for c in s.conditions_added} - set(conditions(op))
    return all(
        not_negative(sub(*((c.lhs, c.rhs) if isinstance(c, Ge) else (c.rhs, c.lhs))), tuple(known))
        for c in stated
        if isinstance(c, (Ge, Le)) and bound & set(c.free_symbols())
    )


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
    if (difference(op.upper, op.lower) or 0) < 0:
        chain = Chain(op)
        chain.go(Int(0), "sum.empty", "sum-empty")
        return chain.derivation()
    if (few := few_indices(op, MAX_WRITTEN)) is not None and _is_short(op, few):
        return _written_out(op, few, ctx)
    signs = _with_signs(op)
    if signs is not None:
        return _continued(signs, ctx, depth, last=last)
    if op.expr.free_of(op.var):
        chain = _constant(op)
    elif is_difference(op.expr, op.var) and (ends := collapse(op)) is not None:
        chain = ends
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


_WITHOUT_VALUE: Final = Failures()


def _harder(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A sum that takes several methods; the first that reaches a value."""
    key = (op, ctx, depth, last)
    if depth <= 0 or key in _WITHOUT_VALUE:
        return None
    methods = (
        _by_signs,
        _cancelling,
        _products,
        _binomials,
        _simpler,
        _by_terms,
        _known_apart,
        _telescoping,
        _counted_from_zero,
        _symmetric,
        _sign_change,
        _constant_factor,
        _logarithms,
        _each_apart,
        _from_zero,
        _by_recurrence,
    )
    for method in () if has_no_formula(op) else methods:
        d = method(op, ctx, depth, last=last)
        if d is not None:
            return d
    few = few_indices(op, MAX_WRITTEN)
    d = _added_up(op) if few is None else _written_out(op, few, ctx)
    if d is None:
        _WITHOUT_VALUE.add(key)
    return d


def _by_signs(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """Absolute values whose signs the bounds tell, cut where they change."""
    chain = cut_at_a_zero(op)
    if chain is None or not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _from_zero(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\\sum_{k=1}^{n} \\binom{n}{k}^2``: the sum from 0 on is simpler."""
    first = whole_number(op.lower)
    letters = [s for s in op.upper.free_symbols() if not op.expr.free_of(s)]
    if first is None or not 0 < first <= MAX_ADDED or not letters or not has_combinatorial(op.expr):
        return None
    whole = Sum(op.expr, op.var, Int(0), op.upper)
    if undefined_term(whole) is not None:
        return None
    parts = [simple_term(op, Int(i)) for i in range(first)]
    chain = Chain(op)
    chain.go(
        add(whole, *(Neg(p) for p in parts)),
        "sum.from_zero",
        "sum-from-zero",
        {"index": op.var, "first": op.lower},
    )
    d = _sum(whole, ctx, depth - 1, last=False)
    if d is None:
        return None
    chain.inside((0,), d)
    _close(chain, last=last)
    return chain.derivation()


MAX_ADDED: Final = 3
"""Terms before a sum that are added and taken away again."""


def _counted_from_zero(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\\sum_{k=-n}^{n} (-1)^k\\binom{2n}{n+k}^3`` with ``k - n`` in place of ``k``."""
    chain = counted_from_zero(op) if has_combinatorial(op.expr) else None
    if chain is None or not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def counted_from_zero(op: Sum) -> Chain | None:
    """The step to an index that starts at 0, for a lower bound that changes
    with the upper one."""
    if not any(s in op.upper.free_symbols() for s in op.lower.free_symbols()):
        return None
    new = tidy(normal(add(op.var, op.lower)))
    chain = Chain(op)
    chain.go(
        Sum(
            tidy(normal(term_at(op, new))),
            op.var,
            Int(0),
            normalize(add(op.upper, Neg(op.lower)), COMBINED),
        ),
        "sum.shift_index",
        "sum-shift-index",
        {"index": op.var, "new": new},
    )
    return chain


def _by_recurrence(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    """A sum whose terms change with its upper bound (Zeilberger's algorithm)."""
    from incal.solvers.sums.recurrence import sum_by_recurrence  # noqa: PLC0415 - cycle

    del depth, last
    return sum_by_recurrence(op, ctx)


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
    if known is not None:
        _close(known, last=last)
        return known.derivation()
    known = difference_of_powers(op)
    if known is not None:
        _close(known, last=last)
        return known.derivation()
    for chain in parts_of_rows(op):
        if _rest(chain, ctx, depth):
            _close(chain, last=last)
            return chain.derivation()
    return None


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
    for way in chain_of((own,), rewritings(op), fractions_apart(op), trigonometric(op)):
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
        found = _by_parts if way.rule == "sum.by_parts" else _collapsed
        if found(chain, ctx, depth):
            _close(chain, last=last)
            return chain.derivation()
    return None


def _by_parts(chain: Chain, ctx: Context, depth: int) -> bool:
    """Two neighbours, which cancel, and a simpler sum."""
    place = _innermost(chain.current)
    assert place is not None
    path, op = place
    *neighbours, simpler = _terms(op.expr)
    first = Sum(add(*neighbours), op.var, op.lower, op.upper)
    second = _with_sign(simpler, lambda u: Sum(u, op.var, op.lower, op.upper))
    inner = Chain(op)
    inner.go(add(first, second), "sum.split", "sum-split")
    ends = collapse(first)
    if ends is None:
        return False
    inner.inside((0,), ends.derivation())
    if not _rest(inner, ctx, depth):
        return False
    chain.inside(path, inner.derivation())
    return True


def _constant_factor(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum 3\sin(kx) = 3\sum \sin(kx)``."""
    split = split_constant(op.expr, op.var)
    if split is None or split[0] == Int(1):
        return None
    chain = Chain(op)
    after = _joined([split], lambda g: Sum(g, op.var, op.lower, op.upper))
    chain.go(after, "sum.constant_factor", "sum-constant-factor")
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _simpler(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum |k| = \sum k`` from 0 on; ``\sin^2(kx) = \frac{1}{2} -
    \frac{\cos(2kx)}{2}``."""
    ways = list(simpler_terms(op))
    as_sum = as_waves(op.expr, op.var)
    if as_sum is not None:
        ways.append((as_sum[0], "sum.trig_powers", "sum-trig-powers", as_sum[1]))
    for after, rule_id, message, params in ways:
        chain = Chain(op)
        chain.go(Sum(after, op.var, op.lower, op.upper), rule_id, message, params)
        if _rest(chain, ctx, depth):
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
        if isinstance(chain.start, Sum) and (nice := with_binomials(chain.current)) is not None:
            chain.go(nice, "sum.write_binomial", "zeil-write-binomial", level=Level.MINOR)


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


def _is_short(op: Sum, indices: list[Expr]) -> bool:
    """``\\sum_{k=n}^{n+4} k^2`` is shorter with the formulas for powers."""
    return not op.lower.free_symbols() or len(indices) <= MAX_WITH_LETTERS


MAX_WITH_LETTERS: Final = 3


# -- a few terms --------------------------------------------------------------------------------
def _written_out(op: Sum, indices: list[Expr], ctx: Context) -> Derivation:
    """``\\sum_{k=1}^{4} k^2 = 1^2 + 2^2 + 3^2 + 4^2 = 30``."""
    chain = Chain(op)
    terms = [term_at(op, i) for i in indices]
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
    if below_zero(op.lower):
        return _symmetric(op, ctx, depth, last=last)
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


def _cancelling(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum_{k=-n}^{n} \sin(kx) = 0``: opposite terms."""
    if not below_zero(op.lower) or combined(add(op.upper, op.lower)) != Int(0):
        return None
    if not _same(add(_mirrored(op), op.expr)):
        return None
    chain = Chain(op)
    params: dict[str, Param] = {"index": op.var, "minus": Neg(op.var)}
    chain.go(Int(0), "sum.odd_term", "sum-odd-term", params)
    return chain.derivation()


def _symmetric(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum_{k=-n}^{n} k^2 = 2 \sum_{k=1}^{n} k^2``: each index together
    with its opposite."""
    if not below_zero(op.lower):
        return None
    k, t, back = op.var, op.expr, _mirrored(op)
    size = combined(Neg(op.lower))
    zero = tidy(term_at(op, Int(0)))
    middle = () if rational_value(zero) == 0 else (zero,)
    params: dict[str, Param] = {"index": k, "minus": Neg(k), "zero": zero}
    chain = Chain(op)
    if combined(add(op.upper, op.lower)) != Int(0):
        ends = (Sum(back, k, Int(1), size), *middle, Sum(t, k, Int(1), op.upper))
        chain.go(
            add(*ends), "sum.negative_terms", "sum-negative-terms", {**params, "first": op.lower}
        )
    elif _same(add(t, Neg(back))):
        twice = Mul((Int(2), Sum(t, k, Int(1), size)))
        chain.go(add(twice, *middle), "sum.even_term", "sum-even-term", params)
    else:
        pairs = Sum(add(t, back), k, Int(1), size)
        chain.go(add(pairs, *middle), "sum.pairs", "sum-pairs", params)
    if not _rest(chain, ctx, depth):
        return None
    _close(chain, last=last)
    return chain.derivation()


def _same(difference: Expr) -> bool:
    """Whether ``difference`` is 0 when it is collected."""
    return rational_value(tidy(expand(difference))) == 0


MAX_CHANGE: Final = 200
"""The last index before which the sign of ``u`` in ``|u|`` may change."""


def _sign_change(op: Sum, ctx: Context, depth: int, *, last: bool) -> Derivation | None:
    r"""``\sum_{k=1}^{n} |k-5|``: the terms before the last change of sign
    apart."""
    lower, upper = whole_number(op.lower), whole_number(op.upper)
    if lower is None:
        return None
    changes = [
        last_change(n.args[0], op.var, lower, MAX_CHANGE)
        for _, n in op.expr.walk()
        if isinstance(n, Apply) and n.fn == "abs" and not n.free_of(op.var)
    ]
    if not changes or any(c is None for c in changes):
        return None
    change = max(c for c in changes if c is not None)
    if change < lower or (upper is not None and upper <= change):
        return None
    chain = Chain(op)
    first = Sum(op.expr, op.var, op.lower, _int(change))
    rest = Sum(op.expr, op.var, _int(change + 1), op.upper)
    needed = at_least(op.upper, _int(change))
    chain.go(
        add(first, rest),
        "sum.sign_change",
        "sum-sign-change",
        {"index": op.var, "last": _int(change)},
        conditions=() if needed is None else (needed,),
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
