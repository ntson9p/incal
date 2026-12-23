r"""The value of an infinite sum, with steps (ADR-0019 §6, P5.3).

:func:`solve_values` works out the infinite sums in a number one at a time.
A sum is, in the order tried,

* zero, geometric (``\frac{A}{1-q}``), or a polynomial times ``q^n``: the sum
  ``S`` minus ``qS`` is a simpler series;
* a sum of convergent series, each worked out alone;
* the limit of its partial sums, when :mod:`incal.solvers.sums` finds a
  formula for these: a telescoping sum;
* a known series (:mod:`.known`): ``e^x``, ``\sin``, ``\ln(1+x)``,
  ``\sum \frac{1}{n^2} = \frac{\pi^2}{6}`` and others, after the term is
  written like the terms of that series;
* an integral of a geometric series (:mod:`.integrals`).

Every step is an equality between numbers that the verifier checks with
proven enclosures (:mod:`incal.verify.series_values`); the messages say why
each series converges.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import replace
from fractions import Fraction
from typing import Any, Final

from incal.algebra.simplify import tidy
from incal.algebra.terms import expand, read_sum, write_sum
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param
from incal.ir.build import add, mul, neg, num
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
    Integral,
    Limit,
    Mul,
    Neg,
    Path,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import split_constant
from incal.solvers.limit import solve_limit
from incal.solvers.series.general import at_sample, compared, read_general, size
from incal.solvers.series.numbers import closing
from incal.solvers.series.terms import (
    INF,
    geometric,
    geometric_expr,
    linear,
    tidy_term,
    with_signs,
)
from incal.solvers.sums import solve_sums
from incal.solvers.sums.common import Chain, finish, term_at
from incal.solvers.sums.differences import S, mixed
from incal.solvers.sums.forms import COMBINED, combined, positive_first
from incal.solvers.sums.waves import as_waves
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.convergence import Verdict, verdict
from incal.verify.evaluate import exact_value
from incal.verify.limits import is_no_limit

Integrate = Callable[[Integral], Derivation | None]
"""The solver for definite integrals (the pipeline's)."""

MAX_DEPTH: Final = 6
MAX_OPERATORS: Final = 8
MAX_PARTS: Final = 6
CLOSINGS: Final = 3


def solve_values(goal: Expr, ctx: Context, integrate: Integrate) -> Derivation | None:
    """``goal`` without its infinite sums and products, or ``None``. A sum
    with a letter that is not an index is a power series or has a parameter:
    it is not solved here."""
    if free_letters(goal):
        return None
    solver = Solver(ctx, integrate)
    chain = Chain(goal)
    if not solver.rest(chain, MAX_DEPTH):
        return None
    if not isinstance(goal, BigOperator):
        if any(isinstance(n, BigOperator) for _, n in chain.current.walk()):
            finite = solve_sums(chain.current, ctx)
            if finite is not None:
                chain.follow(finite)
        close(chain, ctx)
    return chain.derivation() if chain.steps else None


def innermost(e: Expr) -> tuple[Path, BigOperator] | None:
    """The first infinite sum or product with none inside it."""
    return next(
        (
            (path, n)
            for path, n in e.walk()
            if isinstance(n, BigOperator)
            and n.is_infinite
            and not any(map(_infinite, n.children()))
        ),
        None,
    )


def _infinite(e: Expr) -> bool:
    return any(isinstance(n, BigOperator) and n.is_infinite for _, n in e.walk())


class Solver:
    """The methods share the context, and the sums that are being worked
    out: a method may not lead back to one of them."""

    def __init__(self, ctx: Context, integrate: Integrate) -> None:
        self.ctx = ctx
        self.integrate = integrate
        self.open: set[BigOperator] = set()
        self.found: dict[BigOperator, Derivation] = {}

    def rest(self, chain: Chain, depth: int) -> bool:
        """Works out the infinite sums that are left, one at a time."""
        for _ in range(MAX_OPERATORS):
            place = innermost(chain.current)
            if place is None:
                return True
            path, op = place
            d = self.value(op, depth)
            if d is None:
                return False
            chain.inside(path, d)
        return False

    def value(self, op: BigOperator, depth: int) -> Derivation | None:
        """The steps from ``op`` to a number, if a method finds them."""
        if op in self.found:
            return self.found[op]
        if depth <= 0 or op in self.open:
            return None
        self.open.add(op)
        try:
            d = self._value(op, depth)
            if d is not None:
                self.found[op] = d
            return d
        except (UndecidedError, UnsupportedError):
            return None
        finally:
            self.open.discard(op)

    def _value(self, op: BigOperator, depth: int) -> Derivation | None:
        if (rational_value(op.lower) or Fraction(0)).denominator != 1:
            return None
        for method in self.methods(op):
            for chain in method(self, op, depth):
                if self.rest(chain, depth - 1) and not is_unbounded(chain.current):
                    self.close(chain)
                    return chain.derivation()
        return None

    def methods(self, op: BigOperator) -> tuple[Method, ...]:
        """What is tried for ``op``, in order."""
        return methods_for(op)

    def close(self, chain: Chain) -> None:
        """Writes the value of one sum in its final form."""
        close(chain, self.ctx)

    def definite(self, goal: Integral) -> Derivation | None:
        return self.integrate(goal)


Method = Callable[[Solver, Any, int], Iterable[Chain]]
"""The first steps for a sum or a product; the sums that are left are worked
out next."""


def methods_for(op: BigOperator) -> tuple[Method, ...]:
    """The methods for a sum or a product of numbers."""
    from incal.solvers.series import products  # noqa: PLC0415 - cycle
    from incal.solvers.series.integrals import by_integral  # noqa: PLC0415 - cycle
    from incal.solvers.series.known import (  # noqa: PLC0415 - cycle
        binomial_series,
        known_series,
    )

    if isinstance(op, Product):
        return products.METHODS
    return (
        _inner_sums,
        _signs,
        _zero,
        _zero_powers,
        _geometric,
        _shift_and_subtract,
        _written_apart,
        _powers_apart,
        _partial_sums,
        _expanded,
        known_series,
        binomial_series,
        _waves,
        by_integral,
    )


def is_unbounded(e: Expr) -> bool:
    """``\\infty`` stands in ``e``: no value."""
    ends = (ConstKind.INF, ConstKind.NEG_INF)
    return any(isinstance(n, Const) and n.kind in ends for _, n in e.walk())


def close(chain: Chain, ctx: Context) -> None:
    """Brings a number to the form that a textbook writes."""
    finish(chain)
    _spread(chain)
    for _ in range(CLOSINGS):
        reached = closing(chain.current)
        for message, after in reached:
            rule_id = f"sum.{message.partition('-')[2].replace('-', '_')}"
            chain.go(after, rule_id, message, level=Level.MINOR)
        found = next(iter(exact_values.run(chain.current, ctx)), None) if reached else None
        if found is None:
            break  # \\arctan\\frac{\\sqrt{3}}{3} is known, and then there is more to do
        chain.follow(found)


def _spread(chain: Chain) -> None:
    """``2(1 - \\ln 2)`` as ``2 - 2\\ln 2``, and ``\\frac{\\sqrt{3}(\\sqrt{3}\\ln
    3 - \\pi)}{12}`` term by term."""
    e = chain.current
    inner = e.arg if isinstance(e, Neg) else e
    top = inner.num if isinstance(inner, Frac) and rational_value(inner.den) is not None else inner
    sums = [f for f in top.factors if isinstance(f, Add)] if isinstance(top, Mul) else []
    if (isinstance(e, Neg) and isinstance(inner, Add)) or len(sums) == 1:
        parts = [tidy_term(write_sum([t])) for t in read_sum(expand(e), COMBINED)]
        chain.go(add(*positive_first(parts)), "sum.multiply_out", "sum-collect", level=Level.MINOR)


def again(op: Sum, term: Expr) -> Sum:
    """``op`` with another term."""
    return replace(op, expr=term)


def converges(op: Sum, term: Expr) -> bool:
    """``\\sum`` of ``term`` converges."""
    try:
        return verdict(at_sample(term), op.var) is not Verdict.DIVERGENT
    except (UndecidedError, UnsupportedError):
        return False


# -- the term, written in another way ---------------------------------------------------------
def _inner_sums(solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\sum_{k=1}^{n} k`` in the term is ``\\frac{n(n+1)}{2}``."""
    if not any(isinstance(n, BigOperator) for _, n in op.expr.walk()):
        return
    d = solve_sums(op.expr, solver.ctx)
    if d is None:
        return
    chain = Chain(op)
    chain.inside((0,), without_conditions(d))
    yield chain


def without_conditions(d: Derivation) -> Derivation:
    """The conditions on the index hold by themselves inside a sum, and
    those on ``N`` for large ``N``."""
    return replace(d, steps=tuple(replace(s, conditions_added=()) for s in d.steps))


def _signs(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\cos(n\\pi)`` is ``(-1)^n``."""
    written = with_signs(op.expr, op.var)
    if written != op.expr:
        chain = Chain(op)
        chain.go(again(op, written), "conv.signs", "conv-signs", {"n": op.var})
        yield chain


def _zero(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    if rational_value(tidy_term(op.expr)) == 0:
        chain = Chain(op)
        chain.go(Int(0), "sum.zero_terms", "sum-zero-terms", {"term": op.expr})
        yield chain


def _zero_powers(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\sum_{n=0}^{\\infty} \\frac{0^n}{n+1} = 1``: ``0^n = 0`` for ``n \\ge
    1``, and ``0^0 = 1``."""
    exponents = {
        e.exp
        for _, e in op.expr.walk()
        if isinstance(e, Pow) and rational_value(e.base) == 0 and not e.exp.free_of(op.var)
    }
    lower = rational_value(op.lower)
    if len(exponents) != 1 or lower is None:
        return
    line = linear(exponents.pop(), op.var)
    if line is None or line[0] <= 0 or line[0] * lower + line[1] < 0:
        return
    place = -line[1] / line[0]
    later = num(max(place + 1, lower) if place.denominator == 1 else lower)
    if exact_value(term_at(op, later), {}) != 0:
        return  # a part without the power of 0
    chain = Chain(op)
    params: dict[str, Param] = {"n": op.var, "at": Eq(op.var, num(place))}
    if place.denominator != 1 or place < lower:
        chain.go(Int(0), "sum.zero_terms", "sum-zero-terms", {"term": op.expr})
    else:
        value = substitute(op.expr, {op.var: num(place)})
        one = _with_one(value)
        chain.go(one, "sum.zero_powers", "value-zero-powers", params)
    yield chain


def _with_one(e: Expr) -> Expr:
    """``0^0`` as 1."""
    if isinstance(e, Pow) and rational_value(e.base) == 0 and rational_value(e.exp) == 0:
        return Int(1)
    kids = e.children()
    new = tuple(_with_one(c) for c in kids)
    return e if new == kids else e.rebuild(new)


# -- geometric series -------------------------------------------------------------------------
def _geometric(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    g = geometric(op.expr, op.var)
    if g is None or compared(size(g.r), 1) != -1:
        return
    chain = Chain(op)
    if not g.visible:
        written = geometric_expr(g, op.var)
        chain.go(again(op, written), "conv.as_geometric", "conv-as-geometric", {"n": op.var})
    first = tidy_term(term_at(op, op.lower))
    below = add(Int(1), neg(g.r))
    params: dict[str, Param] = {"first": first, "ratio": g.r, "size": size(g.r)}
    chain.go(Frac(first, below), "sum.geometric_series", "value-geometric", params)
    yield chain


def _shift_and_subtract(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``S - qS`` for ``S = \\sum p(n) q^n``: a series with a polynomial of
    lower degree."""
    n = op.var
    m = mixed(op.expr, n)
    if m is None or compared(size(m.q), 1) != -1:
        return
    before = substitute(m.p, {n: add(n, Int(-1))})
    smaller = tidy(expand(add(m.p, Neg(tidy(expand(before))))))
    first = tidy_term(term_at(op, op.lower))
    start = combined(add(op.lower, Int(1)))
    rest = Sum(_with_power(smaller, m.g), n, start, INF)
    body = add(first, rest) if rational_value(first) != 0 else rest
    below = combined(add(Int(1), Neg(m.q)))
    params: dict[str, Param] = {
        "ratio": m.q,
        "size": size(m.q),
        "times": mul(m.q, S),
        "moved": Sum(_with_power(tidy(expand(before)), m.g), n, start, INF),
        "difference": add(S, Neg(mul(m.q, S))) if not isinstance(m.q, Neg) else _plus(m.q),
        "below": below,
    }
    chain = Chain(op)
    after = Mul((tidy_term(Frac(Int(1), below)), body))
    chain.go(after, "sum.shift_and_subtract", "value-shift-and-subtract", params, cost=2.0)
    yield chain


def _with_power(p: Expr, g: Expr) -> Expr:
    """``\\frac{n - 1}{2^n}`` for ``n - 1`` times ``2^{-n}``."""
    if not isinstance(p, (Add, Int)) or p == Int(1):
        return tidy_term(mul(p, g))
    factors = g.factors if isinstance(g, Mul) else (g,)
    below = [Pow(f.base, f.exp.arg) for f in factors if _is_below(f)]  # type: ignore[attr-defined]
    top = mul(p, *(f for f in factors if not _is_below(f)))
    return Frac(top, mul(*below)) if below else top


def _is_below(f: Expr) -> bool:
    return isinstance(f, Pow) and isinstance(f.exp, Neg)


def _plus(q: Neg) -> Expr:
    return add(S, mul(q.arg, S))


# -- several series ---------------------------------------------------------------------------
Part = tuple[Expr, Expr]
"""A constant factor and the term of a series."""


def with_factors(parts: list[Part], wrap: Callable[[Expr], Expr]) -> Expr:
    """``\\sum c_i g_i`` with each ``g_i`` wrapped."""
    out: list[Expr] = []
    for c, g in parts:
        negative = isinstance(c, Neg)
        front = c.arg if isinstance(c, Neg) else c
        body = wrap(g)
        if isinstance(front, Frac) and front.num == Int(1) and body == Int(1):
            whole: Expr = front
        else:
            whole = body if front == Int(1) else mul(front, body)
        out.append(Neg(whole) if negative else whole)
    return add(*out)


def split_terms(t: Expr, n: Sym) -> Part:
    """``-\\frac{3}{n}`` as ``-3`` and ``\\frac{1}{n}``."""
    if isinstance(t, Neg):
        c, g = split_terms(t.arg, n)
        return neg(c), g
    split = split_constant(t, n)
    return (Int(1), t) if split is None else split


def _split(op: Sum, terms: list[Expr], message: str) -> Chain | None:
    """``\\sum (a_n + b_n) = \\sum a_n + \\sum b_n`` for convergent series.
    Terms whose own series diverge stay together."""
    alone = [t for t in terms if converges(op, t)]
    others = [t for t in terms if t not in alone]
    groups = list(alone)
    if others:
        whole = add(*others)
        if not converges(op, whole):
            return None
        groups.append(whole)
    if len(groups) < 2 or len(groups) > MAX_PARTS:
        return None
    chain = Chain(op)
    parts = [split_terms(t, op.var) for t in groups]
    chain.go(with_factors(parts, lambda g: again(op, g)), "sum.split_series", message)
    return chain


def _written_apart(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\sum \\left(\\frac{1}{n^2} + \\frac{1}{2^n}\\right)``, and a constant
    factor in front of a series that has no formula with it."""
    if isinstance(op.expr, Add) and not _is_telescoping(op):
        chain = _split(op, list(op.expr.terms), "value-split")
        if chain is not None:
            yield chain


def _is_telescoping(op: Sum) -> bool:
    from incal.solvers.sums.telescope import telescopes  # noqa: PLC0415 - one use

    return telescopes(op.expr, op.var)


def _powers_apart(solver: Solver, op: Sum, depth: int) -> Iterable[Chain]:
    """``\\frac{1 + 2^n}{3^n}`` is two geometric series."""
    parts = [write_sum([t]) for t in read_sum(expand(op.expr), COMBINED)]
    if len(parts) > 1 and all(geometric(t, op.var) or mixed(t, op.var) for t in parts):
        yield from _expanded(solver, op, depth)


def _expanded(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\frac{n+1}{n^3}`` as ``\\frac{1}{n^2} + \\frac{1}{n^3}``."""
    terms = read_sum(expand(op.expr), COMBINED)
    if not 1 < len(terms) <= MAX_PARTS:
        return
    parts = [tidy_term(write_sum([t])) for t in terms]
    written = add(*positive_first(parts))
    if canonical_key(written) == canonical_key(op.expr):
        return
    chain = Chain(op)
    params: dict[str, Param] = {"term": op.expr, "expanded": written}
    chain.go(again(op, written), "sum.expand_term", "sum-expand-term", params)
    split = _split(op, parts, "value-split")
    if split is not None:
        chain.go(split.current, "sum.split_series", "value-split")
        yield chain


# -- partial sums -----------------------------------------------------------------------------
def _partial_sums(solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """The limit of the partial sums, when they have a formula."""
    chain = by_partial(solver, op)
    if chain is not None:
        yield chain


def by_partial(solver: Solver, op: BigOperator) -> Chain | None:
    """``\\lim_{N \\to \\infty} \\sum_{n=m}^{N} a_n``, for a product too."""
    last = Sym("N" if op.var.name != "N" else "M", Domain.INTEGER)
    finite = replace(op, upper=last)
    d = solve_sums(finite, solver.ctx)
    if d is None:
        return None
    goal = Limit(d.result, last, INF)
    limit = solve_limit(goal, solver.ctx)
    if limit is None or is_no_limit(limit.result) or not limit.steps:
        return None
    kind = "product" if isinstance(op, Product) else "sum"
    chain = Chain(op)
    chain.go(
        Limit(finite, last, INF), f"{kind}.definition", f"value-{kind}-definition", {"N": last}
    )
    start = chain.current
    params: dict[str, Param] = {"N": last, "identity": Eq(finite, d.result)}
    chain.go(goal, f"{kind}.partial", f"value-{kind}-partial", params)
    if chain.current != start:
        inner = without_conditions(d)
        chain.steps[-1] = replace(chain.steps[-1], children=inner.steps)
    steps = without_conditions(limit).steps
    if len(steps) > 1:
        params = {"a": d.result, "n": last}
        chain.go(limit.result, "sum.limit", "conv-limit", params)
        chain.steps[-1] = replace(chain.steps[-1], children=steps)
    else:
        chain.follow(replace(limit, steps=steps))
    return chain


# -- sines and cosines ------------------------------------------------------------------------
def _waves(_solver: Solver, op: Sum, _depth: int) -> Iterable[Chain]:
    """``\\sin^2 n = \\frac{1 - \\cos 2n}{2}``."""
    powers = [n for _, n in op.expr.walk() if isinstance(n, Apply) and n.fn in ("sin", "cos")]
    g = read_general(op.expr, op.var)
    if not powers or (g is not None and len(g.waves) == 1):
        return
    parts = read_sum(op.expr, COMBINED)
    if len(parts) != 1:
        return
    moving = [f for f in parts[0].factors if any(p in [x for _, x in f[0].walk()] for p in powers)]
    if not moving:
        return
    wave = write_sum([type(parts[0])(Fraction(1), tuple(moving))])
    found = as_waves(wave, op.var)
    if found is None:
        return
    others = tuple(f for f in parts[0].factors if f not in moving)
    rest = write_sum([type(parts[0])(parts[0].coef, others)])
    pieces = [tidy_term(mul(write_sum([t]), rest)) for t in read_sum(found[0], COMBINED)]
    chain = Chain(op)
    chain.go(again(op, add(*pieces)), "sum.trig_powers", "sum-trig-powers", found[1])
    if len(pieces) > 1:
        split = _split(op, pieces, "value-split")
        if split is None:
            return
        chain.go(split.current, "sum.split_series", "value-split")
    yield chain


__all__ = [
    "Integrate",
    "Method",
    "Part",
    "Solver",
    "again",
    "by_partial",
    "close",
    "converges",
    "innermost",
    "methods_for",
    "solve_values",
    "split_terms",
    "with_factors",
    "without_conditions",
]
