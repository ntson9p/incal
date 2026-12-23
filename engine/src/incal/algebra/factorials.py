r"""Factorials and binomial coefficients in algebra (ADR-0019, P5.1).

* Values of numbers, one step each: ``5! = 1 \cdot 2 \cdot 3 \cdot 4 \cdot
  5 = 120``, ``\binom{5}{2} = \frac{5 \cdot 4}{2!} = 10``. (The normal form
  folds them too, as it folds ``2^3``; these rules show how.)
* Quotients: ``\frac{(n+1)!}{n!} = n + 1``. Two factorials cancel when
  their arguments differ by a whole number.
* ``\binom{n}{2} = \frac{n(n-1)}{2}``: a binomial coefficient with a small
  lower number as a polynomial.

Every letter in a factorial is a whole number (ADR-0019 §3), and the rules
hold wherever the factorials they replace are defined.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction

from incal.algebra.terms import Options, Term, normalize, read_sum, write_sum
from incal.core.rules import Context, RewriteRule, RuleRegistry, TransformRule
from incal.core.steps import Level, Param
from incal.core.strategy import Strategy, first_rule, repeat, somewhere
from incal.ir.build import add, mul, num
from incal.ir.match import Bindings, get_expr
from incal.ir.nodes import (
    COMBINATORIAL,
    Add,
    Apply,
    BigOperator,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Sym,
    Wild,
)
from incal.ir.normal import rational_value

registry = RuleRegistry()

COMBINED = Options(expand=True, combine=True)
MAX_SHIFT = 20
"""``(n+20)!/n!`` is written as a product of 20 factors, not more."""
MAX_WRITTEN = 8
"""``8!`` is written ``1 \\cdot 2 \\cdots 8`` in its step, a larger one is
only given its value."""

_a = Wild("a")
_n = Sym("n", Domain.INTEGER)


def fact(u: Expr) -> Expr:
    """``u!``."""
    return Apply("factorial", (u,))


def is_factorial(e: Expr) -> bool:
    """``e`` is ``u!``."""
    return isinstance(e, Apply) and e.fn == "factorial"


def has_combinatorial(e: Expr) -> bool:
    """A factorial or a binomial coefficient occurs in ``e``."""
    return any(isinstance(n, Apply) and n.fn in COMBINATORIAL for _, n in e.walk())


def shifted(u: Expr, d: int) -> Expr:
    """``u + d`` with like terms combined: ``n - 1`` shifted by 1 is ``n``."""
    return normalize(add(u, num(d)), COMBINED) if d else u


def difference(u: Expr, v: Expr) -> int | None:
    """``u - v`` when it is a whole number."""
    d = rational_value(normalize(add(u, Neg(v)), COMBINED))
    return int(d) if d is not None and d.denominator == 1 else None


# -- values --------------------------------------------------------------------------------
def _is_value(b: Bindings, _ctx: Context) -> bool:
    e = get_expr(b, "a")
    return isinstance(e, Apply) and e.fn in COMBINATORIAL and rational_value(e) is not None


def _value(b: Bindings, _ctx: Context) -> Expr | None:
    v = rational_value(get_expr(b, "a"))
    return None if v is None else num(v)


def _written(e: Apply) -> Expr:
    """``3!`` as ``1 \\cdot 2 \\cdot 3``, ``\\binom{5}{2}`` as
    ``\\frac{5 \\cdot 4}{1 \\cdot 2}``, when that is short."""
    n = rational_value(e.args[-1])
    assert n is not None
    count = int(n)
    if not 2 <= count <= MAX_WRITTEN:
        return e
    below = Mul(tuple(Int(i) for i in range(1, count + 1)))
    if e.fn == "factorial":
        return below
    top = rational_value(e.args[0])
    if top is None or top.denominator != 1 or top < count:
        return e
    return Frac(Mul(tuple(Int(int(top) - i) for i in range(count))), below)


def _value_params(b: Bindings, ctx: Context) -> dict[str, Param]:
    e = get_expr(b, "a")
    assert isinstance(e, Apply)
    value = _value(b, ctx) or e
    written = _written(e)
    params: dict[str, Param] = {"formula": Eq(e, value), "value": value, "of": e}
    if written != e:
        params["formula"] = Eq(e, written)
    return params


def _value_message(fn: str, message: str) -> RewriteRule:
    def guard(b: Bindings, ctx: Context) -> bool:
        e = get_expr(b, "a")
        return isinstance(e, Apply) and e.fn == fn and _is_value(b, ctx)

    return registry.add(
        RewriteRule(
            id=f"val.{fn}",
            pattern=_a,
            guard=guard,
            build=_value,
            message=message,
            params=_value_params,
            cost=0.5,
            level=Level.MINOR,
            curriculum="precalc",
        )
    )


FACTORIAL = _value_message("factorial", "val-factorial")
BINOMIAL = _value_message("binomial", "val-binomial")

work_out_factorials: Strategy = repeat(somewhere(first_rule(FACTORIAL, BINOMIAL)), limit=20)
"""Every factorial and binomial coefficient of numbers, one step each."""


# -- quotients -----------------------------------------------------------------------------
def rising(u: Expr, d: int) -> tuple[Expr, ...]:
    """The factors of ``\\frac{(u+d)!}{u!} = (u+1)(u+2)…(u+d)``."""
    return tuple(shifted(u, i) for i in range(1, d + 1))


def _pairs(t: Term) -> Iterator[tuple[int, int, int]]:
    """``(i, j, d)``: the factorials ``i`` (above) and ``j`` (below the
    line) of a term, with arguments that differ by ``d``, nearest first."""
    marked = [
        (i, b.args[0], e)
        for i, (b, e) in enumerate(t.factors)
        if isinstance(b, Apply)
        and b.fn == "factorial"
        and isinstance(e, Fraction)
        and e.denominator == 1
    ]
    found: list[tuple[int, int, int, int]] = []
    for i, u, p in marked:
        for j, v, q in marked:
            if p > 0 > q:
                d = difference(u, v)
                if d is not None and abs(d) <= MAX_SHIFT:
                    found.append((abs(d), i, j, d))
    for _, i, j, d in sorted(found):
        yield i, j, d


def _cancelled(t: Term) -> Term:
    """``t`` with every pair of factorials that differ by a whole number
    cancelled."""
    while True:
        pair = next(_pairs(t), None)
        if pair is None:
            return t
        i, j, d = pair
        (u, p), (v, q) = t.factors[i], t.factors[j]
        assert isinstance(u, Apply) and isinstance(v, Apply)
        assert isinstance(p, Fraction) and isinstance(q, Fraction)
        m = min(p, -q)
        left = {i: p - m, j: q + m}
        kept = ((b, left.get(k, e)) for k, (b, e) in enumerate(t.factors))
        t = Term(t.coef, tuple((b, e) for b, e in kept if e != 0))
        low = v.args[0] if d > 0 else u.args[0]
        for f in rising(low, abs(d)):
            t = t.times(_power(f, m if d > 0 else -m))


def _power(f: Expr, k: Fraction) -> Term:
    """``f^k`` as a term, for a whole ``k``."""
    parts = read_sum(f)
    if len(parts) != 1:
        return Term(Fraction(1), ((f, k),))
    (p,) = parts
    return Term(
        p.coef ** int(k), tuple((b, e * k) for b, e in p.factors if isinstance(e, Fraction))
    )


def _distributed(t: Term) -> list[Term] | None:
    """``\\frac{(n+1)! - n!}{n!}`` as ``\\frac{(n+1)!}{n!} - \\frac{n!}{n!}``,
    each part cancelled, when no factorial is left in any part."""
    for i, (b, e) in enumerate(t.factors):
        if not (isinstance(b, Add) and e == 1 and has_combinatorial(b)):
            continue
        rest = Term(t.coef, t.factors[:i] + t.factors[i + 1 :])
        parts = [_cancelled(rest.times(part)) for part in read_sum(b)]
        if not any(has_combinatorial(f) for p in parts for f, _ in p.factors):
            return parts
    return None


def cancel_factorials(e: Expr) -> Expr:
    """``e`` with the factorials cancelled in each of its products."""
    if not has_combinatorial(e) or isinstance(e, BigOperator):
        return e
    if isinstance(e, (Mul, Frac, Pow)):
        terms = read_sum(e)
        if len(terms) == 1:
            if next(_pairs(terms[0]), None) is not None:
                return write_sum([_cancelled(terms[0])])
            parts = _distributed(terms[0])
            if parts is not None:
                return write_sum(parts, COMBINED)
    kids = e.children()
    new = tuple(cancel_factorials(c) for c in kids)
    return e if new == kids else e.rebuild(new)


def absorb_factors(e: Expr) -> Expr:
    """``\\frac{n+2}{(n+2)!}`` as ``\\frac{1}{(n+1)!}`` and ``(n+1) \\cdot n!``
    as ``(n+1)!``, in each term of ``e``."""
    if not has_combinatorial(e):
        return e
    return write_sum([_absorbed(t) for t in read_sum(e)])


def _absorbed(t: Term) -> Term:
    for _ in range(MAX_SHIFT):
        found = next(_absorbing(t), None)
        if found is None:
            return t
        t = found
    return t


def _absorbing(t: Term) -> Iterator[Term]:
    """``t`` with one factor taken into one factorial."""
    for i, (b, e) in enumerate(t.factors):
        if not is_factorial(b) or e not in (1, -1):
            continue
        u = b.children()[0]
        for j, (c, k) in enumerate(t.factors):
            if j == i or not c.free_symbols() or k not in (1, -1):
                continue
            step = 1 if k == e else -1  # (u+1) u! goes up, u!/u goes down
            if difference(c, shifted(u, 1) if step == 1 else u) != 0:
                continue
            new = fact(shifted(u, step))
            yield Term(
                t.coef,
                tuple((new if n == i else f, p) for n, (f, p) in enumerate(t.factors) if n != j),
            )


def _first_pair(e: Expr) -> Expr | None:
    """``(n+1)! = (n+1) \\cdot n!`` for the first pair that cancels in ``e``."""
    for _, node in e.walk():
        if not isinstance(node, (Mul, Frac, Pow)):
            continue
        terms = read_sum(node)
        if len(terms) != 1:
            continue
        for i, j, d in _pairs(terms[0]):
            if d == 0:
                continue
            u, v = terms[0].factors[i][0], terms[0].factors[j][0]
            assert isinstance(u, Apply) and isinstance(v, Apply)
            high, low = (u, v) if d > 0 else (v, u)
            if abs(d) > 4:
                return None
            factors = tuple(reversed(rising(low.args[0], abs(d))))
            return Eq(high, Mul((*factors, low)))
    return None


def _cancel_params(before: Expr, _after: Expr, _ctx: Context) -> dict[str, Param]:
    formula = _first_pair(before) or Eq(fact(_n), Mul((_n, fact(shifted(_n, -1)))))
    return {"formula": formula}


CANCEL_FACTORIALS = registry.add(
    TransformRule(
        id="alg.cancel_factorials",
        transform=lambda e, _ctx: cancel_factorials(e),
        message="alg-cancel-factorials",
        params=_cancel_params,
        cost=0.5,
        level=Level.MAJOR,
        curriculum="precalc",
    )
)


# -- small lower numbers -------------------------------------------------------------------
MAX_LOWER = 6


def polynomial_binomial(e: Expr) -> Expr | None:
    """``\\binom{u}{m}`` with a letter in ``u`` and ``0 \\le m \\le`` 6, as
    ``\\frac{u(u-1)…(u-m+1)}{m!}``."""
    if not (isinstance(e, Apply) and e.fn == "binomial") or not e.args[0].free_symbols():
        return None
    m = rational_value(e.args[1])
    if m is None or m.denominator != 1 or not 0 <= m <= MAX_LOWER:
        return None
    count = int(m)
    if count == 0:
        return Int(1)
    top = mul(*(shifted(e.args[0], -i) for i in range(count)))
    low = rational_value(fact(Int(count)))
    assert low is not None
    return top if low == 1 else Frac(top, num(low))


__all__ = [
    "BINOMIAL",
    "CANCEL_FACTORIALS",
    "FACTORIAL",
    "absorb_factors",
    "cancel_factorials",
    "difference",
    "fact",
    "has_combinatorial",
    "is_factorial",
    "polynomial_binomial",
    "registry",
    "rising",
    "shifted",
    "work_out_factorials",
]
