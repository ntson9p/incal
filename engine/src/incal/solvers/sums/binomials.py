r"""Sums of binomial coefficients over a whole row of Pascal's triangle
(P5.1): ``\sum_{k=0}^{n} \binom{n}{k} = 2^n``.

* **The binomial theorem**: ``\sum_{k=0}^{n} \binom{n}{k} a^k b^{n-k} =
  (a+b)^n``.
* **A polynomial in** ``k`` in front: ``k \binom{n}{k} = n
  \binom{n-1}{k-1}``, so ``\sum k \binom{n}{k} = n 2^{n-1}``.
* **A fraction** ``\frac{1}{k+1}``: ``\frac{1}{k+1} \binom{n}{k} =
  \frac{1}{n+1} \binom{n+1}{k+1}``.
* **Vandermonde's identity**: ``\sum_{k=0}^{r} \binom{m}{k}
  \binom{n}{r-k} = \binom{m+n}{r}``, so ``\sum \binom{n}{k}^2 =
  \binom{2n}{n}``.

The terms depend on the upper bound, so the verifier has no induction for
these steps: it compares the values for 30 successive ``n`` exactly, and the
status is ``numeric`` (ADR-0019 §6).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from typing import Final

from incal.algebra.factorials import (
    difference,
    fact,
    is_factorial,
    polynomial_binomial,
    shifted,
)
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Apply, Domain, Eq, Expr, Frac, Int, Mul, Ne, Neg, Pow, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, linear_parts
from incal.solvers.sums.common import Chain, at_least
from incal.solvers.sums.forms import combined, whole_number
from incal.solvers.sums.telescope import normal

MAX_DEGREE: Final = 4
"""The highest power of ``k`` in front of the binomial coefficient."""
MAX_MISSING: Final = 3
"""Terms missing at an end: ``\\sum_{k=1}^{n-1} \\binom{n}{k}``."""


@dataclass(frozen=True)
class _Row:
    """The term ``constant \\cdot p(k) \\binom{top}{k} a^k b^{top-k}``."""

    top: Expr
    a: Expr
    b: Expr
    constant: Expr
    front: Expr
    """``p(k)``"""
    nonzero: tuple[Expr, ...]
    """The letters that ``constant`` divides by."""


def binomial_sum(op: Sum) -> Chain | None:
    """The steps for a sum over a row of Pascal's triangle."""
    chain = Chain(op)
    current = _from_zero(chain, op)
    if current is None:
        return None
    same = _vandermonde(current)
    if same is not None:
        value, message, params, chosen = same
        needed = at_least(chosen, Int(0))
        stated = () if needed is None else (needed,)
        chain.go(value, "sum.vandermonde", message, params, conditions=stated)
        return chain
    row = _read(current)
    if row is None:
        return None
    if row.front == Int(1):
        return _theorem(chain, current, row)
    p = as_poly(row.front, op.var)
    if p is not None and 2 <= len(p) <= MAX_DEGREE + 1:
        return _polynomial(chain, current, row, p)
    return None


def _from_zero(chain: Chain, op: Sum) -> Sum | None:
    """``\\sum_{k=1}^{n} \\binom{n-1}{k-1}`` counted from 0."""
    lows = [
        n.args[1]
        for _, n in op.expr.walk()
        if isinstance(n, Apply) and n.fn == "binomial" and not n.args[1].free_of(op.var)
    ]
    if not lows:
        return None
    shifts = [d for low in lows if (d := difference(low, op.var)) is not None]
    if not shifts:
        return None
    s = shifts[0]
    if s == 0:
        return op
    k = op.var
    term = tidy(normal(substitute(op.expr, {k: add(k, num(Fraction(-s)))})))
    moved = Sum(
        term,
        k,
        combined(add(op.lower, num(Fraction(s)))),
        combined(add(op.upper, num(Fraction(s)))),
    )
    chain.go(
        moved,
        "sum.shift_index",
        "sum-shift-index",
        {"index": k, "new": shifted(k, -s)},
    )
    return moved


def _read(op: Sum) -> _Row | None:
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    top: Expr | None = None
    a: list[Expr] = []
    b: list[Expr] = []
    constant: list[Expr] = [num(terms[0].coef)] if terms[0].coef != 1 else []
    front: list[tuple[Expr, Fraction]] = []
    nonzero: list[Expr] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn == "binomial" and not base.free_of(k):
            if top is not None or exp != 1 or base.args[1] != k or not base.args[0].free_of(k):
                return None
            top = base.args[0]
        elif isinstance(exp, Fraction):
            if base.free_of(k):
                constant.append(write_sum([Term(Fraction(1), ((base, exp),))]))
            else:
                front.append((base, exp))
        elif not base.free_of(k):
            return None
        elif exp.free_of(k):
            constant.append(Pow(base, exp))
        else:
            linear = linear_parts(expand(exp), k)
            if linear is None or top_of(op) is None:
                return None
            slope = whole_number(linear[0])
            if slope is None:
                return None
            end = combined(add(linear[1], mul(num(Fraction(slope)), top_of(op) or Int(0))))
            if slope < 0 and end == Int(0):  # b^{n-k}
                b.append(base if slope == -1 else Pow(base, Int(-slope)))
                continue
            a.append(tidy(Pow(base, num(Fraction(slope)))))
            if linear[1] != Int(0):
                constant.append(Pow(base, linear[1]))
                if base.free_symbols() and (rational_value(linear[1]) or 1) < 0:
                    nonzero.append(Ne(base, Int(0)))
    if top is None:
        return None
    return _Row(
        top,
        tidy(mul(*a)) if a else Int(1),
        tidy(mul(*b)) if b else Int(1),
        tidy(mul(*constant)) if constant else Int(1),
        write_sum([Term(Fraction(1), tuple(front))]) if front else Int(1),
        tuple(nonzero),
    )


def top_of(op: Sum) -> Expr | None:
    """``n`` in ``\\binom{n}{k}``."""
    return next(
        (
            n.args[0]
            for _, n in op.expr.walk()
            if isinstance(n, Apply) and n.fn == "binomial" and n.args[1] == op.var
        ),
        None,
    )


# -- the binomial theorem ---------------------------------------------------------------------
def _theorem(chain: Chain, op: Sum, row: _Row) -> Chain | None:
    """Terms missing at the two ends are added and taken away."""
    k = op.var
    missing = missing_places(op, row.top)
    if missing is None:
        return None
    total = combined(add(row.a, row.b))
    params: dict[str, Param] = {
        "theorem": _formula(),
        "a": row.a,
        "b": row.b,
        "index": k,
        "top": row.top,
    }
    power: Expr = Pow(total, row.top)
    conditions = row.nonzero
    if rational_value(total) == 0:
        power = Int(0)
        needed = at_least(row.top, Int(1))
        conditions += () if needed is None else (needed,)
    elif rational_value(total) == 1:
        power = Int(1)
    value = power if row.constant == Int(1) else tidy(Mul((row.constant, power)))
    if not missing:
        chain.go(
            value, "sum.binomial_theorem", "sum-binomial-theorem", params, conditions=conditions
        )
        return chain
    whole = Sum(op.expr, k, Int(0), row.top)
    parts = [Neg(simple_term(op, i)) for i in missing]
    chain.go(add(whole, *parts), "sum.whole_row", "sum-whole-row", {"top": row.top})
    chain.go(
        add(value, *parts),
        "sum.binomial_theorem",
        "sum-binomial-theorem",
        params,
        conditions=conditions,
    )
    return chain


def simple_term(op: Sum, i: Expr) -> Expr:
    """The term at ``i``, with ``\\binom{n}{0} = 1`` worked out."""
    return tidy(normal(_simple(substitute(op.expr, {op.var: i}))))


def missing_places(op: Sum, top: Expr) -> list[Expr] | None:
    """The places of the row that the sum leaves out, at most
    :data:`MAX_MISSING` at an end."""
    low, short = whole_number(op.lower), difference(top, op.upper)
    if low is None or short is None or not (0 <= low <= MAX_MISSING and 0 <= short <= MAX_MISSING):
        return None
    first = [num(Fraction(i)) for i in reversed(range(low))]
    return [*first, *(shifted(top, -i) for i in reversed(range(short)))]


def _simple(e: Expr) -> Expr:
    """``e`` with ``\\binom{n}{n-1}`` and ``\\binom{n}{1}`` as ``n``, and other
    binomial coefficients near the ends of a row as polynomials."""
    kids = e.children()
    new = tuple(_simple(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not (isinstance(out, Apply) and out.fn == "binomial"):
        return out
    n, low = out.args
    above = difference(n, low)
    near = low if above is None or above < 0 else num(Fraction(above))
    return polynomial_binomial(Apply("binomial", (n, near))) or out


def _formula() -> Expr:
    a, b, m, j = Sym("a"), Sym("b"), _whole("m"), _whole("j")
    term = Mul((Apply("binomial", (m, j)), Pow(a, j), Pow(b, add(m, Neg(j)))))
    return Eq(Sum(term, j, Int(0), m), Pow(add(a, b), m))


def _whole(name: str) -> Sym:
    return Sym(name, Domain.INTEGER)


# -- a polynomial in front --------------------------------------------------------------------
def _polynomial(chain: Chain, op: Sum, row: _Row, p: tuple[Fraction, ...]) -> Chain | None:
    r"""``k^2 = k(k-1) + k``, and ``k(k-1) \binom{n}{k} = n(n-1)
    \binom{n-2}{k-2}``."""
    k, n = op.var, row.top
    missing = missing_places(op, n)
    if missing is None:
        return None
    ends = [tidy(normal(_simple(substitute(op.expr, {k: i})))) for i in missing]
    ends = [e for e in ends if rational_value(e) != 0]
    if ends:
        whole = Sum(op.expr, k, Int(0), n)
        chain.go(add(whole, *map(Neg, ends)), "sum.whole_row", "sum-whole-row", {"top": n})
        inner = _polynomial(Chain(whole), whole, row, p)
        if inner is None:
            return None
        chain.inside((0,), inner.derivation())
        return chain
    parts = _falling(p)
    ab = _powers(row, k)
    rows = [
        Sum(_product(_falling_power(k, j), Apply("binomial", (n, k)), ab), k, Int(0), n)
        for j in parts
    ]
    factors = [tidy(mul(num(c), row.constant)) for c in parts.values()]
    if len(parts) > 1 or op.lower != Int(0):
        written = add(*(num_times(c, _falling_power(k, j)) for j, c in parts.items()))
        split = add(
            *(s if c == Int(1) else Mul((c, s)) for c, s in zip(factors, rows, strict=True))
        )
        chain.go(
            split,
            "sum.falling_powers",
            "sum-falling-powers",
            {"identity": Eq(row.front, written)},
        )
    values = [_absorbed(row, j) for j in parts]
    total = combined(add(row.a, row.b))
    j = max(parts)  # at n < j both sides are 0, unless the power is 0^{n-j}
    needed = [at_least(n, num(Fraction(j + 1)))] if rational_value(total) == 0 else []
    after = add(*(v if c == Int(1) else Mul((c, v)) for c, v in zip(factors, values, strict=True)))
    chain.go(
        after,
        "sum.binomial_absorb",
        "sum-binomial-absorb",
        {"identity": _identity(n, k, j), "theorem": _formula(), "total": total},
        conditions=(*row.nonzero, *(c for c in needed if c is not None)),
        cost=2.0,
    )
    return chain


def num_times(c: Fraction, e: Expr) -> Expr:
    return e if c == 1 else tidy(Mul((num(c), e)))


def _product(*parts: Expr) -> Expr:
    kept: list[Expr] = []
    for p in parts:
        if p != Int(1):
            kept += p.factors if isinstance(p, Mul) else (p,)
    return mul(*kept) if kept else Int(1)


def _powers(row: _Row, k: Sym) -> Expr:
    """``a^k b^{n-k}``."""
    out: list[Expr] = []
    if row.a != Int(1):
        out.append(Pow(row.a, k))
    if row.b != Int(1):
        out.append(Pow(row.b, add(row.top, Neg(k))))
    return mul(*out) if out else Int(1)


def _falling(p: tuple[Fraction, ...]) -> dict[int, Fraction]:
    """The coefficients of ``1, k, k(k-1), …``, highest first, by Newton's
    forward differences."""
    values = [sum((c * i**d for d, c in enumerate(p)), Fraction(0)) for i in range(len(p))]
    out: dict[int, Fraction] = {}
    factorial = 1
    for j in range(len(p)):
        if values[0]:
            out[j] = values[0] / factorial
        values = [b - a for a, b in pairwise(values)]
        factorial *= j + 1
    return dict(sorted(out.items(), reverse=True))


def _falling_power(u: Expr, j: int) -> Expr:
    """``u(u-1)…(u-j+1)``."""
    return mul(*(shifted(u, -i) for i in range(j))) if j else Int(1)


def _absorbed(row: _Row, j: int) -> Expr:
    """``\\sum k(k-1)…(k-j+1) \\binom{n}{k} a^k b^{n-k} = n(n-1)…(n-j+1) a^j
    (a+b)^{n-j}``."""
    total = combined(add(row.a, row.b))
    if rational_value(total) == 0:
        return Int(0)
    power = Int(1) if rational_value(total) == 1 else Pow(total, shifted(row.top, -j))
    front = Int(1) if row.a == Int(1) or not j else tidy(Pow(row.a, Int(j)))
    return _product(_falling_power(row.top, j), front, power)


def _identity(n: Expr, k: Expr, j: int) -> Expr:
    return Eq(
        _product(_falling_power(k, j), Apply("binomial", (n, k))),
        _product(_falling_power(n, j), Apply("binomial", (shifted(n, -j), shifted(k, -j)))),
    )


# -- the reciprocal of k+1 --------------------------------------------------------------------
def with_reciprocal(op: Sum) -> tuple[Expr, dict[str, Param]] | None:
    r"""``\sum_{k=0}^{n} \frac{1}{k+1} \binom{n}{k} a^k = \frac{1}{n+1}
    \sum_{k=0}^{n} \binom{n+1}{k+1} a^k``; also ``\frac{1}{k+2}
    \binom{n}{k} = \frac{k+1}{(n+1)(n+2)} \binom{n+2}{k+2}``."""
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    factors = terms[0].factors
    rows = [b for b, e in factors if isinstance(b, Apply) and b.fn == "binomial" and e == 1]
    rows = [b for b in rows if not b.args[1].free_of(k) and b.args[0].free_of(k)]
    if len(rows) != 1 or difference(rows[0].args[1], k) is None:
        return None
    old = rows[0]
    n, low = old.args
    found: list[tuple[int, int, Expr]] = []
    for i, (base, exp) in enumerate(factors):
        if exp != -1 or base.free_of(k):
            continue
        ahead = difference(base, low)  # \frac{1}{k+2} \binom{n}{k}: 2
        if ahead is not None and 1 <= ahead <= MAX_MISSING:
            found.append((ahead, i, _further(old, ahead)))
        elif difference(combined(add(base, low)), n) == 1:
            found.append((1, i, Apply("binomial", (shifted(n, 1), low))))
    if not found:
        return None
    ahead, i, new = min(found, key=lambda f: f[:2])
    front = mul(*(shifted(low, j) for j in range(1, ahead))) if ahead > 1 else Int(1)
    below = mul(*(shifted(n, j) for j in range(1, ahead + 1)))
    rest = [f for m, f in enumerate(factors) if m != i and f[0] != old]
    term = tidy(mul(write_sum([Term(terms[0].coef, tuple(rest))]), front, new))
    identity = Eq(Mul((Frac(Int(1), factors[i][0]), old)), Mul((Frac(front, below), new)))
    after = Mul((Frac(Int(1), below), Sum(term, k, op.lower, op.upper)))
    return after, {"identity": identity}


def _further(row: Apply, steps: int) -> Expr:
    return Apply("binomial", tuple(shifted(a, steps) for a in row.args))


# -- two rows ---------------------------------------------------------------------------------
def _vandermonde(op: Sum) -> tuple[Expr, str, dict[str, Param], Expr] | None:
    """``\\sum_{k=0}^{r} \\binom{m}{k} \\binom{n}{r-k} = \\binom{m+n}{r}``: the value,
    the message with its parameters, and ``r``."""
    k = op.var
    terms = read_sum(op.expr, Options())
    low = whole_number(op.lower)
    if len(terms) != 1 or low is None:
        return None
    found: list[Apply] = []
    rest: list[tuple[Expr, Fraction | Expr]] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn == "binomial" and not base.free_of(k):
            if exp not in (1, 2) or not base.args[0].free_of(k):
                return None
            found += [base] * (1 if exp == 1 else 2)
        elif base.free_of(k) and (isinstance(exp, Fraction) or exp.free_of(k)):
            rest.append((base, exp))
        else:
            return None
    if len(found) != 2:
        return None
    one, two = sorted(found, key=lambda b: b.args[1] != k)
    if one.args[1] != k:
        return None
    m, n = one.args[0], two.args[0]
    turned: Expr = two
    ahead = difference(two.args[1], k)
    if ahead is not None:  # \binom{n}{k+s} = \binom{n}{(n-s)-k}
        turned = Apply("binomial", (n, combined(add(n, Neg(two.args[1])))))
        r = shifted(n, -ahead)
    else:
        r = combined(add(two.args[1], k))
        if not r.free_of(k):
            return None
    first = max(0, -ahead) if ahead is not None else 0
    enough = [difference(op.upper, end) for end in (r, m)]
    if not 0 <= low <= first or not any(d is not None and d >= 0 for d in enough):
        return None
    value: Expr = Apply("binomial", (combined(add(m, n)), r))
    c = write_sum([Term(terms[0].coef, tuple(rest))])
    params: dict[str, Param] = {
        "index": k,
        "m": m,
        "n": n,
        "r": r,
        "value": value,
        "symmetry": Eq(two, turned),
    }
    message = "sum-vandermonde" if turned == two else "sum-vandermonde-turned"
    return (value if c == Int(1) else tidy(Mul((c, value)))), message, params, r


# -- factorials --------------------------------------------------------------------------------
def from_factorials(op: Sum) -> tuple[Expr, dict[str, Param]] | None:
    """``\\sum \\frac{x^k}{k!(n-k)!} = \\frac{1}{n!} \\sum \\binom{n}{k} x^k``."""
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    t = terms[0]
    below = [b for b, e in t.factors if is_factorial(b) and e == -1 and not b.free_of(k)]
    if len(below) != 2:
        return None
    one, two = sorted((b.children()[0] for b in below), key=lambda u: difference(u, k) is None)
    n = combined(add(one, two))
    if difference(one, k) is None or not n.free_of(k):
        return None
    left = [(b, e) for b, e in t.factors if b not in below]
    top = fact(n)
    if (top, Fraction(1)) in left:
        left.remove((top, Fraction(1)))
        outside: Expr = Int(1)
    else:
        outside = Frac(Int(1), top)
    row = Apply("binomial", (n, one))
    inner = Sum(tidy(mul(write_sum([Term(t.coef, tuple(left))]), row)), k, op.lower, op.upper)
    identity = Eq(Frac(top, Mul((fact(one), fact(two)))), row)
    return (inner if outside == Int(1) else Mul((outside, inner))), {"identity": identity}


__all__ = ["binomial_sum", "from_factorials", "with_reciprocal"]
