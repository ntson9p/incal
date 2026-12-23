r"""Parts of a row of Pascal's triangle, and terms with more than one
binomial coefficient (P5.1):

* half a row: ``\sum_{k=0}^{n} \binom{2n+1}{k} = 4^n``;
* every other term: ``\sum_{k=0}^{n} \binom{2n}{2k} = 2^{2n-1}``;
* the first terms with alternating signs: ``\sum_{k=0}^{m} (-1)^k
  \binom{n}{k} = (-1)^m \binom{n-1}{m}``;
* a choice from a choice: ``\binom{n}{k} \binom{k}{m} = \binom{n}{m}
  \binom{n-m}{k-m}``;
* the index in front of two binomial coefficients: ``k \binom{n}{k}^2 = n
  \binom{n-1}{k-1} \binom{n}{k}``;
* ``\sum \binom{n}{k} \cos(kx) = (2 \cos \frac{x}{2})^n \cos
  \frac{nx}{2}``.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction
from typing import Final

from incal.algebra.factorials import difference, shifted
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Param
from incal.ir.build import add, mul
from incal.ir.nodes import (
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
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import linear_parts
from incal.solvers.sums.common import Chain, at_least
from incal.solvers.sums.forms import COMBINED, combined, whole_number
from incal.solvers.sums.telescope import normal

Factor = tuple[Expr, "Fraction | Expr"]
_TWO: Final = Int(2)
MAX_MISSING: Final = 3
"""Terms missing at the end of a row."""
_HALF: Final = Frac(Int(1), _TWO)


def parts_of_rows(op: Sum) -> Iterator[Chain]:
    """Each method of this module that fits, up to the next sum or to the
    value."""
    for method in (_half_row, _every_other, _first_terms, _chosen_twice, _absorbed, _waves):
        found = method(op)
        if found is not None:
            yield found


def _binomial(n: Expr, k: Expr) -> Apply:
    return Apply("binomial", (n, k))


def _one_binomial(op: Sum) -> tuple[Expr, Expr, Expr, list[Factor]] | None:
    """``c \\binom{N}{u} f(k)`` as ``(c, N, u, factors of f)``, with ``N``
    free of the index."""
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    row: Apply | None = None
    fixed: list[Factor] = []
    moving: list[Factor] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn == "binomial" and not base.free_of(k):
            if row is not None or exp != 1 or not base.args[0].free_of(k):
                return None
            row = base
        elif base.free_of(k) and (isinstance(exp, Fraction) or exp.free_of(k)):
            fixed.append((base, exp))
        else:
            moving.append((base, exp))
    if row is None:
        return None
    return write_sum([Term(terms[0].coef, tuple(fixed))]), row.args[0], row.args[1], moving


def _with_constant(c: Expr, e: Expr) -> Expr:
    return e if c == Int(1) else Mul((c, e))


# -- half a row -------------------------------------------------------------------------------
def _half_row(op: Sum) -> Chain | None:
    r"""``\binom{m}{k} = \binom{m}{m-k}``: both halves have the same sum."""
    read = _one_binomial(op)
    if read is None or read[3] or read[2] != op.var:
        return None
    c, top, k = read[0], read[1], op.var
    if op.lower == Int(0):
        gap = difference(top, combined(mul(_TWO, op.upper)))
        inside, outside = op.upper, shifted(op.upper, 1)
    elif difference(op.upper, top) == 0:
        gap = difference(combined(mul(_TWO, op.lower)), top)
        inside, outside = op.lower, shifted(op.lower, -1)
    else:
        return None
    if gap not in (0, 1, 2):
        return None
    whole: Expr = Mul((_HALF, Sum(_binomial(top, k), k, Int(0), top)))
    middle: Expr | None = None
    if gap == 0:
        middle = _binomial(top, inside)
        whole = add(whole, Mul((_HALF, middle)))
    elif gap == 2:
        middle = _binomial(top, outside)
        whole = add(whole, Neg(Mul((_HALF, middle))))
    params: dict[str, Param] = {"top": top}
    if middle is not None:
        params["middle"] = middle
    chain = Chain(op)
    message = {1: "sum-half-row", 0: "sum-half-row-with", 2: "sum-half-row-without"}[gap]
    chain.go(_with_constant(c, whole), "sum.half_row", message, params)
    return chain


# -- every other term -------------------------------------------------------------------------
def _every_other(op: Sum) -> Chain | None:
    r"""``(1+1)^m`` and ``(1-1)^m`` have the same terms with an even index,
    and opposite ones with an odd index."""
    read = _one_binomial(op)
    if read is None or read[3]:
        return None
    c, top, low, _ = read
    linear = linear_parts(expand(low), op.var)
    if linear is None or whole_number(linear[0]) != 2:
        return None
    first = whole_number(combined(substitute(low, {op.var: op.lower})))
    beyond = combined(add(substitute(low, {op.var: op.upper}), Neg(top), Int(1)))
    if first not in (0, 1) or any(t.coef < 0 for t in read_sum(beyond, COMBINED)):
        return None
    j, m = Sym("j", Domain.INTEGER), Sym("m", Domain.INTEGER)
    signs = Pow(add(Int(1), Neg(Int(1))), m)
    index = mul(_TWO, j) if first == 0 else add(mul(_TWO, j), Int(1))
    both = add(Pow(add(Int(1), Int(1)), m), signs if first == 0 else Neg(signs))
    bounds = (Int(0), Sym("m", Domain.INTEGER))
    needed = at_least(top, Int(1))
    chain = Chain(op)
    chain.go(
        _with_constant(c, Pow(_TWO, shifted(top, -1))),
        "sum.every_other",
        "sum-every-other-even" if first == 0 else "sum-every-other-odd",
        {"identity": Eq(Sum(_binomial(m, index), j, *bounds), Frac(both, _TWO)), "top": top},
        conditions=() if needed is None else (needed,),
    )
    return chain


# -- the first terms with alternating signs ----------------------------------------------------
def _first_terms(op: Sum) -> Chain | None:
    r"""``(-1)^k \binom{n}{k} = (-1)^k \binom{n-1}{k} - (-1)^{k-1}
    \binom{n-1}{k-1}``: neighbours."""
    read = _one_binomial(op)
    if read is None or read[2] != op.var or len(read[3]) != 1:
        return None
    c, top, k, ((base, exp),) = read[0], read[1], op.var, read[3]
    if base != Neg(Int(1)) or not isinstance(exp, Expr):
        return None
    linear = linear_parts(expand(exp), k)
    slope = None if linear is None else whole_number(linear[0])
    if slope is None or slope % 2 == 0:
        return None
    less = shifted(top, -1)

    def end(at: Expr, *, before: bool) -> Expr:
        sign = tidy(Pow(base, combined(substitute(exp, {k: shifted(at, 1) if before else at}))))
        return tidy(Mul((sign, _binomial(less, at))))

    parts = [end(op.upper, before=False)]
    if op.lower != Int(0):
        parts.append(end(shifted(op.lower, -1), before=True))
    signs = Pow(base, k)
    identity = Eq(
        Mul((signs, _binomial(top, k))),
        add(
            Mul((signs, _binomial(less, k))),
            Neg(Mul((Pow(base, shifted(k, -1)), _binomial(less, shifted(k, -1))))),
        ),
    )
    needed = at_least(top, Int(1))
    chain = Chain(op)
    chain.go(
        _with_constant(c, add(*parts)),
        "sum.pascal_signs",
        "sum-pascal-signs",
        {"identity": identity},
        conditions=() if needed is None else (needed,),
    )
    return chain


# -- a choice from a choice -------------------------------------------------------------------
def _chosen_twice(op: Sum) -> Chain | None:
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    outer: Apply | None = None
    inner: Apply | None = None
    rest: list[Factor] = []
    for base, exp in terms[0].factors:
        if isinstance(base, Apply) and base.fn == "binomial" and exp == 1:
            if base.args[1] == k and base.args[0].free_of(k) and outer is None:
                outer = base
                continue
            if base.args[0] == k and base.args[1].free_of(k) and inner is None:
                inner = base
                continue
        rest.append((base, exp))
    if outer is None or inner is None:
        return None
    n, m = outer.args[0], inner.args[1]
    low = whole_number(op.lower)
    short = difference(n, op.upper)
    if short is None or not 0 <= short <= MAX_MISSING:
        return None
    if low != 0 and difference(op.lower, m) != 0:
        return None
    fewer = combined(add(n, Neg(m)))
    others = write_sum([Term(terms[0].coef, tuple(rest))])
    moved = tidy(normal(substitute(others, {k: add(k, m)})))
    term = _binomial(fewer, k) if moved == Int(1) else tidy(Mul((moved, _binomial(fewer, k))))
    identity = Eq(
        Mul((outer, inner)), Mul((_binomial(n, m), _binomial(fewer, combined(add(k, Neg(m))))))
    )
    needed = at_least(op.upper, m)
    chain = Chain(op)
    chain.go(
        Mul((_binomial(n, m), Sum(term, k, Int(0), shifted(fewer, -short)))),
        "sum.chosen_twice",
        "sum-chosen-twice",
        {"identity": identity, "index": k, "new": combined(add(k, m)), "first": m},
        conditions=() if needed is None else (needed,),
    )
    return chain


# -- the index in front of two rows ------------------------------------------------------------
def _absorbed(op: Sum) -> Chain | None:
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1 or whole_number(op.lower) not in (0, 1):
        return None
    factors = list(terms[0].factors)
    power = next((e for b, e in factors if b == k), None)
    rows: list[Expr] = []
    for b, e in factors:
        if isinstance(b, Apply) and b.fn == "binomial" and not b.free_of(k):
            if e not in (1, 2):
                return None
            rows += [b] * (1 if e == 1 else 2)
    taken = [b for b in rows if isinstance(b, Apply) and b.args[1] == k and b.args[0].free_of(k)]
    if not isinstance(power, Fraction) or power not in (1, 2) or len(rows) != 2 or not taken:
        return None
    taken = taken[: int(power)]
    if len(taken) < power:
        return None
    old = taken[0]
    n = old.args[0]
    new = _binomial(shifted(n, -1), shifted(k, -1))
    left = list(rows)
    for b in taken:
        left.remove(b)
    rest = [(b, e) for b, e in factors if b != k and b not in rows]
    changed = [_binomial(shifted(b.args[0], -1), new.args[1]) for b in taken]
    front = tidy(mul(*(b.args[0] for b in taken)))
    inner = tidy(mul(write_sum([Term(terms[0].coef, tuple(rest))]), *changed, *left))
    chain = Chain(op)
    chain.go(
        Mul((front, Sum(inner, k, Int(1), op.upper))),
        "sum.absorb_index",
        "sum-absorb-index",
        {"identity": Eq(Mul((k, old)), Mul((n, new)))},
    )
    return chain


# -- cosines ----------------------------------------------------------------------------------
def _waves(op: Sum) -> Chain | None:
    r"""The real part of ``\sum \binom{n}{k} e^{ikx} = (1 + e^{ix})^n``."""
    read = _one_binomial(op)
    if read is None or read[2] != op.var or len(read[3]) != 1 or op.lower != Int(0):
        return None
    c, top, k, ((wave, exp),) = read[0], read[1], op.var, read[3]
    if exp != 1 or not isinstance(wave, Apply) or wave.fn not in ("sin", "cos"):
        return None
    linear = linear_parts(expand(wave.args[0]), k)
    if linear is None or rational_value(linear[0]) == 0 or difference(op.upper, top) != 0:
        return None
    turn, start = linear
    half = tidy(Frac(turn, _TWO))
    angle = combined(expand(add(mul(top, half), start)))
    u, m, j = Sym("u"), Sym("m", Domain.INTEGER), Sym("j", Domain.INTEGER)
    i, e = Const(ConstKind.I), Const(ConstKind.E)
    e_u = Pow(e, Mul((i, u)))
    one = Eq(
        add(Int(1), e_u),
        Mul((_TWO, Apply("cos", (Frac(u, _TWO),)), Pow(e, Frac(Mul((i, u)), _TWO)))),
    )
    row = Eq(
        Sum(Mul((_binomial(m, j), Pow(e, Mul((i, j, u))))), j, Int(0), m),
        Pow(add(Int(1), e_u), m),
    )
    chain = Chain(op)
    chain.go(
        _with_constant(
            c, Mul((Pow(Mul((_TWO, Apply("cos", (half,)))), top), Apply(wave.fn, (angle,))))
        ),
        "sum.binomial_wave",
        "sum-binomial-cosine" if wave.fn == "cos" else "sum-binomial-sine",
        {"theorem": row, "identity": one, "u": turn},
    )
    return chain


__all__ = ["parts_of_rows"]
