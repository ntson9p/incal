r"""Writes a function of ``t`` with the functions of the table
(:mod:`incal.solvers.taylor.table`): ``\frac{1}{(1-t)(2-t)} = \frac{1}{1-t} -
\frac{1}{2} \cdot \frac{1}{1-\frac{t}{2}}``.

Each stage is one step of the solution, with the identity it uses: partial
fractions, a law of logarithms, a product-to-sum formula, multiplying out, and
last the form ``c\,t^m\,F(b t^k)`` of every term. :func:`read_terms` reads this
form.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, sqrt
from typing import Final

from incal.algebra import poly
from incal.algebra.simplify import tidy
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.integral.rational import decompose, factor
from incal.solvers.series.numbers import Surd, square_free, surd, surd_expr
from incal.solvers.sums import forms
from incal.solvers.sums.common import Chain, join_logarithms
from incal.solvers.taylor.general import ONE
from incal.solvers.taylor.table import (
    KNOWN,
    E,
    Unit,
    ascending,
    flat,
    function,
    is_negative,
    line_of,
    minus,
    product,
    terms_of,
    unit_of,
)
from incal.verify.constants import ZERO, UndecidedError, UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.local import Expansion, TooShortError
from incal.verify.polynomial import read_polynomial

MAX_STEPS: Final = 12
MAX_POWER: Final = 8
"""The highest power of a sum that is multiplied out."""
MAX_TERMS: Final = 24
MAX_ROUNDS: Final = 4
MAX_PERIOD: Final = 12
"""The largest ``k`` for ``1 - x + x^2 \\mid 1 + x^3``."""
PI: Final = Const(ConstKind.PI)
_NO_LETTER: Final = Context()
_HALF: Final = Fraction(1, 2)
_Q1: Final = Fraction(1)
_TWO: Final = Int(2)

Factor = tuple[Expr, Expr]


@dataclass(frozen=True)
class Flat:
    """``c t^m`` times other powers."""

    c: Expr
    m: int
    others: tuple[Factor, ...]

    def written(self, t: Sym) -> Expr:
        if isinstance(self.c, Neg):
            inner = replace(self, c=self.c.arg).written(t)
            return inner.arg if isinstance(inner, Neg) else Neg(inner)
        front = [f for f in _factors(self.c) if f[0] != ONE]
        named = [f for f in front if self.m and isinstance(f[0], Apply)]
        front = [f for f in front if f not in named]  # t\\ln 2, not \\ln(2)t
        return product([*front, (t, Int(self.m)), *named, *self.others])


def _factors(c: Expr) -> list[Factor]:
    """The factors of a number, with ``-1`` for those below the line."""
    if isinstance(c, Mul):
        return [g for f in c.factors for g in _factors(f)]
    if isinstance(c, Frac):
        below = _factors(c.den)
        return [*_factors(c.num), *((b, tidy(Neg(x))) for b, x in below)]
    if isinstance(c, Pow) and rational_value(c.exp) is not None and isinstance(c.base, Apply):
        return [(c.base, c.exp)]
    return [(c, ONE)]


@dataclass(frozen=True)
class Written:
    """A term ``c t^m F(b t^k)``, or ``c t^m`` without a function."""

    c: Expr
    m: int
    unit: Unit | None


@dataclass(frozen=True)
class Move:
    """The result of a stage."""

    after: Expr
    rule: str
    message: str
    params: dict[str, Param]


def standard_form(e: Expr, t: Sym) -> tuple[Chain, list[Written]] | None:
    """The steps to a sum of terms ``c t^m F(b t^k)``, and these terms."""
    chain = Chain(e)
    for _ in range(MAX_STEPS):
        move = next((m for m in (s(chain.current, t) for s in _STAGES) if m is not None), None)
        if move is None:
            break
        if move.after == chain.current:
            return None
        chain.go(move.after, move.rule, move.message, move.params)
    found = read_terms(chain.current, t)
    return None if found is None else (chain, found)


def read_terms(e: Expr, t: Sym) -> list[Written] | None:
    """The terms when every one has the form ``c t^m F(b t^k)``."""
    out = []
    parts = flats(e, t)
    if not parts:
        return None
    for f in parts:
        found = _as_written(f, t)
        if found is None:
            return None
        out.append(found)
    return out


def _as_written(f: Flat, t: Sym) -> Written | None:
    if not f.others:
        return Written(f.c, f.m, None)
    if len(f.others) != 1:
        return None
    unit = unit_of(*f.others[0], t)
    return None if unit is None else Written(f.c, f.m, unit)


# -- products multiplied out ----------------------------------------------------------------------
def flats(e: Expr, t: Sym) -> list[Flat] | None:
    """The terms of ``e``, with the products multiplied out; ``None`` when
    there are too many."""
    out: list[Flat] = []
    for term in terms_of(e):
        lists = _spread(flat(term), t)
        if lists is None or len(out) + len(lists) > MAX_TERMS:
            return None
        out += [_flat(factors, t) for factors in lists]
    return [f for f in out if rational_value(f.c) != 0] or [Flat(Int(0), 0, ())]


def _spread(factors: list[Factor], t: Sym) -> list[list[Factor]] | None:
    out: list[list[Factor]] = [[]]
    for base, exp in factors:
        r = rational_value(exp)
        many = isinstance(base, Add) and not base.free_of(t)
        if many and r is not None and r.denominator == 1 and 1 <= r <= MAX_POWER:
            for _ in range(int(r)):
                inner = [_spread(flat(s), t) for s in terms_of(base)]
                if any(i is None for i in inner):
                    return None
                options = [x for i in inner if i is not None for x in i]
                if len(out) * len(options) > 8 * MAX_TERMS:
                    return None
                out = [[*a, *b] for a in out for b in options]
        else:
            out = [[*a, (base, exp)] for a in out]
    return out


def _flat(factors: list[Factor], t: Sym) -> Flat:
    constants: list[Factor] = []
    others: dict[Expr, list[Expr]] = {}
    m = 0
    for base, exp in factors:
        r = rational_value(exp)
        if base.free_of(t) and exp.free_of(t):
            constants.append((base, exp))
        elif base == t and r is not None and r.denominator == 1:
            m += int(r)
        else:
            others.setdefault(base, []).append(exp)
    kept: list[Factor] = []
    for base, exps in others.items():
        whole = exps[0] if len(exps) == 1 else forms.combined(add(*exps))
        if rational_value(whole) == 0:
            continue
        kept.append((base, whole))
    c = product(constants) if constants else ONE
    return Flat(c if rational_value(c) is None else num(rational_value(c) or 0), m, tuple(kept))


def _sum(parts: Iterable[Flat], t: Sym) -> Expr:
    """The terms added, like ones together."""
    like: dict[tuple[int, tuple[Factor, ...]], list[Expr]] = {}
    for f in parts:
        like.setdefault((f.m, f.others), []).append(f.c)
    terms: list[Expr] = []
    for (m, others), cs in like.items():
        c = cs[0] if len(cs) == 1 else constant(add(*cs))
        if rational_value(c) != 0:
            terms.append(Flat(c, m, others).written(t))
    return add(*terms) if terms else Int(0)


def _added_up(e: Expr) -> Expr:
    """``\\ln 2`` for ``\\ln(1 + 1)``, and ``\\ln 2 - 484`` for
    ``2 - 486 + \\ln 2``."""
    if isinstance(e, Add) and (v := rational_value(e)) is not None:
        return num(v)
    kids = e.children()
    new = tuple(_added_up(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not isinstance(out, Add):
        return out
    known = [v for t in out.terms if (v := rational_value(t)) is not None]
    if len(known) < 2:
        return out
    total = sum(known)
    rest = [t for t in out.terms if rational_value(t) is None]
    number = [num(total)] if total else []
    return add(*number, *rest) if total > 0 else add(*rest, *number)


def constant(e: Expr) -> Expr:
    """A number in its final form: ``\\frac{\\sqrt{2}}{2}``, ``\\ln 6``."""
    if rational_value(e) is not None:
        return num(rational_value(e) or 0)
    out = _added_up(e)
    for _ in range(MAX_ROUNDS):  # \\ln\\sqrt{1 + 0^2} = \\ln 1 = 0
        found = next(iter(exact_values.run(out, _NO_LETTER)), None)
        new = _added_up(tidy(out if found is None else found.result))
        if new == out:
            break
        out = new
    root = surd(out)
    if root is not None:
        return positive_surd(root) if root[1] else num(root[0])
    joined = join_logarithms(out)
    if joined is not None:
        return joined
    out = _divided(out)
    if not isinstance(out, Add):
        return out
    new = forms.combined(out)
    return new if forms.size(new) <= forms.size(out) else out


def _divided(e: Expr) -> Expr:
    """``\\frac{\\ln 2}{32} - \\frac{1}{6}`` for
    ``\\frac{\\frac{\\ln 2}{16} - \\frac{1}{3}}{2}``."""
    if not isinstance(e, Frac) or not isinstance(e.num, Add):
        return e
    q = rational_value(e.den)
    inside = [t.arg if isinstance(t, Neg) else t for t in e.num.terms]
    if not q or not any(isinstance(t, (Frac, Rat)) for t in inside):
        return e
    return add(*(tidy(mul(num(1 / q), t)) for t in e.num.terms))


def expand_stage(e: Expr, t: Sym) -> Move | None:
    """``(1+t)e^t = e^t + te^t``."""
    if not any(_is_unspread(s, t) for s in terms_of(e)):
        return None
    parts = flats(e, t)
    if parts is None:
        return None
    return Move(_sum(parts, t), "taylor.expand", "taylor-expand", {"x": t})


def _is_unspread(e: Expr, t: Sym) -> bool:
    return any(
        isinstance(base, Add)
        and not base.free_of(t)
        and (r := rational_value(exp)) is not None
        and r.denominator == 1
        and r >= 1
        for base, exp in flat(e)
    )


def join_stage(e: Expr, t: Sym) -> Move | None:
    """``e^t \\cdot e^{2t} = e^{3t}`` and ``\\frac{1}{e^t} = e^{-t}``."""
    parts = flats(e, t)
    if parts is None:
        return None
    most = 0
    for term in terms_of(e):
        times = sum(1 for _, n in term.walk() if _is_exponential(n, t))
        below = isinstance(term, Frac) and any(_is_exponential(n, t) for _, n in term.den.walk())
        most = max(most, 2 if below else times)
    if most < 2:
        return None
    after = _sum([_one_exponential(f, t) for f in parts], t)
    return None if after == e else Move(after, "taylor.powers", "taylor-powers", {"x": t})


def _one_exponential(f: Flat, t: Sym) -> Flat:
    """``2^t \\cdot 3^t = e^{t\\ln 6}``."""
    found = [g for g in f.others if g[0].free_of(t)]
    if len(found) < 2:
        return f
    exponents = [x if b == E else mul(x, Apply("ln", (b,))) for b, x in found]
    line = line_of(add(*(s for x in exponents for s in terms_of(forms.combined(x)))), t)
    if line is None:
        return f
    c, b, k = line
    whole = _monomial(constant(b), k, t)
    exponent = whole if rational_value(c) == 0 else add(c, whole)
    return replace(f, others=(*(g for g in f.others if g not in found), (E, exponent)))


def _is_exponential(n: Expr, t: Sym) -> bool:
    if isinstance(n, Pow):
        return n.base.free_of(t) and not n.exp.free_of(t)
    return isinstance(n, Apply) and n.fn == "exp" and not n.free_of(t)


# -- rational functions ----------------------------------------------------------------------------
@lru_cache(maxsize=1024)
def rational_of(e: Expr, t: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``(N, D)`` in lowest terms with ``e = \\frac{N}{D}``."""
    top: poly.Poly = ()
    below: poly.Poly = (_Q1,)
    for term in terms_of(e):
        n: poly.Poly = (_Q1,)
        d: poly.Poly = (_Q1,)
        for base, exp in flat(term):
            r = rational_value(exp)
            p = read_polynomial(base, t)
            if p is None and isinstance(base, Add) and r is not None:
                inner = rational_of(base, t)  # 1 + \frac{1}{t}
                if inner is None or r.denominator != 1 or abs(r) > MAX_POWER:
                    return None
                u, v = inner if r > 0 else inner[::-1]
                n, d = (
                    poly.mul(n, poly.power(u, abs(int(r)))),
                    poly.mul(d, poly.power(v, abs(int(r)))),
                )
                continue
            if p is None or r is None or r.denominator != 1 or abs(r) > 40 or not p:
                return None
            if r > 0:
                n = poly.mul(n, poly.power(p, int(r)))
            else:
                d = poly.mul(d, poly.power(p, int(-r)))
        top = poly.add(poly.mul(top, d), poly.mul(n, below))
        below = poly.mul(below, d)
        if poly.degree(below) > 40 or poly.degree(top) > 80:
            return None
    top = poly.trim(top)
    if not top:
        return (), (_Q1,)
    g = poly.gcd(top, below)
    top, below = poly.divide(top, g)[0], poly.divide(below, g)[0]
    lead = next(c for c in below if c)
    return poly.scale(top, 1 / lead), poly.scale(below, 1 / lead)


def rational_stage(e: Expr, t: Sym) -> Move | None:
    """The first rational part that does not have the form of the table."""
    known = read_terms(e, t) is not None
    for path, part in _largest(e, lambda n: _is_rational(n, t)):
        found = rational_of(part, t)
        if found is None:
            continue
        shorter = _reduces(part, found[1], t)
        if not shorter and (known or _has_lines(part, t)):
            continue
        if isinstance(part, Add) and not shorter:
            move = _apart_in_sum(part, t)
        else:
            move = _apart(part, *found, t)
        if move is not None:
            return replace(move, after=e.replace_at(path, move.after))
    return None


def _apart_in_sum(part: Add, t: Sym) -> Move | None:
    """The first fraction of a sum that does not have the form, together with
    the others that have the same denominator."""
    below = [_denominator(s, t) for s in part.terms]
    for d, term in zip(below, part.terms, strict=True):
        if d is None or _has_lines(term, t):
            continue
        same = add(*(s for s, other in zip(part.terms, below, strict=True) if other == d))
        body = same.arg if isinstance(same, Neg) else same
        found = rational_of(body, t)
        move = None if found is None else _apart(body, *found, t)
        if move is None:
            continue
        inner = terms_of(Neg(move.after) if body is not same else move.after)
        first, terms = True, list[Expr]()
        for s, other in zip(part.terms, below, strict=True):
            if other != d:
                terms.append(s)
            elif first:
                first = False
                terms += inner
        return replace(move, after=add(*terms))
    return None


def _denominator(e: Expr, t: Sym) -> poly.Poly | None:
    found = None if e.free_of(t) else rational_of(e, t)
    return None if found is None or poly.degree(found[1]) == 0 else found[1]


def _largest(e: Expr, wanted: Callable[[Expr], bool]) -> list[tuple[tuple[int, ...], Expr]]:
    """The largest parts of ``e`` with a property."""
    if wanted(e):
        return [((), e)]
    return [
        ((i, *path), part) for i, c in enumerate(e.children()) for path, part in _largest(c, wanted)
    ]


def _is_rational(n: Expr, t: Sym) -> bool:
    if n.free_of(t) or not isinstance(n, (Add, Mul, Neg, Frac, Pow)):
        return False
    if any(isinstance(s, (Apply, Root)) for _, s in n.walk()):
        return False
    return read_polynomial(n, t) is None and rational_of(n, t) is not None


def _reduces(part: Expr, d: poly.Poly, t: Sym) -> bool:
    """``\\frac{1-t^2}{1-t}`` and ``\\frac{1-t}{1-t^2}`` are simpler in lowest
    terms; ``\\frac{1-t}{1-t^3}`` is not, with ``1 + t + t^2`` below."""
    if poly.degree(d) == 0:
        return True
    below = [base for f in flats(part, t) or () for base, _ in f.others]
    powers = [sum(1 for c in p if c) == 1 for p in (d,)]
    if not below:
        return not all(powers)
    size = max(poly.degree(read_polynomial(b, t) or ()) for b in below)
    base = poly.squarefree(d)
    return poly.degree(base) < size and sum(1 for c in base if c) == 2 and bool(base[0])


def _has_lines(part: Expr, t: Sym) -> bool:
    """Every term is ``c t^m (a + b t^k)^{-p}``, once it is multiplied
    out."""
    parts = flats(part, t)
    if not parts:
        return False
    for f in parts:
        if len(f.others) > 1:
            return False
        if f.others:
            line = line_of(f.others[0][0], t)
            if line is None or rational_value(line[0]) == 0:
                return False
    return True


def _apart(part: Expr, n: poly.Poly, d: poly.Poly, t: Sym) -> Move | None:
    if not n or poly.degree(d) == 0:
        return _identity(part, ascending(n, t), "taylor.cancel", "taylor-cancel")
    found = factor(d)
    simple = found is not None and all(poly.degree(f.p) == 1 or not f.p[1] for f in found[1])
    linear = found is not None and all(poly.degree(f.p) == 1 for f in found[1])
    whole = None
    if not linear:
        pure = _over_binomial(n, d, t)
        if pure is not None:
            return _identity(part, pure, "taylor.split", "taylor-split")
        whole = _multiplied_up(n, d, t)
        if whole is not None and not simple:
            return _multiplied(part, *whole)
    q, r = poly.divide(n, d)
    pieces = decompose(r, d, t) if r else None
    if pieces is None and r:
        surds = _over_surds(r, d, t)
        if surds is not None:
            return _identity(part, add(*([ascending(q, t)] if q else []), surds), *_APART)
        pieces = Frac(ascending(r, t), ascending(d, t))
    fractions = [] if pieces is None else _oriented(pieces, t)
    if fractions is None:
        return None
    if whole is not None and len(fractions) > len(terms_of(whole[0].num)):
        return _multiplied(part, *whole)  # \\frac{1-t}{1-t^4} has two terms, not three
    after = add(*([ascending(q, t)] if q else []), *fractions)
    if after == part:
        return None
    if len(fractions) > 1:
        return _identity(part, after, *_APART)
    return (
        _identity(part, after, "taylor.divide", "taylor-divide")
        if q
        else _identity(part, after, "taylor.cancel", "taylor-one-denominator")
    )


def _multiplied(part: Expr, after: Frac, by: Expr) -> Move:
    move = _identity(part, after, "taylor.multiply_up", "taylor-multiply-up")
    return replace(move, params={**move.params, "factor": by})


_APART: Final = ("taylor.partial_fractions", "taylor-partial-fractions")


def _oriented(pieces: Expr, t: Sym) -> list[Expr] | None:
    """``\\frac{1}{1-t}`` for ``-\\frac{1}{t-1}``, one power of ``t`` above
    each line."""
    parts = flats(pieces, t)
    if parts is None:
        return None
    out: list[Flat] = []
    for f in parts:
        if len(f.others) == 1:
            base, exp = f.others[0]
            p, k = read_polynomial(base, t), rational_value(exp)
            if p is not None and k is not None and p[0]:
                s = Fraction(-1 if p[0] < 0 else 1)
                c = (rational_value(f.c) or 0) * s ** int(k)
                out.append(Flat(num(c), f.m, ((ascending(poly.scale(p, s), t), exp),)))
                continue
        out.append(f)
    return terms_of(_sum(out, t))


def _over_surds(n: poly.Poly, d: poly.Poly, t: Sym) -> Expr | None:
    """``\\frac{t}{1-t-t^2} = \\frac{1}{\\sqrt{5}} (\\frac{1}{1-\\varphi t} -
    \\frac{1}{1-\\psi t})``: a quadratic with two roots that are not
    rational."""
    if poly.degree(d) != 2 or not d[0]:
        return None
    _, b, c = (x / d[0] for x in d)  # 1 + bt + ct^2 = (1 - ut)(1 - vt)
    size = b * b - 4 * c
    if size <= 0:
        return None
    n = tuple(x / d[0] for x in n)
    out = []
    for s in (1, -1):
        u = _surd(-b / 2, Fraction(s, 2), size)
        # the residue: (n_0 u + n_1)/(u - v), with u - v = ±\\sqrt{size}
        # = (n_0 (-b ± \\sqrt{size}) / 2 + n_1)/(± \\sqrt{size})
        first, second = (*n, Fraction(0), Fraction(0))[:2]
        value = _surd(first / 2, s * (second - first * b / 2) / size, size)
        line = add(ONE, mul(u.arg, t) if isinstance(u, Neg) else Neg(mul(u, t)))
        out.append(Flat(value, 0, ((line, Int(-1)),)))
    return _sum(out, t)


def _surd(p: Fraction, q: Fraction, size: Fraction) -> Expr:
    """``p + q\\sqrt{size}``, with a minus sign in front for a negative number:
    ``-\\frac{\\sqrt{5} - 1}{2}``."""
    found = square_free(size)
    if found is None:
        return tidy(add(num(p), mul(num(q), Root(num(size), Int(2)))))
    c, n = found
    return positive_surd((p, q * c, n))


def positive_surd(s: Surd) -> Expr:
    """A number ``a + b\\sqrt{n}``; ``\\frac{1}{\\sqrt{5}}`` stays as it is."""
    a, b, n = s
    if a + b * Fraction(sqrt(n)) < 0:
        return Neg(positive_surd((-a, -b, n)))
    if not a and b * n == 1 and n > 3:
        return Frac(ONE, Root(Int(n), Int(2)))
    return surd_expr(s)


def _identity(before: Expr, after: Expr, rule: str, message: str) -> Move:
    return Move(after, rule, message, {"identity": Eq(before, after)})


def _over_binomial(n: poly.Poly, d: poly.Poly, t: Sym) -> Expr | None:
    """``\\frac{1+t}{1+t^2} = \\frac{1}{1+t^2} + \\frac{t}{1+t^2}`` for a
    denominator ``t^j (a + b t^k)^p``."""
    j = next(i for i, c in enumerate(d) if c)
    rest = d[j:]
    base = poly.squarefree(rest)
    p, over = 0, rest
    while poly.degree(over) > 0:
        over, left = poly.divide(over, base)
        if left:
            return None
        p += 1
    if sum(1 for c in base if c) != 2 or not base[0]:
        return None
    lead = Fraction(over[0])
    unit = 1 / base[0]
    base, lead = poly.scale(base, unit), lead / unit**p
    below: Factor = (ascending(base, t), Int(-p))
    parts = [Flat(num(c / lead), i - j, (below,)) for i, c in enumerate(n) if c]
    return _sum(parts, t)


def _multiplied_up(n: poly.Poly, d: poly.Poly, t: Sym) -> tuple[Frac, Expr] | None:
    """``\\frac{1}{1+t+t^2} = \\frac{1-t}{1-t^3}``, and the factor ``1 - t``."""
    j = next(i for i, c in enumerate(d) if c)
    rest = d[j:]
    base = poly.squarefree(rest)
    m = poly.degree(rest) // poly.degree(base)
    found = cofactor(base)
    lead = rest[0] / base[0] ** m
    if found is None or poly.scale(poly.power(base, m), lead) != rest:
        return None
    whole, up = found
    top = poly.scale(poly.mul(n, poly.power(up, m)), 1 / lead)
    q = 1 / whole[-1] if abs(whole[-1]) < 1 else _Q1  # 8 - t^3, not 1 - \\frac{t^3}{8}
    q = abs(q)
    size = _content_of(up)
    line = ascending(poly.scale(whole, q), t)
    top = poly.scale(top, q**m)
    outside = _content_of(top)
    above = ascending(poly.scale(top, 1 / outside), t)
    whole_ = Frac(
        above if outside.numerator == 1 else mul(Int(outside.numerator), above),
        mul(
            *([Int(outside.denominator)] if outside.denominator != 1 else []),
            *([Pow(t, Int(j))] if j > 1 else [t] if j else []),
            line if m == 1 else Pow(line, Int(m)),
        ),
    )
    factor_ = ascending(poly.scale(up, 1 / size), t)
    return whole_, factor_ if m == 1 else Pow(factor_, Int(m))


def _content_of(p: poly.Poly) -> Fraction:
    whole = p[0]
    for c in p[1:]:
        whole = Fraction(gcd(whole.numerator, c.numerator), lcm(whole.denominator, c.denominator))
    return abs(whole)


def cofactor(p: poly.Poly) -> tuple[poly.Poly, poly.Poly] | None:
    """``(1 - g t^k, C)`` with ``p C = 1 - g t^k`` for the smallest ``k``."""
    for k in range(poly.degree(p) + 1, MAX_PERIOD + 1):
        power = (*[Fraction(0)] * k, _Q1)
        rest = poly.divide(power, p)[1]
        if poly.degree(rest) == 0 and rest:
            whole = poly.scale(poly.sub(power, rest), -1 / rest[0])
            return whole, poly.divide(whole, p)[0]
    return None


# -- logarithms ------------------------------------------------------------------------------------
def names_stage(e: Expr, t: Sym) -> Move | None:
    """``\\arccos t = \\frac{\\pi}{2} - \\arcsin t`` and the like."""
    for path, n in e.walk():
        if not isinstance(n, Apply) or n.free_of(t):
            continue
        after: Expr | None = None
        if n.fn == "arccos":
            after = add(Frac(PI, _TWO), Neg(Apply("arcsin", n.args)))
        elif n.fn == "arccot":  # \arctan\frac{1}{u}, which has the sign of u
            quarter: Expr = Frac(PI, _TWO)
            if _is_below_zero(n.args[0], t):
                quarter = Neg(quarter)
            after = add(quarter, Neg(Apply("arctan", n.args)))
        elif n.fn == "erfc":
            after = add(ONE, Neg(Apply("erf", n.args)))
        elif n.fn == "log" and n.args[0].free_of(t):
            after = Frac(Apply("ln", (n.args[1],)), Apply("ln", (n.args[0],)))
        if after is not None:
            move = _identity(n, after, "taylor.names", "taylor-names")
            return replace(move, after=e.replace_at(path, after))
    return None


def _is_below_zero(u: Expr, t: Sym) -> bool:
    """``u`` is negative near ``t = 0``."""
    try:
        own = Expansion(t, ZERO, 4).of(u)
        return bool(own.c) and own.c[0].sign() < 0
    except (TooShortError, UndecidedError, UnsupportedError):
        return False


def logarithm_stage(e: Expr, t: Sym) -> Move | None:
    """``\\ln\\frac{1+t}{1-t} = \\ln(1+t) - \\ln(1-t)``."""
    for path, n in e.walk():
        if not (isinstance(n, Apply) and n.fn == "ln") or n.free_of(t):
            continue
        if line_of(n.args[0], t) is not None:
            continue
        after = _logarithms(n.args[0], t)
        if after is None or after == n:
            continue
        move = _identity(n, after, "taylor.logarithm", "taylor-logarithm")
        return replace(move, after=e.replace_at(path, after))
    return None


def _logarithms(g: Expr, t: Sym) -> Expr | None:
    numbers: list[Factor] = []
    logs: dict[Expr, Fraction] = {}
    exponents: list[Expr] = []
    negative = False
    for base, exp in flat(g):
        r = rational_value(exp)
        if base.free_of(t) and exp.free_of(t):
            numbers.append((base, exp))
            continue
        if base == E:
            exponents.append(exp)
            continue
        if r is None:
            return None
        inner = rational_of(base, t) if isinstance(base, Add) else None
        if inner is None:
            return None
        for p, s in ((inner[0], r), (inner[1], -r)):
            found = _positive_factors(p)
            if found is None:
                return None
            c, factors = found
            if c < 0:
                if r.denominator != 1:
                    return None
                negative ^= int(r) % 2 == 1
            if abs(c) != 1:
                numbers.append((num(abs(c)), num(s)))
            for q, times in factors:
                f = ascending(q, t)
                logs[f] = logs.get(f, Fraction(0)) + s * times
    if negative:
        numbers.append((Int(-1), ONE))
    c_expr = product(numbers) if numbers else ONE
    c_expr = constant(c_expr)
    front = rational_value(c_expr)
    value = mp_value(c_expr, {})
    if value is None or not value.real > 0:
        return None
    terms = [] if front == 1 else [Apply("ln", (c_expr if front is None else num(front),))]
    out: list[Expr] = [*terms, *exponents]
    for f, count in logs.items():
        if count:
            body = Apply("ln", (f,))
            size = abs(count)
            whole = body if size == 1 else mul(num(size), body)
            out.append(Neg(whole) if count < 0 else whole)
    return add(*out) if out else Int(0)


def _positive_factors(p: poly.Poly) -> tuple[Fraction, list[tuple[poly.Poly, int]]] | None:
    """``p = c \\prod q_i^{e_i}`` with factors ``q_i = a + b t^k`` that are
    positive for ``t = 0``; ``e_i`` may be negative: ``1 + t + t^2 =
    \\frac{1-t^3}{1-t}``."""
    if poly.degree(p) == 0:
        return p[0], []
    line = sum(1 for c in p if c) == 2 and p[0]
    if line:
        s = 1 if p[0] > 0 else -1
        return Fraction(s), [(poly.scale(p, Fraction(s)), 1)]
    if not p[0]:
        return None
    found = factor(p)
    if found is None:
        up = cofactor(p)
        if up is None or poly.degree(up[1]) >= poly.degree(p):
            return None  # nothing is gained for 2 + 2t + t^2 = \frac{4 + t^4}{2 - 2t + t^2}
        rest = _positive_factors(up[1])
        if rest is None:
            return None
        return 1 / rest[0], [(up[0], 1), *((q, -k) for q, k in rest[1])]
    c, factors = found
    out: list[tuple[poly.Poly, int]] = []
    for f in factors:
        q = f.p
        if q[0] < 0:
            q = poly.scale(q, Fraction(-1))
            c = -c if f.multiplicity % 2 else c
        if poly.degree(q) == 2 and q[1]:
            up = cofactor(q)
            if up is None or poly.degree(up[1]) >= poly.degree(q):
                return None
            rest = _positive_factors(up[1])
            if rest is None or rest[0] < 0:
                return None
            c /= rest[0] ** f.multiplicity
            out.append((up[0], f.multiplicity))
            out += [(u, -k * f.multiplicity) for u, k in rest[1]]
        else:
            out.append((q, f.multiplicity))
    return c, out


# -- sines and cosines -----------------------------------------------------------------------------
_WAVES: Final = ("sin", "cos")
_HYPERBOLIC: Final = ("sinh", "cosh")

Wave = tuple[Fraction, str, Expr]
"""``c \\cdot f(angle)``."""


def product_stage(e: Expr, t: Sym) -> Move | None:
    """``\\sin^2 t = \\frac{1 - \\cos 2t}{2}``, and ``e^t \\cosh t =
    \\frac{e^{2t} + 1}{2}``."""
    parts = flats(e, t)
    if parts is None:
        return None
    out: list[Flat] = []
    identities: dict[Expr, Expr] = {}
    for f in parts:
        waves = [g for g in f.others if _is_wave(g, (*_WAVES, *_HYPERBOLIC), t)]
        times = sum(int(rational_value(x) or 0) for _, x in waves)
        lifted = [g for g in f.others if g[0] == E]
        turned = any(_is_wave(g, _HYPERBOLIC, t) for g in waves)
        if times < 2 and not (turned and lifted):
            out.append(f)
            continue
        used = [*(lifted if turned else []), *waves]
        found = _linear(used)
        if found is None:
            return None
        rest = tuple(g for g in f.others if g not in used)
        before = product(used)
        identities[before] = _waves_written(found)
        for c, fn, angle in found:
            whole = constant(mul(num(c), f.c))
            if fn == "one":
                out.append(Flat(whole, f.m, rest))
            elif fn == "exp":
                out.append(Flat(whole, f.m, (*rest, (E, angle))))
            else:
                out.append(Flat(whole, f.m, (*rest, (Apply(fn, (angle,)), ONE))))
    if not identities:
        return None
    params: dict[str, Param] = {"identity": Eq(*next(iter(identities.items())))}
    return Move(_sum(out, t), "taylor.product_to_sum", "taylor-product-to-sum", params)


def _is_wave(g: Factor, names: tuple[str, ...], t: Sym) -> bool:
    r = rational_value(g[1])
    return (
        isinstance(g[0], Apply)
        and g[0].fn in names
        and not g[0].free_of(t)
        and r is not None
        and r.denominator == 1
        and 1 <= r <= MAX_POWER
    )


def _linear(factors: list[Factor]) -> list[Wave] | None:
    """The product as a sum of single functions."""
    out: list[Wave] = [(_Q1, "one", Int(0))]
    for base, exp in factors:
        if base == E:
            out = [w for a in out for w in _times(a, "exp", exp)]
            continue
        assert isinstance(base, Apply)
        for _ in range(int(rational_value(exp) or 0)):
            made = [_times(a, base.fn, base.args[0]) for a in out]
            if any(not m for m in made):
                return None
            out = _collected([w for m in made for w in m])
    return _collected(out)


def _times(a: Wave, fn: str, y: Expr) -> list[Wave]:
    c, f, x = a
    if f == "one":
        return [(c, fn, y)]
    if fn == "one":
        return [a]
    up, down = forms.combined(add(x, y)), forms.combined(add(x, Neg(y)))
    h = c * _HALF
    if f == "exp" and fn == "exp":
        return [(c, "exp", up)]
    if fn == "exp":
        return _times((c, "exp", y), f, x)
    if f == "exp":
        two = [(h, "exp", up), (h if fn == "cosh" else -h, "exp", down)]
        return two if fn in _HYPERBOLIC else []
    pair = (f, fn)
    table: dict[tuple[str, str], list[Wave]] = {
        ("sin", "sin"): [(h, "cos", down), (-h, "cos", up)],
        ("cos", "cos"): [(h, "cos", down), (h, "cos", up)],
        ("sin", "cos"): [(h, "sin", up), (h, "sin", down)],
        ("cos", "sin"): [(h, "sin", up), (-h, "sin", down)],
        ("sinh", "sinh"): [(h, "cosh", up), (-h, "cosh", down)],
        ("cosh", "cosh"): [(h, "cosh", up), (h, "cosh", down)],
        ("sinh", "cosh"): [(h, "sinh", up), (h, "sinh", down)],
        ("cosh", "sinh"): [(h, "sinh", up), (-h, "sinh", down)],
    }
    return table.get(pair, [])


def _collected(waves: list[Wave]) -> list[Wave]:
    total: dict[tuple[str, Expr], Fraction] = {}
    for size, fn, x in waves:
        turned = is_negative(x) and fn != "exp"
        y = minus(x) if turned else x
        c = -size if turned and fn in ("sin", "sinh") else size
        nothing = rational_value(y) == 0 and fn != "one"
        if nothing and fn in ("sin", "sinh"):
            continue
        key = ("one" if nothing else fn, y)
        total[key] = total.get(key, Fraction(0)) + c
    return [(c, fn, x) for (fn, x), c in total.items() if c]


def _waves_written(waves: list[Wave]) -> Expr:
    terms = []
    for c, fn, x in waves:
        body: Expr = ONE if fn == "one" else Pow(E, x) if fn == "exp" else Apply(fn, (x,))
        size = abs(c)
        top = (
            body
            if size.numerator == 1
            else mul(Int(size.numerator), body)
            if fn != "one"
            else (Int(size.numerator))
        )
        whole = top if size.denominator == 1 else Frac(top, Int(size.denominator))
        terms.append(Neg(whole) if c < 0 else whole)
    return add(*terms)


def angle_stage(e: Expr, t: Sym) -> Move | None:
    """``\\sin(t + \\frac{\\pi}{4}) = \\sin\\frac{\\pi}{4} \\cos t + \\cos
    \\frac{\\pi}{4} \\sin t``."""
    parts = flats(e, t)
    if parts is None:
        return None
    out: list[Flat] = []
    identity: Eq | None = None
    for f in parts:
        place = next(
            (
                i
                for i, (g, x) in enumerate(f.others)
                if isinstance(g, Apply)
                and g.fn in (*_WAVES, *_HYPERBOLIC)
                and x == ONE
                and (line := line_of(g.args[0], t)) is not None
                and rational_value(line[0]) != 0
            ),
            None,
        )
        if place is None:
            out.append(f)
            continue
        g = f.others[place][0]
        assert isinstance(g, Apply)
        c, b, k = line_of(g.args[0], t) or (Int(0), ONE, 1)
        if is_negative(b):  # \\cos(1 - t) = \\cos(t - 1)
            c, b = minus(c), minus(b)
            flipped = g.fn in ("sin", "sinh")
        else:
            flipped = False
        rest = (*f.others[:place], *f.others[place + 1 :])
        moving = _monomial(b, k, t)
        made = _angle_sum(g.fn, c, moving)
        if flipped:
            made = [(minus(v), fn) for v, fn in made]
        if identity is None:
            formula = _angle_formula(g.fn, c, moving)
            identity = Eq(Apply(g.fn, (add(moving, c),)) if flipped else g, formula)
        for value, fn in made:
            if rational_value(value) == 0:
                continue
            front = constant(mul(f.c, value))
            out.append(Flat(front, f.m, (*rest, (Apply(fn, (moving,)), ONE))))
    if identity is None:
        return None
    return Move(_sum(out, t), "taylor.angle_sum", "taylor-angle-sum", {"identity": identity})


def _angle_sum(fn: str, c: Expr, x: Expr) -> list[tuple[Expr, str]]:
    """The factors of ``f(x)`` and of its partner in ``fn(c + x)``."""
    up, right = ("sin", "cos") if fn in _WAVES else ("sinh", "cosh")
    size = minus(c) if is_negative(c) else c
    s, r = constant(Apply(up, (size,))), constant(Apply(right, (size,)))
    if is_negative(c):
        s = minus(s)
    if fn == up:
        return [(r, up), (s, right)]
    return [(r, right), (s if fn == "cosh" else minus(s), up)]


def _angle_formula(fn: str, c: Expr, x: Expr) -> Expr:
    up, right = ("sin", "cos") if fn in _WAVES else ("sinh", "cosh")

    def f(name: str, y: Expr) -> Expr:
        return Apply(name, (y,))

    lower = is_negative(c)
    c = minus(c) if lower else c
    first, second = (up, right) if fn == up else (right, up)
    # \\sin(x \\pm c) = \\sin x \\cos c \\pm \\cos x \\sin c
    tail = mul(f(second, x), f(up, c))
    plus = (fn != "cos") != lower
    return add(mul(f(first, x), f(right, c)), tail if plus else Neg(tail))


def _monomial(b: Expr, k: int, t: Sym) -> Expr:
    return Flat(b, k, ()).written(t)


# -- the form of the table -------------------------------------------------------------------------
def form_stage(e: Expr, t: Sym) -> Move | None:
    """``\\frac{1}{2+t} = \\frac{1}{2} \\cdot \\frac{1}{1 - (-\\frac{t}{2})}``,
    ``e^{1+t} = e \\cdot e^t`` and ``\\ln(2+t) = \\ln 2 + \\ln(1 +
    \\frac{t}{2})``."""
    parts = flats(e, t)
    if parts is None or all(_as_written(f, t) is not None for f in parts):
        return None
    out: list[Flat] = []
    for f in parts:
        if _as_written(f, t) is not None:
            out.append(f)
            continue
        made = _formed(f, t)
        if made is None:
            return None
        out += made
    after = _sum(out, t)
    return None if after == e else Move(after, "taylor.form", "taylor-form", {})


def _formed(f: Flat, t: Sym) -> list[Flat] | None:
    if len(f.others) != 1:
        return None
    base, exp = f.others[0]
    r = rational_value(exp)
    if base == E:
        line = line_of(exp, t)
        if line is None:
            return None
        c, b, k = line
        front = constant(mul(f.c, Pow(E, c)))
        return [Flat(front, f.m, ((E, _monomial(b, k, t)),))]
    if base.free_of(t):  # 2^{3t} = e^{3t \ln 2}
        line = line_of(exp, t)
        if line is None:
            return None
        c, b, k = line
        front = f.c if rational_value(c) == 0 else constant(mul(f.c, Pow(base, c)))
        inner = constant(mul(b, Apply("ln", (base,))))
        return [Flat(front, f.m, ((E, _monomial(inner, k, t)),))]
    if isinstance(base, Apply) and base.fn == "ln" and r == 1:
        line = line_of(base.args[0], t)
        if line is None or not _is_positive(line[0]):
            return None
        c, b, k = line
        inside = add(ONE, _monomial(constant(Frac(b, c)), k, t))
        value = constant(mul(f.c, Apply("ln", (c,))))
        return [Flat(value, f.m, ()), Flat(f.c, f.m, ((Apply("ln", (inside,)), ONE),))]
    if isinstance(base, Add) and r is not None:
        line = line_of(base, t)
        if line is None or rational_value(line[0]) == 0:
            return None
        c, b, k = line
        if r.denominator != 1 and not _is_positive(c):
            return None
        front = constant(mul(f.c, Pow(c, num(r))))
        whole = add(ONE, _monomial(constant(Frac(b, c)), k, t))
        return [Flat(front, f.m, ((whole, num(r)),))]
    return None


def _is_positive(c: Expr) -> bool:
    v = mp_value(c, {})
    return v is not None and v.imag == 0 and v.real > 0


Stage = Callable[[Expr, Sym], Move | None]
_STAGES: Final[tuple[Stage, ...]] = (
    names_stage,
    logarithm_stage,
    rational_stage,
    expand_stage,
    join_stage,
    product_stage,
    angle_stage,
    form_stage,
)

__all__ = [
    "KNOWN",
    "Flat",
    "Written",
    "flats",
    "function",
    "read_terms",
    "standard_form",
]
