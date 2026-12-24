r"""Sums over the same places, put in another order (ADR-0019 §6, P5.8).

Three rewritings of finite sums do not change any term, only how the places are
listed. They are proven from the bounds alone:

* **Another order of two sums.** ``\sum_{i=a}^{b} \sum_{j=i+s}^{b+s}`` and
  ``\sum_{j=a+s}^{b+s} \sum_{i=a}^{j-s}`` go through the same pairs ``(i, j)``:
  those with ``a \le i`` and ``i + s \le j \le b + s``. The first or the last
  inner sum may be empty.
* **A cut.** ``\sum_{k=a}^{b} t = \sum_{k=a}^{c} t + \sum_{k=c+1}^{b} t`` when
  ``a - 1 \le c \le b``.
* **Known signs.** ``|k - n|`` is ``n - k`` in a sum up to ``k = n``: a
  linear expression that is not positive at the first and the last index is not
  positive between them.

An inequality ``u \ge 0`` between bounds follows from the conditions when ``u`` is a
sum of them with positive factors and a number that is not negative.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from fractions import Fraction
from typing import Final

from incal.algebra.factorials import COMBINED, difference
from incal.algebra.terms import expand, normalize, read_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, neg, sub
from incal.ir.nodes import Add, Apply, Expr, Ge, Gt, Int, Le, Lt, Sum, Sym
from incal.ir.subst import substitute

Compare = Callable[[Expr, Expr], Verification]
Line = dict[Sym | None, Fraction]
"""A linear expression: the factor of each letter, and the number at ``None``."""

MAX_USED: Final = 3
"""Conditions that are added up for one inequality."""


def same_places(
    a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    """The proof that ``a`` and ``b`` add the same terms."""
    if _swapped(a, b) or _swapped(b, a):
        return Verification(VStatus.PASSED, "the same pairs of indices in another order")
    if _cut(a, b, conditions) or _cut(b, a, conditions):
        return Verification(VStatus.PASSED, "the same terms in consecutive parts")
    return _with_signs(a, b, compare, conditions)


# -- two sums in the other order ------------------------------------------------------------
def in_other_order(s: Sum) -> Sum | None:
    """The double sum ``s`` with its two sums exchanged, when an inner bound
    is the outer index plus a number and the other inner bound fits to it."""
    inner = s.expr
    if s.is_infinite or not isinstance(inner, Sum) or inner.is_infinite:
        return None
    i, j = s.var, inner.var
    if any(not e.free_of(j) for e in (s.lower, s.upper)):
        return None
    below, above = difference(inner.lower, i), difference(inner.upper, i)
    if below is not None and inner.upper.free_of(i):
        if difference(add(s.upper, Int(below)), inner.upper) not in (0, 1):
            return None
        first = Sum(inner.expr, i, s.lower, _moved(j, -below))
        return Sum(first, j, _moved(s.lower, below), inner.upper)
    if above is not None and inner.lower.free_of(i):
        if difference(inner.lower, add(s.lower, Int(above))) not in (0, 1):
            return None
        first = Sum(inner.expr, i, _moved(j, -above), s.upper)
        return Sum(first, j, inner.lower, _moved(s.upper, above))
    return None


def _moved(e: Expr, by: int) -> Expr:
    return normalize(add(e, Int(by)), COMBINED) if by else e


def _swapped(a: Expr, b: Expr) -> bool:
    if not isinstance(a, Sum) or not isinstance(b, Sum) or not isinstance(b.expr, Sum):
        return False
    other = in_other_order(a)
    if other is None or not isinstance(other.expr, Sum):
        return False
    return (
        (other.var, other.expr.var) == (b.var, b.expr.var)
        and other.expr.expr == b.expr.expr
        and _same_bounds(other, b)
        and _same_bounds(other.expr, b.expr)
    )


def _same_bounds(a: Sum, b: Sum) -> bool:
    return difference(a.lower, b.lower) == 0 and difference(a.upper, b.upper) == 0


# -- one sum cut into parts -----------------------------------------------------------------
def _cut(a: Expr, b: Expr, conditions: tuple[Expr, ...]) -> bool:
    """``b`` is a sum of consecutive parts of ``a``."""
    if not isinstance(a, Sum) or a.is_infinite or not isinstance(b, Add):
        return False
    parts = [p for p in b.terms if isinstance(p, Sum)]
    if len(parts) != len(b.terms) or any((p.expr, p.var) != (a.expr, a.var) for p in parts):
        return False
    known = [*map(_line, _facts(conditions)), _line(sub(a.upper, a.lower))]
    start = a.lower
    for p in parts:
        after = add(p.upper, Int(1))
        if difference(p.lower, start) != 0 or not _follows(_line(sub(after, start)), known):
            return False
        start = after
    return difference(parts[-1].upper, a.upper) == 0


# -- absolute values --------------------------------------------------------------------------
def signs_in(s: Sum, conditions: tuple[Expr, ...]) -> dict[Expr, Expr]:
    """The absolute values in the terms of ``s`` whose argument keeps its sign
    from the first index to the last one, with what they are."""
    found: dict[Expr, Expr] = {}
    known = [*map(_line, _facts(conditions)), _line(sub(s.upper, s.lower))]
    for _, e in s.expr.walk():
        if not (isinstance(e, Apply) and e.fn == "abs") or e.free_of(s.var) or e in found:
            continue
        u = e.args[0]
        for value in (u, neg(u)):
            ends = [_line(substitute(value, {s.var: at})) for at in (s.lower, s.upper)]
            if _line(u) is not None and all(_follows(v, known) for v in ends):
                found[e] = normalize(expand(value), COMBINED)
                break
    return found


def _with_signs(
    a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    if not isinstance(a, Sum) or not isinstance(b, Sum) or a.is_infinite or a.var != b.var:
        return None
    if not _same_bounds(a, b):
        return None
    known = signs_in(a, conditions)
    if not known:
        return None
    after = substitute(a.expr, known)
    if normalize(after, COMBINED) == normalize(b.expr, COMBINED):
        return Verification(VStatus.PASSED, "the signs at the first and the last index")
    v = compare(after, b.expr)
    if v.status not in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return Verification(v.status, f"the signs at the first and the last index; {v.method}")


# -- inequalities between bounds --------------------------------------------------------------
def not_negative(e: Expr, conditions: tuple[Expr, ...]) -> bool:
    """``e \\ge 0`` follows from the linear conditions."""
    return _follows(_line(e), [_line(f) for f in _facts(conditions)])


def _facts(conditions: tuple[Expr, ...]) -> Iterator[Expr]:
    """Expressions that are not negative; the letters are whole numbers."""
    for c in conditions:
        if isinstance(c, (Ge, Gt)):
            yield sub(c.lhs, c.rhs)
        elif isinstance(c, (Le, Lt)):
            yield sub(c.rhs, c.lhs)


def _line(e: Expr) -> Line | None:
    out: Line = {}
    for t in read_sum(expand(e), COMBINED):
        if not t.factors:
            out[None] = out.get(None, Fraction(0)) + t.coef
        elif len(t.factors) == 1 and isinstance(t.factors[0][0], Sym) and t.factors[0][1] == 1:
            s = t.factors[0][0]
            out[s] = out.get(s, Fraction(0)) + t.coef
        else:
            return None
    return {s: v for s, v in out.items() if v}


def _follows(u: Line | None, known: list[Line | None], most: int = MAX_USED) -> bool:
    """``u \\ge 0`` from ``g \\ge 0`` for each ``g`` of ``known``."""
    if u is None:
        return False
    letters = [s for s in u if s is not None]
    if not letters:
        return u.get(None, Fraction(0)) >= 0
    if not most:
        return False
    s = letters[0]
    for g in known:
        if g is None or s not in g or g[s] * u[s] < 0:
            continue
        times = u[s] / g[s]
        rest = {x: u.get(x, Fraction(0)) - times * g.get(x, Fraction(0)) for x in (*u, *g)}
        if _follows({x: v for x, v in rest.items() if v}, known, most - 1):
            return True
    return False


def slope_of(e: Expr, k: Sym) -> Fraction | None:
    """The factor of ``k`` in a linear expression with whole factors."""
    found = _line(e)
    if found is None or any(v.denominator != 1 for v in found.values()):
        return None
    return found.get(k, Fraction(0))
