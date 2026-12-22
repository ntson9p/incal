r"""Two polynomial equations where an unknown can be eliminated (ADR-0017 §6).

When one unknown appears in both equations through the same terms, with
proportional coefficients (``x^2 + y^2 = 13`` and ``x^2 - y^2 = 5``: ``y``
only in ``y^2``), adding or subtracting multiples of the equations cancels
it, as for a linear system. The equation left has the other unknown alone;
the rest is as in substitution: it is solved, its values go back into the
first equation, and each case is finished.

The equations are read exactly as polynomials with rational coefficients
in the two unknowns, or with powers of the unknowns in denominators: in
``\frac{1}{x} + \frac{1}{y} = 5`` and ``\frac{1}{x} - \frac{1}{y} = 1``,
adding cancels ``\frac{1}{y}`` and leaves ``\frac{2}{x} = 6``. Nothing
else is tried.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.terms import expand, read_sum
from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.build import add, mul, num, sub
from incal.ir.nodes import Eq, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import is_polynomial
from incal.solvers.integral.common import EXPANDED, poly_expr
from incal.solvers.system.common import SystemSteps, items_of, no_solution, system, used
from incal.solvers.system.linear import elimination_text
from incal.solvers.system.substitution import finish

Monomial = tuple[int, ...]
Polynomial = dict[Monomial, Fraction]


def by_eliminating_powers(goal: Expr, unknowns: tuple[Sym, ...], ctx: Context) -> Derivation | None:
    """Eliminate an unknown that appears through the same terms in both
    equations, then finish by substitution."""
    items = items_of(goal)
    if len(items) != 2 or len(unknowns) != 2:
        return None
    read = [_polynomial(i, unknowns) for i in items]
    if None in read:
        read = [_polynomial(i, unknowns, reciprocals=True) for i in items]
    first, second = read
    if first is None or second is None:
        return None
    for k in (1, 0):  # the later unknown first: the first one is then solved for
        found = _combination(first, second, k)
        if found is None:
            continue
        m1, m2, opposite = found
        sign = 1 if opposite else -1
        combined = {
            m: m2 * second.get(m, Fraction(0)) + sign * m1 * first.get(m, Fraction(0))
            for m in sorted({*first, *second})
        }
        top = max((m for m, c in combined.items() if c != 0), default=None)
        reverse = not opposite and top is not None and combined[top] < 0
        if reverse:
            combined = {m: -c for m, c in combined.items()}
        w = unknowns[1 - k]
        result = _univariate(combined, 1 - k, w)
        constant = [c for m, c in combined.items() if c != 0]
        if result is None and [m for m, c in combined.items() if c != 0] == [(0,) * len(unknowns)]:
            # both unknowns cancel and leave 0 = c with c != 0
            result = Eq(Int(0), num(-constant[0]))
        if result is None:
            continue
        s = SystemSteps(goal)
        key, params = elimination_text(
            items,
            (_times(items[0], m1), _times(items[1], m2)),
            multipliers=(m1, m2),
            opposite=opposite,
            u=unknowns[k],
            result=result,
            reason=False,
            reverse=reverse,
        )
        s.go(system([items[0], result]), "sys.eliminate", key, params)
        if not used(result, unknowns):
            s.go(
                no_solution(unknowns),
                "sys.contradiction",
                "sys-contradiction",
                {"i": 2, "equation": result},
            )
            return s.derivation()
        if finish(s, 1, w, unknowns, ctx):
            return s.derivation()
    return None


def _polynomial(
    e: Expr, unknowns: Sequence[Sym], *, reciprocals: bool = False
) -> Polynomial | None:
    """``lhs - rhs`` as a polynomial with rational coefficients; with
    ``reciprocals``, powers of the unknowns may also be negative
    (``\\frac{1}{x} + \\frac{1}{y} = 5``), each unknown alone in a
    denominator."""
    if not isinstance(e, Eq) or any(s not in unknowns for s in e.free_symbols()):
        return None
    if reciprocals:
        if not all(_reciprocals(side, unknowns) for side in (e.lhs, e.rhs)):
            return None
    elif not all(is_polynomial(side, u) for side in (e.lhs, e.rhs) for u in unknowns):
        return None
    index = {u: i for i, u in enumerate(unknowns)}
    out: Polynomial = {}
    for t in read_sum(expand(sub(e.lhs, e.rhs)), EXPANDED):
        powers = [0] * len(unknowns)
        for base, exp in t.factors:
            if not isinstance(base, Sym) or base not in index:
                return None
            if not isinstance(exp, Fraction) or exp.denominator != 1:
                return None
            if exp < 0 and not reciprocals:
                return None
            powers[index[base]] += int(exp)
        if sum(abs(d) for d in powers) > poly.MAX_DEGREE:
            return None
        key = tuple(powers)
        out[key] = out.get(key, Fraction(0)) + t.coef
    return {m: c for m, c in out.items() if c != 0}


def _reciprocals(e: Expr, unknowns: Sequence[Sym]) -> bool:
    """Every denominator of ``e`` with an unknown is a nonzero number times
    powers of unknowns (``2x``, ``y^2``), so expanding ``e`` keeps where it
    is defined: ``\\frac{x}{x}`` would not."""
    for _, n in e.walk():
        if not isinstance(n, Frac) or all(n.den.free_of(u) for u in unknowns):
            continue
        if not _monomial(n.den, unknowns) or not all(n.num.free_of(u) for u in unknowns):
            return False
    return True


def _monomial(e: Expr, unknowns: Sequence[Sym]) -> bool:
    """``e`` is a nonzero number times powers of unknowns (``2x``, ``y^2``)."""
    factors = e.factors if isinstance(e, Mul) else (e,)
    for factor in factors:
        power = isinstance(factor, Pow) and isinstance(factor.exp, Int) and factor.exp.value >= 1
        f = factor.base if power and isinstance(factor, Pow) else factor
        if not (isinstance(f, Sym) and f in unknowns) and not rational_value(f):
            return False
    return True


def _combination(
    first: Polynomial, second: Polynomial, k: int
) -> tuple[Fraction, Fraction, bool] | None:
    """Whole multipliers ``m1``, ``m2`` and whether to add, so that ``m2``
    times the second plus or minus ``m1`` times the first has no term with
    unknown ``k``; ``None`` when the terms with it are not proportional (or
    the system is linear: the linear methods are better)."""
    with_k = [m for m in sorted({*first, *second}) if m[k] != 0]
    if not with_k or all(min(m) >= 0 and sum(m) <= 1 for m in (*first, *second)):
        return None
    if any(first.get(m, 0) == 0 or second.get(m, 0) == 0 for m in with_k):
        return None
    ratio = second[with_k[0]] / first[with_k[0]]
    if any(second[m] / first[m] != ratio for m in with_k):
        return None
    a, b = first[with_k[0]], second[with_k[0]]
    # whole multipliers: m2 * b = m1 * a in size
    a_whole = abs(a) * math.lcm(a.denominator, b.denominator)
    b_whole = abs(b) * math.lcm(a.denominator, b.denominator)
    g = math.lcm(int(a_whole), int(b_whole))
    return Fraction(g) / a_whole, Fraction(g) / b_whole, (a > 0) != (b > 0)


def _univariate(p: Polynomial, j: int, w: Sym) -> Eq | None:
    """``p = 0`` as an equation in unknown ``j`` alone: the terms with it on
    the left, the number on the right; ``None`` when ``p`` has another
    unknown or none."""
    coefficients: dict[int, Fraction] = {}
    for m, c in p.items():
        if c == 0:
            continue
        if any(e for i, e in enumerate(m) if i != j):
            return None
        coefficients[m[j]] = coefficients.get(m[j], Fraction(0)) + c
    if not any(d != 0 for d, c in coefficients.items() if c != 0):
        return None
    constant = coefficients.pop(0, Fraction(0))
    if min(coefficients) > 0:
        top = max(coefficients)
        full = [coefficients.get(d, Fraction(0)) for d in range(top + 1)]
        return Eq(poly_expr((Fraction(0), *full[1:]), w), num(-constant))
    terms: list[Expr] = []
    for d in sorted(coefficients, reverse=True):  # x, then \frac{1}{x}, then \frac{1}{x^2}
        c = coefficients[d]
        if c == 0:
            continue
        size = abs(c)
        if d > 0:
            power: Expr = w if d == 1 else Pow(w, Int(d))
            body = power if size == 1 else mul(num(size), power)
        else:
            power = w if d == -1 else Pow(w, Int(-d))
            bottom = power if size.denominator == 1 else mul(Int(size.denominator), power)
            body = Frac(Int(size.numerator), bottom)
        terms.append(body if c > 0 else Neg(body))
    return Eq(add(*terms), num(-constant))


def _times(e: Expr, m: Fraction) -> Expr:
    """The equation ``e`` multiplied by ``m``, each side multiplied out."""
    if m == 1 or not isinstance(e, Eq):
        return e
    return Eq(expand(mul(num(m), e.lhs)), expand(mul(num(m), e.rhs)))
