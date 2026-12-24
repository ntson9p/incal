r"""Powers over a row of Pascal's triangle with alternating signs (ADR-0019 §6, P5.8).

``\Delta q(k) = q(k+1) - q(k)`` lowers the degree of a polynomial ``q`` by one, and the
leading coefficient ``c`` of a polynomial of degree ``d`` becomes ``d c``. So the difference
taken ``n`` times,

``\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k} q(k)``,

is ``n!\,c`` for a polynomial ``c k^n + \dots`` of degree at most ``n``. This gives the
value of the sum for ``q(k) = (\alpha k + \beta)^n`` and ``(\alpha k + \beta)^{n-1}`` when
``\alpha`` and ``\beta`` do not have the index in them. No recurrence with a fixed number of
terms holds for such a sum, because the exponent grows with ``n``.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.algebra.factorials import COMBINED, difference
from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, num
from incal.ir.nodes import Apply, Expr, Int, Pow, Sum, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.verify.evaluate import exact_value
from incal.verify.polynomial import read_polynomial
from incal.verify.telescoping import least_value_of

Compare = Callable[[Expr, Expr], Verification]


@dataclass(frozen=True)
class RowPower:
    """``front \\cdot (-1)^{k + turn} \\binom{n}{k} (slope\\,k + rest)^{n - gap}``"""

    n: Expr
    front: Expr
    turn: Expr
    slope: Expr
    rest: Expr
    gap: int

    @property
    def value(self) -> Expr:
        """The sum over the whole row, from ``k = 0`` to ``n``."""
        if self.gap:
            return Int(0)
        q = rational_value(self.slope)
        minus = q is not None and q < 0
        size = num(-q) if q is not None and minus else self.slope
        sign = _sign(add(self.n, self.turn, self.n if minus else Int(0)))
        if sign == Pow(Int(-1), self.n) and q is not None and abs(q) != 1:
            sign, size = Int(1), num(-abs(q))
        power = [] if size == Int(1) else [Pow(size, self.n)]
        parts = [self.front, sign, *power, Apply("factorial", (self.n,))]
        kept = [p for p in parts if p != Int(1)]
        return mul(*kept)


def read_row(op: Sum) -> RowPower | None:
    """The term of ``op`` in this form; its bounds are not looked at."""
    k = op.var
    terms = read_sum(op.expr, Options())
    if len(terms) != 1:
        return None
    n: Expr | None = None
    power: tuple[Expr, Expr] | None = None
    turn: Expr | None = None
    front = []
    for base, exp in terms[0].factors:
        written = num(exp) if isinstance(exp, Fraction) else exp
        if base.free_of(k) and written.free_of(k):
            front.append((base, exp))
        elif isinstance(base, Apply) and base.fn == "binomial":
            if n is not None or exp != 1 or base.args[1] != k or not base.args[0].free_of(k):
                return None
            n = base.args[0]
        elif rational_value(base) == -1:
            found = _linear(written, k)
            if found is None or turn is not None:
                return None
            slope = rational_value(found[0])
            if slope is None or slope.denominator != 1 or slope % 2 == 0:
                return None
            turn = found[1]
        elif written.free_of(k) and power is None:
            power = (base, written)
        else:
            return None
    if n is None or power is None or turn is None:
        return None
    line, gap = _linear(power[0], k), difference(n, power[1])
    if line is None or gap is None or gap < 0:
        return None
    return RowPower(n, write_sum([Term(terms[0].coef, tuple(front))]), turn, *line, gap)


def over_a_row(
    a: Expr, b: Expr, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    """The proof that a sum of this kind has the value on the other side."""
    for one, other in ((a, b), (b, a)):
        if not isinstance(one, Sum) or one.lower != Int(0):
            continue
        row = read_row(one)
        if row is None or difference(row.n, one.upper) != 0:
            continue
        if not _holds_first(one, other, row, conditions):
            return None
        v = compare(row.value, other)
        if v.status in (VStatus.PASSED, VStatus.NUMERIC):
            return Verification(v.status, "the difference of a polynomial taken n times")
    return None


def _holds_first(s: Sum, value: Expr, row: RowPower, conditions: tuple[Expr, ...]) -> bool:
    """The theorem is about polynomials, so about exponents ``n - gap \\ge 1``. The
    places with a smaller one are added up one by one: those before that, or for a row
    that gets shorter (``\\binom{5-n}{k}``) the last ones."""
    letters = row.n.free_symbols()
    if len(letters) != 1:
        return False
    (n,) = letters
    line = read_polynomial(row.n, n)
    if line is None or len(line) != 2:
        return False
    for v in range(least_value_of(n, conditions), MAX_FIRST):
        at: dict[Expr, Expr] = {n: num(Fraction(v))}
        top = line[0] + line[1] * v
        if top > row.gap if line[1] > 0 else top < 0:
            return True
        if not 0 <= top <= row.gap:
            continue
        here = [substitute(e, at) for e in (s, value)]
        if any(free_letters(e) for e in here):
            return False
        x, y = (exact_value(e, {}) for e in here)
        if x is not None and x != y:
            return False
    return False


MAX_FIRST: Final = 60


def _linear(e: Expr, k: Sym) -> tuple[Expr, Expr] | None:
    """``(\\alpha, \\beta)`` for ``\\alpha k + \\beta``."""
    slope, rest = [], []
    for t in read_sum(expand(e), COMBINED):
        if write_sum([t]).free_of(k):
            rest.append(t)
            continue
        if (k, Fraction(1)) not in t.factors:
            return None
        others = tuple(f for f in t.factors if f != (k, Fraction(1)))
        part = Term(t.coef, others)
        if not write_sum([part]).free_of(k):
            return None
        slope.append(part)
    if not slope:
        return None
    return write_sum(slope), write_sum(rest) if rest else Int(0)


def _sign(e: Expr) -> Expr:
    """``(-1)^e`` for a whole number ``e``, without even parts of ``e``."""
    left = []
    for t in read_sum(expand(e), COMBINED):
        if t.coef.denominator != 1:
            left.append(t)
        elif t.coef % 2:
            left.append(Term(Fraction(1), t.factors))
    if not left:
        return Int(1)
    exponent = write_sum(left)
    return Int(-1) if exponent == Int(1) else Pow(Int(-1), exponent)
