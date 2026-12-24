r"""Taylor polynomials of rational functions by long division, beginning with
the lowest powers: ``\frac{1}{1+x+x^3} = 1 - x + x^2 - 2x^3 + \cdots``.

Every line takes the next term times the denominator away from what is left, so
that its lowest power disappears. When no power up to ``(x-a)^n`` is left, the
terms make up ``T_n``. The derivatives of such a function are much longer.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Final

from incal.algebra import poly
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul
from incal.ir.nodes import Add, Eq, Expr, Frac, Int, Meta, Neg, Table
from incal.solvers.analysis.chart import one_fraction
from incal.solvers.sums.common import Chain
from incal.solvers.taylor.derivatives import polynomial_call, statement
from incal.solvers.taylor.series import Setting
from incal.solvers.taylor.table import ascending
from incal.verify.polynomial import read_polynomial

MAX_SIZE: Final = 12
"""The highest power in the numerator and the denominator."""
_PLAIN: Final = Meta(hints=("plain",))


def by_division(s: Setting, n: int) -> Derivation | None:
    """The steps from ``f`` to ``T_n(x)`` for a quotient of polynomials with
    rational coefficients."""
    read = _read(s)
    if read is None:
        return None
    top, below = read
    power = s.power
    written = Frac(_in_order(top, power), _in_order(below, power))
    chain = Chain(s.f)
    params: dict[str, Param] = {"n": Int(n), "power": power, "call": polynomial_call(s, n)}
    chain.go(written, "taylor.sort", "taylor-rational", params)
    lines, quotient = _lines(top, below, n, power)
    if not lines:
        return None  # no power up to n in the numerator: T_n = 0
    result = Eq(polynomial_call(s, n), _in_order(poly.trim(quotient), power))
    params |= {"below": written.den}
    steps = (
        *chain.steps,
        statement(
            "taylor.division",
            "taylor-division",
            chain.current,
            Table((lines[0],), tuple((e,) for e in lines[1:]), _PLAIN)
            if len(lines) > 1
            else lines[0],
            params,
        ),
        statement("taylor.combine", "taylor-division-result", chain.current, result, params),
    )
    return Derivation(s.f, result, steps, float(len(steps)))


def _in_order(p: poly.Poly, power: Expr) -> Expr:
    """``-11 + 7x - 3x^5``: the first term is the one to divide."""
    return ascending(p, power, sorted_=True)


def _read(s: Setting) -> tuple[poly.Poly, poly.Poly] | None:
    """The numerator and the denominator in powers of ``x - a``, without a
    common power."""
    g = s.centred()
    whole = one_fraction(g, s.letter) if isinstance(g, Add) else g
    if isinstance(whole, Neg) and isinstance(whole.arg, Frac):
        whole = Frac(Neg(whole.arg.num), whole.arg.den)
    if not isinstance(whole, Frac):
        return None
    top, below = read_polynomial(whole.num, s.letter), read_polynomial(whole.den, s.letter)
    if not top or not below or not below[0] or max(len(top), len(below)) > MAX_SIZE + 1:
        return None
    return top, below


def _lines(
    top: poly.Poly, below: poly.Poly, n: int, power: Expr
) -> tuple[list[Expr], list[Fraction]]:
    """``1 - (1 + x + x^3) = -x - x^3``, …, and the coefficients."""
    q = _in_order(below, power)
    left = top
    lines: list[Expr] = []
    found = [Fraction(0)] * (n + 1)
    for k in range(n + 1):
        c = left[k] / below[0] if k < len(left) else Fraction(0)
        if not c:
            continue
        found[k] = c
        term = tuple([Fraction(0)] * k + [c])
        after = poly.sub(left, poly.mul(term, below))
        size = _in_order(tuple([Fraction(0)] * k + [abs(c)]), power)
        taken = mul(size, q) if size != Int(1) else q
        before = _in_order(left, power)
        lines.append(
            Eq(add(before, taken if c < 0 else Neg(taken)), _in_order(after, power)),
        )
        left = after
    return lines, found


__all__ = ["by_division"]
