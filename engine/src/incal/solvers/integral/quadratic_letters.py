r"""``\int \frac{dx}{ax^2 + bx + c}`` with letters: completing the square (docs/06 §2).

``4a(ax^2 + bx + c) = (2ax + b)^2 + 4ac - b^2`` has no fractions; for ``a = 1`` and ``b = 2h``
it is ``(x + h)^2 + c - h^2``. The integral of the new form is in the table
(:mod:`.table`): an arctangent or a logarithm, by the sign of the last part.

Where ``b^2 - 4ac`` is a square, ``a^2 - 2ab + b^2 = (a - b)^2``, it is written as one, so that
no root of it is needed. A denominator that is a product, ``(x - a)(x - b)`` or ``x(x + b)``, is
left to partial fractions."""

from __future__ import annotations

from collections.abc import Iterator

from incal.algebra.terms import expand, read_sum, write_sum
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Integral, Pow, Rat, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import constant_coefficients, depends, rational, tidy
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search
from incal.solvers.integral.table import is_not_zero, opposite, whole_root


def _complete_square(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    if not isinstance(f, Frac) or depends(f.num, x) or not isinstance(f.den, Add):
        return
    if _is_completed(f.den, x):
        return
    found = constant_coefficients(f.den, x)
    if found is None or len(found) != 3 or not _in_letters(found):
        return
    c, b, a = (_worked(e) for e in found)
    if rational(b) == 0 or rational(c) == 0 or rational(f.num) == 0:
        return
    half = tidy(Frac(b, Int(2)))
    if rational(a) == 1 and not any(isinstance(n, (Frac, Rat)) for _, n in half.walk()):
        line, four = tidy(add(x, half)), num(1)
        rest = _worked(sub(c, Pow(half, Int(2))))
        above = f.num
    else:
        line, four = tidy(add(mul(num(2), a, x), b)), tidy(mul(num(4), a))
        rest = _worked(sub(mul(num(4), a, c), Pow(b, Int(2))))
        above = tidy(mul(four, f.num))
    square: Expr = Pow(line, Int(2))
    done = square if rational(rest) == 0 else add(square, _as_square(rest))
    message = "int-complete-square" if four == Int(1) else "int-complete-square-letters"
    params: dict[str, Param] = {"q": f.den, "square": done, "four": four}
    new = Frac(above, done)
    d = rewritten(node, new, "int.complete_square", message, params, search, 0.8, is_not_zero(a))
    if d is not None:
        yield d


def _in_letters(coefficients: list[Expr]) -> bool:
    """Letters, and no functions of them: ``x^2 - 2x\\cos t + 1`` has other formulas."""
    return any(c.free_symbols() for c in coefficients) and not any(
        isinstance(n, Apply) for c in coefficients for _, n in c.walk()
    )


def _is_completed(e: Add, x: Sym) -> bool:
    """``(2x + b)^2 + 4c - b^2``"""
    moving = [t for t in e.terms if depends(t, x)]
    return len(moving) == 1 and any(isinstance(n, Pow) for _, n in moving[0].walk())


def _worked(e: Expr) -> Expr:
    """``4c - b^2``: worked out, a positive term first."""
    return write_sum(sorted(read_sum(expand(e)), key=lambda t: t.coef < 0))


def _as_square(rest: Expr) -> Expr:
    """``-(a - b)^2`` for ``4ab - (a + b)^2``, else as it is"""
    line = _line_of(rest)
    if line is not None:
        return Pow(line, Int(2))
    line = _line_of(opposite(rest))
    return rest if line is None else neg(Pow(line, Int(2)))


def _line_of(e: Expr) -> Expr | None:
    """``a - b`` for ``a^2 - 2ab + b^2``"""
    terms = read_sum(e)
    if len(terms) != 3:
        return None
    roots = [r for t in terms if (r := whole_root(write_sum([t]))) is not None]
    key = canonical_key(_worked(e))
    for i, one in enumerate(roots):
        for two in roots[i + 1 :]:
            for line in (sub(one, two), add(one, two)):
                if canonical_key(_worked(Pow(line, Int(2)))) == key:
                    return tidy(line)
    return None


METHODS = [Method("int.complete_square_letters", 0.8, _complete_square)]
