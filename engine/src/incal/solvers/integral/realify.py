"""Real forms of antiderivatives (docs/13 §3.5).

An antiderivative must be real wherever the integrand is real. Oracles
often answer ``\\ln x`` for ``\\int \\frac{dx}{x}`` (complex for ``x < 0``) or
``\\operatorname{arcosh} x`` for ``\\int \\frac{dx}{\\sqrt{x^2 - 1}}`` (complex for
``x < -1``); :func:`realify` rewrites those into forms that are real on
every real interval where the integrand is: ``\\ln|x|``,
``\\ln|x + \\sqrt{x^2 - 1}|``. The result is checked like any other answer.
"""

from __future__ import annotations

from incal.algebra.terms import is_positive
from incal.ir.build import add, sub
from incal.ir.nodes import Apply, Expr, Int, Pow, Root


def realify(e: Expr) -> Expr:
    """``e`` with logarithms of absolute values and the inverse hyperbolic
    cosine written as a logarithm."""
    kids = e.children()
    if kids:
        new = tuple(realify(k) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    if isinstance(e, Apply) and len(e.args) == 1:
        (u,) = e.args
        if e.fn == "ln" and not _absolute(u) and not is_positive(u):
            return Apply("ln", (Apply("abs", (u,)),))
        if e.fn == "arcosh":
            root = Root(sub(Pow(u, Int(2)), Int(1)), Int(2))
            return Apply("ln", (Apply("abs", (add(u, root),)),))
    return e


def _absolute(u: Expr) -> bool:
    return isinstance(u, Apply) and u.fn == "abs"
