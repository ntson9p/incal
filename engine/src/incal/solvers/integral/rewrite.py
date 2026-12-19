"""Rewriting the integrand into a form the table or the sum rule can finish
(docs/06 §2.4):

* ``int.rewrite_simplify``: simplify the integrand (``x^2\\sqrt{x} =
  x^{5/2}``, ``\\frac{\\sin x}{\\cos x} = \\tan x``, cancelling);
* ``int.expand``: multiply out (``(x + 1)^2 = x^2 + 2x + 1``) and split a
  fraction over a monomial (``\\frac{x^2 + 1}{x} = x + \\frac{1}{x}``);
* ``int.complete_square``: ``x^2 + 2x + 5 = (x + 1)^2 + 4`` in a denominator
  or under a square root, for the arctangent, arcsine and logarithm entries.
"""

from __future__ import annotations

from collections.abc import Iterator

from incal.algebra import poly
from incal.algebra.terms import Options, expand, normalize
from incal.core.steps import Derivation, Param
from incal.ir.build import add, mul, num
from incal.ir.nodes import Add, Expr, Frac, Int, Integral, Neg, Pow, Root, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import as_poly, depends, rewrite_step, tidy
from incal.solvers.integral.search import Method, Search
from incal.solvers.integral.table import sqrt_rational

CLEAN = Options(combine=True, cancel=True, identities=True)


def rewritten(  # noqa: PLR0917 - the parts of one rewrite
    node: Integral,
    g: Expr,
    rule_id: str,
    message: str,
    params: dict[str, Param],
    search: Search,
    cost: float,
) -> Derivation | None:
    """``\\int f\\,dx = \\int g\\,dx`` as a step, then ``\\int g\\,dx`` solved."""
    x = node.var
    after = Integral(g, x)
    shown: dict[str, Param] = {"f": node.expr, "g": g, **params}
    step = rewrite_step(rule_id, message, node, after, shown, cost=cost)
    rest = search.everything(after)
    if rest is None:
        return None
    return Derivation(node, step.after, (step,), cost).then(rest)


def _simplify(node: Integral, search: Search) -> Iterator[Derivation]:
    f = node.expr
    for opts in (Options(), CLEAN):
        g = normalize(f, opts)
        if g != f:
            d = rewritten(node, g, "int.rewrite_simplify", "int-rewrite-simplify", {}, search, 0.4)
            if d is not None:
                yield d
            return


def _expand(node: Integral, search: Search) -> Iterator[Derivation]:
    f = node.expr
    g = expand(f)
    if g != f and isinstance(g, Add) and canonical_key(g) != canonical_key(f):
        d = rewritten(node, g, "int.expand", "int-expand", {}, search, 0.6)
        if d is not None:
            yield d


# -- completing the square ------------------------------------------------------------------
def completed_square(q: Expr, x: Sym) -> Expr | None:
    """``ax^2 + bx + c`` (with ``b ≠ 0``) as ``±(sx + t)^2 + k`` when ``|a|``
    is a square, else ``a(x + t)^2 + k``; ``None`` for anything else."""
    if not _has_linear_term(q, x):
        return None
    p = as_poly(q, x)
    if p is None or poly.degree(p) != 2 or p[1] == 0:
        return None
    c, b, a = p
    k = c - b * b / (4 * a)
    s = sqrt_rational(abs(a))
    if s[1] == 1:  # |a| = s^2: (sx + b/(2s))^2 with the sign of a
        root = s[0]
        inner = tidy(add(mul(num(root), x), num(b / (2 * root * (1 if a > 0 else -1)))))
        square: Expr = Pow(inner, Int(2))
        if a < 0:
            square = Neg(square)
    else:
        inner = tidy(add(x, num(b / (2 * a))))
        square = mul(num(a), Pow(inner, Int(2)))
    if k == 0:
        return square
    terms = [num(k), square] if a < 0 else [square, num(k)]
    return add(*terms)


def _has_linear_term(q: Expr, x: Sym) -> bool:
    if not isinstance(q, Add):
        return False
    for t in q.terms:
        p = as_poly(t, x)
        if p is not None and poly.degree(p) == 1:
            return True
    return False


def _complete_square(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    for _, n in f.walk():
        target: Expr | None = None
        if isinstance(n, Frac) and depends(n.den, x):
            target = n.den.radicand if isinstance(n.den, Root) else n.den
        elif isinstance(n, Root):
            target = n.radicand
        if target is None:
            continue
        done = completed_square(target, x)
        if done is None:
            continue
        g = _replace_node(f, target, done)
        d = rewritten(
            node,
            g,
            "int.complete_square",
            "int-complete-square",
            {"q": target, "square": done},
            search,
            0.8,
        )
        if d is not None:
            yield d
        return


def _replace_node(e: Expr, old: Expr, new: Expr) -> Expr:
    key = canonical_key(old)

    def replace(n: Expr) -> Expr:
        if canonical_key(n) == key:
            return new
        kids = n.children()
        if not kids:
            return n
        out = tuple(replace(k) for k in kids)
        return n if out == kids else n.rebuild(out)

    return replace(e)


METHODS = [
    Method("int.rewrite_simplify", 0.4, _simplify),
    Method("int.expand", 0.6, _expand),
    Method("int.complete_square", 0.8, _complete_square),
]
