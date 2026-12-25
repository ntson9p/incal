"""Rewriting the integrand into a form the table or the sum rule can finish
(docs/06 §2.4):

* ``int.rewrite_simplify``: simplify the integrand (``x^2\\sqrt{x} =
  x^{5/2}``, ``\\frac{\\sin x}{\\cos x} = \\tan x``, cancelling);
* ``int.expand``: multiply out (``(x + 1)^2 = x^2 + 2x + 1``) and split a
  fraction over a monomial (``\\frac{x^2 + 1}{x} = x + \\frac{1}{x}``);
* ``int.minus_in_front``: ``\\frac{1}{-x^2 - 1} = -\\frac{1}{x^2 + 1}``
* ``int.complete_square``: ``x^2 + 2x + 5 = (x + 1)^2 + 4`` in a denominator
  or under a square root, for the arctangent, arcsine and logarithm entries;
  the linear coefficient may be a surd (``x^2 + \\sqrt{2}x + 1``), and a
  product under a root is multiplied out first (``\\sqrt{x(4 - x)}``);
* ``int.clear_fractions``: ``\\frac{1}{1 + \\frac{1}{x}} = \\frac{x}{x + 1}``;
* ``int.clear_exponential``: ``\\frac{1}{1 + ae^{-x}} = \\frac{e^x}{e^x + a}``;
* ``int.divide_exponential``: ``\\frac{e^x - 1}{e^x + 1} = -1 + \\frac{2e^x}{e^x + 1}``;
* ``int.one_root``: ``\\sqrt{x + 1}\\sqrt{x - 1} = \\sqrt{x^2 - 1}``;
* ``int.fourth_powers``: ``\\frac{1}{x^4 - a^4} = \\frac{1}{2a^2}(\\frac{1}{x^2 - a^2} -
  \\frac{1}{x^2 + a^2})``;
* ``int.conjugate``: a denominator ``\\sqrt{x + 1} + \\sqrt{x}`` whose
  conjugate turns it into a number: ``\\frac{1}{\\sqrt{x + 1} + \\sqrt{x}}
  = \\sqrt{x + 1} - \\sqrt{x}``.
"""

from __future__ import annotations

from collections.abc import Iterator
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.terms import Options, expand, normalize, read_sum, write_sum
from incal.algebra.values import Surd, surd_expr, surd_of
from incal.core.steps import Derivation, Param
from incal.ir.build import E, add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Lt,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import (
    as_poly,
    bracketed,
    constant_coefficients,
    depends,
    poly_expr,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.search import Method, Search
from incal.solvers.integral.table import sqrt_rational

CLEAN = Options(combine=True, cancel=True, identities=True)
MAX_ONE_ROOT = 24
"""The exponents together, for a product of powers that is multiplied out under one root."""


def rewritten(  # noqa: PLR0917 - the parts of one rewrite
    node: Integral,
    g: Expr,
    rule_id: str,
    message: str,
    params: dict[str, Param],
    search: Search,
    cost: float,
    conditions: tuple[Expr, ...] = (),
) -> Derivation | None:
    """``\\int f\\,dx = \\int g\\,dx`` as a step, then ``\\int g\\,dx`` solved."""
    x = node.var
    after = Integral(g, x)
    shown: dict[str, Param] = {"f": node.expr, "g": g, **params}
    step = rewrite_step(rule_id, message, node, after, shown, cost=cost, conditions=conditions)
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


# -- exponentials of logarithms -------------------------------------------------------------
def _exp_logs(node: Integral, search: Search) -> Iterator[Derivation]:
    """``e^{x + 2\\ln x} = e^x e^{2\\ln x} = x^2 e^x``: an exponent that is a sum
    with logarithms is split, and each ``e^{k\\ln w}`` becomes ``w^k`` (the
    same number where ``\\ln w`` is real, ``w > 0``)."""
    first: list[Eq] = []
    g = _split_exp_logs(node.expr, first)
    if not first:
        return
    g = tidy(g)
    params: dict[str, Param] = {"rule": first[0]}
    d = rewritten(node, g, "int.exp_log", "int-exp-log", params, search, 0.4)
    if d is not None:
        yield d


def _split_exp_logs(e: Expr, done: list[Eq]) -> Expr:
    if isinstance(e, Pow) and e.base == E and isinstance(e.exp, Add):
        logs: list[Expr] = []
        rest: list[Expr] = []
        for t in read_sum(e.exp, Options()):
            factors = t.factors
            if len(factors) == 1 and factors[0][1] == 1 and _is_log(factors[0][0]):
                (w,) = factors[0][0].children()
                k = num(t.coef)
                logs.append(w if t.coef == 1 else Pow(bracketed(w), k))
                done.append(Eq(Pow(E, write_sum([t])), logs[-1]))
            else:
                rest.append(write_sum([t]))
        if logs and rest:
            return mul(Pow(E, add(*rest) if len(rest) > 1 else rest[0]), *logs)
        return e
    kids = e.children()
    if not kids:
        return e
    out = tuple(_split_exp_logs(k, done) for k in kids)
    return e if out == kids else e.rebuild(out)


def _is_log(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "ln" and len(e.args) == 1


# -- roots as powers ------------------------------------------------------------------------
def _roots_as_powers(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    first: list[Eq] = []
    g = _powers_of_roots(f, x, first)
    if not first:
        return
    rule = first[-1]  # the outermost root
    d = rewritten(node, g, "int.root_as_power", "int-root-as-power", {"rule": rule}, search, 0.3)
    if d is not None:
        yield d


def _powers_of_roots(e: Expr, x: Sym, done: list[Eq]) -> Expr:
    """``e`` with each root of a power ``\\sqrt[k]{u^m}`` written ``u^{m/k}``,
    innermost first, where that is the same real number: for odd ``m`` under
    an even root (the radicand is real only for ``u ≥ 0``), or a fractional
    ``m`` with an even denominator (``u^m`` is real only for ``u ≥ 0``). A
    radicand that holds a root is simplified first, so that nested roots
    become one power: ``\\sqrt{x\\sqrt{x}} = \\sqrt{x^{3/2}} = x^{3/4}``."""
    kids = e.children()
    if not kids:
        return e
    new = tuple(_powers_of_roots(k, x, done) for k in kids)
    if new != kids:
        e = e.rebuild(new)
    if not (isinstance(e, Root) and depends(e, x)):
        return e
    rad = e.radicand
    if any(isinstance(n, Root) or (isinstance(n, Pow) and _fractional(n)) for _, n in rad.walk()):
        rad = normalize(rad, Options())
    if not isinstance(rad, Pow):
        return e
    k, m = rational(e.index), rational(rad.exp)
    if k is None or m is None or k.denominator != 1 or k < 2:
        return e
    odd_under_even = m.denominator == 1 and m.numerator % 2 == 1 and k.numerator % 2 == 0
    if not (odd_under_even or m.denominator % 2 == 0):
        return e
    power = Pow(rad.base, num(m / k))
    done.append(Eq(e, power))
    return power


def _fractional(p: Pow) -> bool:
    m = rational(p.exp)
    return m is not None and m.denominator != 1


# -- completing the square ------------------------------------------------------------------
def completed_square(q: Expr, x: Sym) -> Expr | None:
    """``ax^2 + bx + c`` (with ``b ≠ 0``) as ``±(sx + t)^2 + k`` when ``|a|``
    is a square, else ``a(x + t)^2 + k``; ``None`` for anything else."""
    if not _has_linear_term(q, x):
        return _surd_square(q, x)
    p = as_poly(q, x)
    if p is None or poly.degree(p) != 2 or p[1] == 0:
        return None
    c, b, a = p
    return _square_form(a, (b, 1), c, x)


def _surd_square(q: Expr, x: Sym) -> Expr | None:
    """``ax^2 + b\\sqrt{n}\\,x + c`` with rational ``a``, ``b``, ``c``
    (``x^2 + \\sqrt{2}x + 1 = (x + \\frac{\\sqrt{2}}{2})^2 + \\frac{1}{2}``)."""
    coefficients = constant_coefficients(q, x)
    if coefficients is None or len(coefficients) != 3:
        return None
    a, c = rational(coefficients[2]), rational(coefficients[0])
    b = surd_of(coefficients[1])
    if a is None or c is None or b is None or b[1] == 1 or b[0] == 0:
        return None
    return _square_form(a, b, c, x)


def _square_form(a: Fraction, b: Surd, c: Fraction, x: Sym) -> Expr:
    """``ax^2 + bx + c`` (``b = b_0\\sqrt{n}``, so ``b^2`` is rational) as
    ``±(sx + t)^2 + k`` when ``|a| = s^2``, else ``a(x + t)^2 + k``."""
    k = c - b[0] * b[0] * b[1] / (4 * a)
    s = sqrt_rational(abs(a))
    if s[1] == 1:  # |a| = s^2: (sx + b/(2s))^2 with the sign of a
        root = s[0]
        shift = surd_expr((b[0] / (2 * root * (1 if a > 0 else -1)), b[1]))
        inner = tidy(add(mul(num(root), x), shift))
        square: Expr = Pow(inner, Int(2))
        if a < 0:
            square = Neg(square)
    else:
        inner = tidy(add(x, surd_expr((b[0] / (2 * a), b[1]))))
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
        under_root = False
        if isinstance(n, Frac) and depends(n.den, x):
            under_root = isinstance(n.den, Root)
            target = n.den.radicand if isinstance(n.den, Root) else n.den
        elif isinstance(n, Root):
            under_root, target = True, n.radicand
        if target is None:
            continue
        # under a root a product (x(4 - x)) is multiplied out first; in a
        # denominator partial fractions do better
        expanded = expand(target) if under_root and isinstance(target, Mul) else target
        done = completed_square(expanded, x)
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


# -- a denominator that is always negative ----------------------------------------------------
def _minus_in_front(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{N}{-x^2 + x - 2} = -\\frac{N}{x^2 - x + 2}``: a quadratic that is never 0 is
    a sum of squares when its leading coefficient is positive."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac):
        return
    p = as_poly(f.den, x)
    if p is None or poly.degree(p) != 2 or p[2] > 0 or p[1] * p[1] >= 4 * p[0] * p[2]:
        return
    g = Neg(Frac(f.num, _turned(f.den)))
    params: dict[str, Param] = {"q": f.den, "f": f, "g": g}
    found = rewritten(node, g, "int.minus_in_front", "int-minus-in-front", params, search, 0.3)
    if found is not None:
        yield found


def _turned(q: Expr) -> Expr:
    """``x^2 - x + 2`` for ``-x^2 + x - 2``"""
    if not isinstance(q, Add):
        return tidy(Neg(q))
    return Add(tuple(tidy(t.arg if isinstance(t, Neg) else Neg(t)) for t in q.terms))


# -- fractions inside of a denominator ----------------------------------------------------------
def _clear_fractions(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{1}{1 + \\frac{1}{x}} = \\frac{x}{x + 1}``: both have a value and are equal
    wherever the first one has a value."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac) or not isinstance(f.den, Add):
        return
    terms = [t.arg if isinstance(t, Neg) else t for t in f.den.terms]
    below = [t.den for t in terms if isinstance(t, Frac)]
    if not any(depends(d, x) for d in below):
        return
    whole: Expr = Int(1)
    for d in below:
        if not isinstance(tidy(Frac(whole, d)), Frac):
            continue  # it is in there already
        whole = d if not isinstance(tidy(Frac(d, whole)), Frac) else tidy(mul(whole, d))
    den = tidy(normalize(add(*(mul(whole, t) for t in f.den.terms)), CLEAN))
    if any(isinstance(n, Frac) and depends(n.den, x) for _, n in den.walk()):
        return
    g = Frac(whole if f.num == Int(1) else tidy(mul(bracketed(f.num), bracketed(whole))), den)
    params: dict[str, Param] = {"d": whole}
    found = rewritten(node, g, "int.clear_fractions", "int-clear-fractions", params, search, 0.4)
    if found is not None:
        yield found


def _clear_exponential(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{1}{1 + ae^{-x}} = \\frac{e^x}{e^x + a}``: the numerator is now the derivative of
    the denominator, up to a number."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac) or depends(f.num, x):
        return
    below = _with_exponential(f.den, x)
    if below is None:
        return
    power = below[2]
    if _rate(power, x) >= 0:
        return
    assert isinstance(f.den, Add)
    factor = Pow(E, tidy(Neg(power.exp)))
    den = add(*(tidy(normalize(mul(factor, t), CLEAN)) for t in f.den.terms))
    g = Frac(factor if f.num == Int(1) else mul(bracketed(f.num), factor), den)
    params: dict[str, Param] = {"d": factor}
    rule = "int.clear_exponential"
    found = rewritten(node, g, rule, "int-clear-exponential", params, search, 0.4)
    if found is not None:
        yield found


def _with_exponential(e: Expr, x: Sym) -> tuple[Expr, Expr, Pow] | None:
    """``(a, b, e^{kx})`` for ``a + be^{kx}``, with ``a`` and ``b`` free of ``x``"""
    if not isinstance(e, Add):
        return None
    moving = [t for t in e.terms if depends(t, x)]
    if len(moving) != 1:
        return None
    powers = [n for _, n in moving[0].walk() if isinstance(n, Pow) and n.base == E]
    if len(powers) != 1 or not depends(powers[0], x):
        return None
    b = tidy(Frac(moving[0], powers[0]))
    a = add(*(t for t in e.terms if t is not moving[0]))
    return None if depends(b, x) else (a, b, powers[0])


def _rate(power: Pow, x: Sym) -> Fraction:
    """``k`` for ``e^{kx}``, 0 when it is not a number"""
    c = constant_coefficients(power.exp, x)
    return (rational(c[1]) if c is not None and len(c) == 2 else None) or Fraction(0)


def _divide_exponential(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{1 - ae^{-x}}{1 + ae^{-x}} = 1 - \\frac{2ae^{-x}}{1 + ae^{-x}}``, and
    ``\\frac{1}{1 + e^x} = 1 - \\frac{e^x}{1 + e^x}``"""
    x, f = node.var, node.expr
    below = _with_exponential(f.den, x) if isinstance(f, Frac) else None
    if below is None or not isinstance(f, Frac):
        return
    above = _with_exponential(f.num, x)
    if above is None and not depends(f.num, x) and _rate(below[2], x) > 0:
        above = (f.num, Int(0), below[2])
    if above is None or above[2] != below[2]:
        return
    (p, q, power), (c, b, _) = above, below
    whole = tidy(normalize(Frac(p, c), CLEAN))
    left = tidy(normalize(add(q, Neg(mul(whole, bracketed(b)))), CLEAN))
    if left == Int(0):
        return
    rest = tidy(mul(bracketed(left), power))
    g = add(whole, tidy(Frac(rest, f.den)))
    params: dict[str, Param] = {"top": f.num, "c": whole, "q": f.den, "r": rest}
    rule = "int.divide_exponential"
    divided = any(isinstance(n, Frac) and rational(n.den) is None for _, n in whole.walk())
    where = (Ne(c.arg if isinstance(c, Neg) else c, Int(0)),) if divided else ()
    found = rewritten(node, g, rule, "int-divide-exponential", params, search, 0.4, where)
    if found is not None:
        yield found


# -- multiplying by the conjugate ------------------------------------------------------------
def _conjugate(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{N}{t_1 + t_2} = \\frac{N(t_1 - t_2)}{t_1^2 - t_2^2}`` where each
    ``t`` is a square root (times a constant) or a polynomial, one of them
    a root in ``x``, and ``t_1^2 - t_2^2`` is a nonzero number ``D``. The
    roots then sit in the numerator. No guard is needed: where the
    integrand is real, ``(t_1 + t_2)(t_1 - t_2) = D \\ne 0``, so the conjugate
    is never zero."""
    x, f = node.var, node.expr
    if not isinstance(f, Frac) or not isinstance(f.den, Add) or len(f.den.terms) != 2:
        return
    t1, t2 = f.den.terms
    squares = (_square(t1, x), _square(t2, x))
    if squares[0] is None or squares[1] is None:
        return
    if not any(isinstance(n, Root) and depends(n, x) for t in (t1, t2) for _, n in t.walk()):
        return
    d = rational(normalize(add(squares[0], Neg(squares[1])), CLEAN))
    if d is None or d == 0:
        return
    conjugate = add(t1, t2.arg if isinstance(t2, Neg) else Neg(t2))
    top = conjugate if f.num == Int(1) else mul(bracketed(f.num), bracketed(conjugate))
    g = tidy(top if d == 1 else Frac(top, num(d)))
    params: dict[str, Param] = {"conjugate": conjugate, "product": num(d)}
    found = rewritten(node, g, "int.conjugate", "int-conjugate", params, search, 0.5)
    if found is not None:
        yield found


def _square(t: Expr, x: Sym) -> Expr | None:
    """``t^2`` for a square root times a constant (``c\\sqrt{A} → c^2 A``) or a
    polynomial in ``x``; ``None`` for anything else."""
    if isinstance(t, Neg):
        return _square(t.arg, x)
    factors = t.factors if isinstance(t, Mul) else (t,)
    roots = [r for r in factors if isinstance(r, Root) and r.index == Int(2)]
    if len(roots) == 1:
        rest = [c for c in factors if c is not roots[0]]
        if any(depends(c, x) for c in rest):
            return None
        return expand(mul(*(Pow(bracketed(c), Int(2)) for c in rest), roots[0].radicand))
    if any(isinstance(n, Root) for _, n in t.walk()) or as_poly(t, x) is None:
        return None
    return expand(Pow(bracketed(t), Int(2)))


def _one_root(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{\\sqrt{x + 1}\\sqrt{x - 1}}{x^2 - 1} = \\frac{1}{\\sqrt{x^2 - 1}}``, and
    ``x\\sqrt{\\frac{1 + x}{1 - x}} = \\frac{x^2 + x}{\\sqrt{1 - x^2}}``: two roots of linear
    terms are the root of their product wherever both have a value, and so is the root of their
    quotient when it is positive on one bounded interval only."""
    x = node.var
    terms = read_sum(node.expr, Options())
    if len(terms) != 1:
        return
    above: poly.Poly = (terms[0].coef,)
    below: poly.Poly = (Fraction(1),)
    if sum(abs(e) for _, e in terms[0].factors if isinstance(e, Fraction)) > MAX_ONE_ROOT:
        return
    halves: list[tuple[poly.Poly, int]] = []
    """``(l, k)`` for ``l^{k/2}`` with an odd ``k``"""
    k: Fraction
    for base, exp in terms[0].factors:
        p = as_poly(base, x)
        if not isinstance(exp, Fraction):
            return
        if p is not None and exp.denominator == 1:
            if exp > 0:
                above = poly.mul(above, poly.power(p, int(exp)))
            else:
                below = poly.mul(below, poly.power(p, -int(exp)))
        elif p is not None and exp.denominator == 2 and poly.degree(p) == 1:
            halves.append((p, exp.numerator))
        else:
            inner, k = base, exp * 2
            if isinstance(base, Root):
                inner, k = base.radicand, exp
            elif isinstance(base, Pow):
                inner, k = base.base, k * (rational(base.exp) or 0)
            found = _bounded_quotient(inner, x)
            is_square_root = not isinstance(base, Root) or base.index == Int(2)
            if found is None or not is_square_root or k.denominator != 1 or k % 2 == 0:
                return
            halves += [(found[0], int(k)), (found[1], -int(k))]
    if len(halves) != 2 or poly.degree(poly.gcd(halves[0][0], halves[1][0])) != 0:
        return
    where = _both_positive(halves[0][0], halves[1][0], x)
    for p, m in halves:  # l^{m/2} = l^{(m + 1)/2} / \\sqrt l
        n = (m + 1) // 2
        if n > 0:
            above = poly.mul(above, poly.power(p, n))
        elif n < 0:
            below = poly.mul(below, poly.power(p, -n))
    square = poly.mul(halves[0][0], halves[1][0])
    common = poly.gcd(above, below)
    above, below = poly.divide(above, common)[0], poly.divide(below, common)[0]
    if poly.degree(below) == 0:
        above, below = poly.scale(above, 1 / below[0]), (Fraction(1),)
    under_root = poly_expr(square, x)
    if isinstance(under_root, Add) and isinstance(under_root.terms[0], Neg):  # 1 - x^2
        under_root = Add(tuple(sorted(under_root.terms, key=lambda t: isinstance(t, Neg))))
    root = Root(under_root, Int(2))
    whole, rest = poly.divide(above, square)
    if not poly.trim(rest):  # the product itself: \\sqrt{x + 1}\\sqrt{x - 1}
        top, under = mul(bracketed(poly_expr(whole, x)), root), poly_expr(below, x)
    else:
        top, under = poly_expr(above, x), mul(bracketed(poly_expr(below, x)), root)
    g = tidy(top if under == Int(1) else Frac(top, under))
    params: dict[str, Param] = {"root": root}
    d = rewritten(node, g, "int.one_root", "int-one-root", params, search, 0.4, where)
    if d is not None:
        yield d


def _both_positive(a: poly.Poly, b: poly.Poly, x: Sym) -> tuple[Expr, ...]:
    """``x > 1`` for ``\\sqrt{x + 1}\\sqrt{x - 1}``: the root of the product has values for ``x <
    -1`` as well. Between two places nothing has to be said."""
    if a[1] * b[1] < 0:
        return ()
    ends = (-a[0] / a[1], -b[0] / b[1])
    return (Gt(x, num(max(ends))) if a[1] > 0 else Lt(x, num(min(ends))),)


def _bounded_quotient(e: Expr, x: Sym) -> tuple[poly.Poly, poly.Poly] | None:
    """``(1 + x, 1 - x)`` for ``\\sqrt{\\frac{1 + x}{1 - x}}``, both positive where the root has a
    value; None for ``\\sqrt{\\frac{x - 1}{x + 1}}``, where both can be negative."""
    turned = isinstance(e, Neg)
    e = e.arg if isinstance(e, Neg) else e
    if not isinstance(e, Frac):
        return None
    a, b = as_poly(e.num, x), as_poly(e.den, x)
    if a is None or b is None or poly.degree(a) != 1 or poly.degree(b) != 1:
        return None
    if turned:
        b = poly.scale(b, Fraction(-1))
    if a[1] * b[1] > 0:
        return None
    end = -a[0] / a[1]
    if end == -b[0] / b[1]:
        return None
    middle = (end - b[0] / b[1]) / 2
    if poly.value(a, middle) < 0:
        a, b = poly.scale(a, Fraction(-1)), poly.scale(b, Fraction(-1))
    return a, b


def _fourth_powers(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{1}{x^4 - a^4} = \\frac{1}{2a^2}(\\frac{1}{x^2 - a^2} - \\frac{1}{x^2 + a^2})``,
    for a letter ``a``: with numbers these are partial fractions."""
    f, x = node.expr, node.var
    if not isinstance(f, Frac) or depends(f.num, x):
        return
    found = constant_coefficients(f.den, x)
    if found is None or len(found) != 5 or any(c != Int(0) for c in found[1:4]):
        return
    ends = [c.arg if isinstance(c, Neg) else c for c in (found[0], found[4])]
    minus = [isinstance(c, Neg) for c in (found[0], found[4])]
    if ends[1] != Int(1) or minus[0] == minus[1]:
        return
    if not isinstance(ends[0], Pow) or ends[0].exp != Int(4):
        return
    a = ends[0].base
    square, own = Pow(x, Int(2)), Pow(a, Int(2))
    less, more = Frac(Int(1), add(square, Neg(own))), Frac(Int(1), add(square, own))
    front = Frac(f.num, mul(num(2), own))
    terms = (less, Neg(more)) if minus[0] else (more, Neg(less))
    d = rewritten(
        node,
        mul(front, Add(terms)),
        "int.fourth_powers",
        "int-fourth-powers",
        {"a": a},
        search,
        0.4,
        (Ne(a, Int(0)),),
    )
    if d is not None:
        yield d


METHODS = [
    Method("int.root_as_power", 0.3, _roots_as_powers),
    Method("int.exp_log", 0.4, _exp_logs),
    Method("int.rewrite_simplify", 0.4, _simplify),
    Method("int.expand", 0.6, _expand),
    Method("int.minus_in_front", 0.3, _minus_in_front),
    Method("int.clear_fractions", 0.4, _clear_fractions),
    Method("int.clear_exponential", 0.4, _clear_exponential),
    Method("int.divide_exponential", 0.4, _divide_exponential),
    Method("int.complete_square", 0.8, _complete_square),
    Method("int.conjugate", 0.5, _conjugate),
    Method("int.one_root", 0.4, _one_root),
    Method("int.fourth_powers", 0.4, _fourth_powers),
]
