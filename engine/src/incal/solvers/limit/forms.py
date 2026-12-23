r"""Rewrites for the forms ``0 · ∞`` and ``∞ - ∞`` (docs/06 §3, Phase 3
work package P3.5b).

Like :mod:`.methods`, each one rewrites the body of a limit into one with
the same limit (equal near the point, ``t ≠ p``), as a student would; the
solver then finishes the new limit or rewrites it again:

* **a product as one quotient** (``0 · ∞``): the factors that are
  reciprocals (``\frac{1}{h}``, ``h^{-k}``, ``e^{-u}``) go to the
  denominator (``\frac{1}{x}\ln(1+x) = \frac{\ln(1+x)}{x}``); when there is
  none, an algebraic factor ``a`` is written as ``\frac{1}{1/a}``
  (``x \ln x = \frac{\ln x}{1/x}``). The quotient must have the form
  ``\frac{0}{0}`` or ``\frac{∞}{∞}``, for L'Hôpital's rule or a standard
  limit;
* **sines and cosines** for ``\tan``, ``\cot``, ``\sec`` and ``\csc``
  (``\cot x = \frac{\cos x}{\sin x}``);
* **a common denominator** for a sum with quotients that are not all
  quotients of polynomials (``\frac{1}{x} - \frac{1}{\sin x} =
  \frac{\sin x - x}{x \sin x}``);
* **logarithms combined**: ``\ln A - \ln B = \ln\frac{A}{B}`` and
  ``\ln A + \ln B = \ln(AB)``, which hold where ``A > 0`` and ``B > 0``;
  that is checked near the point;
* **the dominant term factored out** of ``∞ - ∞`` when one term grows
  faster than every other (``x - \ln x = x\left(1 - \frac{\ln x}{x}\right)``);
* **a root with a variable index** as a power (``\sqrt[n]{a} = a^{1/n}``
  where ``a > 0``), so that ``f^g = e^{g \ln f}`` applies;
* **absolute values** with a known sign (P3.6): ``|u| = u`` where ``u > 0``
  near the point on the side of the approach, ``|u| = -u`` where ``u < 0``;
  and ``\sqrt{u^2} = |u|``.
"""

from __future__ import annotations

from incal.core.steps import Derivation, Param
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Limit, Mul, Neg, Pow, Root, Sym
from incal.ir.subst import substitute
from incal.solvers.integral.common import as_poly, bracketed, depends, rational, rewrite_step
from incal.solvers.limit.analysis import Order, analyze, approach_of, positive_near
from incal.solvers.limit.methods import (
    REWRITE_COST,
    Method,
    _approaches,
    _derivation,
    _indeterminate_quotient,
    _listed,
    _same_limit,
    _summed,
)
from incal.verify.limits import infinity_sign


def _rewritten(
    goal: Limit, body: Expr, rule: str, message: str, params: dict[str, Param]
) -> Derivation:
    step = rewrite_step(rule, message, goal, _same_limit(goal, body), params, cost=REWRITE_COST)
    return _derivation(goal, step)


def _product(factors: list[Expr]) -> Expr:
    if not factors:
        return Int(1)
    return factors[0] if len(factors) == 1 else Mul(tuple(factors))


def _factors(e: Expr) -> list[Expr]:
    if isinstance(e, Mul):
        return [g for f in e.factors for g in _factors(f)]
    return [e]


def _signed(term: Expr) -> tuple[int, Expr]:
    return (-1, term.arg) if isinstance(term, Neg) else (1, term)


def _with_sign(sign: int, e: Expr) -> Expr:
    return Neg(e) if sign < 0 else e


# -- a product as one quotient ---------------------------------------------------------------------
def as_quotient(goal: Limit) -> Derivation | None:
    """A product ``0 · ∞`` written as a quotient ``\\frac{0}{0}`` or
    ``\\frac{∞}{∞}``. A constant divisor stays below."""
    f, t = goal.expr, goal.var
    divisor: Expr = Int(1)
    if isinstance(f, Frac) and not depends(f.den, t):
        divisor = f.den
        f = f.num
    if not isinstance(f, Mul):
        return None
    up: list[Expr] = []
    down: list[Expr] = []
    for factor in _factors(f):
        split = _reciprocal(factor, t)
        if split is None:
            up.append(factor)
            continue
        top, bottom = split
        if top is not None:
            up.append(top)
        down.append(bottom)
    if down and divisor != Int(1):
        down.insert(0, divisor)
    params: dict[str, Param] = {"t": t}
    if down:
        message = "lim-as-quotient"
        body = Frac(_product(up), _product(down))
    else:
        moved = next((i for i, g in enumerate(up) if _algebraic(g, t)), None)
        if moved is None or len(up) < 2:
            return None
        a = up[moved]
        message = "lim-as-quotient-reciprocal"
        params["factor"] = a
        body = Frac(_product(up[:moved] + up[moved + 1 :]), Frac(divisor, a))
    quotient = _indeterminate_quotient(body, goal)
    if quotient is None:
        return None
    # the rewrite is an identity near the point; the steps that find the
    # limits of the new quotient state any conditions they need
    params["form"] = quotient[0]
    return _rewritten(goal, body, "lim.as_quotient", message, params)


def _reciprocal(e: Expr, t: Sym) -> tuple[Expr | None, Expr] | None:
    """``(n, d)`` for a factor ``\\frac{n}{d}`` with ``d`` depending on
    ``t`` (``n`` is ``None`` for 1): a quotient, a negative power or an
    exponential with a negative exponent."""
    if not depends(e, t):
        return None
    if isinstance(e, Frac) and depends(e.den, t):
        return (None if rational(e.num) == 1 else e.num), e.den
    if isinstance(e, Pow):
        k = rational(e.exp)
        if k is not None and k < 0:
            return None, (e.base if k == -1 else Pow(e.base, num(-k)))
        if isinstance(e.exp, Neg):
            return None, Pow(e.base, e.exp.arg)
    if isinstance(e, Apply) and e.fn == "exp" and isinstance(e.args[0], Neg):
        return None, Apply("exp", (e.args[0].arg,))
    return None


def _algebraic(e: Expr, t: Sym) -> bool:
    """A polynomial in ``t`` (not constant), or a root or a power of one."""
    if isinstance(e, Root):
        return rational(e.index) is not None and _algebraic(e.radicand, t)
    if isinstance(e, Pow) and rational(e.exp) is not None:
        return _algebraic(e.base, t)
    p = as_poly(e, t)
    return p is not None and len(p) >= 2


# -- sines and cosines -----------------------------------------------------------------------------
_IN_SIN_COS: dict[str, tuple[str | None, str]] = {
    "tan": ("sin", "cos"),
    "cot": ("cos", "sin"),
    "sec": (None, "cos"),
    "csc": (None, "sin"),
}
"""``f(u) = \\frac{n(u)}{d(u)}`` (``n`` is ``None`` for 1)."""


def sin_cos(goal: Limit) -> Derivation | None:
    """``\\tan``, ``\\cot``, ``\\sec`` and ``\\csc`` of arguments that depend
    on ``t`` written with ``\\sin`` and ``\\cos``."""
    f, t = goal.expr, goal.var
    mapping: dict[Expr, Expr] = {}
    identities: list[Expr] = []
    for _, node in f.walk():
        base, k = (node.base, rational(node.exp)) if isinstance(node, Pow) else (node, None)
        if not isinstance(base, Apply) or base.fn not in _IN_SIN_COS or not depends(base, t):
            continue
        top, bottom = _IN_SIN_COS[base.fn]
        u = base.args[0]
        n: Expr = Int(1) if top is None else Apply(top, (u,))
        d: Expr = Apply(bottom, (u,))
        if isinstance(node, Pow) and k is not None and k.denominator == 1 and k > 1:
            power = num(k)
            n = n if top is None else Pow(n, power)
            mapping.setdefault(node, Frac(n, Pow(d, power)))
        if base not in mapping:
            mapping[base] = Frac(Int(1) if top is None else Apply(top, (u,)), d)
            identities.append(Eq(base, mapping[base]))
    if not mapping:
        return None
    body = substitute(f, mapping)
    params: dict[str, Param] = {"identities": _listed(identities)}
    return _rewritten(goal, body, "lim.sin_cos", "lim-sin-cos", params)


# -- a common denominator --------------------------------------------------------------------------
def one_fraction(goal: Limit) -> Derivation | None:
    """A sum with a quotient whose denominator depends on ``t``, over the
    product of the different denominators (the method for quotients of
    polynomials, :func:`.methods.common_denominator`, finds the least one)."""
    f, t = goal.expr, goal.var
    if not isinstance(f, Add):
        return None
    terms = [_signed(term) for term in f.terms]
    denominators: list[Expr] = []
    for _, term in terms:
        if isinstance(term, Frac) and depends(term.den, t) and term.den not in denominators:
            denominators.append(term.den)
    if not denominators or all(_polynomial_quotient(term, t) for _, term in terms):
        return None
    tops: list[Expr] = []
    for sign, term in terms:
        top, den = (term.num, term.den) if isinstance(term, Frac) else (term, Int(1))
        others = [d for d in denominators if d != den]
        if isinstance(term, Frac) and not depends(term.den, t):
            others = list(denominators)
            top = term
        tops.append(_with_sign(sign, _times(top, others)))
    denominator = _product(denominators)
    body = Frac(_summed(tops), denominator)
    params: dict[str, Param] = {"t": t, "denominator": denominator}
    return _rewritten(goal, body, "lim.common_denominator", "lim-common-denominator", params)


def _times(top: Expr, others: list[Expr]) -> Expr:
    factors = [] if rational(top) == 1 and others else [top]
    return _product(factors + others)


def _polynomial_quotient(term: Expr, t: Sym) -> bool:
    if isinstance(term, Frac):
        return as_poly(term.num, t) is not None and as_poly(term.den, t) is not None
    return as_poly(term, t) is not None


# -- logarithms combined ---------------------------------------------------------------------------
def log_combine(goal: Limit) -> Derivation | None:
    """``\\ln A ± \\ln B`` as one logarithm, in the body or in one of its
    factors, where every ``A`` and ``B`` is positive near the point."""
    f = goal.expr
    if isinstance(f, Add):
        combined = _combined(f, goal)
        if combined is None:
            return None
        body, args = combined
    elif isinstance(f, Mul):
        for i, factor in enumerate(f.factors):
            if isinstance(factor, Add) and (combined := _combined(factor, goal)) is not None:
                inner, args = combined
                body = Mul((*f.factors[:i], inner, *f.factors[i + 1 :]))
                break
        else:
            return None
    else:
        return None
    a, b = Sym("a"), Sym("b")
    ln_a, ln_b = Apply("ln", (a,)), Apply("ln", (b,))
    laws = _listed(
        [
            Eq(Add((ln_a, ln_b)), Apply("ln", (Mul((a, b)),))),
            Eq(Add((ln_a, Neg(ln_b))), Apply("ln", (Frac(a, b),))),
        ]
    )
    params: dict[str, Param] = {"t": goal.var, "p": goal.point, "args": _listed(args), "laws": laws}
    return _rewritten(goal, body, "lim.log_combine", "lim-log-combine", params)


def _combined(e: Add, goal: Limit) -> tuple[Expr, list[Expr]] | None:
    t = goal.var
    ups: list[Expr] = []
    downs: list[Expr] = []
    rest: list[Expr] = []
    first: int | None = None
    for i, term in enumerate(e.terms):
        sign, inner = _signed(term)
        if isinstance(inner, Apply) and inner.fn == "ln" and depends(inner, t):
            (ups if sign > 0 else downs).append(inner.args[0])
            first = i if first is None else first
        else:
            rest.append(term)
    args = ups + downs
    if len(args) < 2 or first is None:
        return None
    if not all(positive_near(a, at) for a in args for at in _approaches(goal)):
        return None
    if ups:
        top = _product(ups)
        log: Expr = Apply("ln", (Frac(top, _product(downs)) if downs else top,))
    else:
        log = Neg(Apply("ln", (_product(downs),)))
    terms = [*rest[:first], log, *rest[first:]]
    return _summed(terms), args


# -- the dominant term -----------------------------------------------------------------------------
def factor_dominant(goal: Limit) -> Derivation | None:
    """``∞ - ∞`` where one term grows faster than every other: ``T(1 + \\dots)``
    with each other term divided by ``T``, which tends to 0."""
    f = goal.expr
    if not isinstance(f, Add):
        return None
    dominant: int | None = None
    for at in _approaches(goal):
        facts = [analyze(term, at) for term in f.terms]
        if any(fact is None or fact.value is None for fact in facts):
            return None
        signs = {fact.infinite for fact in facts if fact is not None and fact.infinite}
        if signs != {1, -1}:
            return None
        orders: list[tuple[int, Order]] = []
        for i, fact in enumerate(facts):
            if fact is not None and fact.infinite:
                if fact.order is None:
                    return None
                orders.append((i, fact.order))
        top = max(orders, key=lambda io: _key(io[1]))
        if sum(1 for _, o in orders if _key(o) == _key(top[1])) > 1:
            return None
        if dominant is not None and dominant != top[0]:
            return None
        dominant = top[0]
    if dominant is None:
        return None
    sign, term = _signed(f.terms[dominant])
    inner: list[Expr] = []
    for i, other in enumerate(f.terms):
        if i == dominant:
            inner.append(Int(1))
            continue
        s, o = _signed(other)
        inner.append(_with_sign(s * sign, Frac(o, term)))
    body = _with_sign(sign, Mul((term, Add(tuple(inner)))))
    params: dict[str, Param] = {"term": term, "t": goal.var}
    return _rewritten(goal, body, "lim.factor_dominant", "lim-factor-dominant", params)


def _key(o: Order) -> tuple[object, ...]:
    return (o.a, o.b, o.c)


# -- a root with a variable index ------------------------------------------------------------------
def root_as_power(goal: Limit) -> Derivation | None:
    """``\\sqrt[n]{a} = a^{1/n}`` for roots whose index depends on ``t``,
    where ``a > 0`` near the point."""
    f, t = goal.expr, goal.var
    mapping: dict[Expr, Expr] = {}
    for _, node in f.walk():
        if isinstance(node, Root) and depends(node.index, t) and node not in mapping:
            if not all(positive_near(node.radicand, at) for at in _approaches(goal)):
                return None
            mapping[node] = Pow(node.radicand, Frac(Int(1), node.index))
    if not mapping:
        return None
    body = substitute(f, mapping)
    a, n = Sym("a"), Sym("n")
    law = Eq(Root(a, n), Pow(a, Frac(Int(1), n)))
    return _rewritten(goal, body, "lim.root_as_power", "lim-root-as-power", {"law": law})


# -- absolute values -----------------------------------------------------------------------------
def abs_sign(goal: Limit) -> Derivation | None:
    """``|u| = u`` where ``u > 0`` near the point, ``|u| = -u`` where
    ``u < 0``, on the one side of the approach (or for large ``|t|``)."""
    f, t = goal.expr, goal.var
    at = approach_of(goal)
    if at is None:
        return None
    mapping: dict[Expr, Expr] = {}
    facts: list[Expr] = []
    for _, node in f.walk():
        if not (isinstance(node, Apply) and node.fn == "abs" and depends(node, t)):
            continue
        if node in mapping:
            continue
        u = node.args[0]
        if positive_near(u, at):
            mapping[node] = bracketed(u)
        elif positive_near(Neg(u), at):
            mapping[node] = Neg(bracketed(u))
        else:
            return None
        facts.append(Eq(node, mapping[node]))
    if not mapping:
        return None
    body = substitute(f, mapping)
    params: dict[str, Param] = {"t": t, "p": goal.point, "facts": _listed(facts)}
    message = "lim-abs-sign-infinity" if infinity_sign(goal.point) else "lim-abs-sign"
    return _rewritten(goal, body, "lim.abs_sign", message, params)


def sqrt_square(goal: Limit) -> Derivation | None:
    """``\\sqrt{u^2} = |u|``."""
    f, t = goal.expr, goal.var
    mapping: dict[Expr, Expr] = {}
    for _, node in f.walk():
        if (
            isinstance(node, Root)
            and node.index == Int(2)
            and isinstance(node.radicand, Pow)
            and node.radicand.exp == Int(2)
            and depends(node, t)
        ):
            mapping.setdefault(node, Apply("abs", (node.radicand.base,)))
    if not mapping:
        return None
    a = Sym("a")
    law = Eq(Root(Pow(a, Int(2))), Apply("abs", (a,)))
    return _rewritten(
        goal, substitute(f, mapping), "lim.sqrt_square", "lim-sqrt-square", {"law": law}
    )


FORMS: tuple[Method, ...] = (
    as_quotient,
    sin_cos,
    one_fraction,
    log_combine,
    factor_dominant,
    root_as_power,
    abs_sign,
    sqrt_square,
)
"""The rewrites of this module, in the order they are tried (after those
of :mod:`.methods`; the cheapest solution wins)."""

__all__ = [
    "FORMS",
    "abs_sign",
    "as_quotient",
    "factor_dominant",
    "log_combine",
    "one_fraction",
    "root_as_power",
    "sin_cos",
    "sqrt_square",
]
