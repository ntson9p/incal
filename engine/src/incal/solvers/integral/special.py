"""Integrals that define special functions (docs/06 §2.1, the
nonelementary entries of the table).

Some integrands have no elementary antiderivative: their integrals *define*
special functions, which the IR, the verifier (mpmath) and the oracle
adapter know. :func:`special_entry` recognises them for the variable or a
linear argument ``u = ax + b`` (the antiderivative is then
``\\frac{1}{a} G(u)``, as in :mod:`.table`); the denominator must be the
argument itself:

==================================  ==================================================
integrand                           antiderivative
==================================  ==================================================
``e^{-u^2}``                        ``\\frac{\\sqrt{\\pi}}{2}\\operatorname{erf}(u)``
``e^{u^2}``                         ``\\frac{\\sqrt{\\pi}}{2}\\operatorname{erfi}(u)``
``\\frac{e^u}{u}``                  ``\\operatorname{Ei}(u)``
``\\frac{\\sin u}{u}``              ``\\operatorname{Si}(u)``
``\\frac{\\cos u}{u}``              ``\\operatorname{Ci}(|u|)``
``\\frac{\\sinh u}{u}``             ``\\operatorname{Shi}(u)``
``\\frac{\\cosh u}{u}``             ``\\operatorname{Chi}(|u|)``
``\\frac{1}{\\ln u}``               ``\\operatorname{li}(u)``
==================================  ==================================================

**Guards.** The argument is linear in ``x`` with a slope that is not zero
(:func:`.common.linear_parts`), and the integrand is exactly the entry
(coefficient 1: constant factors are taken out first by
``int.constant_multiple``). Each formula holds on every interval of the
integrand's real domain (``u ≠ 0`` for the quotients, ``u > 0``,
``u ≠ 1`` for ``\\frac{1}{\\ln u}``), with the conventions below.

**Conventions: real forms (docs/13 §3.5).** An antiderivative must be real
wherever the integrand is. The verifier evaluates the special functions
with mpmath; the oracles were compared on the same integrals:

* ``\\operatorname{Ei}(u)`` is real for ``u < 0`` and ``u > 0`` (the
  principal value ``\\int_{-\\infty}^{u} \\frac{e^t}{t}\\,dt``), so one formula
  serves both sides of 0. SymPy and Giac answer ``\\operatorname{Ei}(x)``;
  Maxima's ``-\\Gamma(0, -x)`` is ``\\operatorname{Ei}(x) + i\\pi`` for ``x > 0``;
* ``\\operatorname{li}(u)`` is real for ``u > 0``, which is where
  ``\\frac{1}{\\ln u}`` is real. SymPy answers ``\\operatorname{li}(x)``, Giac
  ``\\operatorname{Ei}(\\ln x)`` (the same function there), Maxima
  ``-\\Gamma(0, -\\ln x)`` (``+ i\\pi`` for ``x > 1``);
* ``\\operatorname{Ci}(u)`` and ``\\operatorname{Chi}(u)`` are
  ``\\operatorname{Ci}(-u) + i\\pi`` and ``\\operatorname{Chi}(-u) + i\\pi``
  for ``u < 0`` (mpmath, SymPy and Maxima agree), while
  ``\\frac{\\cos u}{u}`` and ``\\frac{\\cosh u}{u}`` are real there. We write
  ``\\operatorname{Ci}(|u|)`` and ``\\operatorname{Chi}(|u|)``: real for every
  ``u ≠ 0``, with derivative ``\\frac{\\cos u}{u}`` (``\\frac{\\cosh u}{u}``) on
  both sides because the cosines are even. SymPy's
  ``-\\ln x + \\frac{\\ln x^2}{2} + \\operatorname{Ci}(x)`` is the same real
  function, written with a cancelling ``i\\pi``; Giac's
  ``\\operatorname{Ci}(x)`` is not real for ``x < 0``, and its
  ``\\frac{\\operatorname{Ei}(x) + \\operatorname{Ei}(-x)}{2}`` equals
  ``\\operatorname{Chi}(|x|)``;
* ``\\operatorname{erf}``, ``\\operatorname{erfi}``, ``\\operatorname{Si}`` and
  ``\\operatorname{Shi}`` are real on the whole real line (Giac and Maxima
  write ``\\operatorname{erfi}(x)`` as ``-i\\operatorname{erf}(ix)``).

Each step states the special function's definition (its message).

Methods that bring other integrands to these entries:

* ``int.exp_square``: a quadratic exponent written as ``±u^2`` with ``u``
  linear, completing the square when there is a linear term and taking the
  constant ``e^k`` out: ``e^{-4x^2} = e^{-(2x)^2}``,
  ``e^{-x^2 + 2x} = e \\cdot e^{-(x - 1)^2}``;
* ``int.exp_shift``: ``\\frac{e^{ax + b}}{cx + d}`` with the exponent written
  as a multiple of the denominator plus a constant, taken out:
  ``e^x = e^{-1}e^{x + 1}`` over ``x + 1``;
* ``int.double_angle_product``: ``\\sin u\\cos u = \\frac{1}{2}\\sin 2u`` over a
  denominator that is not trigonometric (``\\frac{\\sin x\\cos x}{x}``), so
  that the sine integral entry applies.

Scaled arguments (``\\frac{e^{3x}}{x}``, ``\\frac{\\sin 3x}{x}``) are left to the
substitution ``u = 3x`` (``\\frac{dx}{x} = \\frac{du}{u}``), and products
such as ``x^2 e^{-x^2}`` or ``\\frac{e^x}{x^2}`` to integration by parts.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction

from incal.algebra import poly
from incal.algebra.terms import Term, read_sum, write_sum
from incal.algebra.values import surd_expr, surd_of
from incal.core.rules import Context
from incal.core.steps import Derivation, Param, Step
from incal.ir.build import INF, PI, E, add, mul, num
from incal.ir.nodes import (
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Integral,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import (
    TIDY,
    as_poly,
    bracketed,
    depends,
    linear_parts,
    rational,
    rewrite_step,
    tidy,
)
from incal.solvers.integral.rewrite import rewritten
from incal.solvers.integral.search import Method, Search, tidied
from incal.solvers.integral.table import Entry, fn, sqrt_rational

Builder = Callable[[Expr], Expr]

NEG_INF = Const(ConstKind.NEG_INF)

REWRITE_COST = 0.6


@dataclass(frozen=True)
class SpecialEntry:
    """A table entry whose antiderivative is a special function."""

    entry: Entry
    definition: Eq
    """The special function's definition (in the formula's variable)."""


def _half_sqrt_pi(g: Expr) -> Expr:
    """``\\frac{\\sqrt{\\pi}}{2} g``."""
    return mul(Frac(Root(PI, Int(2)), Int(2)), g)


def _abs(u: Expr) -> Expr:
    return fn("abs", u)


_QUOTIENTS: dict[str, tuple[str, Builder]] = {
    "sin": ("si", lambda u: fn("Si", u)),
    "cos": ("ci", lambda u: fn("Ci", _abs(u))),
    "sinh": ("shi", lambda u: fn("Shi", u)),
    "cosh": ("chi", lambda u: fn("Chi", _abs(u))),
}
"""``∫ \\frac{F(u)}{u} du`` for ``F(u) = \\sin u``, …: (kind, antiderivative)."""


def _definition(kind: str, x: Sym) -> Eq:
    """The definition of the special function of ``kind``, in ``x``."""
    t = Sym("s") if x.name == "t" else Sym("t")
    if kind in ("erf", "erfi"):
        square = Pow(t, Int(2))
        exponent = Neg(square) if kind == "erf" else square
        density = Integral(Pow(E, exponent), t, Int(0), x)
        return Eq(fn(kind, x), mul(Frac(Int(2), Root(PI, Int(2))), density))
    if kind == "ei":
        return Eq(fn("Ei", x), Integral(Frac(Pow(E, t), t), t, NEG_INF, x))
    if kind == "si":
        return Eq(fn("Si", x), Integral(Frac(fn("sin", t), t), t, Int(0), x))
    if kind == "ci":
        return Eq(fn("Ci", x), Neg(Integral(Frac(fn("cos", t), t), t, x, INF)))
    if kind == "shi":
        return Eq(fn("Shi", x), Integral(Frac(fn("sinh", t), t), t, Int(0), x))
    if kind == "chi":
        ei = add(fn("Ei", x), fn("Ei", Neg(x)))
        return Eq(fn("Chi", x), Frac(ei, Int(2)))
    assert kind == "li"
    return Eq(fn("li", x), Integral(Frac(Int(1), fn("ln", t)), t, Int(0), x))


SPECIAL_KINDS: tuple[str, ...] = ("erf", "erfi", "ei", "si", "ci", "shi", "chi", "li")
"""Message suffixes of the special entries (``int-special-erf``, …)."""


def special_entry(f: Expr, x: Sym) -> SpecialEntry | None:
    """The special-function antiderivative of ``f``, or ``None``."""
    w = _exponent(f)
    if w is not None:  # as written: e^{-(2x)^2} is not read as e^{-4x^2}
        return _gaussian(w, x)
    terms = read_sum(f, TIDY)
    if len(terms) != 1 or terms[0].coef != 1:
        return None
    factors = terms[0].factors
    if not all(_moving(b, e, x) for b, e in factors):
        return None  # a constant factor: taken out first
    if len(factors) == 1:
        base, exp = factors[0]
        if base == E and isinstance(exp, Expr):
            return _gaussian(exp, x)
        if isinstance(base, Apply) and base.fn == "ln" and len(base.args) == 1 and exp == -1:
            return _special("li", base.args[0], x, _function("li"), _reciprocal_ln)
        return None
    if len(factors) != 2:
        return None
    for (den, power), (top, exp) in (factors, factors[::-1]):
        if power != -1 or linear_parts(den, x) is None:
            continue
        key = canonical_key(den)
        if top == E and isinstance(exp, Expr) and canonical_key(exp) == key:
            return _special("ei", den, x, _function("Ei"), _over(_power_of_e))
        if (
            isinstance(top, Apply)
            and top.fn in _QUOTIENTS
            and len(top.args) == 1
            and exp == 1
            and canonical_key(top.args[0]) == key
        ):
            kind, build = _QUOTIENTS[top.fn]
            return _special(kind, den, x, build, _over(_function(top.fn)))
    return None


def _function(name: str) -> Builder:
    """``v ↦ name(v)``."""
    return lambda v: fn(name, v)


def _moving(base: Expr, exp: object, x: Sym) -> bool:
    return depends(base, x) or (isinstance(exp, Expr) and depends(exp, x))


def _over(top: Builder) -> Builder:
    """``v ↦ \\frac{top(v)}{v}``."""
    return lambda v: Frac(top(v), v)


def _reciprocal_ln(v: Expr) -> Expr:
    return Frac(Int(1), fn("ln", v))


def _power_of_e(v: Expr) -> Expr:
    return Pow(E, v)


def _gaussian(w: Expr, x: Sym) -> SpecialEntry | None:
    """``e^{-u^2}`` (erf) or ``e^{u^2}`` (erfi) with ``u`` linear."""
    negative = isinstance(w, Neg)
    square = w.arg if isinstance(w, Neg) else w
    if not (isinstance(square, Pow) and rational(square.exp) == 2):
        return None
    u = square.base
    if negative:
        return _special(
            "erf",
            u,
            x,
            lambda v: _half_sqrt_pi(fn("erf", v)),
            lambda v: Pow(E, Neg(Pow(v, Int(2)))),
        )
    return _special(
        "erfi", u, x, lambda v: _half_sqrt_pi(fn("erfi", v)), lambda v: Pow(E, Pow(v, Int(2)))
    )


def _special(kind: str, u: Expr, x: Sym, build: Builder, integrand: Builder) -> SpecialEntry | None:
    """The entry ``∫ integrand(u) dx = \\frac{1}{a} build(u)`` for ``u = ax + b``,
    or ``None`` if ``u`` is not linear in ``x``."""
    parts = linear_parts(u, x)
    if parts is None:
        return None
    a, _b = parts
    g = build(u)
    result = tidy(g if rational(a) == 1 else mul(_reciprocal(a), g))
    formula = Eq(Integral(integrand(x), x), build(x))
    return SpecialEntry(Entry(result, kind, formula, u, a), _definition(kind, x))


def _reciprocal(a: Expr) -> Expr:
    """``\\frac{1}{a}``, with the root in the numerator for a surd
    (``\\frac{1}{\\sqrt{2}/2} = \\sqrt{2}``)."""
    found = surd_of(a)
    if found is None or found[0] == 0:
        return Frac(Int(1), a)
    c, n = found
    return surd_expr((1 / (c * n), n))


def special(node: Integral, _ctx: Context) -> Step | None:
    """A special-function entry, for ``x`` or a linear argument."""
    x, f = node.var, node.expr
    found = special_entry(f, x)
    if found is None:
        return None
    entry = found.entry
    params: dict[str, Expr] = {"formula": entry.formula, "definition": found.definition, "x": x}
    if entry.linear:
        shifted = rational(entry.slope) == 1  # x + b: nothing to divide by
        return rewrite_step(
            "int.special_linear",
            "int-special-shifted" if shifted else "int-special-linear",
            node,
            entry.result,
            {**params, "u": entry.inner, "a": entry.slope},
            cost=0.6,
        )
    return rewrite_step(
        "int.special",
        f"int-special-{entry.kind}",
        node,
        entry.result,
        params,
        cost=0.5,
    )


# -- the exponent as a square -------------------------------------------------------------
def _exponent(e: Expr) -> Expr | None:
    """``w`` for ``e^w`` or ``\\exp w``."""
    if isinstance(e, Pow) and e.base == E:
        return e.exp
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1:
        return e.args[0]
    return None


def _exponential(f: Expr, x: Sym) -> Expr | None:
    """The first ``e^w`` in ``f`` with ``w`` depending on ``x``."""
    return next((n for _, n in f.walk() if _exponent(n) is not None and depends(n, x)), None)


def _is_square(w: Expr, x: Sym) -> bool:
    """``w = ±u^2`` with ``u`` linear: already the form of the entries."""
    square = w.arg if isinstance(w, Neg) else w
    return (
        isinstance(square, Pow)
        and rational(square.exp) == 2
        and linear_parts(square.base, x) is not None
    )


def _as_square(w: Expr, x: Sym) -> tuple[Expr, Fraction] | None:
    """A quadratic ``w = ax^2 + bx + c`` (rational coefficients) as
    ``(±u^2, k)`` with ``u = \\sqrt{|a|}(x + \\frac{b}{2a})`` and
    ``k = c - \\frac{b^2}{4a}``."""
    p = as_poly(w, x)
    if p is None or poly.degree(p) != 2:
        return None
    c, b, a = p
    shift = b / (2 * a)
    k = c - b * b / (4 * a)
    r, n = sqrt_rational(abs(a))  # \\sqrt{|a|} = r\\sqrt{n}
    slope = tidy(mul(surd_expr((r, n)), x))
    u = tidy(add(slope, surd_expr((r * shift, n)))) if shift else slope
    square: Expr = Pow(u, Int(2))
    return (Neg(square) if a < 0 else square), k


def _exp_square(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return
    moving = [(b, e) for b, e in terms[0].factors if _moving(b, e, x)]
    if len(moving) != 1 or moving[0][0] != E:
        return
    target = _exponential(f, x)
    w = None if target is None else _exponent(target)
    if target is None or w is None or _is_square(w, x):
        return
    found = _as_square(w, x)
    if found is None:
        return
    square, k = found
    g = _replace_node(f, target, Pow(E, square))
    rule = "int.exp_square"
    if k == 0:
        params: dict[str, Param] = {"q": w, "square": square}
        d = _rewritten(node, None, g, rule, "int-exp-square", params, search)
    else:
        shifted = add(square, num(k)) if k > 0 else add(square, Neg(num(-k)))
        params = {"q": w, "square": shifted, "c": _exp_of(k)}
        d = _rewritten(node, _exp_of(k), g, rule, "int-exp-complete-square", params, search)
    if d is not None:
        yield d


def _exp_of(k: Fraction) -> Expr:
    """``e^k`` (``e`` for ``k = 1``)."""
    return E if k == 1 else Pow(E, num(k))


def _rewritten(  # noqa: PLR0917 - the parts of one rewrite
    node: Integral,
    constant: Expr | None,
    g: Expr,
    rule: str,
    message: str,
    params: dict[str, Param],
    search: Search,
) -> Derivation | None:
    """``\\int f\\,dx = c\\int g\\,dx`` as one step (the constant ``c``, if
    any, taken out at once), then ``\\int g\\,dx`` solved."""
    x = node.var
    inner = Integral(g, x)
    after = inner if constant is None else mul(constant, inner)
    shown: dict[str, Param] = {"f": node.expr, "g": g, **params}
    step = rewrite_step(rule, message, node, after, shown, cost=REWRITE_COST)
    rest = search.everything(after)
    if rest is None:
        return None
    return tidied(Derivation(node, after, (step,), REWRITE_COST).then(rest), search.ctx)


def _replace_node(e: Expr, old: Expr, new: Expr) -> Expr:
    key = canonical_key(old)

    def go(n: Expr) -> Expr:
        if canonical_key(n) == key:
            return new
        kids = n.children()
        if not kids:
            return n
        out = tuple(go(k) for k in kids)
        return n if out == kids else n.rebuild(out)

    return go(e)


# -- shifting the exponent to the denominator ---------------------------------------------
def _exp_shift(node: Integral, search: Search) -> Iterator[Derivation]:
    """``\\frac{e^{ax + b}}{cx + d}``: ``e^{ax + b} = e^k e^{\\frac{a}{c}(cx + d)}``."""
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return
    moving = [(b, e) for b, e in terms[0].factors if _moving(b, e, x)]
    if len(moving) != 2:
        return
    for (den, power), (top, exp) in (moving, moving[::-1]):
        if power != -1 or top != E or not isinstance(exp, Expr):
            continue
        d_parts, e_parts = linear_parts(den, x), linear_parts(exp, x)
        if d_parts is None or e_parts is None:
            continue
        values = [rational(v) for v in (*e_parts, *d_parts)]
        if any(v is None for v in values):
            continue
        a, b, c, d = (v for v in values if v is not None)
        ratio = a / c
        k = b - ratio * d
        if k == 0:
            continue  # a multiple of the denominator: the substitution does it
        exponent = den if ratio == 1 else mul(num(ratio), bracketed(den))
        target = _exponential(f, x)
        if target is None:
            return
        shifted = Pow(E, exponent)
        g = _replace_node(f, target, shifted)
        factor = _exp_of(k)
        params: dict[str, Param] = {"old": target, "new": mul(factor, shifted), "c": factor}
        out = _rewritten(node, factor, g, "int.exp_shift", "int-exp-shift", params, search)
        if out is not None:
            yield out
        return


# -- sin u cos u = ½ sin 2u ---------------------------------------------------------------
def _double_angle(node: Integral, search: Search) -> Iterator[Derivation]:
    x, f = node.var, node.expr
    terms = read_sum(f, TIDY)
    if len(terms) != 1:
        return
    t = terms[0]
    sines = [
        i
        for i, (b, e) in enumerate(t.factors)
        if isinstance(b, Apply) and b.fn == "sin" and e == 1 and len(b.args) == 1
    ]
    cosines = [
        i
        for i, (b, e) in enumerate(t.factors)
        if isinstance(b, Apply) and b.fn == "cos" and e == 1 and len(b.args) == 1
    ]
    if len(sines) != 1 or len(cosines) != 1:
        return
    s, c = t.factors[sines[0]][0], t.factors[cosines[0]][0]
    assert isinstance(s, Apply) and isinstance(c, Apply)
    u = s.args[0]
    if canonical_key(u) != canonical_key(c.args[0]) or linear_parts(u, x) is None:
        return
    rest = [fb for i, fb in enumerate(t.factors) if i not in (sines[0], cosines[0])]
    if not any(depends(b, x) and isinstance(e, Fraction) and e < 0 for b, e in rest):
        return  # only over a denominator (\\frac{\\sin x\\cos x}{x}); else t = \\sin u is simpler
    if any(isinstance(b, Apply) and b.fn in _TRIG for b, _ in rest):
        return
    double = fn("sin", tidy(mul(Int(2), bracketed(u))))
    g = write_sum([Term(t.coef / 2, ((double, Fraction(1)), *rest))], TIDY)
    identity = Eq(mul(fn("sin", u), fn("cos", u)), Frac(double, Int(2)))
    out = rewritten(
        node,
        g,
        "int.double_angle_product",
        "int-double-angle-product",
        {"identity": identity},
        search,
        0.8,
    )
    if out is not None:
        yield out


_TRIG = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})


METHODS = [
    Method("int.exp_square", REWRITE_COST, _exp_square),
    Method("int.exp_shift", REWRITE_COST, _exp_shift),
    Method("int.double_angle_product", 0.8, _double_angle),
]
