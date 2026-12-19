"""Derivative rules, Phase 0 set (docs/10: power, sum, constant multiple).

Every rule works on a ``Derivative`` node ``d/dx f``. The chain, product and
quotient rules and the elementary-function table come in Phase 1.
"""

from __future__ import annotations

from collections.abc import Iterator

from incal.core.rules import Context, GoalRule, Plan, RewriteRule, RuleRegistry
from incal.core.steps import Level
from incal.ir.build import add, mul
from incal.ir.match import Bindings, get_expr, get_seq, var_wild
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Wild,
    WildSeq,
)
from incal.ir.normal import rational_value

registry = RuleRegistry()

_X = var_wild("x")
_f = Wild("f")
_c = Wild("c")
_n = Wild("n")


def _var(b: Bindings) -> Sym:
    v = get_expr(b, "x")
    if not isinstance(v, Sym):  # pragma: no cover - var_wild only matches symbols
        raise TypeError("the variable of a derivative must be a symbol")
    return v


def times(coefficient: Expr, expr: Expr) -> Expr:
    """``coefficient · expr`` with a leading minus sign pulled out:
    ``-3 · x^{2}`` is built as ``-(3x^{2})``."""
    if isinstance(coefficient, Neg):
        return Neg(mul(coefficient.arg, expr))
    return mul(coefficient, expr)


def negated(e: Expr) -> Expr:
    """``-e`` without a double minus."""
    return e.arg if isinstance(e, Neg) else Neg(e)


def _fx(name: str, x: Sym) -> Expr:
    return Apply(name, (x,))


def _formula(b: Bindings, kind: str) -> Expr:
    """The general rule, written with the problem's variable (shown in the
    explanation, never used for computing)."""
    x = _var(b)
    f, g, c, n = _fx("f", x), _fx("g", x), Sym("c"), Sym("n")
    match kind:
        case "constant":
            return Eq(Derivative(c, x), Int(0))
        case "power":
            return Eq(Derivative(Pow(x, n), x), mul(n, Pow(x, add(n, Neg(Int(1))))))
        case "negation":
            return Eq(Derivative(Neg(f), x), Neg(Derivative(f, x)))
        case "constant_multiple":
            return Eq(Derivative(mul(c, f), x), mul(c, Derivative(f, x)))
        case "constant_divisor":
            return Eq(Derivative(Frac(f, c), x), mul(Frac(Int(1), c), Derivative(f, x)))
        case "sum":
            return Eq(Derivative(add(f, g), x), add(Derivative(f, x), Derivative(g, x)))
        case "reciprocal":
            return Eq(Frac(Int(1), Pow(x, n)), Pow(x, Neg(n)))
    raise ValueError(kind)  # pragma: no cover


# -- d/dx c = 0 ----------------------------------------------------------------
CONSTANT = registry.add(
    RewriteRule(
        id="diff.constant",
        pattern=Derivative(_c, _X),
        guard=lambda b, _ctx: get_expr(b, "c").free_of(_var(b)),
        build=lambda _b, _ctx: Int(0),
        message="diff-constant",
        params=lambda b, _ctx: {
            "c": get_expr(b, "c"),
            "x": _var(b),
            "formula": _formula(b, "constant"),
        },
        cost=0.5,
        level=Level.MAJOR,
    )
)

# -- d/dx x = 1 ----------------------------------------------------------------
IDENTITY = registry.add(
    RewriteRule(
        id="diff.identity",
        pattern=Derivative(_X, _X),
        build=lambda _b, _ctx: Int(1),
        message="diff-identity",
        params=lambda b, _ctx: {"x": _var(b)},
        cost=0.5,
        level=Level.MAJOR,
    )
)


# -- d/dx x^n = n x^{n-1}, n free of x -----------------------------------------
def _power(b: Bindings, _ctx: Context) -> Expr | None:
    x, n = _var(b), get_expr(b, "n")
    return times(n, Pow(x, add(n, Neg(Int(1)))))


POWER = registry.add(
    RewriteRule(
        id="diff.power",
        pattern=Derivative(Pow(_X, _n), _X),
        guard=lambda b, _ctx: get_expr(b, "n").free_of(_var(b)),
        build=_power,
        message="diff-power",
        params=lambda b, _ctx: {
            "x": _var(b),
            "n": get_expr(b, "n"),
            "formula": _formula(b, "power"),
        },
        cost=1.0,
        level=Level.MAJOR,
    )
)


# -- d/dx sqrt[k]{x} → d/dx x^{1/k}, k even ---------------------------------------
def _even_index(b: Bindings, _ctx: Context) -> bool:
    # For odd k, the real root of a negative x differs from the principal
    # power x^{1/k}, so the rewrite would change the function there.
    k = get_expr(b, "k")
    return isinstance(k, Int) and k.value >= 2 and k.value % 2 == 0


ROOT_AS_POWER = registry.add(
    RewriteRule(
        id="diff.root_as_power",
        pattern=Derivative(Root(_X, Wild("k")), _X),
        guard=_even_index,
        build=lambda b, _ctx: Derivative(Pow(_var(b), Frac(Int(1), get_expr(b, "k"))), _var(b)),
        message="diff-root-as-power",
        params=lambda b, _ctx: {
            "x": _var(b),
            "formula": Eq(
                Root(_var(b), get_expr(b, "k")), Pow(_var(b), Frac(Int(1), get_expr(b, "k")))
            ),
        },
        cost=0.5,
        level=Level.MINOR,
    )
)


# -- d/dx c/x^n → d/dx c x^{-n}, c and n free of x ----------------------------------
def _reciprocal_exponent(b: Bindings) -> Expr | None:
    x, d = _var(b), get_expr(b, "d")
    if d == x:
        return Int(1)
    if isinstance(d, Pow) and d.base == x and d.exp.free_of(x):
        return d.exp
    return None


def _reciprocal(b: Bindings, _ctx: Context) -> Expr | None:
    x, c, n = _var(b), get_expr(b, "c"), _reciprocal_exponent(b)
    if n is None:
        return None
    p = Pow(x, negated(n))
    return Derivative(p if c == Int(1) else times(c, p), x)


RECIPROCAL_AS_POWER = registry.add(
    RewriteRule(
        id="diff.reciprocal_as_power",
        pattern=Derivative(Frac(_c, Wild("d")), _X),
        guard=lambda b, _ctx: (
            get_expr(b, "c").free_of(_var(b)) and _reciprocal_exponent(b) is not None
        ),
        build=_reciprocal,
        message="diff-reciprocal-as-power",
        params=lambda b, _ctx: {"x": _var(b), "formula": _formula(b, "reciprocal")},
        cost=0.5,
        level=Level.MINOR,
    )
)

# -- d/dx (-f) = -(d/dx f) -------------------------------------------------------
NEGATION = registry.add(
    RewriteRule(
        id="diff.negation",
        pattern=Derivative(Neg(_f), _X),
        build=lambda b, _ctx: Neg(Derivative(get_expr(b, "f"), _var(b))),
        message="diff-negation",
        params=lambda b, _ctx: {"x": _var(b), "formula": _formula(b, "negation")},
        cost=0.5,
        level=Level.MINOR,
    )
)


# -- d/dx (c·f) = c · d/dx f, c free of x ---------------------------------------------
def _split_constants(b: Bindings) -> tuple[tuple[Expr, ...], tuple[Expr, ...]]:
    x = _var(b)
    factors = get_seq(b, "fs")
    return (
        tuple(f for f in factors if f.free_of(x)),
        tuple(f for f in factors if not f.free_of(x)),
    )


def _constant_multiple(b: Bindings, _ctx: Context) -> Expr | None:
    consts, rest = _split_constants(b)
    if not consts or not rest:
        return None
    return mul(*consts, Derivative(mul(*rest), _var(b)))


CONSTANT_MULTIPLE = registry.add(
    RewriteRule(
        id="diff.constant_multiple",
        pattern=Derivative(Mul((WildSeq("fs"),)), _X),
        build=_constant_multiple,
        message="diff-constant-multiple",
        params=lambda b, _ctx: {
            "x": _var(b),
            "c": mul(*_split_constants(b)[0]),
            "formula": _formula(b, "constant_multiple"),
        },
        cost=1.0,
        level=Level.MAJOR,
    )
)


# -- d/dx (f / c) = (1/c) · d/dx f, c free of x, c ≠ 0 -----------------------------------
def _nonzero_constant_divisor(b: Bindings, _ctx: Context) -> bool:
    x, c = _var(b), get_expr(b, "c")
    return c.free_of(x) and not get_expr(b, "f").free_of(x) and rational_value(c) != 0


CONSTANT_DIVISOR = registry.add(
    RewriteRule(
        id="diff.constant_divisor",
        pattern=Derivative(Frac(_f, _c), _X),
        guard=_nonzero_constant_divisor,
        build=lambda b, _ctx: mul(
            Frac(Int(1), get_expr(b, "c")), Derivative(get_expr(b, "f"), _var(b))
        ),
        message="diff-constant-divisor",
        params=lambda b, _ctx: {
            "x": _var(b),
            "c": get_expr(b, "c"),
            "formula": _formula(b, "constant_divisor"),
        },
        cost=1.0,
        level=Level.MAJOR,
    )
)


# -- d^n/dx^n f = d/dx (d^{n-1}/dx^{n-1} f) ---------------------------------------------
def _is_higher_order(e: Expr, _bindings: object = None) -> bool:
    return isinstance(e, Derivative) and e.order >= 2


def _higher_order_plans(b: Bindings, _ctx: Context) -> Iterator[Plan]:
    d = get_expr(b, "d")
    if not isinstance(d, Derivative):  # pragma: no cover - guarded by the pattern
        return
    inner = Derivative(d.expr, d.var, d.order - 1)
    var = d.var
    yield Plan(
        subgoals=(inner,),
        combine=lambda results: Derivative(results[0], var),
        show=Derivative(inner, var),
        params={
            "x": var,
            "order": d.order,
            "formula": Eq(d, Derivative(inner, var)),
        },
    )


HIGHER_ORDER = registry.add(
    GoalRule(
        id="diff.higher_order",
        pattern=Wild("d", _is_higher_order),
        plans=_higher_order_plans,
        message="diff-higher-order",
        cost=0.5,
        level=Level.MAJOR,
    )
)


# -- d/dx (f ± g ± …) = d/dx f ± d/dx g ± … ------------------------------------------------
def _sum_plans(b: Bindings, _ctx: Context) -> Iterator[Plan]:
    x = _var(b)
    terms = get_seq(b, "ts")
    signs = tuple(isinstance(t, Neg) for t in terms)
    goals = tuple(Derivative(t.arg if isinstance(t, Neg) else t, x) for t in terms)

    def signed(parts: tuple[Expr, ...]) -> Expr:
        return add(*(Neg(p) if s else p for p, s in zip(parts, signs, strict=True)))

    yield Plan(
        subgoals=goals,
        combine=signed,
        show=signed(goals),
        params={"x": x, "formula": _formula(b, "sum")},
    )


SUM = registry.add(
    GoalRule(
        id="diff.sum",
        pattern=Derivative(Add((WildSeq("ts"),)), _X),
        plans=_sum_plans,
        message="diff-sum",
        cost=1.0,
        level=Level.MAJOR,
    )
)

LOCAL_RULES: tuple[RewriteRule, ...] = (
    CONSTANT,
    IDENTITY,
    POWER,
    ROOT_AS_POWER,
    RECIPROCAL_AS_POWER,
    NEGATION,
    CONSTANT_MULTIPLE,
    CONSTANT_DIVISOR,
)
"""Rewrite rules on a single ``Derivative``, in priority order."""

GOAL_RULES: tuple[GoalRule, ...] = (HIGHER_ORDER, SUM)
"""Goal rules, tried after the rewrite rules."""
