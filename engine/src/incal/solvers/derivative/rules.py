"""Derivative rules (docs/06 §1, Phase 1 set).

Every rule works on a ``Derivative`` node ``\\frac{d}{dx} f``.

* **Rewrite rules** (one step): constant, identity, power, constant multiple
  and divisor, minus sign, roots and reciprocals as powers, and the table of
  elementary derivatives for ``F(x)`` (:mod:`.table`).
* **Goal rules** (a step with sub-problems, solved by the engine and put
  back together): sum, product, quotient, chain, logarithmic
  differentiation and higher order.

Derivatives of unknown functions of the variable (``\\frac{dy}{dx}`` for a
dependent ``y``, ``f'(x)``) cannot be simplified and stay in the answer.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator

from incal.algebra.simplify import tidy
from incal.core.rules import Context, GoalRule, Plan, RewriteRule, RuleRegistry
from incal.core.steps import Level, Param
from incal.ir.build import add, mul
from incal.ir.match import Bindings, get_expr, get_seq, var_wild
from incal.ir.nodes import (
    Add,
    Apply,
    Derivative,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Wild,
    WildSeq,
)
from incal.ir.normal import rational_value
from incal.solvers.derivative.table import TABLE_KINDS, outer_derivative, product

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


def d(expr: Expr, x: Sym, ctx: Context, order: int = 1) -> Derivative:
    """``\\frac{d}{dx} expr`` in the notation of the problem (∂ for partial
    derivatives)."""
    meta = Meta(hints=ctx.notation) if ctx.notation else None
    return Derivative(expr, x, order, meta)


def times(coefficient: Expr, expr: Expr) -> Expr:
    """``coefficient · expr`` with a leading minus sign pulled out:
    ``-3 · x^{2}`` is built as ``-(3x^{2})``."""
    if isinstance(coefficient, Neg):
        return Neg(mul(coefficient.arg, expr))
    return mul(coefficient, expr)


def negated(e: Expr) -> Expr:
    """``-e`` without a double minus."""
    return e.arg if isinstance(e, Neg) else Neg(e)


def depends(e: Expr, x: Sym) -> bool:
    """True if ``e`` depends on ``x``."""
    return not e.free_of(x)


def is_irreducible(e: Derivative) -> bool:
    """The derivative of an unknown function of the variable itself
    (``\\frac{dy}{dx}``, ``f'(x)``): no rule can simplify it."""
    f = e.expr
    return (
        isinstance(f, Apply)
        and not f.is_known
        and all(isinstance(a, Sym) for a in f.args)
        and e.var in f.args
    )


# -- formulas shown in explanations ---------------------------------------------
_DEPENDENT = Meta(hints=("dependent",))


def unknown(name: str, x: Sym) -> Expr:
    """A function ``name`` of ``x`` written as just ``name`` (``f``, ``u``)."""
    return Apply(name, (x,), _DEPENDENT)


def fresh_name(avoid: Expr, preferred: tuple[str, ...] = ("u", "v", "w", "t")) -> str:
    """A one-letter name for an inner function that is not a symbol of the
    problem."""
    used = {s.name for s in avoid.free_symbols()}
    return next((n for n in preferred if n not in used), "u")


def _formula(b: Bindings, ctx: Context, kind: str) -> Expr:
    """The general rule, written with the problem's variable (shown in the
    explanation, never used for computing)."""
    x = _var(b)
    f, g, c, n = unknown("f", x), unknown("g", x), Sym("c"), Sym("n")
    match kind:
        case "constant":
            return Eq(d(c, x, ctx), Int(0))
        case "power":
            return Eq(d(Pow(x, n), x, ctx), mul(n, Pow(x, add(n, Neg(Int(1))))))
        case "negation":
            return Eq(d(Neg(f), x, ctx), Neg(d(f, x, ctx)))
        case "constant_multiple":
            return Eq(d(mul(c, f), x, ctx), mul(c, d(f, x, ctx)))
        case "constant_divisor":
            return Eq(d(Frac(f, c), x, ctx), mul(Frac(Int(1), c), d(f, x, ctx)))
        case "sum":
            return Eq(d(add(f, g), x, ctx), add(d(f, x, ctx), d(g, x, ctx)))
        case "product":
            return Eq(
                d(mul(f, g), x, ctx),
                add(mul(d(f, x, ctx), g), mul(f, d(g, x, ctx))),
            )
        case "quotient":
            return Eq(
                d(Frac(f, g), x, ctx),
                Frac(
                    add(mul(d(f, x, ctx), g), Neg(mul(f, d(g, x, ctx)))),
                    Pow(g, Int(2)),
                ),
            )
        case "log_diff":
            return Eq(
                d(Pow(f, g), x, ctx),
                mul(Pow(f, g), d(mul(g, Apply("ln", (f,))), x, ctx)),
            )
    raise ValueError(kind)  # pragma: no cover


def _params(
    kind: str, **extra: Callable[[Bindings, Context], Param]
) -> Callable[[Bindings, Context], dict[str, Param]]:
    def params(b: Bindings, ctx: Context) -> dict[str, Param]:
        out: dict[str, Param] = {"x": _var(b), "formula": _formula(b, ctx, kind)}
        for key, fn in extra.items():
            out[key] = fn(b, ctx)
        return out

    return params


# -- d/dx c = 0 ----------------------------------------------------------------
CONSTANT = registry.add(
    RewriteRule(
        id="diff.constant",
        pattern=Derivative(_c, _X),
        guard=lambda b, _ctx: get_expr(b, "c").free_of(_var(b)),
        build=lambda _b, _ctx: Int(0),
        message="diff-constant",
        params=_params("constant", c=lambda b, _ctx: get_expr(b, "c")),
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
        params=_params("power", n=lambda b, _ctx: get_expr(b, "n")),
        cost=1.0,
        level=Level.MAJOR,
    )
)


# -- d/dx \sqrt[k]{u} → d/dx u^{1/k}, k even ----------------------------------------
def _even_index(b: Bindings, _ctx: Context) -> bool:
    # For odd k, the real root of a negative u differs from the principal
    # power u^{1/k}; odd roots have a table entry instead.
    k = get_expr(b, "k")
    return isinstance(k, Int) and k.value >= 2 and k.value % 2 == 0


def _root_as_power(b: Bindings) -> Eq:
    u, k = get_expr(b, "u"), get_expr(b, "k")
    return Eq(Root(u, k), Pow(u, Frac(Int(1), k)))


ROOT_AS_POWER = registry.add(
    RewriteRule(
        id="diff.root_as_power",
        pattern=Derivative(Root(Wild("u"), Wild("k")), _X),
        guard=lambda b, ctx: _even_index(b, ctx) and depends(get_expr(b, "u"), _var(b)),
        build=lambda b, ctx: d(_root_as_power(b).rhs, _var(b), ctx),
        message="diff-root-as-power",
        params=lambda b, _ctx: {"x": _var(b), "formula": _root_as_power(b)},
        cost=0.5,
        level=Level.MINOR,
    )
)


# -- d/dx c/u^n → d/dx c·u^{-n}, c free of x -------------------------------------------
def _as_power(den: Expr, x: Sym) -> tuple[Expr, Expr, Expr]:
    """``den = k · base^n`` with ``k`` and ``n`` free of ``x``: returns
    ``(k, base, n)`` (``k`` is 1 if absent, ``n`` is 1 if ``den`` is no
    power)."""
    consts: list[Expr] = []
    core = den
    if isinstance(den, Mul):
        consts = [f for f in den.factors if not depends(f, x)]
        varying = [f for f in den.factors if depends(f, x)]
        core = mul(*varying)
    k = mul(*consts) if consts else Int(1)
    if isinstance(core, Pow) and core.exp.free_of(x):
        return k, core.base, core.exp
    if isinstance(core, Root) and isinstance(core.index, Int) and core.index.value % 2 == 0:
        return k, core.radicand, Frac(Int(1), core.index)
    return k, core, Int(1)


def _reciprocal_rewrite(b: Bindings) -> Eq | None:
    x, c, den = _var(b), get_expr(b, "c"), get_expr(b, "den")
    k, base, n = _as_power(den, x)
    coefficient = c if k == Int(1) else Frac(c, k)
    power = Pow(base, negated(n))
    rhs = power if coefficient == Int(1) else times(coefficient, power)
    return Eq(Frac(c, den), rhs)


RECIPROCAL_AS_POWER = registry.add(
    RewriteRule(
        id="diff.reciprocal_as_power",
        pattern=Derivative(Frac(_c, Wild("den")), _X),
        guard=lambda b, _ctx: (
            get_expr(b, "c").free_of(_var(b))
            and depends(get_expr(b, "den"), _var(b))
            and _reciprocal_rewrite(b) is not None
        ),
        build=lambda b, ctx: d(_rhs(_reciprocal_rewrite(b)), _var(b), ctx),
        message="diff-reciprocal-as-power",
        params=lambda b, _ctx: {"x": _var(b), "formula": _rhs_eq(_reciprocal_rewrite(b))},
        cost=0.5,
        level=Level.MINOR,
    )
)


def _rhs(eq: Eq | None) -> Expr:
    if eq is None:  # pragma: no cover - guarded
        raise ValueError("no rewrite")
    return eq.rhs


def _rhs_eq(eq: Eq | None) -> Eq:
    if eq is None:  # pragma: no cover - guarded
        raise ValueError("no rewrite")
    return eq


# -- d/dx (-f) = -(d/dx f) -------------------------------------------------------
NEGATION = registry.add(
    RewriteRule(
        id="diff.negation",
        pattern=Derivative(Neg(_f), _X),
        build=lambda b, ctx: Neg(d(get_expr(b, "f"), _var(b), ctx)),
        message="diff-negation",
        params=_params("negation"),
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


def _constant_multiple(b: Bindings, ctx: Context) -> Expr | None:
    consts, rest = _split_constants(b)
    if not consts or not rest:
        return None
    return mul(*consts, d(mul(*rest), _var(b), ctx))


CONSTANT_MULTIPLE = registry.add(
    RewriteRule(
        id="diff.constant_multiple",
        pattern=Derivative(Mul((WildSeq("fs"),)), _X),
        build=_constant_multiple,
        message="diff-constant-multiple",
        params=_params("constant_multiple", c=lambda b, _ctx: mul(*_split_constants(b)[0])),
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
        build=lambda b, ctx: mul(Frac(Int(1), get_expr(b, "c")), d(get_expr(b, "f"), _var(b), ctx)),
        message="diff-constant-divisor",
        params=_params("constant_divisor", c=lambda b, _ctx: get_expr(b, "c")),
        cost=1.0,
        level=Level.MAJOR,
    )
)


# -- log_b u with a variable base: change to natural logarithms --------------------------
def _change_of_base(b: Bindings) -> Eq:
    base, u = get_expr(b, "base"), get_expr(b, "u")
    return Eq(Apply("log", (base, u)), Frac(Apply("ln", (u,)), Apply("ln", (base,))))


LOG_CHANGE_BASE = registry.add(
    RewriteRule(
        id="diff.log_change_base",
        pattern=Derivative(Apply("log", (Wild("base"), Wild("u"))), _X),
        guard=lambda b, _ctx: depends(get_expr(b, "base"), _var(b)),
        build=lambda b, ctx: d(_change_of_base(b).rhs, _var(b), ctx),
        message="diff-log-change-base",
        params=lambda b, _ctx: {"x": _var(b), "formula": _change_of_base(b)},
        cost=0.5,
        level=Level.MINOR,
    )
)


# -- the table: d/dx F(x) = F'(x) --------------------------------------------------------
def _table_rule(kind: str) -> RewriteRule:
    def outer(b: Bindings) -> Expr | None:
        x, f = _var(b), get_expr(b, "f")
        o = outer_derivative(f, x)
        if o is None or o.kind != kind or o.inner != x:
            return None
        return o.derivative

    def guard(b: Bindings, _ctx: Context) -> bool:
        return outer(b) is not None

    def build(b: Bindings, _ctx: Context) -> Expr | None:
        return outer(b)

    def params(b: Bindings, ctx: Context) -> dict[str, Param]:
        x, f = _var(b), get_expr(b, "f")
        rhs = outer(b)
        return {"x": x, "formula": Eq(d(f, x, ctx), rhs if rhs is not None else f)}

    def conditions(b: Bindings, _ctx: Context) -> tuple[Expr, ...]:
        o = outer_derivative(get_expr(b, "f"), _var(b))
        return o.conditions if o is not None else ()

    return RewriteRule(
        id=f"diff.{kind}",
        pattern=Derivative(_f, _X),
        guard=guard,
        build=build,
        message=f"diff-{kind.replace('_', '-')}",
        params=params,
        conditions=conditions,
        cost=1.0,
        level=Level.MAJOR,
    )


TABLE_RULES: tuple[RewriteRule, ...] = tuple(
    registry.add(_table_rule(kind)) for kind in TABLE_KINDS
)
"""``d/dx F(x) = F'(x)`` for every table entry (``diff.sin``, ``diff.ln``, …)."""


# -- d/dx (f ± g ± …) = d/dx f ± d/dx g ± … ------------------------------------------------
def _sum_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    x = _var(b)
    terms = get_seq(b, "ts")
    signs = tuple(isinstance(t, Neg) for t in terms)
    goals = tuple(d(t.arg if isinstance(t, Neg) else t, x, ctx) for t in terms)

    def signed(parts: tuple[Expr, ...]) -> Expr:
        return add(*(Neg(p) if s else p for p, s in zip(parts, signs, strict=True)))

    yield Plan(
        subgoals=goals,
        combine=lambda results: tidy(signed(results)),
        show=signed(goals),
        params={"x": x, "formula": _formula(b, ctx, "sum")},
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


# -- d/dx (f g h) = f' g h + f g' h + f g h' ----------------------------------------------------
def _product_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    x = _var(b)
    factors = get_seq(b, "fs")
    goals = tuple(d(f, x, ctx) for f in factors)

    def expand(parts: tuple[Expr, ...]) -> Expr:
        return add(
            *(
                product(*(parts[i] if i == j else f for i, f in enumerate(factors)))
                for j in range(len(factors))
            )
        )

    yield Plan(
        subgoals=goals,
        combine=lambda results: tidy(expand(results)),
        show=add(
            *(
                mul(*(goals[i] if i == j else f for i, f in enumerate(factors)))
                for j in range(len(factors))
            )
        ),
        params={"x": x, "formula": _formula(b, ctx, "product")},
    )


PRODUCT = registry.add(
    GoalRule(
        id="diff.product",
        pattern=Derivative(Mul((WildSeq("fs"),)), _X),
        guard=lambda b, _ctx: all(depends(f, _var(b)) for f in get_seq(b, "fs")),
        plans=_product_plans,
        message="diff-product",
        cost=2.0,
        level=Level.MAJOR,
    )
)


# -- d/dx (f/g) = (f' g - f g') / g^2 ------------------------------------------------------------
def _quotient_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    x = _var(b)
    f, g = get_expr(b, "f"), get_expr(b, "g")
    goals = (d(f, x, ctx), d(g, x, ctx))

    def formula(df: Expr, dg: Expr, flat: bool) -> Expr:
        left = product(df, g) if flat else mul(df, g)
        right = product(f, dg) if flat else mul(f, dg)
        return Frac(add(left, negated(right)), Pow(g, Int(2)))

    yield Plan(
        subgoals=goals,
        combine=lambda results: tidy(formula(results[0], results[1], flat=True)),
        show=formula(goals[0], goals[1], flat=False),
        params={"x": x, "formula": _formula(b, ctx, "quotient")},
    )


QUOTIENT = registry.add(
    GoalRule(
        id="diff.quotient",
        pattern=Derivative(Frac(_f, Wild("g")), _X),
        guard=lambda b, _ctx: (
            depends(get_expr(b, "f"), _var(b)) and depends(get_expr(b, "g"), _var(b))
        ),
        plans=_quotient_plans,
        message="diff-quotient",
        cost=2.5,
        level=Level.MAJOR,
    )
)


# -- d/dx F(u) = F'(u) · du/dx ------------------------------------------------------------------
def _chain_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    x, f = _var(b), get_expr(b, "f")
    o = outer_derivative(f, x)
    if o is None:  # pragma: no cover - guarded
        return
    du = d(o.inner, x, ctx)
    name = fresh_name(f)
    big_u = unknown(name, x)
    general = outer_derivative(f.replace_at(o.path, big_u), x)
    outer_formula = Eq(
        d(f.replace_at(o.path, big_u), x, ctx),
        product(general.derivative if general else big_u, d(big_u, x, ctx)),
    )
    yield Plan(
        subgoals=(du,),
        combine=lambda results: tidy(product(o.derivative, results[0])),
        show=product(o.derivative, du),
        params={"x": x, "u": o.inner, "name": Sym(name), "formula": outer_formula},
        bindings=((name, o.inner),),
        conditions=o.conditions,
    )


def _chain_guard(b: Bindings, _ctx: Context) -> bool:
    x, f = _var(b), get_expr(b, "f")
    o = outer_derivative(f, x)
    return o is not None and o.inner != x and depends(o.inner, x)


CHAIN = registry.add(
    GoalRule(
        id="diff.chain",
        pattern=Derivative(_f, _X),
        guard=_chain_guard,
        plans=_chain_plans,
        message="diff-chain",
        cost=2.0,
        level=Level.MAJOR,
    )
)


# -- d/dx f^g = f^g · d/dx (g ln f), f > 0 ----------------------------------------------------
def _log_diff_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    x, f, g = _var(b), get_expr(b, "base"), get_expr(b, "exp")
    whole = Pow(f, g)
    inner = d(product(g, Apply("ln", (f,))), x, ctx)
    yield Plan(
        subgoals=(inner,),
        combine=lambda results: tidy(product(whole, results[0])),
        show=product(whole, inner),
        params={"x": x, "formula": _formula(b, ctx, "log_diff")},
        conditions=(Gt(f, Int(0)),),
    )


LOG_DIFF = registry.add(
    GoalRule(
        id="diff.log_diff",
        pattern=Derivative(Pow(Wild("base"), Wild("exp")), _X),
        guard=lambda b, _ctx: (
            depends(get_expr(b, "base"), _var(b)) and depends(get_expr(b, "exp"), _var(b))
        ),
        plans=_log_diff_plans,
        message="diff-log-diff",
        cost=3.0,
        level=Level.MAJOR,
        method_note="method-logarithmic-differentiation",
    )
)


# -- d^n/dx^n f = d/dx (d^{n-1}/dx^{n-1} f) ---------------------------------------------
def _is_higher_order(e: Expr, _bindings: object = None) -> bool:
    return isinstance(e, Derivative) and e.order >= 2


def _higher_order_plans(b: Bindings, ctx: Context) -> Iterator[Plan]:
    dd = get_expr(b, "d")
    if not isinstance(dd, Derivative):  # pragma: no cover - guarded by the pattern
        return
    var = dd.var
    inner = d(dd.expr, var, ctx, dd.order - 1)
    yield Plan(
        subgoals=(inner,),
        combine=lambda results: d(results[0], var, ctx),
        show=d(inner, var, ctx),
        params={
            "x": var,
            "order": dd.order,
            "formula": Eq(dd, d(inner, var, ctx)),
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

LOCAL_RULES: tuple[RewriteRule, ...] = (
    CONSTANT,
    IDENTITY,
    POWER,
    ROOT_AS_POWER,
    RECIPROCAL_AS_POWER,
    NEGATION,
    CONSTANT_MULTIPLE,
    CONSTANT_DIVISOR,
    LOG_CHANGE_BASE,
    *TABLE_RULES,
)
"""Rewrite rules on a single ``Derivative``, in priority order."""

GOAL_RULES: tuple[GoalRule, ...] = (
    HIGHER_ORDER,
    SUM,
    PRODUCT,
    QUOTIENT,
    LOG_DIFF,
    CHAIN,
)
"""Goal rules, tried after the rewrite rules."""
