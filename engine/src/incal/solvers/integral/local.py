"""Local integration rules (docs/06 §2.1): each is always right to apply.

* ``int.table`` / ``int.table_linear``: a standard antiderivative, for the
  variable or a linear argument ``ax + b``;
* ``int.constant``: ``\\int c\\,dx = cx``;
* ``int.sum``: the integral of a sum is the sum of the integrals;
* ``int.negation``: ``\\int -f\\,dx = -\\int f\\,dx``;
* ``int.constant_multiple``: ``\\int c f\\,dx = c \\int f\\,dx``.
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Level, Step
from incal.ir.build import mul, num
from incal.ir.nodes import Add, Eq, Expr, Int, Integral, Neg, Sym
from incal.solvers.integral.common import depends, rational, rewrite_step, split_constant
from incal.solvers.integral.table import table_entry

_f, _g, _c = Sym("f"), Sym("g"), Sym("c")


def table(node: Integral, ctx: Context) -> Step | None:
    """A table entry, for ``x`` or a linear argument."""
    x, f = node.var, node.expr
    entry = table_entry(f, x, ctx.assumptions)
    if entry is None:
        return None
    if entry.linear:
        return rewrite_step(
            "int.table_linear",
            "int-linear",
            node,
            entry.result,
            {"formula": entry.formula, "u": entry.inner, "a": entry.slope, "x": x},
            cost=0.6,
            conditions=entry.conditions,
        )
    return rewrite_step(
        "int.table",
        f"int-table-{entry.kind}",
        node,
        entry.result,
        {"formula": entry.formula, "x": x},
        cost=0.5,
        conditions=entry.conditions,
    )


def constant(node: Integral, _ctx: Context) -> Step | None:
    """``\\int c\\,dx = cx``."""
    x, f = node.var, node.expr
    if depends(f, x):
        return None
    return rewrite_step(
        "int.constant",
        "int-constant",
        node,
        x if f == Int(1) else mul(f, x),
        {"c": f, "x": x, "formula": Eq(Integral(_c, x), mul(_c, x))},
        cost=0.3,
    )


def sum_rule(node: Integral, _ctx: Context) -> Step | None:
    """``\\int (f ± g)\\,dx = \\int f\\,dx ± \\int g\\,dx``."""
    x, f = node.var, node.expr
    if not isinstance(f, Add):
        return None
    parts: list[Expr] = []
    for t in f.terms:
        if isinstance(t, Neg):
            parts.append(Neg(Integral(t.arg, x)))
        else:
            parts.append(Integral(t, x))
    return rewrite_step(
        "int.sum",
        "int-sum",
        node,
        Add(tuple(parts)),
        {"formula": Eq(Integral(Add((_f, _g)), x), Add((Integral(_f, x), Integral(_g, x))))},
        cost=0.2,
        level=Level.MINOR,
    )


def negation(node: Integral, _ctx: Context) -> Step | None:
    """``\\int -f\\,dx = -\\int f\\,dx``."""
    x, f = node.var, node.expr
    if not isinstance(f, Neg):
        return None
    return rewrite_step(
        "int.negation",
        "int-negation",
        node,
        Neg(Integral(f.arg, x)),
        {"formula": Eq(Integral(Neg(_f), x), Neg(Integral(_f, x)))},
        cost=0.2,
        level=Level.MINOR,
    )


def constant_multiple(node: Integral, _ctx: Context) -> Step | None:
    """``\\int c f\\,dx = c\\int f\\,dx`` for ``c`` free of ``x``."""
    x, f = node.var, node.expr
    split = split_constant(f, x)
    if split is None:
        return None
    c, g = split
    after: Expr = mul(c, Integral(g, x))
    value = rational(c)
    if value is not None and value < 0:  # -4\int f, not (-4)\int f
        after = Neg(Integral(g, x) if value == -1 else mul(num(-value), Integral(g, x)))
    return rewrite_step(
        "int.constant_multiple",
        "int-constant-multiple",
        node,
        after,
        {
            "c": c,
            "formula": Eq(Integral(mul(_c, _f), x), mul(_c, Integral(_f, x))),
        },
        cost=0.2,
        level=Level.MINOR,
    )


LOCAL_RULES = [constant, table, negation, sum_rule, constant_multiple]
"""In order: the first that applies is used."""
