"""The table of elementary derivatives (docs/06 §1).

:func:`outer_derivative` splits ``F(u)`` into the outer function ``F`` and
the inner part ``u`` and returns ``F'(u)``. With ``u = x`` it is a table rule
(``\\frac{d}{dx}\\sin x = \\cos x``); otherwise the chain rule multiplies by
``\\frac{du}{dx}``.

Every formula holds for the principal values the verifier computes, not only
on the textbook domain (``\\operatorname{arcosh}`` uses
``\\frac{1}{\\sqrt{u-1}\\sqrt{u+1}}``, which equals ``\\frac{1}{\\sqrt{u^2-1}}``
for ``u > 1`` and stays right for ``u < -1``).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from incal.ir.build import E
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Expr,
    Frac,
    Gt,
    Int,
    Meta,
    Mul,
    Ne,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value

_FN_POWER = Meta(hints=("fn_power",))


def fn(name: str, u: Expr) -> Expr:
    """``name(u)``."""
    return Apply(name, (u,))


def squared_fn(name: str, u: Expr) -> Expr:
    """``\\sec^2 u`` (printed in function-power form)."""
    return Pow(fn(name, u), Int(2), _FN_POWER)


def product(*factors: Expr) -> Expr:
    """A product with nested products flattened, factors equal to 1 dropped
    and minus signs pulled to the front: ``product(-a, b) = -(ab)``."""
    flat: list[Expr] = []
    negative = False
    for factor in factors:
        f = factor
        while isinstance(f, Neg):
            negative = not negative
            f = f.arg
        if isinstance(f, Mul):
            flat.extend(f.factors)
        elif f != Int(1):
            flat.append(f)
    body: Expr = Int(1) if not flat else flat[0] if len(flat) == 1 else Mul(tuple(flat))
    return Neg(body) if negative else body


def _one_over(den: Expr) -> Expr:
    return Frac(Int(1), den)


def _sqrt(u: Expr) -> Expr:
    return Root(u, Int(2))


def _sq(u: Expr) -> Expr:
    return Pow(u, Int(2))


def _minus_one(n: Expr) -> Expr:
    """``n - 1`` as written by the power rule (``2 - 1``, ``\\frac{1}{2} - 1``)."""
    return Add((n, Neg(Int(1))))


FUNCTION_TABLE: dict[str, Callable[[Expr], Expr]] = {
    "sin": lambda u: fn("cos", u),
    "cos": lambda u: Neg(fn("sin", u)),
    "tan": lambda u: squared_fn("sec", u),
    "cot": lambda u: Neg(squared_fn("csc", u)),
    "sec": lambda u: Mul((fn("sec", u), fn("tan", u))),
    "csc": lambda u: Neg(Mul((fn("csc", u), fn("cot", u)))),
    "arcsin": lambda u: _one_over(_sqrt(Add((Int(1), Neg(_sq(u)))))),
    "arccos": lambda u: Neg(_one_over(_sqrt(Add((Int(1), Neg(_sq(u))))))),
    "arctan": lambda u: _one_over(Add((Int(1), _sq(u)))),
    "arccot": lambda u: Neg(_one_over(Add((Int(1), _sq(u))))),
    "arcsec": lambda u: _one_over(Mul((fn("abs", u), _sqrt(Add((_sq(u), Neg(Int(1)))))))),
    "arccsc": lambda u: Neg(_one_over(Mul((fn("abs", u), _sqrt(Add((_sq(u), Neg(Int(1))))))))),
    "sinh": lambda u: fn("cosh", u),
    "cosh": lambda u: fn("sinh", u),
    "tanh": lambda u: squared_fn("sech", u),
    "coth": lambda u: Neg(squared_fn("csch", u)),
    "sech": lambda u: Neg(Mul((fn("sech", u), fn("tanh", u)))),
    "csch": lambda u: Neg(Mul((fn("csch", u), fn("coth", u)))),
    "arsinh": lambda u: _one_over(_sqrt(Add((_sq(u), Int(1))))),
    "arcosh": lambda u: _one_over(Mul((_sqrt(Add((u, Neg(Int(1))))), _sqrt(Add((u, Int(1))))))),
    "artanh": lambda u: _one_over(Add((Int(1), Neg(_sq(u))))),
    "exp": lambda u: fn("exp", u),
    "ln": _one_over,
    "abs": lambda u: Frac(u, fn("abs", u)),
}
"""``F'(u)`` for the one-argument built-in functions."""


@dataclass(frozen=True)
class Outer:
    """``F(u)`` split for differentiation: inner part, ``F'(u)``, the table
    entry used (a message suffix) and the conditions the formula needs."""

    inner: Expr
    derivative: Expr
    kind: str
    path: tuple[int, ...]
    """Where ``u`` sits in ``F(u)``."""
    conditions: tuple[Expr, ...] = ()


def outer_derivative(e: Expr, x: Sym) -> Outer | None:
    """Split ``e`` as ``F(u)`` with ``F`` from the table, or ``None``.

    Covers the one-argument functions above, ``\\log_b u``, ``u^n`` (``n``
    free of ``x``), ``e^u``, ``a^u`` (``a > 0`` free of ``x``) and odd roots
    ``\\sqrt[k]{u}``. Even roots are first rewritten as powers by a rule.
    """
    if isinstance(e, Apply) and e.is_known:
        if e.fn == "log":
            base, u = e.args
            if not base.free_of(x):
                return None
            return Outer(u, _one_over(product(u, fn("ln", base))), "log", (1,))
        inner = e.args[0] if e.fn == "ln" and len(e.args) == 1 else None
        if isinstance(inner, Apply) and inner.fn == "abs" and len(inner.args) == 1:
            # \\frac{d}{dx} \\ln|u| = \\frac{1}{u}, for negative u as well
            (u,) = inner.args
            return Outer(u, _one_over(u), "ln_abs", (0, 0), (Ne(u, Int(0)),))
        table = FUNCTION_TABLE.get(e.fn)
        if table is None:
            return None
        (u,) = e.args
        conditions: tuple[Expr, ...] = (Ne(u, Int(0)),) if e.fn == "abs" else ()
        return Outer(u, table(u), e.fn, (0,), conditions)
    if isinstance(e, Pow):
        base, n = e.base, e.exp
        if n.free_of(x) and not base.free_of(x):
            return Outer(base, product(n, Pow(base, _minus_one(n))), "power", (0,))
        if base.free_of(x) and not n.free_of(x):
            if isinstance(base, Const) and base.kind is ConstKind.E:
                return Outer(n, Pow(E, n), "exp", (1,))
            value = rational_value(base)
            if value is not None and (value <= 0 or value == 1):
                return None
            conditions = () if value is not None else (Gt(base, Int(0)),)
            return Outer(n, product(Pow(base, n), fn("ln", base)), "exp_base", (1,), conditions)
        return None
    if isinstance(e, Root):
        k = e.index
        if isinstance(k, Int) and k.value >= 3 and k.value % 2 == 1:
            u = e.radicand
            inner_power = Pow(u, Int(k.value - 1))
            return Outer(
                u,
                _one_over(product(k, Root(inner_power, k))),
                "odd_root",
                (0,),
                (Ne(u, Int(0)),),
            )
    return None


TABLE_KINDS: tuple[str, ...] = (
    *FUNCTION_TABLE,
    "ln_abs",
    "log",
    "exp_base",
    "odd_root",
)
"""Message suffixes of the table rules (``diff-sin``, ``diff-exp-base``, …);
``power`` and ``exp`` (``e^x``) have rules of their own."""
