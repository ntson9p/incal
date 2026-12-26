"""The table of elementary derivatives (docs/06 §1).

:func:`outer_derivative` splits ``F(u)`` into the outer function ``F`` and
the inner part ``u`` and returns ``F'(u)``. With ``u = x`` it is a table rule
(``\\frac{d}{dx}\\sin x = \\cos x``); otherwise the chain rule multiplies by
``\\frac{du}{dx}``.

Every formula holds for the principal values the verifier computes, not only
on the textbook domain (``\\operatorname{arcosh}`` uses
``\\frac{1}{\\sqrt{u-1}\\sqrt{u+1}}``, which equals ``\\frac{1}{\\sqrt{u^2-1}}``
for ``u > 1`` and stays right for ``u < -1``).

The special functions of several arguments (:data:`SPECIAL_TABLE`) are
differentiated by one argument, the only one that depends on ``x``: the
amplitude of an incomplete elliptic integral, the parameter of a complete
one, the last argument of ``{}_2F_1``, ``Γ(a, ·)`` and ``E_n``. When more
than one argument depends on ``x`` there is no table entry.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction

from incal.ir.build import E, num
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


def _sin_sq(u: Expr) -> Expr:
    return squared_fn("sin", u)


def _delta(m: Expr, u: Expr) -> Expr:
    """``1 - m\\sin^2 u``."""
    return Add((Int(1), Neg(product(m, _sin_sq(u)))))


def _shifted(e: Expr, k: int) -> Expr:
    """``e + k`` as a number when ``e`` is one (``n + 1``, ``2``)."""
    value = rational_value(e)
    if value is not None:
        return num(value + k)
    return Add((e, Int(k) if k > 0 else Neg(Int(-k))))


def _ratio(top: tuple[Expr, ...], bottom: Expr) -> Expr:
    """``\\frac{ab}{c}`` (a number when all are numbers)."""
    values = [rational_value(t) for t in (*top, bottom)]
    if all(v is not None for v in values) and values[-1] != 0:
        result = Fraction(1)
        for v in values[:-1]:
            assert v is not None
            result *= v
        assert values[-1] is not None
        return num(result / values[-1])
    return Frac(product(*top), bottom)


def _elliptic_k_derivative(args: tuple[Expr, ...]) -> Expr:
    """``K'(m) = \\frac{E(m) - (1 - m)K(m)}{2m(1 - m)}``."""
    (m,) = args
    one_minus = Add((Int(1), Neg(m)))
    top = Add((fn("EllipticE", m), Neg(product(one_minus, fn("EllipticK", m)))))
    return Frac(top, product(Int(2), m, one_minus))


def _elliptic_e_derivative(args: tuple[Expr, ...]) -> Expr:
    """``E'(m) = \\frac{E(m) - K(m)}{2m}``."""
    (m,) = args
    return Frac(Add((fn("EllipticE", m), Neg(fn("EllipticK", m)))), product(Int(2), m))


def _expint_derivative(args: tuple[Expr, ...]) -> Expr:
    """``\\frac{d}{dx}E_n(x) = -E_{n-1}(x)``; ``E_0(x) = \\frac{e^{-x}}{x}``."""
    n, u = args
    if rational_value(n) == 1:
        return Neg(Frac(Pow(E, Neg(u)), u))
    return Neg(Apply("expint", (_shifted(n, -1), u)))


def _bessel_derivative(args: tuple[Expr, ...]) -> Expr:
    """``J_0'(x) = -J_1(x)``, ``J_n'(x) = \\frac{J_{n-1}(x) - J_{n+1}(x)}{2}``"""
    n, u = args
    if rational_value(n) == 0:
        return Neg(Apply("besselj", (Int(1), u)))
    before, after = (Apply("besselj", (_shifted(n, k), u)) for k in (-1, 1))
    return Frac(Add((before, Neg(after))), Int(2))


@dataclass(frozen=True)
class Special:
    """A derivative formula of a special function: by the argument at
    ``index``, with the conditions it needs (removable singularities of the
    formula), under the message suffix ``kind``."""

    kind: str
    index: int
    formula: Callable[[tuple[Expr, ...]], Expr]
    conditions: Callable[[tuple[Expr, ...]], tuple[Expr, ...]] = lambda _args: ()


SPECIAL_TABLE: dict[tuple[str, int], tuple[Special, ...]] = {
    ("Gamma", 1): (Special("gamma", 0, lambda a: Mul((fn("Gamma", a[0]), fn("digamma", a[0])))),),
    ("digamma", 1): (Special("digamma", 0, lambda a: Apply("polygamma", (Int(1), a[0]))),),
    ("polygamma", 2): (
        Special("polygamma", 1, lambda a: Apply("polygamma", (_shifted(a[0], 1), a[1]))),
    ),
    ("EllipticF", 2): (Special("elliptic_f", 0, lambda a: _one_over(_sqrt(_delta(a[1], a[0])))),),
    ("EllipticE", 2): (Special("elliptic_e", 0, lambda a: _sqrt(_delta(a[1], a[0]))),),
    ("EllipticPi", 3): (
        Special(
            "elliptic_pi",
            1,
            lambda a: _one_over(product(_delta(a[0], a[1]), _sqrt(_delta(a[2], a[1])))),
        ),
    ),
    ("EllipticK", 1): (
        Special(
            "elliptic_k",
            0,
            _elliptic_k_derivative,
            lambda a: (Ne(a[0], Int(0)), Ne(a[0], Int(1))),
        ),
    ),
    ("EllipticE", 1): (
        Special("elliptic_e_complete", 0, _elliptic_e_derivative, lambda a: (Ne(a[0], Int(0)),)),
    ),
    ("hyp2f1", 4): (
        Special(
            "hyp2f1",
            3,
            lambda a: product(
                _ratio((a[0], a[1]), a[2]),
                Apply("hyp2f1", (_shifted(a[0], 1), _shifted(a[1], 1), _shifted(a[2], 1), a[3])),
            ),
        ),
    ),
    ("uppergamma", 2): (
        Special(
            "uppergamma",
            1,
            lambda a: Neg(Mul((Pow(a[1], _shifted(a[0], -1)), Pow(E, Neg(a[1]))))),
        ),
    ),
    ("expint", 2): (Special("expint", 1, _expint_derivative),),
    ("besselj", 2): (Special("besselj", 1, _bessel_derivative),),
}
"""``\\frac{∂}{∂u}`` of the special functions by one argument ``u``, keyed by
the function and its number of arguments. ``Π(n|m)`` (complete, third
kind) has no entry: its derivative by ``m`` is not short."""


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
        special = _special_outer(e, x)
        if special is not None or (e.fn, len(e.args)) in SPECIAL_TABLE:
            return special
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


def _special_outer(e: Apply, x: Sym) -> Outer | None:
    """``F(…, u, …)`` for a function of :data:`SPECIAL_TABLE` whose only
    argument that depends on ``x`` is ``u``, or ``None``."""
    entries = SPECIAL_TABLE.get((e.fn, len(e.args)), ())
    moving = [i for i, a in enumerate(e.args) if not a.free_of(x)]
    if len(moving) != 1:
        return None
    for entry in entries:
        if entry.index == moving[0]:
            return Outer(
                e.args[entry.index],
                entry.formula(e.args),
                entry.kind,
                (entry.index,),
                entry.conditions(e.args),
            )
    return None


SPECIAL_KINDS: tuple[str, ...] = tuple(
    dict.fromkeys(entry.kind for entries in SPECIAL_TABLE.values() for entry in entries)
)
"""Message suffixes of the special-function entries, each once."""

TABLE_KINDS: tuple[str, ...] = (
    *FUNCTION_TABLE,
    "ln_abs",
    "log",
    "exp_base",
    "odd_root",
    *SPECIAL_KINDS,
)
"""Message suffixes of the table rules (``diff-sin``, ``diff-exp-base``, …);
``power`` and ``exp`` (``e^x``) have rules of their own."""
