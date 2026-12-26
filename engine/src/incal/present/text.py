"""Plain-text printer (copy/paste, accessibility, the API's ``text`` fields).

The format is a conventional calculator syntax: ``3*x^2 + 5*x - 7``,
``sin(x)``, ``sqrt(x)``, ``d/dx(x^2)``.
"""

from __future__ import annotations

from incal.ir.claims import PARTS_TEXT, PHRASES, RELATION_TEXT
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    Approx,
    At,
    BigOperator,
    Bounds,
    Claim,
    Const,
    ConstKind,
    Dec,
    Derivative,
    Eq,
    Expr,
    FiniteSet,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Integral,
    Interval,
    Le,
    Limit,
    Lt,
    Mul,
    NamedSet,
    Ne,
    Neg,
    Or,
    Piecewise,
    Pow,
    Rat,
    Root,
    SetKind,
    Sym,
    Table,
    Transform,
    Tuple,
    Union,
    Wild,
    WildSeq,
    int_text,
)
from incal.ir.sequences import is_subscript
from incal.ir.transforms import step_name
from incal.present.latex import (
    MAX_PRIMES,
    PREC_ADD,
    PREC_ATOM,
    PREC_MUL,
    PREC_POW,
    PREC_REL,
    counted,
    is_chain,
    is_dependent,
    is_parts,
    partial_subscripts,
    plus_minus,
    precedence,
    primed_dependent,
)

_CONSTANTS = {
    ConstKind.E: "e",
    ConstKind.PI: "pi",
    ConstKind.I: "i",
    ConstKind.EULER: "gamma",
    ConstKind.INF: "oo",
    ConstKind.NEG_INF: "-oo",
    ConstKind.UNDEFINED: "undefined",
}


def to_text(expr: Expr) -> str:
    """Render ``expr`` as plain text."""
    return _p(expr, 0)


def _p(e: Expr, min_prec: int) -> str:
    s = _node(e)
    if isinstance(e, Frac) or (isinstance(e, Rat) and e.p > 0):
        prec = PREC_MUL  # 1/2 is a division in text: (1/2)^x, x^(1/2)
    elif isinstance(e, Apply):
        # fn(args) binds tightest in text form; n! like a power: (n!)^2, x/n!
        prec = PREC_POW if e.fn == "factorial" else PREC_ATOM
    elif isinstance(e, BigOperator):
        prec = PREC_ATOM  # sum(…) is a call in text form
    else:
        prec = precedence(e)
    return f"({s})" if prec < min_prec else s


def _node(e: Expr) -> str:
    if isinstance(e, Int):
        return int_text(e.value)
    if isinstance(e, Rat):
        return f"{int_text(e.p)}/{int_text(e.q)}"
    if isinstance(e, Dec):
        return e.text
    if isinstance(e, Sym):
        return e.name
    if isinstance(e, Const):
        if e.kind is ConstKind.UNDEFINED and e.meta is not None and "divergent" in e.meta.hints:
            return "diverges"
        if e.kind is ConstKind.UNDEFINED and e.meta is not None and "no_limit" in e.meta.hints:
            return "does not exist"
        return _CONSTANTS[e.kind]
    if isinstance(e, Add):
        out = _p(e.terms[0], PREC_ADD)
        for t in e.terms[1:]:
            if isinstance(t, Neg):
                out += f" {'±' if 'pm' in t.hints() else '-'} {_p(t.arg, PREC_MUL)}"
            elif isinstance(t, Int) and t.value < 0:
                out += f" - {-t.value}"
            else:
                out += f" + {_p(t, PREC_ADD + 1)}"
        return out
    if isinstance(e, Mul):
        return "*".join(_p(f, PREC_MUL + 1 if i else PREC_MUL) for i, f in enumerate(e.factors))
    if isinstance(e, Neg):
        return f"{'±' if 'pm' in e.hints() else '-'}{_p(e.arg, PREC_MUL)}"
    if isinstance(e, Frac):
        # a*b/c reads left to right as (a*b)/c, so a product needs no brackets
        num = _p(e.num, PREC_MUL + 1) if isinstance(e.num, Frac) else _p(e.num, PREC_MUL)
        return f"{num}/{_p(e.den, PREC_POW)}"
    if isinstance(e, Pow):
        return f"{_p(e.base, PREC_POW + 1)}^{_p(e.exp, PREC_ATOM)}"
    if isinstance(e, Root):
        if isinstance(e.index, Int) and e.index.value == 2:
            return f"sqrt({_p(e.radicand, 0)})"
        return f"root({_p(e.radicand, 0)}, {_p(e.index, 0)})"
    if isinstance(e, Apply):
        if is_dependent(e):
            return e.fn
        if is_subscript(e):
            return f"{e.fn}_{_p(e.args[0], PREC_ATOM)}"
        if e.fn == "factorial":
            return f"{_p(e.args[0], PREC_ATOM)}!"
        if e.fn == "step":
            name = step_name(e).replace("script", "U")
            return f"{name}({_p(e.args[0], 0)})"
        if e.fn == "impulse" and len(e.args) > 1:
            return f"delta^({_p(e.args[1], 0)})({_p(e.args[0], 0)})"
        name = _TEXT_NAMES.get(e.fn, e.fn)
        return f"{name}({', '.join(_p(a, 0) for a in e.args)})"
    if isinstance(e, Derivative) and primed_dependent(e) is not None:
        assert isinstance(e.expr, Apply)
        return e.expr.fn + ("'" * e.order if e.order <= MAX_PRIMES else f"^({e.order})")
    if isinstance(e, Derivative) and is_dependent(e.expr):
        order = f"^{e.order}" if e.order > 1 else ""
        assert isinstance(e.expr, Apply)
        return f"d{order}{e.expr.fn}/d{e.var.name}{order}"
    if isinstance(e, Derivative) and (found := partial_subscripts(e)) is not None:
        g, variables = found
        names = "".join(v.name for v in variables)
        if "short" in g.hints():
            return f"{g.fn}_{names}"
        return f"{g.fn}_{names}({', '.join(_p(a, 0) for a in g.args)})"
    if isinstance(e, Derivative):
        order = f"^{e.order}" if e.order > 1 else ""
        d = "∂" if "partial" in e.hints() else "d"
        return f"{d}{order}/{d}{e.var.name}{order}({_p(e.expr, 0)})"
    if (
        isinstance(e, At)
        and isinstance(e.expr, Derivative)
        and primed_dependent(e.expr) is not None
        and e.var == e.expr.var
    ):
        return f"{_p(e.expr, PREC_ATOM)}({_p(e.point, 0)})"
    if isinstance(e, At):
        return f"at({_p(e.expr, 0)}, {e.var.name} = {_p(e.point, 0)})"
    if isinstance(e, Bounds):
        return f"bounds({_p(e.expr, 0)}, {e.var.name}, {_p(e.lower, 0)}, {_p(e.upper, 0)})"
    if isinstance(e, Transform):
        name = "laplace" if e.kind == "laplace" else "inverse_laplace"
        return f"{name}({_p(e.expr, 0)}, {e.var.name}, {_p(e.target, 0)})"
    if isinstance(e, Piecewise):
        parts = [f"{_p(v, 0)} for {_p(c, 0)}" for v, c in e.pieces]
        return (
            "piecewise(" + "; ".join(p.replace("for otherwise", "otherwise") for p in parts) + ")"
        )
    if isinstance(e, Table):
        rows = [e.header, *e.rows]
        return "; ".join(" | ".join(_p(c, 0) for c in r) for r in rows)
    if isinstance(e, Tuple) and is_parts(e):
        return PARTS_TEXT.join(_p(t, 0) for t in e.items)
    if isinstance(e, Claim):
        return _claim(e)
    if isinstance(e, Tuple):
        inner = ", ".join(_p(t, 0) for t in e.items)
        return inner if "bare" in e.hints() else f"({inner})"
    if isinstance(e, Integral):
        if e.lower is not None and e.upper is not None:
            return f"integrate({_p(e.expr, 0)}, {e.var.name}, {_p(e.lower, 0)}, {_p(e.upper, 0)})"
        return f"integrate({_p(e.expr, 0)}, {e.var.name})"
    if isinstance(e, BigOperator):
        name = type(e).__name__.lower()
        return f"{name}({', '.join(_p(a, 0) for a in (e.expr, e.var, e.lower, e.upper))})"
    if isinstance(e, Limit):
        side = f", {e.side!r}" if e.side else ""
        return f"limit({_p(e.expr, 0)}, {e.var.name}, {_p(e.point, 0)}{side})"
    if isinstance(e, Eq):
        return f"{_p(e.lhs, PREC_ADD)} = {_p(e.rhs, PREC_ADD)}"
    if isinstance(e, (Approx, Ne, Lt, Le, Gt, Ge)):
        op = {"Approx": "~=", "Ne": "!=", "Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">="}[
            type(e).__name__
        ]
        return f"{_p(e.lhs, PREC_ADD)} {op} {_p(e.rhs, PREC_ADD)}"
    if isinstance(e, And) and is_chain(e):
        first, second = e.items
        assert isinstance(first, (Lt, Le, Gt, Ge)) and isinstance(second, (Lt, Le, Gt, Ge))
        ops = {"Lt": "<", "Le": "<=", "Gt": ">", "Ge": ">="}
        return (
            f"{_p(first.lhs, PREC_ADD)} {ops[type(first).__name__]} {_p(first.rhs, PREC_ADD)} "
            f"{ops[type(second).__name__]} {_p(second.rhs, PREC_ADD)}"
        )
    both = plus_minus(e)
    if both is not None:
        return _node(both)
    if isinstance(e, (And, Or)):
        word = " and " if isinstance(e, And) else " or "
        return word.join(_p(t, PREC_REL) for t in e.items)
    if isinstance(e, In):
        return f"{_p(e.element, PREC_ADD)} in {_p(e.set, PREC_ADD)}"
    if isinstance(e, FiniteSet):
        return "{" + ", ".join(_p(t, 0) for t in e.items) + "}"
    if isinstance(e, Interval):
        left, right = "(" if e.left_open else "[", ")" if e.right_open else "]"
        return f"{left}{_p(e.lo, 0)}, {_p(e.hi, 0)}{right}"
    if isinstance(e, Union):
        return " U ".join(_p(t, PREC_ADD + 1) for t in e.items)
    if isinstance(e, NamedSet):
        return {SetKind.REALS: "R", SetKind.INTEGERS: "Z"}[e.kind]
    if isinstance(e, Wild):
        return f"{e.name}_"
    if isinstance(e, WildSeq):
        return f"{e.name}___"
    raise TypeError(f"no text form for {type(e).__name__}")  # pragma: no cover


def _claim(e: Claim) -> str:
    """A claim in its words (:mod:`incal.ir.claims`)."""
    phrase = PHRASES[e.kind]
    if phrase.layout == "relation":
        lhs, rhs = (_p(t, PREC_ADD) for t in e.items)
        return f"{lhs} {RELATION_TEXT[e.kind]} {rhs}"
    if phrase.layout == "words":
        return phrase.one
    if phrase.layout == "side":
        letter, point = (_p(t, PREC_POW) for t in e.items)
        return f"{letter} = {point}{phrase.one}"
    if phrase.layout == "expansion":
        return " = ".join(_p(t, PREC_ADD) for t in e.items) + " + ..."
    alone = (len(e.items) == 1 and phrase.layout != "subject") or e.kind == "valid_for"
    items = [_p(t, 0 if alone else PREC_REL) for t in e.items]
    if phrase.layout == "subject":
        return items[0] + phrase.one
    if not items:
        return phrase.none
    return phrase.label(counted(e.items)) + ", ".join(items)


_TEXT_NAMES = {
    "impulse": "delta",
    "Gamma": "gamma",
    "uppergamma": "gamma",  # gamma(a, x), as in Maxima and Giac
    "FresnelS": "fresnelS",
    "FresnelC": "fresnelC",
}
