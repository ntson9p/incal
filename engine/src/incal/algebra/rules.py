"""Fine-grained algebra rules: one small move per step.

``2 - 1 → 1``, ``x^1 → x``, ``3·2x → 6x``, ``5·1 → 5``, ``a - 0 → a``. The
default simplifier is the staged one in :mod:`incal.algebra.simplify`; these
rules remain for explanations that need single moves (and as teaching rules
for a target-directed search, docs/05 §4.1).
"""

from __future__ import annotations

from fractions import Fraction
from math import gcd

from incal.core.rules import Context, RewriteRule, RuleRegistry
from incal.core.steps import Level
from incal.core.strategy import Strategy, first_rule, label, repeat, somewhere
from incal.ir.build import add, mul, num
from incal.ir.match import Bindings, get_expr, get_seq
from incal.ir.nodes import Add, Expr, Frac, Int, Mul, Ne, Neg, Pow, Wild, WildSeq
from incal.ir.normal import is_numeric, is_rational_literal, numeric_fold, rational_value

registry = RuleRegistry()

_a = Wild("a")
_rest = WildSeq("rest")


def _is_zero(e: Expr, _bindings: object = None) -> bool:
    return isinstance(e, Int) and e.value == 0


def _is_one(e: Expr, _bindings: object = None) -> bool:
    return isinstance(e, Int) and e.value == 1


def _fold(b: Bindings, _ctx: Context) -> Expr | None:
    return numeric_fold(get_expr(b, "a"))


FOLD_NUMERIC = registry.add(
    RewriteRule(
        id="alg.fold_numeric",
        pattern=_a,
        guard=lambda b, _c: (
            is_numeric(get_expr(b, "a")) and numeric_fold(get_expr(b, "a")) is not None
        ),
        build=_fold,
        message="alg-fold-numeric",
        params=lambda b, _c: {"before": get_expr(b, "a")},
        cost=0.1,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)


def _flatten_mul(b: Bindings, _ctx: Context) -> Expr | None:
    out: list[Expr] = []
    for f in get_seq(b, "rest"):
        out.extend(f.factors if isinstance(f, Mul) else (f,))
    return mul(*out)


FLATTEN_MUL = registry.add(
    RewriteRule(
        id="alg.flatten_mul",
        pattern=Mul((_rest,)),
        guard=lambda b, _c: any(isinstance(f, Mul) for f in get_seq(b, "rest")),
        build=_flatten_mul,
        message="alg-flatten-mul",
        cost=0.05,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)


def _mul_numbers(b: Bindings, _ctx: Context) -> Expr | None:
    factors = get_seq(b, "rest")
    numbers = [f for f in factors if is_rational_literal(f)]
    if len(numbers) < 2:
        return None
    product = Fraction(1)
    for f in numbers:
        v = rational_value(f)
        if v is None:  # pragma: no cover - literals always have values
            return None
        product *= v
    others = [f for f in factors if not is_rational_literal(f)]
    if product == 0:
        return Int(0)
    magnitude = num(abs(product))
    rest = others if magnitude == Int(1) and others else [magnitude, *others]
    body = mul(*rest)
    return Neg(body) if product < 0 else body


MUL_NUMBERS = registry.add(
    RewriteRule(
        id="alg.mul_numbers",
        pattern=Mul((_rest,)),
        guard=lambda b, _c: sum(is_rational_literal(f) for f in get_seq(b, "rest")) >= 2,
        build=_mul_numbers,
        message="alg-mul-numbers",
        cost=0.2,
        level=Level.MINOR,
        curriculum="arithmetic",
    )
)


def _flatten_add(b: Bindings, _ctx: Context) -> Expr | None:
    out: list[Expr] = []
    for t in get_seq(b, "rest"):
        out.extend(t.terms if isinstance(t, Add) else (t,))
    return add(*out)


FLATTEN_ADD = registry.add(
    RewriteRule(
        id="alg.flatten_add",
        pattern=Add((_rest,)),
        guard=lambda b, _c: any(isinstance(t, Add) for t in get_seq(b, "rest")),
        build=_flatten_add,
        message="alg-flatten-add",
        cost=0.05,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)


def _pull_neg(b: Bindings, _ctx: Context) -> Expr | None:
    factors = get_seq(b, "rest")
    negs = sum(isinstance(f, Neg) for f in factors)
    body = mul(*(f.arg if isinstance(f, Neg) else f for f in factors))
    return Neg(body) if negs % 2 else body


MUL_NEG = registry.add(
    RewriteRule(
        id="alg.mul_neg",
        pattern=Mul((_rest,)),
        guard=lambda b, _c: any(isinstance(f, Neg) for f in get_seq(b, "rest")),
        build=_pull_neg,
        message="alg-mul-neg",
        cost=0.2,
        level=Level.MINOR,
        curriculum="pre-algebra",
    )
)


def _number_first(b: Bindings, _ctx: Context) -> Expr | None:
    factors = get_seq(b, "rest")
    numbers = [f for f in factors if is_rational_literal(f)]
    others = [f for f in factors if not is_rational_literal(f)]
    return mul(*numbers, *others)


NUMBER_FIRST = registry.add(
    RewriteRule(
        id="alg.number_first",
        pattern=Mul((_rest,)),
        guard=lambda b, _c: (
            any(is_rational_literal(f) for f in get_seq(b, "rest")[1:])
            and not is_rational_literal(get_seq(b, "rest")[0])
        ),
        build=_number_first,
        message="alg-number-first",
        cost=0.05,
        level=Level.TRIVIAL,
        curriculum="pre-algebra",
    )
)


MUL_ZERO = registry.add(
    RewriteRule(
        id="alg.mul_zero",
        pattern=Mul((Wild("z", _is_zero), _rest)),
        build=lambda _b, _c: Int(0),
        message="alg-mul-zero",
        cost=0.1,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)

MUL_ONE = registry.add(
    RewriteRule(
        id="alg.mul_one",
        pattern=Mul((Wild("o", _is_one), _rest)),
        build=lambda b, _c: mul(*get_seq(b, "rest")),
        message="alg-mul-one",
        cost=0.1,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)


def _drop_zero_terms(b: Bindings, _ctx: Context) -> Expr | None:
    terms = get_seq(b, "rest")
    kept = [t for t in terms if not (_is_zero(t) or (isinstance(t, Neg) and _is_zero(t.arg)))]
    return add(*kept) if kept else Int(0)


ADD_ZERO = registry.add(
    RewriteRule(
        id="alg.add_zero",
        pattern=Add((_rest,)),
        guard=lambda b, _c: any(
            _is_zero(t) or (isinstance(t, Neg) and _is_zero(t.arg)) for t in get_seq(b, "rest")
        ),
        build=_drop_zero_terms,
        message="alg-add-zero",
        cost=0.1,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)

NEG_ZERO = registry.add(
    RewriteRule(
        id="alg.neg_zero",
        pattern=Neg(Wild("z", _is_zero)),
        build=lambda _b, _c: Int(0),
        message="alg-neg-zero",
        cost=0.05,
        level=Level.TRIVIAL,
        curriculum="arithmetic",
    )
)

NEG_NEG = registry.add(
    RewriteRule(
        id="alg.neg_neg",
        pattern=Neg(Neg(_a)),
        build=lambda b, _c: get_expr(b, "a"),
        message="alg-neg-neg",
        cost=0.1,
        level=Level.MINOR,
        curriculum="arithmetic",
    )
)

POW_ONE = registry.add(
    RewriteRule(
        id="alg.pow_one",
        pattern=Pow(_a, Wild("o", _is_one)),
        build=lambda b, _c: get_expr(b, "a"),
        message="alg-pow-one",
        params=lambda b, _c: {"base": get_expr(b, "a")},
        cost=0.1,
        level=Level.TRIVIAL,
        curriculum="pre-algebra",
    )
)

POW_ZERO = registry.add(
    RewriteRule(
        id="alg.pow_zero",
        pattern=Pow(_a, Wild("z", _is_zero)),
        build=lambda _b, _c: Int(1),
        message="alg-pow-zero",
        params=lambda b, _c: {"base": get_expr(b, "a")},
        conditions=lambda b, _c: (
            () if is_numeric(get_expr(b, "a")) else (Ne(get_expr(b, "a"), Int(0)),)
        ),
        guard=lambda b, _c: rational_value(get_expr(b, "a")) != 0,
        cost=0.1,
        level=Level.MINOR,
        curriculum="pre-algebra",
    )
)


def _reduce_fraction(b: Bindings, _ctx: Context) -> Expr | None:
    p, q = get_expr(b, "p"), get_expr(b, "q")
    if not (isinstance(p, Int) and isinstance(q, Int)) or q.value == 0:
        return None
    if gcd(p.value, q.value) == 1 and q.value != 1:
        return None
    return num(Fraction(p.value, q.value))


REDUCE_FRACTION = registry.add(
    RewriteRule(
        id="alg.reduce_fraction",
        pattern=Frac(Wild("p"), Wild("q")),
        build=_reduce_fraction,
        message="alg-reduce-fraction",
        cost=0.3,
        level=Level.MINOR,
        curriculum="arithmetic",
    )
)

CLEANUP_RULES = (
    FLATTEN_ADD,
    FLATTEN_MUL,
    MUL_ZERO,
    FOLD_NUMERIC,
    MUL_NUMBERS,
    MUL_NEG,
    MUL_ONE,
    NUMBER_FIRST,
    POW_ONE,
    POW_ZERO,
    REDUCE_FRACTION,
    NEG_ZERO,
    NEG_NEG,
    ADD_ZERO,
)

cleanup: Strategy = label("simplify", repeat(somewhere(first_rule(*CLEANUP_RULES))))
"""Tidy up one small move at a time: the clean-up rules anywhere until none
applies."""
