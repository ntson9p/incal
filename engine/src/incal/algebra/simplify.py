"""Staged simplification (docs/05 §4.1).

"Simplify" is shown as up to six steps, each applied to the whole
expression at once and verified on its own:

1. **Simplify each term**: multiply the numbers, merge powers of the same
   base, write negative powers as fractions (``3·2x^{2-1} → 6x``).
2. **Take out the common factor**: ``e^x\\sin x + e^x\\cos x →
   e^x(\\sin x + \\cos x)``; clears fractions inside a fraction.
3. **Expand**: ``2x(x - 3) + x^2 + 1 → 2x^2 - 6x + x^2 + 1``.
4. **Combine like terms**: ``→ 3x^2 - 6x + 1``.
5. **Cancel common factors** of a numerator and a denominator:
   ``\\frac{2x(x^2 + 4)}{(x^2 + 4)^2} → \\frac{2x}{x^2 + 4}`` (polynomial GCDs).
6. **Use identities**: ``\\sin^2 x + \\cos^2 x = 1``,
   ``\\frac{\\sin x}{\\cos x} = \\tan x`` (and the hyperbolic ones).

The target of each stage is computed by :mod:`incal.algebra.terms`, a
deterministic normal form, so the steps go straight to a well-defined
result instead of searching. Stages that change nothing are not shown.
"""

from __future__ import annotations

from incal.algebra.terms import Options, normalize
from incal.core.rules import Context, RuleRegistry, StepParamsFn, Transform, TransformRule
from incal.core.steps import Level, Param
from incal.core.strategy import Strategy, attempt, label, rule, seq
from incal.ir.build import add, mul
from incal.ir.nodes import Apply, Eq, Expr, Frac, Int, Pow, Sym

registry = RuleRegistry()

TERMS = Options()
FACTOR = Options(factor=True)
EXPAND = Options(factor=True, expand=True)
COMBINE = Options(factor=True, expand=True, combine=True)
CANCEL = Options(factor=True, expand=True, combine=True, cancel=True)
IDENTITIES = Options(factor=True, expand=True, combine=True, cancel=True, identities=True)

_a, _b, _c, _x = Sym("a"), Sym("b"), Sym("c"), Sym("x")


def _formula(formula: Expr) -> StepParamsFn:
    """Parameters of a stage: the general law it applies, as a formula."""

    def params(_before: Expr, _after: Expr, _ctx: Context) -> dict[str, Param]:
        return {"formula": formula}

    return params


def _stage(opts: Options) -> Transform:
    def run(expr: Expr, _ctx: Context) -> Expr | None:
        return normalize(expr, opts)

    return run


SIMPLIFY_TERMS = registry.add(
    TransformRule(
        id="alg.simplify_terms",
        transform=_stage(TERMS),
        message="alg-simplify-terms",
        params=_formula(Eq(mul(Pow(_x, _a), Pow(_x, _b)), Pow(_x, add(_a, _b)))),
        cost=0.2,
        level=Level.MINOR,
    )
)

FACTOR_COMMON = registry.add(
    TransformRule(
        id="alg.factor_common",
        transform=_stage(FACTOR),
        message="alg-factor-common",
        params=_formula(Eq(add(mul(_a, _b), mul(_a, _c)), mul(_a, add(_b, _c)))),
        cost=0.3,
        level=Level.MINOR,
    )
)

EXPAND_PRODUCTS = registry.add(
    TransformRule(
        id="alg.expand",
        transform=_stage(EXPAND),
        message="alg-expand",
        params=_formula(Eq(mul(_a, add(_b, _c)), add(mul(_a, _b), mul(_a, _c)))),
        cost=0.3,
        level=Level.MINOR,
    )
)

COMBINE_LIKE_TERMS = registry.add(
    TransformRule(
        id="alg.combine_like_terms",
        transform=_stage(COMBINE),
        message="alg-combine-like-terms",
        params=_formula(Eq(add(mul(_a, _x), mul(_b, _x)), mul(add(_a, _b), _x))),
        cost=0.3,
        level=Level.MINOR,
    )
)

COLLECT_LIKE_TERMS = registry.add(
    TransformRule(
        id="alg.collect_like_terms",
        transform=_stage(Options(combine=True)),
        message="alg-combine-like-terms",
        params=_formula(Eq(add(mul(_a, _x), mul(_b, _x)), mul(add(_a, _b), _x))),
        cost=0.2,
        level=Level.MINOR,
    )
)
"""Like terms combined, nothing multiplied out (for final answers)."""

CANCEL_FACTORS = registry.add(
    TransformRule(
        id="alg.cancel",
        transform=_stage(CANCEL),
        message="alg-cancel",
        params=_formula(Eq(Frac(mul(_a, _c), mul(_b, _c)), Frac(_a, _b))),
        cost=0.3,
        level=Level.MINOR,
    )
)

_u = Sym("u")


def _identity_params(_before: Expr, _after: Expr, _ctx: Context) -> dict[str, Param]:
    sin, cos = Apply("sin", (_u,)), Apply("cos", (_u,))
    return {
        "formula": Eq(add(Pow(sin, Int(2)), Pow(cos, Int(2))), Int(1)),
        "quotient": Eq(Apply("tan", (_u,)), Frac(sin, cos)),
    }


USE_IDENTITIES = registry.add(
    TransformRule(
        id="trig.identities",
        transform=_stage(IDENTITIES),
        message="trig-identities",
        params=_identity_params,
        cost=0.3,
        level=Level.MINOR,
    )
)

STAGES = (
    SIMPLIFY_TERMS,
    FACTOR_COMMON,
    EXPAND_PRODUCTS,
    COMBINE_LIKE_TERMS,
    CANCEL_FACTORS,
    USE_IDENTITIES,
)

simplify: Strategy = label("simplify", seq(*(attempt(rule(r)) for r in STAGES)))
"""Simplify the whole expression in up to six verified stages."""


def tidy(expr: Expr) -> Expr:
    """Stage 1 only (each term simplified on its own): used when a goal
    rule puts the results of its sub-problems together."""
    return normalize(expr, TERMS)


def simplified(expr: Expr) -> Expr:
    """The result of all stages."""
    return normalize(expr, IDENTITIES)
