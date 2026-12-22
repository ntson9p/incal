r"""The steps of a function's asymptotes (ADR-0018 §4, P4.9c-3).

A teacher's order: the domain; the ends of the domain where ``f`` is not
defined, the only places a vertical asymptote can be, because ``f`` is
continuous on its domain (for a periodic ``f`` with infinitely many such
points, the shift that repeats them); the one-sided limits there, from
inside the domain; the vertical asymptotes; the limits as ``x \to ±∞`` and
the horizontal asymptotes; where ``f \to ±∞``, the slope ``m = \lim
\frac{f(x)}{x}`` and the intercept ``b = \lim (f(x) - mx)`` of a slant
asymptote. Each limit is worked out by the limit solver, its steps shown
under the step that states it (:mod:`incal.pipeline_analysis` builds
them).
"""

from __future__ import annotations

from incal.core.steps import Level, Param, Step
from incal.ir.build import add, mul
from incal.ir.nodes import Apply, Claim, Eq, Expr, Frac, Limit, Sym, Tuple
from incal.solvers.analysis.chart import bare
from incal.solvers.analysis.common import fact
from incal.verify.analysis import Definition
from incal.verify.chart import listed

M: Sym = Sym("m")
B: Sym = Sym("b")


def height(d: Definition) -> Sym:
    """The letter of the graph's vertical axis: ``y`` (``z`` when the
    variable is ``y``)."""
    return Sym("z") if d.x.name == "y" else Sym("y")


def candidates_step(d: Definition, domain: Expr, points: list[Expr]) -> Step:
    """The finite ends of the domain where ``f`` is not defined."""
    after = listed(points, d.x)
    key = "fn-vertical-candidates" if points else "fn-vertical-candidates-none"
    return fact("fn.vertical-candidates", key, domain, after, {"f": Sym(d.name), "points": after})


def shift_step(d: Definition, shift: Expr) -> Step:
    """``f(x + P) = f(x)``: the limits repeat with the points."""
    before = Apply(d.name, (add(d.x, shift),))
    return fact(
        "fn.periodic-shift",
        "fn-periodic-shift",
        before,
        d.call,
        {"formula": Eq(before, d.call), "shift": shift},
    )


def limit_step(
    d: Definition,
    goal: Limit,
    value: Expr,
    children: tuple[Step, ...],
    *,
    key: str,
    shown: Expr | None = None,
) -> Step:
    """The limit ``goal`` (of ``f``, or of ``shown`` when it is another
    expression in ``f(x)``) and its value, worked out by ``children``."""
    written = Limit(d.call if shown is None else shown, goal.var, goal.point, goal.side)
    params: dict[str, Param] = {
        "limit": written,
        "statement": Eq(written, value),
        "point": Eq(d.x, goal.point),
        "f": Sym(d.name),
        "x": d.x,
        "form": Eq(height(d), add(mul(M, d.x), B)),
        "quotient": Frac(d.call, d.x),
    }
    return fact("fn.limit", key, goal, value, params, children=children)


def cancel_step(d: Definition, before: Expr, after: Expr, term: Expr) -> Step:
    """``f(x) - mx`` with the term ``mx`` of ``f`` cancelled."""
    params: dict[str, Param] = {"term": term, "statement": Eq(before, after), "x": d.x}
    return fact("fn.slant-cancel", "fn-slant-cancel", before, after, params, level=Level.MINOR)


def no_limit_step(d: Definition, goal: Limit, value: Expr) -> Step:
    """A periodic ``f`` that is not constant has no limit at ``±∞``."""
    return fact(
        "fn.periodic-no-limit",
        "fn-periodic-no-limit",
        goal,
        value,
        {"f": Sym(d.name), "x": d.x},
    )


def claim_step(
    d: Definition,
    before: Expr,
    claim: Claim,
    *,
    key: str,
    lines: list[Expr],
    holes: list[Expr] | None = None,
) -> Step:
    """The asymptotes of one kind, from the limits found before."""
    params: dict[str, Param] = {"f": Sym(d.name), "x": d.x}
    if lines:
        params["lines"] = bare(lines)
    if holes:
        params["holes"] = bare(holes)
    rule = {
        "vertical_asymptotes": "fn.vertical-asymptotes",
        "horizontal_asymptotes": "fn.horizontal-asymptotes",
        "slant_asymptotes": "fn.slant-asymptotes",
    }
    return fact(rule[claim.kind], key, before, claim, params)


def statements(items: list[Expr]) -> Expr:
    """Several statements side by side (one alone)."""
    return items[0] if len(items) == 1 else Tuple(tuple(items))


__all__ = [
    "B",
    "M",
    "cancel_step",
    "candidates_step",
    "claim_step",
    "height",
    "limit_step",
    "no_limit_step",
    "shift_step",
    "statements",
]
