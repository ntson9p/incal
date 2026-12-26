"""The integral solver (docs/06 §2): every indefinite integral of a problem
worked out with steps, where the rules can.

:func:`integrate` returns a complete derivation or ``None``;
:func:`integrate_partial` keeps what the rules manage (splitting sums,
taking out constants, solving the parts it can) and leaves the integrals it
cannot do in place, for the pipeline to close with the oracle as named gap
steps.
"""

from __future__ import annotations

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Expr, Integral
from incal.solvers.integral import (
    exponential,
    hyperbolic,
    local,
    parts,
    quadratic_letters,
    rational,
    rewrite,
    special,
    substitution,
    trig,
    trigrational,
    trigsub,
    weierstrass,
)
from incal.solvers.integral.search import (
    configure,
    deepening,
    has_indefinite,
    session,
    solve,
    solve_all,
    tidied,
)

configure(
    [*local.LOCAL_RULES, special.special],
    [
        *rewrite.METHODS,
        *quadratic_letters.METHODS,
        *exponential.METHODS,
        *hyperbolic.METHODS,
        *special.METHODS,
        *rational.METHODS,
        *trig.METHODS,
        substitution.METHOD,
        *parts.METHODS,
        *trigsub.METHODS,
        *trigrational.METHODS,
        *weierstrass.METHODS,
    ],
)


def integrate(goal: Expr, ctx: Context) -> Derivation | None:
    """A derivation that removes every indefinite integral from ``goal``."""
    with session():
        return deepening(lambda: solve_all(goal, 0, ctx))


def integrate_partial(goal: Expr, ctx: Context) -> Derivation:
    """The rules' best effort: complete when :func:`integrate` succeeds,
    otherwise the local rules applied as far as they go, with every
    sub-integral the search can solve solved."""
    with session():
        full = deepening(lambda: solve_all(goal, 0, ctx))
        if full is not None:
            return full
        return _partial(goal, ctx)


def _partial(goal: Expr, ctx: Context) -> Derivation:
    d = Derivation.identity(goal)
    done: set[tuple[int, ...]] = set()
    while True:
        target = None
        for path, n in d.result.walk():
            if isinstance(n, Integral) and n.lower is None and path not in done:
                target = (path, n)
                break
        if target is None:
            return tidied(d, ctx) if not has_indefinite(d.result) else d
        path, node = target
        sub = solve(node, 0, ctx) or _split(node, ctx)
        if sub is None:
            done.add(path)
            continue
        root = d.result
        steps = tuple(s.lifted(root, path) for s in sub.steps)
        d = Derivation(
            d.start, root.replace_at(path, sub.result), d.steps + steps, d.cost + sub.cost
        )
        done = {p for p in done if not _below(p, path)}


def _split(node: Integral, ctx: Context) -> Derivation | None:
    """One local rule that splits ``node`` into smaller integrals."""
    for rule in (local.negation, local.sum_rule, local.constant_multiple):
        step = rule(node, ctx)
        if step is not None:
            return Derivation(node, step.after, (step,), step.cost)
    return None


def _below(p: tuple[int, ...], root: tuple[int, ...]) -> bool:
    return p[: len(root)] == root
