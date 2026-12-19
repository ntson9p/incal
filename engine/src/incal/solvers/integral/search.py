"""The search for an antiderivative (docs/06 §2).

:func:`solve` turns one indefinite integral ``\\int f\\,dx`` into an
expression without integrals, as a derivation whose steps are all about that
integral (in ``x``). It works in two layers:

* **Local rules** that are always right to apply (docs/06 §2.1): a table
  entry, the constant rule, the sum rule, taking out a minus sign or a
  constant factor. They are applied greedily and never undone.
* **Methods** (substitution, integration by parts, rewriting the integrand,
  partial fractions, …) when no local rule finishes the job. Each method
  offers derivations; the cheapest one wins (:func:`incal.core.search.score`).
  Methods are tried in order of their own cost, and one whose cost already
  exceeds the best solution found is skipped (branch and bound).

The search state lives in a :class:`Session` per problem (a context
variable): solved integrals are remembered by their canonical key, integrals
being worked on are tracked to stop cycles, and a work budget and a depth
limit bound the search. The budget counts work, not time, so the result is
deterministic. A failure caused by a limit is never remembered, since the
same integral may succeed with more room.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from contextlib import contextmanager
from contextvars import ContextVar
from dataclasses import dataclass, field

from incal.algebra.simplify import SIMPLIFY_TERMS
from incal.core.rules import Context
from incal.core.search import STEP_PENALTY, score
from incal.core.steps import Derivation, Step
from incal.ir.nodes import Expr, Integral, Sym
from incal.ir.normal import canonical_key
from incal.solvers.integral.common import is_indefinite

MAX_DEPTH = 6
"""Methods applied one inside another (local rules do not count)."""

WORK_BUDGET = 400
"""Integrals solved (or attempted) per problem."""


@dataclass
class Session:
    """The state of one problem's search."""

    work: int = 0
    hard_cuts: int = 0
    """How often a cycle or the budget cut the search short (a failure
    below such a cut proves nothing and is not remembered)."""
    solved: dict[str, Derivation] = field(default_factory=dict)
    failed: dict[str, int] = field(default_factory=dict)
    """The most remaining depth with which an integral is known to fail."""
    active: set[str] = field(default_factory=set)
    budget: int = WORK_BUDGET
    max_depth: int = MAX_DEPTH
    derivatives: dict[str, Derivation | None] = field(default_factory=dict)
    """Derivatives worked out so far (by canonical key of ``g`` and ``x``)."""


_CURRENT: ContextVar[Session | None] = ContextVar("incal_integral_session", default=None)


@contextmanager
def session(budget: int = WORK_BUDGET, max_depth: int = MAX_DEPTH) -> Iterator[Session]:
    """The search session of the current problem (a new one if none is
    active)."""
    current = _CURRENT.get()
    if current is not None:
        yield current
        return
    s = Session(budget=budget, max_depth=max_depth)
    token = _CURRENT.set(s)
    try:
        yield s
    finally:
        _CURRENT.reset(token)


@dataclass(frozen=True)
class Search:
    """What a method may ask of the search: solve another integral one level
    deeper."""

    depth: int
    ctx: Context

    def integral(self, node: Integral) -> Derivation | None:
        """Solve ``node`` (one level deeper)."""
        return solve(node, self.depth + 1, self.ctx)

    def everything(self, expr: Expr) -> Derivation | None:
        """Solve every indefinite integral in ``expr`` (one level deeper)."""
        return solve_all(expr, self.depth + 1, self.ctx)

    def easy(self, node: Integral) -> Derivation | None:
        """Solve ``node`` with at most one more method (for ``v = \\int dv``
        in integration by parts, which should be quick)."""
        with session() as s:
            return solve(node, max(self.depth + 1, s.max_depth - 1), self.ctx)

    def same_level(self, expr: Expr) -> Derivation | None:
        """Solve every indefinite integral in ``expr`` at this level (for a
        rewrite of the integrand that makes the problem simpler)."""
        return solve_all(expr, self.depth, self.ctx)


@dataclass(frozen=True)
class Method:
    """A way to attack an integral the local rules cannot finish."""

    id: str
    cost: float
    """A lower bound of the cost of the method's own steps."""
    run: Callable[[Integral, Search], Iterator[Derivation]]


LocalRule = Callable[[Integral, Context], Step | None]
"""A local rule: one step from ``\\int f\\,dx``, or ``None``."""

_LOCAL: list[LocalRule] = []
_METHODS: list[Method] = []


def configure(local: list[LocalRule], methods: list[Method]) -> None:
    """Install the rules and methods (done once by :mod:`.solver`)."""
    _LOCAL[:] = local
    _METHODS[:] = sorted(methods, key=lambda m: (m.cost, m.id))


def solve(node: Integral, depth: int, ctx: Context) -> Derivation | None:
    """A derivation from ``node`` to an expression without indefinite
    integrals, or ``None``."""
    with session() as s:
        key = canonical_key(node)
        found = s.solved.get(key)
        if found is not None:
            return found
        remaining = s.max_depth - depth
        if remaining < 0 or s.failed.get(key, -1) >= remaining:
            return None
        if key in s.active or s.work >= s.budget:
            s.hard_cuts += 1
            return None
        s.work += 1
        hard = s.hard_cuts
        s.active.add(key)
        try:
            found = _solve(node, depth, ctx)
        finally:
            s.active.discard(key)
        if found is not None:
            s.solved[key] = found
        elif s.hard_cuts == hard:
            s.failed[key] = remaining
        return found


def deepening(run: Callable[[], Derivation | None]) -> Derivation | None:
    """Iterative deepening: ``run`` with at most 0, 1, 2, … methods inside
    one another, until it succeeds (so the simplest solution is found
    first and easy integrals cost little)."""
    with session() as s:
        top = s.max_depth
        for level in range(top + 1):
            s.max_depth = level
            found = run()
            if found is not None or s.work >= s.budget:
                s.max_depth = top
                return found
        s.max_depth = top
        return None


def _solve(node: Integral, depth: int, ctx: Context) -> Derivation | None:
    for rule in _LOCAL:
        step = rule(node, ctx)
        if step is None:
            continue
        head = Derivation(node, step.after, (step,), step.cost)
        rest = solve_all(step.after, depth, ctx)
        if rest is not None:
            return tidied(head.then(rest), ctx)
        break  # a local rule applied but left an integral the search cannot do
    return _methods(node, depth, ctx)


def _methods(node: Integral, depth: int, ctx: Context) -> Derivation | None:
    with session() as s:
        if depth >= s.max_depth:
            return None  # no room for a method's own sub-problems
    search = Search(depth, ctx)
    chosen: Derivation | None = None
    for method in _METHODS:
        if chosen is not None and method.cost + STEP_PENALTY >= score(chosen)[0]:
            break
        for d in method.run(node, search):
            if d.result == node or has_indefinite(d.result):
                continue
            if chosen is None or score(d) < score(chosen):
                chosen = d
    return chosen


def solve_all(expr: Expr, depth: int, ctx: Context) -> Derivation | None:
    """Solve every indefinite integral in ``expr``, leftmost first; each
    solution's steps are shown on the whole expression."""
    d = Derivation.identity(expr)
    while True:
        path = _first_integral(d.result)
        if path is None:
            return d
        node = d.result.at(path)
        assert isinstance(node, Integral)
        sub = solve(node, depth, ctx)
        if sub is None:
            return None
        root = d.result
        steps = tuple(step.lifted(root, path) for step in sub.steps)
        after = root.replace_at(path, sub.result)
        d = Derivation(d.start, after, d.steps + steps, d.cost + sub.cost)


def _first_integral(e: Expr) -> tuple[int, ...] | None:
    for path, n in e.walk():
        if is_indefinite(n):
            return path
    return None


def has_indefinite(e: Expr) -> bool:
    """True while an indefinite integral is left."""
    return _first_integral(e) is not None


def tidied(d: Derivation, ctx: Context) -> Derivation:
    """``d`` followed by a "simplify each term" step when that changes the
    result (``3 \\cdot \\frac{x^3}{3} → x^3``)."""
    step = SIMPLIFY_TERMS.apply(d.result, ctx)
    if step is None:
        return d
    return Derivation(d.start, step.after, (*d.steps, step), d.cost + step.cost)


def remembered_derivative(
    g: Expr, x: Sym, compute: Callable[[Expr, Sym], Derivation | None]
) -> Derivation | None:
    """``compute(g, x)``, remembered for the rest of the problem."""
    with session() as s:
        key = f"{canonical_key(g)}|{x.name}"
        if key not in s.derivatives:
            s.derivatives[key] = compute(g, x)
        return s.derivatives[key]
