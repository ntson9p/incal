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
from dataclasses import dataclass, field, replace
from fractions import Fraction

from incal.algebra.simplify import COLLECT_LIKE_TERMS, SIMPLIFY_TERMS
from incal.core.rules import Context
from incal.core.search import STEP_PENALTY, score
from incal.core.steps import Derivation, Step
from incal.core.work import Meter, metered
from incal.ir.build import mul, num
from incal.ir.nodes import Add, Expr, Frac, Integral, Mul, Neg, Sym
from incal.ir.normal import canonical_key, rational_value
from incal.solvers.integral.common import is_indefinite

MAX_DEPTH = 6
TIDY_ROUNDS = 3
"""How many more times the "simplify each term" step may run inside one step."""
"""Methods applied one inside another (local rules do not count)."""

WORK_BUDGET = 400
"""Integrals solved (or attempted) per problem."""

ALGEBRA_BUDGET: int | None = 100_000
"""Algebra work units (:mod:`incal.core.work`) the search may spend per
problem; ``None``: no limit. Calibrated on the 1,009-problem textbook
corpus: the native solver's whole solution (search, simplification and
presentation) costs at most 66,318 units there (``rat038``), 22,210 at the
99th percentile. So no textbook solution comes near the limit, while a
search lost in symbolic expansion (``(a + bx)^6/(c + kx)^4``: 36 s
without a result) stops after a few seconds and the engines answer."""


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
    meter: Meter = field(default_factory=Meter)
    algebra_start: int = 0
    algebra_budget: int | None = None

    def exhausted(self) -> bool:
        """The search has attempted as many integrals, or spent as much
        algebra work, as it may."""
        if self.work >= self.budget:
            return True
        limit = self.algebra_budget
        return limit is not None and self.meter.spent - self.algebra_start >= limit


_CURRENT: ContextVar[Session | None] = ContextVar("incal_integral_session", default=None)


@contextmanager
def session(budget: int = WORK_BUDGET, max_depth: int = MAX_DEPTH) -> Iterator[Session]:
    """The search session of the current problem (a new one if none is
    active)."""
    current = _CURRENT.get()
    if current is not None:
        yield current
        return
    with metered() as meter:
        s = Session(
            budget=budget,
            max_depth=max_depth,
            meter=meter,
            algebra_start=meter.spent,
            algebra_budget=ALGEBRA_BUDGET,
        )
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
        if key in s.active or s.exhausted():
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
            if found is not None or s.exhausted():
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
        steps = tuple(_merged(step.lifted(root, path), path) for step in sub.steps)
        after = root.replace_at(path, sub.result)
        after = _merge_numbers(after, path) or after
        d = Derivation(d.start, after, d.steps + steps, d.cost + sub.cost)


def _merged(step: Step, path: tuple[int, ...]) -> Step:
    """``step`` with ``9 \\cdot \\frac{1}{2}\\int f`` shown as
    ``\\frac{9}{2}\\int f`` (the merged product is highlighted)."""
    before = _merge_numbers(step.before, path)
    after = _merge_numbers(step.after, path)
    if before is None and after is None:
        return step
    parent = (path[:-1],)
    return replace(
        step,
        before=before or step.before,
        after=after or step.after,
        focus_before=parent if before is not None else step.focus_before,
        focus_after=parent if after is not None else step.focus_after,
    )


def _merge_numbers(tree: Expr, path: tuple[int, ...]) -> Expr | None:
    """``a (b g)`` → ``(ab) g`` for numbers ``a``, ``b`` when the product
    ``b g`` sits at ``path`` inside ``a \\cdot □``; ``None`` otherwise."""
    if not path or path[-1] != 1:
        return None
    parent = tree.at(path[:-1])
    if not isinstance(parent, Mul) or len(parent.factors) != 2:
        return None
    outer, inner = parent.factors
    if not isinstance(inner, Mul) or len(inner.factors) < 2:
        return None
    a, b = rational_value(outer), rational_value(inner.factors[0])
    if a is None or b is None:
        return None
    rest = inner.factors[1:]
    c = a * b
    merged = mul(*rest) if abs(c) == 1 else mul(num(abs(c)), *rest)
    if c < 0:
        merged = Neg(merged)
    return tree.replace_at(path[:-1], merged)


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
    spread = spread_numbers(d.result)
    step = SIMPLIFY_TERMS.apply(spread, ctx)
    if step is None and spread == d.result:
        return d
    if step is None:
        step = SIMPLIFY_TERMS.apply(d.result, ctx)
        if step is None:
            return d
    elif spread != d.result:
        step = replace(step, before=d.result)
    for _ in range(TIDY_ROUNDS):  # one step to the end: -3(-\cos x) → 3\cos x
        again = SIMPLIFY_TERMS.apply(step.after, ctx)
        if again is None:
            break
        step = replace(step, after=again.after, focus_after=again.focus_after)
    steps = d.steps
    collected = COLLECT_LIKE_TERMS.apply(step.after, ctx)
    if collected is not None and _count_terms(collected.after) < _count_terms(step.after):
        tidy_step = step
        if steps and steps[-1].rule_id == step.rule_id:
            tidy_step = replace(steps[-1], after=step.after, focus_after=step.focus_after)
            steps = steps[:-1]
        cost = d.cost + tidy_step.cost + collected.cost
        return Derivation(d.start, collected.after, (*steps, tidy_step, collected), cost)
    if steps and steps[-1].rule_id == step.rule_id:  # merge with the last tidy step
        last = steps[-1]
        step = replace(last, after=step.after, focus_after=step.focus_after)
        return Derivation(d.start, step.after, (*steps[:-1], step), d.cost)
    return Derivation(d.start, step.after, (*steps, step), d.cost + step.cost)


def _count_terms(e: Expr) -> int:
    return len(e.terms) if isinstance(e, Add) else 1


def spread_numbers(e: Expr) -> Expr:
    """A number times a sum that is itself a term of a sum, multiplied out
    (``x + \\frac{3}{4}(\\frac{x}{2} + \\arctan x)`` →
    ``x + \\frac{3x}{8} + \\frac{3}{4}\\arctan x``), so that the terms can be
    simplified together."""
    if isinstance(e, Neg) and isinstance(e.arg, Add):  # -(a - b) → -a + b
        return Add(tuple(mul(num(-1), spread_numbers(u)) for u in e.arg.terms))
    if not isinstance(e, Add):
        whole = _number_times_sum(e)
        if whole is None or not _nested_fraction(whole[1]):
            return e
        # \frac{x - \frac{\sin 2x}{2}}{2} → \frac{x}{2} - \frac{\sin 2x}{4}
        c, inner = whole
        return Add(tuple(mul(num(c), spread_numbers(u)) for u in inner.terms))
    terms: list[Expr] = []
    for t in e.terms:
        parts = _number_times_sum(t)
        if parts is None:
            terms.append(spread_numbers(t))
            continue
        c, inner = parts
        terms.extend(mul(num(c), spread_numbers(u)) for u in inner.terms)
    return Add(tuple(terms))


def _nested_fraction(s: Add) -> bool:
    return any(isinstance(t.arg if isinstance(t, Neg) else t, Frac) for t in s.terms)


def _number_times_sum(t: Expr) -> tuple[Fraction, Add] | None:
    """``(c, s)`` for ``t = c·s``, ``-s``, ``\\frac{s}{n}`` or ``\\frac{c·s}{n}``."""
    if isinstance(t, Neg):
        inner = _number_times_sum(t.arg)
        if inner is not None:
            return -inner[0], inner[1]
        return (Fraction(-1), t.arg) if isinstance(t.arg, Add) else None
    if isinstance(t, Frac):
        n = rational_value(t.den)
        if n is None or n == 0:
            return None
        if isinstance(t.num, Add):
            return 1 / n, t.num
        inner = _number_times_sum(t.num)
        return None if inner is None else (inner[0] / n, inner[1])
    if isinstance(t, Mul):
        sums = [f for f in t.factors if isinstance(f, Add)]
        rest = [rational_value(f) for f in t.factors if not isinstance(f, Add)]
        if len(sums) != 1 or any(v is None for v in rest):
            return None
        c = Fraction(1)
        for v in rest:
            assert v is not None
            c *= v
        return c, sums[0]
    return None


def remembered_derivative(
    g: Expr, x: Sym, compute: Callable[[Expr, Sym], Derivation | None]
) -> Derivation | None:
    """``compute(g, x)``, remembered for the rest of the problem."""
    with session() as s:
        key = f"{canonical_key(g)}|{x.name}"
        if key not in s.derivatives:
            s.derivatives[key] = compute(g, x)
        return s.derivatives[key]
