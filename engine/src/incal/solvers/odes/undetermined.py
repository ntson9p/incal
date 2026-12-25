r"""One solution of a linear equation by undetermined coefficients (P5.11).

When the right side is a sum of ``x^k e^{ax}\cos bx`` and ``x^k e^{ax}\sin bx``, a solution of
the same kind exists: a polynomial of the same degree in front of each function, times
``x^s`` when ``a + bi`` is a root of the characteristic equation that counts ``s`` times.
Each part of the right side has a solution of its own, and the sum of them is the one that
is looked for. For Cauchy-Euler equations the same holds with ``\ln|x|`` for ``x``."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass, replace
from typing import Final

from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import And, Eq, Expr, Meta, Pow, Sym
from incal.ir.subst import free_letters
from incal.solvers.equation.solver import solve_equation
from incal.solvers.odes.characteristic import Zeros
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    same,
    size,
    total,
)
from incal.solvers.odes.higher_form import Linear
from incal.solvers.odes.waves import (
    Form,
    Line,
    Wave,
    Waves,
    World,
    form_expr,
    line_sum,
    plus,
    times,
    worked,
)
from incal.solvers.system.common import items_of
from incal.solvers.system.solver import solve_system

SYSTEM: Final = Meta(hints=("system",))
MAX_SIZE: Final = 120
"""The longest number that is worked with in an elimination; textbooks need about 50."""
UNKNOWNS: Final = "A B D E F G H J K L M P Q R S U V W"


@dataclass(frozen=True)
class Task:
    """A linear equation whose right side is known in waves."""

    form: Linear
    world: World
    c: tuple[Expr, ...]
    """``c_0, …, c_n``: the operator is ``c_n D^n + … + c_0`` in ``t``."""
    zeros: Zeros

    @property
    def q(self) -> Question:
        return self.form.q

    def applied(self, w: Wave) -> Wave:
        """The left side for ``y = w``."""
        out = replace(w, cos=(), sin=())
        for k, c in enumerate(self.c):
            if k:
                w = w.rate()
            if c != ZERO:
                part = w.times(c)
                out = replace(out, cos=line_sum(out.cos, part.cos), sin=line_sum(out.sin, part.sin))
        return out

    def rate(self, w: Wave) -> Wave:
        """The derivative for ``x``."""
        found = w.rate()
        if self.world.u is None:
            return found
        return replace(found.times(self.world.slope), a=plus(w.a, num(-1)))


def undetermined(task: Task, right: Waves, whole: Eq, name: str) -> tuple[Expr, Step] | None:
    """One solution ``y_p``, and the step that finds it."""
    q = task.q
    function = task.form.named(name).function(name)
    if len(right) == 1:
        found = _one(task, right[0], whole, name)
        if found is None:
            return None
        value, children = found
        step = q.fact("particular", whole, Eq(function, value), {"y_p": function}, children)
        return value, step
    parts: list[Step] = []
    values: list[Expr] = []
    functions: list[Expr] = []
    for i, w in enumerate(right, 1):
        own = f"{name}{i}"
        eq = task.form.equation_for(own, task.world.written(w))
        found = _one(task, w, eq, own)
        if found is None:
            return None
        value, children = found
        one = task.form.named(own).function(own)
        said = {"right": eq.rhs, "y_p": one}
        parts.append(q.fact("part", eq, Eq(one, value), said, children))
        values.append(value)
        functions.append(one)
    value = total(*values)
    params = {"y_p": function, "sum": Eq(function, total(*functions))}
    return value, q.fact("particular-sum", whole, Eq(function, value), params, tuple(parts))


def _one(task: Task, w: Wave, eq: Eq, name: str) -> tuple[Expr, tuple[Step, ...]] | None:
    """The form, its derivatives, the equation with it, and the numbers."""
    q, world = task.q, task.world
    ode = task.form.named(name)
    raised = task.zeros.times_of(w.a, w.b)
    letters: list[Sym] = []
    names = q.names.copy()

    def line() -> Line:
        found: list[Form] = []
        for _ in range(w.degree + 1):
            letters.append(names.new(UNKNOWNS))
            found.append({letters[-1]: ONE})
        return (*({} for _ in range(raised)), *reversed(found))

    cos = line()
    tried = Wave(w.a, w.b, cos, () if w.b == ZERO else line())
    function = ode.function(name)
    form = Eq(function, world.written(tried, raised=raised))
    power = world.of_power(raised)
    params: dict[str, Expr | str | int] = {"right": eq.rhs, "power": power, "y_p": function}
    is_number = eq.rhs.free_of(q.x)
    key = "guess-raised" if raised else "guess-constant" if is_number else "guess"
    steps = [q.fact("guess", eq, form, params, key=key)]
    rates, own = [], tried
    top = task.form.order
    for k in range(1, top + 1):
        own = task.rate(own)
        rates.append(Eq(ode.derivative(name, k), world.written(own)))
    steps.append(q.fact("guess-rates", form, listed(rates), {"y_p": function}))
    put = Eq(world.written(task.applied(tried)), eq.rhs)
    steps.append(q.fact("put-in", eq, put, {"y_p": function}))
    equations = _compared(task.applied(tried), w)
    if equations is None:
        return None
    goal = system(equations)
    key = "compare" if len(equations) > 1 else "compare-one"
    steps.append(q.fact("compare", put, goal, key=key))
    solved = solved_for(q, equations, letters)
    if solved is None:
        return None
    values, more = solved
    steps += more
    return world.written(tried.with_values(values)), tuple(steps)


def _compared(left: Wave, right: Wave) -> list[Eq] | None:
    """The numbers in front of the same functions, highest powers first."""
    out: list[Eq] = []
    for k in range(max(len(p) for p in (left.cos, left.sin, right.cos, right.sin)) - 1, -1, -1):
        for a, b in ((left.cos, right.cos), (left.sin, right.sin)):
            one: Form = a[k] if k < len(a) else {}
            two: Form = b[k] if k < len(b) else {}
            if not one and not two:
                continue
            if not any(s is not None for s in one):
                return None
            out.append(Eq(form_expr(one), form_expr(two)))
    return out


# -- systems of linear equations -------------------------------------------------------------------
def system(equations: Sequence[Expr]) -> Expr:
    return equations[0] if len(equations) == 1 else And(tuple(equations), SYSTEM)


def listed(equations: Sequence[Expr]) -> Expr:
    """``y' = … \\text{ and } y'' = …``"""
    return equations[0] if len(equations) == 1 else And(tuple(equations))


def solved_for(
    q: Question, equations: Sequence[Eq], letters: Sequence[Sym]
) -> tuple[dict[Sym, Expr], tuple[Step, ...]] | None:
    """The values of the unknown numbers, and the step that finds them; none when the
    equations say them already."""
    unknown = set(letters)
    if all(e.lhs in unknown and not free_letters(e.rhs) & unknown for e in equations):
        return {e.lhs: e.rhs for e in equations if isinstance(e.lhs, Sym)}, ()
    goal = system(equations)
    turning = _turning_pair(equations, letters)
    if turning is not None:
        found_two, p, r = turning
        said: dict[str, Expr | str | int] = {"p": p, "q": r}
        said |= {"A": letters[0], "B": letters[1]}
        result = system([Eq(s, found_two[s]) for s in letters])
        return found_two, (q.fact("unknowns", goal, result, said, key="unknowns-pair"),)
    if len(letters) == 1:
        found = solve_equation(goal, letters[0], q.ctx) if isinstance(goal, Eq) else None
    else:
        found = solve_system(goal, tuple(letters), q.ctx)
    if found is not None:
        values = _values_of(found.result, letters)
        if values is not None:
            step = q.fact("unknowns", goal, found.result, {}, found.steps)
            return values, (step,)
    try:
        values = eliminated(equations, letters)
    except TooLongError:
        return None
    if values is None or set(values) != unknown:
        return None
    result = system([Eq(s, values[s]) for s in letters])
    return values, (q.fact("unknowns", goal, result),)


def _turning_pair(
    equations: Sequence[Eq], letters: Sequence[Sym]
) -> tuple[dict[Sym, Expr], Expr, Expr] | None:
    """``A = \\frac{pf}{p^2 + q^2}`` and ``B = \\frac{qf}{p^2 + q^2}`` for ``pA + qB = f`` and
    ``pB - qA = 0``, with letters in ``p`` and ``q``: elimination would divide by ``p``, which
    can be 0 (resonance), and ``p^2 + q^2`` is easier to read than its product."""
    if len(equations) != 2 or len(letters) != 2:
        return None
    rows = [form_of(total(e.lhs, minus(e.rhs)), letters) for e in equations]
    first, second = rows
    if first is None or second is None:
        return None
    a, b = letters
    (p, q), (r, s) = ((row.get(a, ZERO), row.get(b, ZERO)) for row in (first, second))
    if ZERO in {p, q} or not free_letters(p) | free_letters(q):
        return None
    if not same(p, s) or not same(q, minus(r)):
        return None
    f, g = (minus(row.get(None, ZERO)) for row in (first, second))
    whole = total(Pow(p, num(2)), neat(Pow(q, num(2))))
    values = {
        a: quotient(neat(total(product(p, f), minus(product(q, g)))), whole),
        b: quotient(neat(total(product(q, f), product(p, g))), whole),
    }
    return values, p, q


def _values_of(e: Expr, letters: Sequence[Sym]) -> dict[Sym, Expr] | None:
    out: dict[Sym, Expr] = {}
    for item in items_of(e):
        if not isinstance(item, Eq) or not isinstance(item.lhs, Sym) or item.lhs not in letters:
            return None
        if free_letters(item.rhs) & set(letters):
            return None
        out[item.lhs] = item.rhs
    return out if set(out) == set(letters) else None


class TooLongError(Exception):
    """The numbers of an elimination grow too long to be of use."""


def eliminated(equations: Sequence[Eq], letters: Sequence[Sym]) -> dict[Sym, Expr] | None:
    """The values by elimination, with numbers that can have letters in them. A letter that
    is not fixed is left out; ``None`` when the equations contradict each other."""
    rows: list[Form] = []
    for eq in equations:
        found = form_of(total(eq.lhs, minus(eq.rhs)), letters)
        if found is None:
            return None
        rows.append(found)
    solved: dict[Sym, Form] = {}
    for given in rows:
        r = given
        for s, f in solved.items():
            if s in r:
                r = _put(r, s, f)
        new = next((s for s in letters if s in r), None)
        if new is None:
            if r:
                return None
            continue
        head = r[new]
        own = {t: worked(minus(quotient(v, head))) for t, v in r.items() if t != new}
        own = {t: v for t, v in own.items() if v != ZERO}
        solved = {t: _put(f, new, own) if new in f else f for t, f in solved.items()}
        solved[new] = own
    return {s: form_expr(solved[s]) for s in letters if s in solved}


def _put(f: Form, s: Sym, value: Form) -> Form:
    """The form ``f`` with another one for the letter ``s``."""
    c = f[s]
    out: Form = {t: v for t, v in f.items() if t != s}
    for t, v in value.items():
        out[t] = plus(out.get(t, ZERO), times(c, v))
        if size(out[t]) > MAX_SIZE:
            raise TooLongError
    return {t: v for t, v in out.items() if v != ZERO}


def form_of(e: Expr, letters: Sequence[Sym]) -> Form | None:
    """``2A + 3B - 1`` as its numbers."""
    out: Form = {}
    rest = e
    for s in letters:
        found = linear_in(rest, s)
        if found is None or not all(found[0].free_of(t) for t in letters):
            return None
        a, rest = found
        a = worked(a)
        if a != ZERO:
            out[s] = a
    rest = worked(rest)
    if rest != ZERO:
        out[None] = rest
    return out


__all__ = [
    "Task",
    "TooLongError",
    "eliminated",
    "form_of",
    "listed",
    "solved_for",
    "system",
    "undetermined",
]
