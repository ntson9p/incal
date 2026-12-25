r"""Two linear differential equations for two functions, solved as equations for one function
after the other (ADR-0020 §6, P5.12).

* An equation with one function only, ``x' = 2x``, is solved on its own. Its solution goes
  into the other equation, which then is one for the second function.
* An equation with one function without a derivative, ``x' = x + 2y``, gives this function:
  ``y = \frac{x' - x}{2}``. This and its derivative go into the other equation, which then
  is an equation of a higher order for ``x`` alone. Its solution gives ``y``.
* Else a multiple of one equation, or of its derivative, is subtracted from the other one,
  so that the highest derivative of a function cancels: ``x' + y' = 2x``, ``x' - y' = 2y``.
  Each time an order gets smaller, so one of the first two cases comes up."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra.terms import expand
from incal.algebra.values import surd_expr, surd_of
from incal.core.steps import Step
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    Add,
    And,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.integral.common import derivative
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    OdeError,
    Question,
    Solution,
    factors_of,
    functions,
    linear_in,
    minus,
    neat,
    product,
    quotient,
    rate,
    same,
    shortest,
    terms_of,
    total,
)
from incal.solvers.odes.undetermined import form_of, listed, system
from incal.solvers.odes.waves import (
    Line,
    Wave,
    Waves,
    World,
    form_expr,
    in_front,
    plus,
    read,
    times,
    worked,
)
from incal.verify.intervals import derivative as raw_derivative
from incal.verify.odes import in_letters, jet

type Solve = Callable[[Question], Iterator[Solution]]
"""The solutions of an equation for one function."""
type Factors = Mapping[int, Expr]
"""``u'' - 3u'`` as the numbers in front of ``u, u', u'', …``"""

MAX_COMBINED: Final = 8
"""How often a multiple of an equation is subtracted."""
EULER: Final = Const(ConstKind.E)
PARTED: Final = {("sin", "tan"): ("sec", "cos"), ("cos", "cot"): ("csc", "sin")}
"""``\\sin t\\tan t = \\sec t - \\cos t`` and ``\\cos t\\cot t = \\csc t - \\sin t``."""


# -- expressions -----------------------------------------------------------------------------------
def said(q: Question, e: Expr) -> Expr:
    """``e`` with the functions and their derivatives for their letters."""
    back: dict[Expr, Expr] = {}
    for s in free_letters(e):
        name, mark, order = s.name.partition("#")
        if mark and name in q.ode.names:
            back[s] = q.ode.derivative(name, int(order))
    return substitute(e, back)


def rate_of(e: Expr, x: Sym) -> Expr | None:
    found = derivative(e, x)
    if found is None:
        return rate(e, x)
    raw = substitute(raw_derivative(e, x), {Apply("ln", (EULER,)): ONE})
    return shortest(_short(found.result, x), _short(raw, x))


def _short(e: Expr, x: Sym | None = None) -> Expr:
    ways = [w for w in (neat(e), neat(expand(e))) if functions(w) <= functions(e)]
    parted = _parted(e)
    if parted != e:
        ways.append(neat(expand(parted)))
    return shortest(*(w if x is None else _powers_together(w, x) for w in ways))


def _parted(e: Expr) -> Expr:
    """``\\sec t - \\cos t`` for ``\\sin t\\tan t``: with other terms they often cancel."""
    if isinstance(e, Add):
        return total(*(_parted(t) for t in e.terms))
    if isinstance(e, Neg):
        return minus(_parted(e.arg))
    if isinstance(e, Frac):
        return quotient(_parted(e.num), e.den)
    if not isinstance(e, Mul):
        return e
    for f in e.factors:
        for (first, second), names in PARTED.items():
            if isinstance(f, Apply) and f.fn == first and Apply(second, f.args) in e.factors:
                left = list(e.factors)
                left.remove(f)
                left.remove(Apply(second, f.args))
                one, two = (Apply(name, f.args) for name in names)
                return product(*left, total(one, minus(two)))
    return e


def _powers_together(e: Expr, x: Sym) -> Expr:
    """``|t|^r`` for ``t^2|t|^{r - 2}`` and ``\\frac{|t|^r}{t}`` for ``t|t|^{r - 2}``, as they come
    out of a derivative."""
    size = Apply("abs", (x,))
    if e.free_of(size):
        return e
    if isinstance(e, Add):
        return neat(total(*(_powers_together(t, x) for t in e.terms)))
    if isinstance(e, Neg):
        return minus(_powers_together(e.arg, x))
    sides = (e.num, e.den) if isinstance(e, Frac) else (e,)
    times = 0
    rises: list[Expr] = []
    others: tuple[list[Expr], list[Expr]] = ([], [])
    for i, side in enumerate(sides):
        for f in factors_of(side):
            base, exp = (f.base, f.exp) if isinstance(f, Pow) else (f, ONE)
            if isinstance(f, Root):
                base, exp = f.radicand, quotient(ONE, f.index)
            value = rational_value(exp)
            whole = value is not None and value.denominator == 1
            if base == x and value is not None and whole:
                times += -int(value) if i else int(value)
            elif base == size and not whole:
                rises.append(minus(exp) if i else exp)
            else:
                others[i].append(_powers_together(f, x) if isinstance(f, Add) else f)
    if not rises:
        return e
    odd = times % 2
    rise = _roots_together(worked(total(*rises, Int(times + odd))))
    power = World(x, x).exponential(rise)
    return in_front(quotient(product(*others[0]), product(*others[1], *([x] * odd))), power)


def _gathered(q: Question, e: Expr) -> Expr:
    """A right side with the terms of the same kind together."""
    if e.free_of(q.x):
        return worked(e)
    world, waves = _read(q, e)
    if waves is None:
        return _short(e, q.x)
    return _alike_below(total(*(world.written(w) for w in waves)))


def _read(q: Question, e: Expr) -> tuple[World, Waves | None]:
    """The parts ``t^ke^{at}\\cos bt``; else ``|t|^a\\cos(b\\ln|t|)``, where a sign can get lost."""
    world = World(q.x)
    waves = read(e, world)
    if waves is None:
        world = World(q.x, q.x, q.positive, bars=True)
        waves = read(e, world)
        if waves is not None and not same(e, total(*(world.written(w) for w in waves))):
            waves = None
    if waves is None:
        return world, None
    return world, tuple(replace(w, a=_roots_together(w.a), b=_roots_together(w.b)) for w in waves)


def _alike_below(e: Expr) -> Expr:
    """``\\frac{a}{k - m} - \\frac{b}{k - m}`` for ``\\frac{a}{k - m} + \\frac{b}{m - k}``"""
    if not isinstance(e, Add):
        return e
    seen: list[Expr] = []
    out: list[Expr] = []
    for t in e.terms:
        bare = t.arg if isinstance(t, Neg) else t
        if isinstance(bare, Frac) and isinstance(bare.den, Add):
            other = next((d for d in seen if d != bare.den and same(d, minus(bare.den))), None)
            if other is not None:
                out.append(
                    Frac(bare.num, other) if isinstance(t, Neg) else Neg(Frac(bare.num, other))
                )
                continue
            seen.append(bare.den)
        out.append(t)
    return Add(tuple(out))


def shaped(q: Question, e: Expr, constants: Sequence[Sym]) -> Expr:
    """``(C_1 + C_2)\\cos t + (C_2 - C_1)\\sin t + t`` for a formula that has these terms in
    another order: first the part with the constants, then the rest."""
    rest = substitute(e, dict.fromkeys(constants, ZERO))
    parts: list[tuple[Sym, Expr]] = []
    left = e
    for c in constants:
        found = linear_in(left, c)
        if found is None:
            return _short(e, q.x)
        front, left = found
        if front != ZERO and not same(front, ZERO):
            parts.append((c, front))
    world, waves = _read(q, total(*(product(c, front) for c, front in parts)))
    if waves is not None:
        first = [_written(world, _by_number(w, constants)) for w in waves]
    else:
        first = [_short(product(c, front), q.x) for c, front in parts]
    return total(*first, _gathered(q, rest))


def _written(world: World, w: Wave) -> Expr:
    """``-e^t(C_1\\cos t + C_2\\sin t)``: a minus sign of all terms stands in front."""
    values = [e for p in (w.cos, w.sin) for f in p for e in f.values()]
    if len(values) > 1 and all(is_minus(e) for e in values):
        return minus(world.written(w.times(Int(-1)), rising=True))
    return world.written(w, rising=True)


def _by_number(w: Wave, constants: Sequence[Sym]) -> Wave:
    """``\\frac{C_2 - 2C_1}{2}``, ``-(C_1 + C_2)``: a number in front with several constants."""

    def put(p: Line) -> Line:
        return tuple({None: _front(f[None], constants)} if f else f for f in p)

    return replace(w, cos=put(w.cos), sin=put(w.sin))


def _front(e: Expr, constants: Sequence[Sym]) -> Expr:
    """The constants in their order, minus signs last, over one line."""
    f = form_of(e, constants)
    if f is None or None in f:
        return e
    f = {s: _roots_together(c) for s, c in f.items()}

    def key(s: Sym | None) -> tuple[bool, int]:
        return is_minus(f[s]), constants.index(s) if s in constants else 0

    order = sorted(f, key=key)
    values = [rational_value(f[s]) for s in order]
    known = [v for v in values if v is not None]
    if len(known) < len(values):
        if all(is_minus(c) for c in f.values()):
            return Neg(form_expr({s: minus(f[s]) for s in order}))
        return form_expr({s: f[s] for s in order})
    below = lcm(*(v.denominator for v in known))
    above = gcd(*(int(v * below) for v in known))
    by = Fraction(below, above) * (-1 if known[0] < 0 else 1)
    inner = form_expr({s: num(v * by) for s, v in zip(order, known, strict=True)})
    out = quotient(product(Int(above), inner), Int(below))
    return Neg(out) if by < 0 else out


def _roots_together(e: Expr) -> Expr:
    """``\\frac{\\sqrt{13} - 2}{3}`` for ``\\frac{1}{3}(\\frac{13}{\\sqrt{13}} - 2)``"""
    found: dict[int, Fraction] = {}
    for t in terms_of(expand(e)):
        s = surd_of(t)
        if s is None:
            return e
        found[s[1]] = found.get(s[1], Fraction(0)) + s[0]
    found = {n: c for n, c in found.items() if c}
    if not any(n > 1 for n in found):
        return e  # a rational number
    below = lcm(*(c.denominator for c in found.values()))
    order = sorted(found, key=lambda n: (found[n] < 0, n))
    minus_all = all(c < 0 for c in found.values())
    by = -below if minus_all else below
    out = quotient(total(*(surd_expr((found[n] * by, n)) for n in order)), Int(below))
    return Neg(out) if minus_all else out


def is_minus(e: Expr) -> bool:
    if isinstance(e, Add):
        return all(is_minus(t) for t in e.terms)
    return isinstance(e, Neg) or (rational_value(e) or 0) < 0


# -- equations -------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Row:
    """An equation ``\\sum a_{ik} y_i^{(k)} = g``."""

    eq: Eq
    """As it is written."""
    a: Mapping[str, Factors]
    """The numbers that are not 0, for each function that the equation has."""
    g: Expr

    def order(self, name: str) -> int:
        return max(self.a.get(name, {-1: ZERO}))


def read_row(q: Question, eq: Eq) -> Row | None:
    """The factors of the functions; ``None`` for an equation that is not linear."""
    rest = in_letters(total(eq.lhs, minus(eq.rhs)), q.ode)
    letters = {s for s in free_letters(rest) if "#" in s.name}
    found: dict[str, dict[int, Expr]] = {}
    for name, top in zip(q.ode.names, q.ode.orders, strict=True):
        for k in range(top, -1, -1):
            parts = linear_in(rest, jet(name, k))
            if parts is None or free_letters(parts[0]) & letters:
                return None
            front, rest = parts
            if front != ZERO and not same(front, ZERO):
                found.setdefault(name, {})[k] = worked(front)
    return Row(eq, found, _gathered(q, minus(rest)))


def row_of(q: Question, a: Mapping[str, Factors], g: Expr) -> Row:
    """The equation with these factors, the highest derivatives first."""
    terms = [
        _times(c, q.ode.derivative(name, k))
        for name in q.ode.names
        for k, c in sorted(a.get(name, {}).items(), reverse=True)
    ]
    return Row(Eq(total(*terms), g), a, g)


def _times(c: Expr, d: Expr) -> Expr:
    return minus(in_front(c.arg, d)) if isinstance(c, Neg) else in_front(c, d)


def _kept(a: Mapping[int, Expr]) -> Factors:
    return {k: c for k, c in a.items() if c != ZERO and not same(c, ZERO)}


def _scaled(a: Factors, c: Expr) -> Factors:
    return {k: times(c, v) for k, v in a.items()}


def _added(a: Factors, b: Factors) -> Factors:
    return _kept({k: plus(a.get(k, ZERO), b.get(k, ZERO)) for k in {**a, **b}})


def _rate(a: Factors, x: Sym) -> Factors | None:
    """The factors of the derivative of ``\\sum a_k u^{(k)}``."""
    out: Factors = {k + 1: c for k, c in a.items()}
    for k, c in a.items():
        if not c.free_of(x):
            own = rate_of(c, x)
            if own is None:
                return None
            out = _added(out, {k: own})
    return out


def _single(q: Question, u: str, a: Factors, g: Expr) -> tuple[Row, Expr]:
    """The equation for one function divided by the factor of the highest derivative, or with
    whole numbers; and the number by which it was multiplied."""
    lead = a[max(a)]
    if not lead.free_of(q.x):
        by: Expr = Int(-1) if is_minus(lead) else ONE
    else:
        ratios = [rational_value(worked(quotient(c, lead))) for c in a.values()]
        whole = lcm(*(r.denominator for r in ratios if r is not None))
        by = worked(quotient(num(whole), lead))
    if by != ONE:
        a = {k: worked(product(c, by)) for k, c in a.items()}
        g = _gathered(q, product(g, by))
    return row_of(q, {u: a}, g), by


def _arranged(q: Question, u: str, before: Eq, row: Row, by: Expr) -> tuple[Step, ...]:
    """The step from an equation as it came out to this form."""
    if row.eq == before:
        return ()
    params: dict[str, Expr | str | int] = {"u": Sym(u)}
    if by == ONE:
        return (q.fact("system-arrange", before, row.eq, params),)
    params["factor"] = by
    return (q.fact("system-arrange", before, row.eq, params, key="system-arrange-times"),)


# -- one function from an equation -----------------------------------------------------------------
@dataclass(frozen=True)
class Expressed:
    """``v = \\frac{u' - u - \\sin t}{2}``: ``\\sum r_k u^{(k)} + h``."""

    r: Factors
    h: Expr

    def rate(self, q: Question) -> Expressed | None:
        r, h = _rate(self.r, q.x), rate_of(self.h, q.x)
        return None if r is None or h is None else Expressed(r, _gathered(q, h))

    def expr(self, u: str) -> Expr:
        """In letters, over one line when there are fractions."""
        values = [rational_value(c) for c in self.r.values()]
        known = [v for v in values if v is not None]
        below: Expr = ONE
        if len(known) == len(values):
            below = Int(lcm(*(v.denominator for v in known)))
        else:
            shared = [c.den for c in map(_bare, self.r.values()) if isinstance(c, Frac)]
            if shared and all(d == shared[0] for d in shared):
                below = shared[0]
        terms = [
            _times(worked(product(c, below)), jet(u, k))
            for k, c in sorted(self.r.items(), reverse=True)
        ]
        last = _short(product(self.h, below))
        terms += [t for t in (total(last),) if t != ZERO]
        if terms and is_minus(terms[0]):
            terms.sort(key=is_minus)
        return quotient(total(*terms), below)


def _bare(c: Expr) -> Expr:
    return c.arg if isinstance(c, Neg) else c


def solved_for(row: Row, v: str, u: str) -> Expressed:
    """The function ``v``, of which the equation has no derivative."""
    front = row.a[v][0]
    r = {k: worked(minus(quotient(c, front))) for k, c in row.a.get(u, {}).items()}
    return Expressed(r, _short(quotient(row.g, front)))


# -- the method ------------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Work:
    """A system on the way: its equations now, and the steps to them."""

    q: Question
    solve: Solve
    rows: tuple[Row, Row]
    steps: tuple[Step, ...] = ()

    def other(self, name: str) -> str:
        (found,) = [n for n in self.q.ode.names if n != name]
        return found


def by_elimination(q: Question, solve: Solve) -> Iterator[Solution]:
    """The solutions ``x = … \\text{ and } y = …``."""
    rows = [read_row(q, eq) for eq in q.ode.equations]
    known = [r for r in rows if r is not None]
    if len(known) < len(rows):
        raise OdeError("ode-system-nonlinear")
    first, second = known
    yield from _solutions(_Work(q, solve, (first, second)), MAX_COMBINED)


def _solutions(w: _Work, left: int) -> Iterator[Solution]:
    for i, row in enumerate(w.rows):
        if not row.a:
            yield _contradiction(w.q, row, w.steps)
            return
        if len(row.a) == 1:
            yield from _one_first(w, row, w.rows[1 - i])
            return
    ways = list(_ways(w))
    alike = all(c.free_of(w.q.x) for row in w.rows for f in row.a.values() for c in f.values())
    for i, v in ways:
        found = False
        for one in _expressed(w, w.rows[i], w.rows[1 - i], v):
            found = True
            yield one
        if alike and not found:
            return  # the other way has the same integrals, with more terms
    if not ways and left:
        for v in reversed(w.q.ode.names):
            smaller = _combined(w, v)
            if smaller is not None:
                yield from _solutions(smaller, left - 1)
                return


def _contradiction(q: Question, row: Row, steps: Sequence[Step]) -> Solution:
    """No functions solve the system when their terms cancel and ``0 = 1`` is left."""
    if same(row.g, ZERO):
        raise OdeError("ode-system-dependent")
    none = In(Tuple(q.ode.functions), EMPTY_SET)
    last = q.fact("system-contradiction", row.eq, none, {"statement": row.eq})
    return Solution((none,), (*steps, last))


def _ways(w: _Work) -> Iterator[tuple[int, str]]:
    """The equations that give a function: best without a right side such as ``\\tan t``, which
    has to be differentiated then, and with the factor 1, else with a number."""
    found = [
        (i, v) for v in reversed(w.q.ode.names) for i, row in enumerate(w.rows) if row.order(v) == 0
    ]

    def rank(way: tuple[int, str]) -> tuple[bool, int]:
        i, v = way
        c = w.rows[i].a[v][0]
        value = rational_value(c)
        hard = _read(w.q, w.rows[i].g)[1] is None
        if value is not None:
            return hard, 0 if abs(value) == 1 else 1
        return hard, 2 if c.free_of(w.q.x) else 3

    yield from sorted(found, key=rank)


# -- the first function ----------------------------------------------------------------------------
@dataclass(frozen=True)
class _Known:
    """The formula of one function, and the steps to it."""

    name: str
    formula: Expr
    steps: tuple[Step, ...]
    constants: tuple[Sym, ...]
    conditions: tuple[Expr, ...]

    def rates(self, q: Question, top: int) -> list[Expr] | None:
        """``u, u', …``, the terms of the same kind together."""
        rows = [self.formula]
        for _ in range(top):
            found = rate_of(rows[-1], q.x)
            if found is None:
                return None
            rows.append(shaped(q, found, self.constants))
        return rows

    def shown(self, q: Question, rows: Sequence[Expr]) -> tuple[Step, ...]:
        """The step with the derivatives, when there are any."""
        if len(rows) < 2:
            return ()
        eqs = [Eq(q.ode.derivative(self.name, k), e) for k, e in enumerate(rows) if k]
        said_ = {"u": Sym(self.name)}
        own = Eq(q.ode.function(self.name), self.formula)
        return (q.fact("system-rates", own, listed(eqs), said_),)


def _alone(
    w: _Work,
    name: str,
    row: Row,
    count: int,
    before: _Known | None = None,
) -> Iterator[_Known]:
    """The solutions of an equation with one function. ``count`` constants are needed in the
    whole answer; those of ``before`` are in use."""
    q = w.q
    f, own = q.ode.function(name), row.a[name]
    used = () if before is None else before.constants
    if max(own) == 0:
        value = _gathered(q, quotient(row.g, own[0]))
        done = Eq(f, value)
        steps = () if done == row.eq else (q.fact("system-direct", row.eq, done, {"u": Sym(name)}),)
        yield _Known(name, value, steps, used, ())
        return
    names = q.names.copy()
    names.used |= {c.name for c in used}
    names.several = count > 1
    ode = q.ode.about(name, row.eq)
    if before is not None:
        ode = replace(ode, conditions=(*ode.conditions, *before.conditions))
    inner = q.about(ode, names)
    for found in w.solve(inner):
        (part, *more) = found.parts
        if more or not isinstance(part, Eq) or part.lhs != f or part.rhs.contains(f):
            continue
        if any(free_letters(c) & set(used) for c in found.conditions):
            continue
        said_: dict[str, Expr | str | int] = {"u": Sym(name)}
        key = "system-solve"
        if used:
            key = "system-solve-next" if len(used) == 1 else "system-solve-next-several"
            said_["constants"] = used[0] if len(used) == 1 else listed(used)
        constants, where = (*used, *found.constants), found.conditions
        done = Eq(f, shaped(q, part.rhs, constants))
        step = q.fact("system-solve", row.eq, done, said_, found.steps, key=key, conditions=where)
        yield _Known(name, done.rhs, (step,), constants, where)


def _one_first(w: _Work, row: Row, other: Row) -> Iterator[Solution]:
    """``x' = 2x`` is solved, and its solution put into ``y' = x + y``."""
    q = w.q
    (u,) = row.a
    v = w.other(u)
    if other.order(v) < 0:
        raise OdeError("ode-system-free", v=Sym(v))
    first: tuple[Step, ...] = ()
    if row.order(u) and w.steps:  # an equation that came out on the way
        plain, by = _single(q, u, row.a[u], row.g)
        first = _arranged(q, u, row.eq, plain, by)
        row = plain
    count = row.order(u) + other.order(v)
    for known in _alone(w, u, row, count):
        steps = (*w.steps, *first, *known.steps)
        if other.order(v) == 0:
            yield from _second(w, known, other, steps)
            continue
        top = other.order(u)
        rows = known.rates(q, max(top, 0))
        if rows is None:
            continue
        put: dict[Expr, Expr] = {jet(u, k): e for k, e in enumerate(rows)}
        moved = total(*(product(c, put[jet(u, k)]) for k, c in other.a.get(u, {}).items()))
        right = shaped(q, total(other.g, minus(moved)), known.constants)
        then = row_of(q, {v: other.a[v]}, right)
        if top >= 0:
            params = {"u": Sym(u), "v": Sym(v)}
            step = q.fact("system-put-known", other.eq, then.eq, params)
            steps = (*steps, *known.shown(q, rows), step)
        for last in _alone(w, v, then, count, known):
            both = replace(last, conditions=(*known.conditions, *last.conditions))
            yield _whole(q, {u: known.formula, v: last.formula}, (*steps, *last.steps), both)


def _whole(
    q: Question, formulas: Mapping[str, Expr], steps: Sequence[Step], last: _Known
) -> Solution:
    answer = And(tuple(Eq(q.ode.function(n), formulas[n]) for n in q.ode.names))
    done = q.fact("system-together", steps[-1].after, answer)
    where = tuple(dict.fromkeys(last.conditions))
    return Solution((answer,), (*steps, done), last.constants, where)


# -- one function by the other one -----------------------------------------------------------------
def _second(
    w: _Work, known: _Known, row: Row, steps: tuple[Step, ...], given: Expressed | None = None
) -> Iterator[Solution]:
    """``y = \\frac{x' - x}{2}`` with the formula for ``x``."""
    q, u = w.q, known.name
    v = w.other(u)
    if given is None:
        given = solved_for(row, v, u)
        eq = Eq(q.ode.function(v), said(q, given.expr(u)))
        if eq != row.eq:
            steps = (*steps, q.fact("system-express", row.eq, eq, {"v": Sym(v)}))
    eq = Eq(q.ode.function(v), said(q, given.expr(u)))
    if not given.r:
        formula = shaped(q, given.h, ())
        yield _whole(q, {u: known.formula, v: formula}, steps, known)
        return
    top = max(given.r)
    rows = known.rates(q, top)
    if rows is None:
        return
    put: dict[Expr, Expr] = {jet(u, k): e for k, e in enumerate(rows)}
    formula = shaped(q, substitute(given.expr(u), put), known.constants)
    done = Eq(q.ode.function(v), formula)
    key = "system-other" if set(given.r) == {0} else "system-other-rates"
    params = {"u": Sym(u), "v": Sym(v)}
    last = q.fact("system-other", eq, done, params, key=key)
    every = (*steps, *known.shown(q, rows), last)
    yield _whole(q, {u: known.formula, v: formula}, every, known)


def _expressed(w: _Work, row: Row, other: Row, v: str) -> Iterator[Solution]:
    """``v`` from one equation, put into the other one."""
    q, u = w.q, w.other(v)
    given = solved_for(row, v, u)
    own = Eq(q.ode.function(v), said(q, given.expr(u)))
    steps = list(w.steps)
    if own != row.eq:
        steps.append(q.fact("system-express", row.eq, own, {"v": Sym(v)}))
    forms = [given]
    for _ in range(other.order(v)):
        following = forms[-1].rate(q)
        if following is None:
            return
        forms.append(following)
    if len(forms) > 1:
        eqs = [Eq(q.ode.derivative(v, k), said(q, f.expr(u))) for k, f in enumerate(forms) if k]
        steps.append(q.fact("system-rate", own, listed(eqs), {"v": Sym(v)}))
    put: dict[Expr, Expr] = {jet(v, k): f.expr(u) for k, f in enumerate(forms)}
    lhs, rhs = (said(q, substitute(in_letters(e, q.ode), put)) for e in other.eq.children())
    raw = Eq(lhs, rhs)
    a, g = dict(other.a.get(u, {})), other.g
    both: Factors = a
    for k, c in other.a.get(v, {}).items():
        both = _added(both, _scaled(forms[k].r, c))
        g = total(g, minus(product(c, forms[k].h)))
    steps.append(q.fact("system-put", other.eq, raw, {"u": Sym(u), "v": Sym(v)}))
    if not both:
        rest = row_of(q, {}, _short(g, q.x))
        steps.append(q.fact("system-nothing", raw, rest.eq, {"u": Sym(u)}))
        yield _contradiction(q, rest, steps)
        return
    single, by = _single(q, u, both, _gathered(q, g))
    steps += _arranged(q, u, raw, single, by)
    for known in _alone(w, u, single, max(both)):
        yield from _second(w, known, row, (*steps, *known.steps), given)


# -- a multiple of one equation from the other one -------------------------------------------------
def _combined(w: _Work, v: str) -> _Work | None:
    """The system with a smaller order of ``v`` in one of its equations."""
    q = w.q
    i, j = sorted((0, 1), key=lambda n: w.rows[n].order(v))
    low, high = w.rows[i], w.rows[j]
    steps = list(w.steps)
    if low.order(v) < 1 or not low.a[v][low.order(v)].free_of(q.x):
        return None
    apart = high.order(v) - low.order(v)
    if apart:
        a: Mapping[str, Factors] = low.a
        g: Expr | None = low.g
        for _ in range(apart):
            found = {name: _rate(f, q.x) for name, f in a.items()}
            a = {name: f for name, f in found.items() if f is not None}
            g = None if g is None else rate_of(g, q.x)
            if g is None or len(a) < len(found):
                return None
        lower = row_of(q, a, _gathered(q, g or ZERO))
        key = "system-differentiate" if apart == 1 else "system-differentiate-more"
        params: dict[str, Expr | str | int] = {"times": apart}
        params["top"] = q.ode.derivative(v, high.order(v))
        steps.append(q.fact("system-differentiate", low.eq, lower.eq, params, key=key))
    else:
        lower = low
    top = high.order(v)
    c, d = high.a[v][top], lower.a[v][top]
    if not c.free_of(q.x) or not d.free_of(q.x):
        return None
    p, r = _multipliers(c, d)
    both = {
        name: _added(_scaled(high.a.get(name, {}), p), _scaled(lower.a.get(name, {}), minus(r)))
        for name in q.ode.names
    }
    a = {name: f for name, f in both.items() if f}
    g = _gathered(q, total(product(p, high.g), minus(product(r, lower.g))))
    heads = [f[max(f)] for f in a.values()]
    if heads and is_minus(heads[0]):
        p, r = worked(minus(p)), worked(minus(r))
        a = {name: _scaled(f, Int(-1)) for name, f in a.items()}
        g = _gathered(q, minus(g))
    new = row_of(q, a, g)
    pair = system([high.eq, lower.eq] if j == 0 else [lower.eq, high.eq])
    params = {"top": q.ode.derivative(v, top), "one": high.eq, "two": lower.eq}
    params |= {"p": _size(p), "r": _size(r)}
    opposite = not same(worked(product(p, r)), worked(product(_size(p), _size(r))))
    if _size(p) == _size(r) == ONE:
        key = "system-add" if opposite else "system-subtract"
    elif ONE in (_size(p), _size(r)):
        key = "system-combine-one-add" if opposite else "system-combine-one"
        if _size(p) == ONE:
            params |= {"one": lower.eq, "p": _size(r)}
    else:
        key = "system-combine-add" if opposite else "system-combine"
    step = q.fact("system-combine", pair, new.eq, params, key=key)
    steps.append(replace(step, bindings=(("p", p), ("r", r), ("one", high.eq), ("two", lower.eq))))
    rows = (low, new) if j == 1 else (new, low)
    return replace(w, rows=rows, steps=tuple(steps))


def _size(e: Expr) -> Expr:
    return worked(minus(e)) if is_minus(e) else e


def _multipliers(c: Expr, d: Expr) -> tuple[Expr, Expr]:
    """``(p, r)`` with ``pc = rd``: whole numbers without a common factor when there are."""
    a, b = rational_value(c), rational_value(d)
    if a is None or b is None:
        return (ONE, worked(quotient(c, d))) if not same(c, d) else (ONE, ONE)
    m, n = a.numerator * b.denominator, b.numerator * a.denominator
    k = gcd(m, n)
    sign = -1 if n < 0 else 1
    return Int(sign * n // k), Int(sign * m // k)


__all__ = ["Solve", "by_elimination", "is_minus", "rate_of", "said", "shaped"]
