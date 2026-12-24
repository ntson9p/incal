r"""Linear recurrences of the first order, ``a_{n+1} = p(n)\, a_n + q(n)`` (P5.7).

* ``a_{n+1} = 2a_n``: every element is 2 times the one before (geometric).
* ``a_{n+1} = a_n + 3``: arithmetic; ``a_{n+1} = a_n + q(n)``: the sum of the
  differences.
* ``a_{n+1} = 2a_n + 1``: the constant solution ``L`` (``L = 2L + 1``) is taken
  away, and ``a_n - L`` is geometric. Also for letters: ``a_{n+1} = ra_n + d``.
* ``a_{n+1} = (n+1)a_n``: the product of the factors.
* Any other one is divided by the solution ``P_n`` of ``P_{n+1} = p(n)P_n``:
  ``b_n = \frac{a_n}{P_n}`` has the differences ``\frac{q(n)}{P_{n+1}}``.

A sum without a formula stays in the answer: ``a_n = \sum_{k=1}^{n} \frac{1}{k}``.
"""

from __future__ import annotations

from dataclasses import dataclass, replace

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import add, mul, neg, sub
from incal.ir.nodes import (
    Add,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Ne,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.recurrences.common import (
    Linear,
    Names,
    Solution,
    cancelled,
    fact,
    flat,
    formula,
    inner_problem,
    moved,
    positive_first,
    read_linear,
    shortest,
    substituted,
    times,
    value_of,
    worked,
)
from incal.solvers.sums import solve_sums
from incal.verify.check import equivalent
from incal.verify.recurrences import Initial, Recurrence


@dataclass(frozen=True)
class _First:
    """``a_{n+1} = p a_n + q`` with the place of its first element."""

    rec: Recurrence
    name: str
    p: Expr
    q: Expr
    low: int
    names: Names
    ctx: Context

    @property
    def n(self) -> Sym:
        return self.rec.n

    @property
    def start(self) -> int:
        return self.rec.initial[0].place if self.rec.initial else self.rec.start

    @property
    def value(self) -> Expr | None:
        """The first element, when it is given."""
        return self.rec.initial[0].value if self.rec.initial else None

    def written(self) -> Eq:
        """``a_{n+1} = p a_n + q``, or ``a_n = …`` as it was given."""
        return self.relation(self.name, self.p, self.q)

    def relation(self, name: str, p: Expr, q: Expr) -> Eq:
        p, q = (moved(e, self.n, self.low) for e in (p, q))
        old = self.rec.element(name, shifted(self.n, self.low))
        terms = [times(p, old)] + ([] if q == Int(0) else [q])
        flat = [t for e in terms for t in (e.terms if isinstance(e, Add) else (e,))]
        return Eq(self.rec.element(name, shifted(self.n, self.low + 1)), add(*flat))

    def inner(self, name: str, p: Expr, q: Expr, value: Expr | None) -> Recurrence:
        """The recurrence of another sequence with this place and ``n``."""
        given = () if value is None else (Initial(name, self.start, value),)
        return inner_problem(self.rec, [self.relation(name, p, q)], given)


def solve_first(rec: Recurrence, lin: Linear, names: Names, ctx: Context) -> Solution | None:
    """Steps to the closed form, or ``None``."""
    if lin.order != 1:
        return None
    n, low = rec.n, lin.low
    top, old = lin.coefficients[lin.high], lin.coefficients[low]
    p = moved(worked(_over(neg(old), top)), n, -low)
    q = moved(worked(_over(lin.right, top)), n, -low)
    f = _First(rec, lin.name, p, q, low, names, ctx)
    (eq,) = rec.equations
    steps: list[Step] = []
    if eq != f.written():
        steps.append(fact("rec.standard", "rec-solved", eq, f.written()))
        f = replace(f, rec=replace(rec, equations=(f.written(),)))
    found = _method(f)
    return None if found is None else found.after(steps)


def _over(a: Expr, b: Expr) -> Expr:
    return a if b == Int(1) else Frac(a, b)


def _method(f: _First) -> Solution | None:
    one, plain = f.p == Int(1), f.q == Int(0)
    if f.p.free_of(f.n) and plain:
        return _geometric(f)
    if one:
        return _arithmetic(f) if f.q.free_of(f.n) else _telescoping(f)
    if f.p.free_of(f.n) and f.q.free_of(f.n):
        return _fixed_point(f)
    return _product(f) if plain else _by_a_factor(f)


# -- one step at a time ----------------------------------------------------------------------------
def _finished(
    f: _First, steps: list[Step], shown: Eq, conditions: tuple[Expr, ...] = ()
) -> Solution:
    """The first value put into ``a_n = 2^n a_0``."""
    first = f.rec.element(f.name, Int(f.start))
    assert f.value is not None
    value = substitute(shown.rhs, {first: f.value})
    plain = all(s == f.n for s in value.free_symbols()) and not value_is_root(f.value, f.n)
    value = shortest(value) if plain else _in_order(value)
    last = formula(f.rec, f.name, value)
    if last != shown:
        steps.append(
            fact("rec.result", "rec-first-value", shown, last, {"first": Eq(first, f.value)})
        )
    return Solution({f.name: value}, tuple(steps))


def _in_order(e: Expr) -> Expr:
    """``c r^n`` for ``r^n c``, and ``c r^n`` for ``1 \\cdot``"""
    if isinstance(e, Mul):
        e = mul(*(x for x in (*e.factors[1:], e.factors[0]) if x != Int(1)))
        return e if isinstance(e, Mul) else worked(e)
    return worked(e)


def _geometric(f: _First) -> Solution:
    since = shifted(f.n, -f.start)
    if f.value is None:
        (c,) = f.names.constants(1)
        value = Pow(f.p, f.n) if f.p != Int(1) else Int(1)
        shown = formula(f.rec, f.name, c if f.p == Int(1) else mul(c, value))
        step = fact(
            "rec.geometric",
            "rec-geometric-general",
            f.written(),
            shown,
            {"factor": f.p, "constant": c},
        )
        return Solution({f.name: shown.rhs}, (step,), (c,))
    first = f.rec.element(f.name, Int(f.start))
    shown = formula(f.rec, f.name, first if f.p == Int(1) else mul(first, Pow(f.p, since)))
    params = {"factor": f.p, "times": since, "first": first}
    step = fact("rec.geometric", "rec-geometric", f.written(), shown, params)
    return _finished(f, [step], shown)


def _arithmetic(f: _First) -> Solution:
    if f.value is None:
        (c,) = f.names.constants(1)
        shown = formula(f.rec, f.name, add(c, times(f.q, f.n)))
        params = {"difference": f.q, "constant": c}
        step = fact("rec.arithmetic", "rec-arithmetic-general", f.written(), shown, params)
        return Solution({f.name: shown.rhs}, (step,), (c,))
    since = shifted(f.n, -f.start)
    first = f.rec.element(f.name, Int(f.start))
    shown = formula(f.rec, f.name, add(first, times(f.q, since)))
    params = {"difference": f.q, "times": since, "first": first}
    step = fact("rec.arithmetic", "rec-arithmetic", f.written(), shown, params)
    return _finished(f, [step], shown)


def _index(f: _First) -> Sym:
    """The index of a sum, which has its own letters."""
    return Sym(f.names.free("k j i m l"), Domain.INTEGER)


def _telescoping(f: _First) -> Solution:
    """``a_n = a_0 + \\sum_{k=0}^{n-1} q(k)``"""
    k = _index(f)
    total = Sum(substitute(f.q, {f.n: k}), k, Int(f.start), shifted(f.n, -1))
    first: Expr = f.rec.element(f.name, Int(f.start))
    constants: tuple[Sym, ...] = ()
    key = "rec-telescope"
    if f.value is None:
        constants = f.names.constants(1)
        first, key = constants[0], "rec-telescope-general"
    shown = formula(f.rec, f.name, add(first, total))
    params = {"first": f.rec.element(f.name, Int(f.start)), "difference": f.q}
    steps = [fact("rec.telescope", key, f.written(), shown, params)]
    solved = solve_sums(total, f.ctx)
    if solved is None:
        return _with_sum(f, steps, shown, total, constants)
    whole = formula(f.rec, f.name, flat(first, solved.result))
    steps.append(fact("rec.work-out", "rec-work-out-sum", shown, whole, children=solved.steps))
    if f.value is not None:
        return _finished(f, steps, whole)
    kept = _with_index(solved.result, f.n)
    last = formula(f.rec, f.name, flat(kept, first))
    if last != whole:
        steps.append(
            fact("rec.constant-changed", "rec-constant-changed", whole, last, {"constant": first})
        )
    return Solution({f.name: last.rhs}, tuple(steps), constants)


def _with_sum(
    f: _First, steps: list[Step], shown: Eq, total: Sum, constants: tuple[Sym, ...]
) -> Solution:
    """A sum without a formula, from 1 to ``n``."""
    later = Sum(moved(total.expr, total.var, -1), total.var, Int(f.start + 1), f.n)
    first = constants[0] if constants else f.value
    assert first is not None
    value = later if first == Int(0) else add(first, later)
    last = formula(f.rec, f.name, value)
    steps.append(fact("rec.shifted-sum", "rec-shifted-sum", shown, last, {"var": total.var}))
    return Solution({f.name: value}, tuple(steps), constants)


def _renamed(message: str, before: Eq, after: Eq, constant: Expr) -> Step:
    return fact("rec.constant-changed", message, before, after, {"constant": constant})


def _with_index(e: Expr, n: Sym) -> Expr:
    """``2^n`` for ``2^n - 1``: the letter for the constant takes up the
    number."""
    terms = e.terms if isinstance(e, Add) else (e,)
    kept = [t for t in terms if not t.free_of(n)]
    return add(*kept) if kept else Int(0)


# -- a constant solution ---------------------------------------------------------------------------
def _fixed_point(f: _First) -> Solution | None:
    level = Sym(f.names.new("L K M"))
    put = Eq(level, flat(times(f.p, level), f.q))
    solved = solve_equation(put, level, f.ctx)
    if solved is not None and isinstance(solved.result, Eq) and solved.result.lhs == level:
        value = value_of(solved.result.rhs, f.n)
        children = solved.steps
    else:
        value, children = value_of(Frac(f.q, sub(Int(1), f.p)), f.n), ()
    conditions: tuple[Expr, ...] = ()
    if f.p.free_symbols():
        conditions = (Ne(f.p, Int(1)),)
    step = replace(
        fact(
            "rec.fixed-point",
            "rec-fixed-point",
            f.written(),
            Eq(level, value),
            {"equation": put},
            children=children,
        ),
        conditions_added=conditions,
    )
    name = f.names.new("b c d u v")
    old = f.rec.element(f.name, f.n)
    meaning = _less(old, value)
    first = None if f.value is None else value_of(sub(f.value, value), f.n)
    if f.value is not None and f.p.free_symbols():
        first = positive_first(_less(f.value, value))
    inner = f.inner(name, f.p, Int(0), first)
    solved_inner = solve_first_order(inner, f)
    if solved_inner is None:
        return None
    back = _back(solved_inner.formulas[name], value, f.n)
    found = substituted(
        f.rec, "less-constant", (name, meaning), inner, solved_inner, back, {"level": value}
    )
    return replace(found.after([step]), conditions=(*conditions, *found.conditions))


def _less(e: Expr, value: Expr) -> Expr:
    """``a_n + 1`` for ``a_n - (-1)``"""
    minus = worked(neg(value))
    return add(e, *(minus.terms if isinstance(minus, Add) else (minus,)))


def _back(inner: Expr, value: Expr, n: Sym) -> Expr:
    """``b_n + L``"""
    whole = flat(inner, value)
    if any(s != n for s in whole.free_symbols()) or value_is_root(value, n):
        return positive_first(whole)
    return shortest(whole)


def value_is_root(value: Expr, n: Sym) -> bool:
    """``1 + \\sqrt{2}``"""
    return rational_value(worked(value)) is None and value.free_of(n)


def solve_first_order(inner: Recurrence, f: _First) -> Solution | None:
    lin = read_linear(inner, inner.equations[0])
    return None if lin is None else solve_first(inner, lin, f.names, f.ctx)


# -- factors that change ---------------------------------------------------------------------------
def _factor(f: _First) -> tuple[Product, Expr | None, tuple[Step, ...]]:
    """``\\prod_{k=s}^{n-1} p(k)`` and its value."""
    k = _index(f)
    product = Product(substitute(f.p, {f.n: k}), k, Int(f.start), shifted(f.n, -1))
    solved = solve_sums(product, f.ctx)
    if solved is None:
        return product, None, ()
    return product, solved.result, solved.steps


def _product(f: _First) -> Solution | None:
    """``a_n = a_0 \\prod_{k=0}^{n-1} p(k)``"""
    product, value, made = _factor(f)
    if value is None:
        return None
    first: Expr = f.rec.element(f.name, Int(f.start))
    constants: tuple[Sym, ...] = ()
    key = "rec-product"
    if f.value is None:
        constants = f.names.constants(1)
        first, key = constants[0], "rec-product-general"
    shown = formula(f.rec, f.name, mul(first, product))
    params = {"first": f.rec.element(f.name, Int(f.start)), "factor": f.p}
    steps = [fact("rec.telescope", key, f.written(), shown, params)]
    whole = formula(f.rec, f.name, _times(first, value))
    steps.append(fact("rec.work-out", "rec-work-out-product", shown, whole, children=made))
    if f.value is not None:
        return _finished(f, steps, whole)
    front, kept = _without_factor(value)
    last = formula(f.rec, f.name, _times(first, kept))
    if front:
        steps.append(
            fact("rec.constant-changed", "rec-factor-changed", whole, last, {"constant": first})
        )
    return Solution({f.name: last.rhs}, tuple(steps), constants)


def _times(a: Expr, b: Expr) -> Expr:
    if b == Int(1):
        return a
    if isinstance(b, Frac):
        return Frac(a if b.num == Int(1) else _times(a, b.num), b.den)
    return mul(a, *b.factors) if isinstance(b, Mul) else mul(a, b)


def _without_factor(e: Expr) -> tuple[bool, Expr]:
    """``n(n+1)`` for ``\\frac{n(n+1)}{2}``"""
    top, below = (e.num, e.den) if isinstance(e, Frac) else (e, Int(1))
    parts = []
    changed = False
    for side in (top, below):
        factors = side.factors if isinstance(side, Mul) else (side,)
        kept = [x for x in factors if rational_value(x) is None]
        changed |= len(kept) != len(factors) and side != Int(1)
        parts.append(mul(*kept) if len(kept) > 1 else kept[0] if kept else Int(1))
    return changed, parts[0] if parts[1] == Int(1) else Frac(parts[0], parts[1])


def _by_a_factor(f: _First) -> Solution | None:
    """``b_n = \\frac{a_n}{P_n}`` with ``P_{n+1} = p(n) P_n``"""
    steps: list[Step] = []
    value: Expr = Pow(f.p, f.n)
    if not f.p.free_of(f.n):
        name = f.names.new("P S R")
        product, found, made = _factor(f)
        if found is None:
            return None
        _, value = _without_factor(found)
        plain, solution = f.relation(name, f.p, Int(0)), formula(f.rec, name, value)
        params = {"product": product}
        steps.append(fact("rec.factor", "rec-factor", plain, solution, params, children=made))
    after = moved(value, f.n, 1)
    change = cancelled(Frac(f.q, after))
    if equivalent(mul(change, after), f.q).status not in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    name = f.names.new("b c d u v")
    old = f.rec.element(f.name, f.n)
    at_first = worked(substitute(value, {f.n: Int(f.start)}))
    first = None if f.value is None else value_of(Frac(f.value, at_first), f.n)
    inner = f.inner(name, Int(1), change, first)
    solved = solve_first_order(inner, f)
    if solved is None:
        return None
    back = _multiplied(value, solved.formulas[name], constants=bool(solved.constants))
    new = (name, Frac(old, value))
    whole = substituted(f.rec, "over-factor", new, inner, solved, back, {"factor": value})
    return whole.after(steps)


def _multiplied(value: Expr, inner: Expr, *, constants: bool) -> Expr:
    has_sum = any(isinstance(e, Sum) for _, e in inner.walk())
    if has_sum or constants:
        return _times(value, inner) if not isinstance(value, Frac) else mul(value, inner)
    return worked(mul(value, inner))


__all__ = ["solve_first"]
