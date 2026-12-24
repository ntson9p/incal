r"""Shared pieces of the methods for finite sums and products: their bounds,
the condition under which they have terms, and the steps that write a value
the way a textbook does."""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import replace
from fractions import Fraction
from itertools import islice
from typing import Final

from incal.algebra.closed_form import closed_form, expanded_form, read_form
from incal.algebra.factorials import difference, shifted
from incal.algebra.simplify import SIMPLIFY_TERMS, tidy
from incal.algebra.terms import Options, Term, normalize, read_sum, write_sum
from incal.algebra.values import exact_values
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.core.strategy import rule
from incal.ir.build import add, mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    BigOperator,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Ge,
    Int,
    Le,
    Mul,
    Ne,
    Neg,
    Pow,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.common import rewrite_step
from incal.solvers.sums.forms import (
    COMBINED,
    LONG,
    combined,
    gathered,
    gentle,
    is_long,
    is_readable,
    size,
    unworked,
    whole_number,
    with_powers,
)
from incal.solvers.sums.writing import has_angle, neat
from incal.verify.sum_terms import defined_from, undefined_term


def has_operator(e: Expr) -> bool:
    """A sum or a product is left in ``e``."""
    return any(isinstance(n, BigOperator) for _, n in e.walk())


def count(op: BigOperator) -> Expr:
    """How many terms ``op`` has: ``upper - lower + 1``."""
    return combined(add(op.upper, Neg(op.lower), Int(1)))


def few_indices(op: BigOperator, most: int) -> list[Expr] | None:
    """The indices when there are at most ``most``, also between bounds with
    letters: ``n, n+1, n+2``."""
    more = difference(op.upper, op.lower)
    if more is None or not 0 <= more < most:
        return None
    return [shifted(op.lower, i) for i in range(more + 1)]


def written_count(op: BigOperator) -> Expr:
    """``upper - lower + 1`` as it is written before it is worked out."""
    return add(op.upper, Neg(op.lower), Int(1))


def term_at(op: BigOperator, value: Expr) -> Expr:
    """The term of ``op`` at the index ``value``, as it is written."""
    return substitute(op.expr, {op.var: value})


# -- the condition for terms to exist -----------------------------------------------------------
def conditions(op: BigOperator) -> tuple[Expr, ...]:
    """``upper \\ge lower``, solved for the letter when there is one:
    ``n \\ge 1`` for the bounds 1 and ``2n - 1``. For a lower bound with
    letters also that every term has a value: ``m \\ge 1`` in
    ``\\sum_{k=m}^{n} \\frac{1}{k(k+1)}``."""
    if op.is_infinite:
        return ()
    if below_zero(op.lower) and _not_negative(op.upper):  # m \ge 0, n \ge 0
        ends = (at_least(combined(Neg(op.lower)), Int(0)), at_least(op.upper, Int(0)))
        return tuple(dict.fromkeys(c for c in ends if c is not None))
    stated = [_with_terms(op, at_least(op.upper, op.lower))]
    first = defined_from(op)
    if first is not None:
        stated.append(at_least(op.lower, num(Fraction(first))))
    return tuple(c for c in stated if c is not None)


def _with_terms(op: BigOperator, stated: Expr | None) -> Expr | None:
    r"""``n \ge 1`` for ``\sum_{k=0}^{n} \frac{k}{n}``: at the first values of the
    bound the terms have no value."""
    if not (isinstance(stated, Ge) and isinstance(stated.lhs, Sym)):
        return stated
    n, first = stated.lhs, whole_number(stated.rhs)
    if first is None or op.expr.free_of(n):
        return stated
    for i in range(first, first + MAX_LATE):
        if undefined_term(substitute(op, {n: num(Fraction(i))})) is None:
            return Ge(n, num(Fraction(i))) if i > first else stated
    return stated


MAX_LATE: Final = 4
"""Values of a bound at which the terms may have no value."""


def below_zero(lower: Expr) -> bool:
    """``-n`` or ``1 - 2n``: a first index with minus signs only."""
    letters = [t for t in read_sum(lower, COMBINED) if t.factors]
    return bool(letters) and all(t.coef < 0 for t in letters)


def _not_negative(upper: Expr) -> bool:
    return all(t.coef > 0 for t in read_sum(upper, COMBINED))


def at_least(high: Expr, low: Expr) -> Expr | None:
    """``high \\ge low``; ``None`` when that has no letter in it."""
    gap = combined(add(high, Neg(low)))
    if rational_value(gap) is not None:
        return None
    letters = gap.free_symbols()
    solved = _solved(gap, letters[0]) if len(letters) == 1 else _apart(gap)
    return solved or Ge(high, low)


def _apart(gap: Expr) -> Expr | None:
    """``n - m - 1 \\ge 0`` as ``n \\ge m + 1``: the letters with a minus
    sign and the number on the right."""
    left, right = [], []
    for t in read_sum(gap, COMBINED):
        if t.factors and t.coef > 0:
            left.append(t)
        else:
            right.append(Term(-t.coef, t.factors))
    if not left or not any(t.factors for t in right):
        return None
    return Ge(write_sum(left), write_sum(right))


def _solved(gap: Expr, n: Sym) -> Expr | None:
    """``a n + b \\ge 0`` as ``n \\ge c`` or ``n \\le c`` for a whole ``c``."""
    slope, rest = Fraction(0), Fraction(0)
    for t in read_sum(gap, COMBINED):
        if not t.factors:
            rest += t.coef
        elif t.factors == ((n, Fraction(1)),):
            slope += t.coef
        else:
            return None
    if slope < 0:
        return Le(n, num(Fraction(int(rest / -slope // 1))))
    if slope == 0:
        return None
    return Ge(n, num(Fraction(-int(rest / slope // 1))))


def with_conditions(d: Derivation, extra: tuple[Expr, ...]) -> Derivation:
    """``d`` with ``extra`` stated by its first step."""
    if not d.steps or not extra:
        return d
    first = d.steps[0]
    stated = tuple(dict.fromkeys((*extra, *first.conditions_added)))
    return replace(d, steps=(replace(first, conditions_added=stated), *d.steps[1:]))


def not_one(q: Expr) -> Expr:
    """``q \\neq 1``, solved when ``q`` is ``c x``, ``\\frac{c}{x}`` or
    ``e^{cx}``: ``\\frac{1}{x} \\neq 1`` is ``x \\neq 1``."""
    if isinstance(q, Pow) and q.base == Const(ConstKind.E):
        terms = read_sum(q.exp, COMBINED)
        if len(terms) == 1 and _one_letter(terms[0]):
            return Ne(terms[0].factors[0][0], Int(0))
        return Ne(q, Int(1))
    terms = read_sum(q, COMBINED)
    if len(terms) == 1 and (power := _one_letter(terms[0])):
        c = terms[0].coef
        return Ne(terms[0].factors[0][0], num(1 / c if power == 1 else c))
    return Ne(q, Int(1))


def _one_letter(t: Term) -> int:
    """1 for ``c x``, -1 for ``\\frac{c}{x}``, else 0."""
    if len(t.factors) != 1 or not isinstance(t.factors[0][0], Sym):
        return 0
    power = t.factors[0][1]
    return int(power) if isinstance(power, Fraction) and abs(power) == 1 else 0


# -- derivations ------------------------------------------------------------------------------
class Failures:
    """Sums that a method has no value for. The methods come back to the same
    sum by several ways. Only failures are kept: a value has the notation of
    the problem it was found in, which does not count for ``==``."""

    MOST: Final = 4096

    def __init__(self) -> None:
        self._keys: set[object] = set()

    def __contains__(self, key: object) -> bool:
        return key in self._keys

    def add(self, key: object) -> None:
        if len(self._keys) >= self.MOST:
            self._keys.clear()
        self._keys.add(key)


class Chain:
    """The steps so far and the expression they reach."""

    def __init__(self, start: Expr) -> None:
        self.start = start
        self.current = start
        self.steps: list[Step] = []
        self.cost = 0.0

    def go(
        self,
        after: Expr,
        rule_id: str,
        message: str,
        params: Mapping[str, Param] | None = None,
        *,
        level: Level = Level.MAJOR,
        conditions: tuple[Expr, ...] = (),
        cost: float = 1.0,
    ) -> None:
        """One step to ``after`` (none when nothing changes)."""
        if after == self.current:
            return
        self.steps.append(
            rewrite_step(
                rule_id,
                message,
                self.current,
                after,
                params,
                level=level,
                conditions=conditions,
                cost=cost,
            )
        )
        self.current = after
        self.cost += cost

    def follow(self, d: Derivation) -> None:
        """The steps of ``d``, which starts here."""
        if d.start != self.current:
            raise ValueError("derivations do not connect")
        self.steps.extend(d.steps)
        self.current = d.result
        self.cost += d.cost

    def inside(self, path: tuple[int, ...], d: Derivation) -> None:
        """The steps of ``d`` at the place ``path`` of the expression."""
        root = self.current
        self.steps.extend(s.lifted(root, path) for s in d.steps)
        self.current = root.replace_at(path, d.result)
        self.cost += d.cost

    def derivation(self) -> Derivation:
        return Derivation(self.start, self.current, tuple(self.steps), self.cost)


# -- the value in its final form ------------------------------------------------------------------
def finish(chain: Chain) -> None:
    """Brings a value without sums to its final form: a number, or the
    letters factored (``\\frac{n(n+1)(2n+1)}{6}``)."""
    for d in islice(exact_values.run(chain.current, Context()), 1):
        chain.follow(d)
    known_binomials(chain)
    e = chain.current
    if has_angle(e):
        e = neat(tidy(neat(e)))  # \sin a - \sin(-a)
    elif isinstance(e, Add):
        e = neat(e)
    joined = join_logarithms(e)
    if joined is not None and not is_long(joined):
        chain.go(neat(tidy(e)), "sum.collect", "sum-collect", level=Level.MINOR)
        chain.go(joined, "sum.join_logs", "sum-join-logs", level=Level.MINOR)
        return
    if not e.free_symbols():
        value = e if has_angle(e) else normalize(e, NUMBER)
        v = rational_value(value)
        if v is None or max(abs(v.numerator), v.denominator) >= 10**LONG:
            value = with_powers(e) or value
            if is_long(value) and (v is None or not is_readable(value)):
                value = gentle(e)  # \\ln(100!)
        chain.go(neat(value), "sum.number", "sum-number")
        return
    final = _with_number(e) or closed_form(e)
    if is_long(final):
        shorter = [w for w in (with_powers(e), unworked(e)) if w is not None]
        final = min((*shorter, final) if is_long(e) else shorter, key=size)
        if not is_long(e) and size(final) < size(e):
            chain.go(neat(final), "sum.collect", "sum-collect", level=Level.MINOR)
            return
    over_one = over_one_denominator(final)
    if over_one is not None:
        chain.go(neat(over_one), "sum.one_fraction", "sum-one-fraction", level=Level.MINOR)
        return
    together = gathered(e)
    if together is not None and (size(together) < size(final) or _divided_base(final)):
        chain.go(neat(together), "sum.one_fraction", "sum-one-fraction", level=Level.MINOR)
        return
    if size(final) > 2 * size(e) > 2 * SHORT:  # \frac{1 - x^{51}}{1 - x} divided out
        chain.go(neat(tidy(e)), "sum.collect", "sum-collect", level=Level.MINOR)
        return
    if canonical_key(final) == canonical_key(e) and size(final) >= size(e):
        chain.go(neat(e), "sum.collect", "sum-collect", level=Level.MINOR)
        return  # at most the order of factors differs
    first = tidy(e)
    if _has_exponent(final) and size(first) < size(final):  # n \cdot 2^{n-1} - n
        chain.go(neat(first), "sum.collect", "sum-collect", level=Level.MINOR)
        return
    keys = [canonical_key(v) for v in (e, final)]
    if canonical_key(first) not in keys and size(first) <= size(e):
        for d in islice(rule(SIMPLIFY_TERMS).run(chain.current, Context()), 1):
            chain.follow(d)
    f = read_form(e)
    polynomial = None if f is None else expanded_form(f)
    if polynomial is None:
        chain.go(neat(final), "sum.collect", "sum-collect", level=Level.MINOR)
        return
    if isinstance(chain.current, Add) and isinstance(polynomial, Add):
        chain.go(neat(polynomial), "sum.expand", "sum-expand", level=Level.MINOR)
        chain.go(neat(final), "sum.factor", "sum-factor", level=Level.MINOR)
        return
    chain.go(neat(final), "sum.collect", "sum-collect", level=Level.MINOR)


def over_one_denominator(e: Expr) -> Expr | None:
    """``\\frac{2^{n+1}}{n+1} - \\frac{1}{n+1}`` as ``\\frac{2^{n+1} - 1}{n+1}``:
    for terms that all have the same denominator with a letter."""
    terms = read_sum(e, COMBINED)
    if len(terms) == 1:  # \\frac{\\frac{a}{x} - \\frac{1}{x}}{n+1}
        for i, (b, x) in enumerate(terms[0].factors):
            inner = over_one_denominator(b) if isinstance(b, Add) and x == 1 else None
            if inner is not None:
                rest = terms[0].factors[:i] + terms[0].factors[i + 1 :]
                return write_sum([Term(terms[0].coef, rest).times(read_sum(inner)[0])])
    if len(terms) < 2:
        return None
    lowest: list[dict[Expr, Fraction]] = [
        {b: x for b, x in t.factors if isinstance(x, Fraction) and x < 0 and b.free_symbols()}
        for t in terms
    ]
    shared = {
        b: max(low[b] for low in lowest)
        for b in lowest[0]
        if all(b in low for low in lowest) and not _has_letter_power(b)
    }
    if not shared:
        return None
    below = Term(Fraction(1), tuple((b, -x) for b, x in shared.items()))
    return Frac(write_sum([t.times(below) for t in terms], COMBINED), write_sum([below]))


def _has_exponent(e: Expr) -> bool:
    """A power with a letter in its exponent."""
    return any(isinstance(n, Pow) and n.exp.free_symbols() for _, n in e.walk())


def _has_letter_power(e: Expr) -> bool:
    return any(isinstance(n, Pow) and n.exp.free_symbols() for _, n in e.walk())


SHORT: Final = 10


def _divided_base(e: Expr) -> bool:
    """A power such as ``(\\frac{1}{x})^n`` or ``(e^x)^n`` is in ``e``."""
    return any(
        isinstance(n, Pow)
        and isinstance(n.base, (Frac, Pow))
        and rational_value(n.base) is None
        and bool(n.exp.free_symbols())
        for _, n in e.walk()
    )


def _with_number(e: Expr) -> Expr | None:
    r"""``\frac{n(n+1)(2n+1)}{6} - 5``, where factoring everything gives
    ``\frac{(n-2)(2n^2 + 7n + 15)}{6}``: the constant term apart when the
    rest then has linear factors only."""
    f = read_form(e)
    polynomial = None if f is None else expanded_form(f)
    if polynomial is None or not isinstance(polynomial, Add):
        return None
    c = next((t for t in polynomial.terms if not t.free_symbols()), None)
    if c is None or _all_linear(closed_form(e)):
        return None
    rest = closed_form(add(e, Neg(c)))
    return add(rest, c) if _all_linear(rest) else None


def _all_linear(e: Expr) -> bool:
    """``e`` is a product or quotient of linear factors and their powers."""
    if isinstance(e, Neg):
        return _all_linear(e.arg)
    if isinstance(e, Frac):
        return not e.den.free_symbols() and _all_linear(e.num)
    if isinstance(e, Mul):
        return all(_all_linear(f) for f in e.factors)
    if isinstance(e, Pow):
        return not e.exp.free_symbols() and _all_linear(e.base)
    if isinstance(e, Add):
        return all(not any(isinstance(n, Pow) for _, n in t.walk()) for t in e.terms)
    return True


def known_binomials(chain: Chain) -> None:
    r"""``\binom{m}{m+1} = 0``, ``\binom{m}{m} = 1`` and ``\binom{m}{0} = 1``,
    for a letter ``m`` that is not negative."""
    stated: dict[Expr, None] = {}
    known = {
        c.lhs: first
        for c in (conditions(chain.start) if isinstance(chain.start, BigOperator) else ())
        if isinstance(c, Ge) and (first := rational_value(c.rhs)) is not None
    }

    def is_too_large(low: Expr, top: Expr) -> bool:
        r"""``\binom{0}{n+1} = 0`` for ``n \ge 0``, which is stated"""
        if rational_value(top) is None:
            return False
        needed = at_least(low, add(top, Int(1)))
        if not isinstance(needed, Ge) or not isinstance(needed.lhs, Sym):
            return False
        least = rational_value(needed.rhs)
        if least is None or least > max(known.get(needed.lhs, 0), 0):
            return False
        stated.setdefault(needed)
        return True

    def written(e: Expr) -> Expr:
        kids = e.children()
        new = tuple(written(c) for c in kids)
        out = e if new == kids else e.rebuild(new)
        if not (isinstance(out, Apply) and out.fn == "binomial"):
            return out
        top, low = out.args
        if low == Int(1) and top.free_symbols():
            return top
        if is_too_large(low, top):
            return Int(0)
        above = difference(low, top)
        if above is None and rational_value(low) != 0:
            return out
        if above is not None and above < 0:
            return out
        if top.free_symbols():
            stated.setdefault(at_least(top, Int(0)) or Ge(top, Int(0)))
        return Int(0) if above else Int(1)

    after = written(chain.current)
    chain.go(
        after,
        "sum.known_binomial",
        "sum-known-binomial",
        level=Level.MINOR,
        conditions=tuple(stated),
    )


def join_logarithms(e: Expr) -> Expr | None:
    r"""``\ln(n+1) - \ln 2 - \ln n`` as ``\ln \frac{n+1}{2n}``: two or more
    logarithms with the same base and whole coefficients, and nothing else."""
    if not isinstance(tidy(e), Add):
        return None
    top: list[Expr] = []
    bottom: list[Expr] = []
    kinds: list[Apply] = []
    for t in read_sum(e, Options(combine=True)):
        if len(t.factors) != 1 or t.factors[0][1] != 1 or t.coef.denominator != 1:
            return None
        log = t.factors[0][0]
        if not isinstance(log, Apply) or log.fn not in ("ln", "log"):
            return None
        kinds.append(log)
        size = abs(int(t.coef))
        u = log.args[-1]
        (top if t.coef > 0 else bottom).append(u if size == 1 else Pow(u, Int(size)))
    if len(kinds) < 2:
        return None
    first = kinds[0]
    if any((k.fn, k.args[:-1]) != (first.fn, first.args[:-1]) for k in kinds):
        return None
    inside = closed_form(Frac(mul(*top), mul(*bottom)) if bottom else mul(*top))
    return Apply(first.fn, (*first.args[:-1], inside))


NUMBER: Final = Options(factor=True, expand=True, combine=True, cancel=True, identities=True)


def factorwise(e: Expr) -> Expr:
    """``e`` with the sums in it worked out one by one, but its factors kept:
    ``\\frac{2n(2n+1)(2 \\cdot 2n+1)}{6}`` gives ``\\frac{2n(2n+1)(4n+1)}{6}``."""
    if isinstance(e, Add):
        return combined(e)
    if isinstance(e, (Mul, Frac, Neg)):
        return e.rebuild(tuple(factorwise(c) for c in e.children()))
    if isinstance(e, Pow):
        return Pow(factorwise(e.base), e.exp, e.meta)
    return e


def fresh_index(e: Expr, preferred: tuple[str, ...] = ("k", "j", "i", "m", "r")) -> Sym:
    """A whole-number letter that does not occur in ``e``."""
    used = {n.name for _, n in e.walk() if isinstance(n, Sym)}
    name = next((p for p in preferred if p not in used), "k_1")
    return Sym(name, Domain.INTEGER)


__all__ = [
    "Chain",
    "Failures",
    "conditions",
    "count",
    "factorwise",
    "finish",
    "fresh_index",
    "has_operator",
    "join_logarithms",
    "not_one",
    "term_at",
    "with_conditions",
    "written_count",
]
