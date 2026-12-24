r"""The sum of a power series as a function (ADR-0019 §5, P5.4):
``\sum_{n=1}^{\infty} \frac{x^n}{n} = -\ln(1-x)`` for ``-1 \le x < 1``.

The methods for sums of numbers (:mod:`.values`, :mod:`.known`) also work with
letters, as soon as they can ask for the sign of ``x`` and whether ``|x| < 1``.
:func:`solve_function` answers with a number for each letter
(:func:`.general.sampled`), positive and inside the interval of convergence.
For the methods, the parts of the base that are not letters (``x - 2``, ``\ln
x``) are letters as well: ``\frac{(x-2)^n}{n}`` is read as ``\frac{w^n}{n}``.

One method is only here: a polynomial times ``x^n``, by differentiating the
geometric series term by term, as in a calculus textbook.

The value found this way holds for the other numbers ``x`` too when its parts
are analytic there; the verifier decides that
(:mod:`incal.verify.series_functions`), and finds the single numbers at which
the formula has no value.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import pairwise
from math import factorial
from typing import Final

import mpmath

from incal.algebra import poly
from incal.algebra.closed_form import closed_form
from incal.algebra.simplify import tidy
from incal.algebra.terms import Term, expand, read_sum, write_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Add,
    Apply,
    BigOperator,
    Const,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Pow,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import free_letters, substitute
from incal.solvers.series import known
from incal.solvers.series.general import compared, power, sampled, sign, size
from incal.solvers.series.numbers import surd, surd_expr
from incal.solvers.series.terms import INF, tidy_term, without_binomials
from incal.solvers.series.values import (
    Integrate,
    Method,
    Solver,
    methods_for,
    with_factors,
)
from incal.solvers.sums.common import Chain, finish
from incal.solvers.sums.differences import mixed
from incal.solvers.sums.forms import COMBINED, positive_first
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.evaluate import mp_value
from incal.verify.polynomial import read_polynomial
from incal.verify.power_series import Powers, linear_in, reach, read_powers

MAX_DEPTH: Final = 5
MAX_ORDER: Final = 6
"""The highest degree of the polynomial in front of ``x^n``."""
MAX_GROUPS: Final = 4
_ONE: Final = Int(1)
_Q1: Final = Fraction(1)
_INSIDE: Final = 0.37
"""The sample has ``|w| = 0.37\\,\\rho``."""
_OTHERS: Final = tuple(Fraction(*q) for q in ((13, 11), (17, 23), (29, 19), (31, 37), (5, 7)))
"""Numbers for the other letters."""
_LETTERS: Final = ("t", "u", "z", "s", "v", "w", "r", "q")
"""Letters for the formulas of the known series."""


def solve_function(
    goal: Sum, x: Sym, ctx: Context, integrate: Integrate, *, positive: bool = True
) -> Derivation | None:
    """The steps from ``goal`` to a function of ``x`` without a series, for
    the numbers ``x`` inside the interval of convergence; ``None`` when no
    method finds one. Without ``positive`` the formula is the one for a
    negative base ``w`` of the powers: ``\\cos\\sqrt{-x}`` for ``\\sum
    \\frac{x^n}{(2n)!}`` and ``x < 0``."""
    chain = Chain(goal)
    polynomial = without_binomials(goal.expr, goal.var)
    if polynomial != goal.expr:
        goal = replace(goal, expr=polynomial)
        name = "function-binomial-polynomial"
        chain.go(goal, "sum.binomial_polynomial", name, {"n": goal.var})
    found = read_powers(goal.expr, goal.var)
    if found is None:
        return None
    inner = Context(variable=x, locale=ctx.locale)
    try:
        names = _names(goal, found)
        if names is None:
            written = _with_power(found, goal.var)
            chain.go(replace(goal, expr=written), "conv.as_geometric", "conv-tidy", {"n": goal.var})
            found = read_powers(written, goal.var)
            names = None if found is None else _names(chain.current, found)
        if names is None or found is None:
            return None
        turned = names if positive else names.turned(x)
        return None if turned is None else _solved(chain, turned, found, inner, integrate)
    except (UndecidedError, UnsupportedError):
        return None


def _solved(
    chain: Chain, names: _Names, found: Powers, ctx: Context, integrate: Integrate
) -> Derivation | None:
    goal = names.short(chain.current)
    assert isinstance(goal, Sum)
    values = names.sample(found, goal.var)
    if values is None:
        return None
    with sampled(values):
        d = _Functions(ctx, integrate).value(goal, MAX_DEPTH)
        if d is None or any(isinstance(n, BigOperator) for _, n in d.result.walk()):
            return None
        short = Chain(goal)
        short.follow(d)
        if not names.has_lines:
            _close(short)
        steps = [names.long_step(s) for s in short.steps]
        if steps:
            steps[0] = replace(steps[0], before=chain.current)
        chain.steps.extend(steps)
        chain.current = names.long(short.current)
        plain = _without_logarithm(chain.current)
        chain.go(plain, "sum.collect", "sum-collect", level=Level.MINOR)
        chain.cost += short.cost
    if names.has_lines:
        with sampled(names.long_values(values)):
            _close(chain)
    return chain.derivation()


def _with_power(p: Powers, n: Sym) -> Expr:
    """``n e^{-nx}`` as ``n (e^{-x})^n``."""
    return tidy_term(mul(p.front, p.c, Pow(p.main, n)))


# -- letters for the parts of the term --------------------------------------------------------
@dataclass(frozen=True)
class _Names:
    """``w`` stands for ``x - 2``. The letters of the problem have other names
    too, so that they are not mixed up with those of the formulas."""

    parts: Mapping[Expr, Expr]
    """The new letter for each part."""
    formula: Sym
    """The letter ``x`` of the known formulas in a message."""
    negative: Expr | None = None
    """A part that is negative: its letter stands for ``-x``."""

    def turned(self, x: Sym) -> _Names | None:
        """The names for a negative base of the powers."""
        with_x = [p for p in self.parts if not p.free_of(x)]
        return replace(self, negative=with_x[0]) if len(with_x) == 1 else None

    def short(self, e: Expr) -> Expr:
        out = substitute(e, self.parts)
        if self.negative is None:
            return out
        new = self.parts[self.negative]
        return substitute(out, {new: Neg(new)})

    def long(self, e: Expr) -> Expr:
        back = {new: old for old, new in self.parts.items()}
        if self.negative is not None:
            new = self.parts[self.negative]
            back |= {Neg(new): self.negative, new: tidy_term(neg(self.negative))}
        return substitute(e, {**back, known.X: self.formula})

    @property
    def has_lines(self) -> bool:
        """``x - 2`` or ``-x`` has a new letter: then the value can still
        be simplified in ``x``."""
        return self.negative is not None or any(isinstance(e, Add) for e in self.parts)

    def long_step(self, s: Step) -> Step:
        """A step in the letters of the problem, with the message for a
        series with a letter."""
        return replace(
            s,
            before=self.long(s.before),
            after=self.long(s.after),
            title=self._message(s.title),
            explanation=None if s.explanation is None else self._message(s.explanation),
            children=tuple(self.long_step(c) for c in s.children),
        )

    def _message(self, m: Msg) -> Msg:
        key, _, attribute = m.key.partition(".")
        own = _MESSAGES.get(key, key)
        params = {k: self.long(v) if isinstance(v, Expr) else v for k, v in m.params}
        if own.startswith("function-"):
            params["t"] = self.formula
        return Msg.of(f"{own}.{attribute}" if attribute else own, params)

    def sample(self, p: Powers, n: Sym) -> dict[Expr, Expr] | None:
        """A positive number for each new letter, with ``|w|`` at a third of
        the way to the end of the interval of convergence."""
        rho = reach(p.c, n).rho
        letters = sorted(
            (e for e in self.parts.values() if isinstance(e, Sym)), key=lambda s: s.name
        )
        values: dict[Expr, Expr] = {
            s: num(_OTHERS[i % len(_OTHERS)]) for i, s in enumerate(letters)
        }
        base = substitute(p.base, self.parts)
        moved = next((s for s in letters if _exponent(base, s)), None)
        if moved is None:
            return None
        k = _exponent(base, moved)
        rest = Apply(
            "abs",
            (mul(substitute(p.ratio, self.parts), substitute(base, {**values, moved: _ONE})),),
        )
        with mpmath.workdps(30):
            most = mpmath.mpf(1) if rho is None else mp_value(rho, {})
            beside = mp_value(rest, {})
            if not (most and beside):
                return None
            v = mpmath.re(most * _INSIDE / beside) ** (1 / mpmath.mpf(k))
            values[moved] = num(Fraction(str(mpmath.nstr(v, 6))).limit_denominator(5000))
        return values if rational_value(values[moved]) else None

    def _value(self, old: Expr, values: Mapping[Expr, Expr]) -> Expr:
        found = values[self.parts[old]]
        return neg(found) if old == self.negative else found

    def long_values(self, values: Mapping[Expr, Expr]) -> dict[Expr, Expr]:
        """The sample for the letters of the problem: ``x`` from the value
        of ``x - 2``."""
        out: dict[Expr, Expr] = {
            old: self._value(old, values) for old in self.parts if isinstance(old, Sym)
        }
        for old in self.parts:
            free = [s for s in free_letters(old) if s not in out]
            line = linear_in(old, free[0]) if len(free) == 1 else None
            if len(free) == 1 and line is None:
                out |= _near_the_middle(old, free[0], self._value(old, values))
            elif line is not None:
                rest = substitute(old, {free[0]: Int(0)})
                out[free[0]] = tidy_term(
                    substitute(Frac(add(self._value(old, values), neg(rest)), line), out)
                )
        return out


def _near_the_middle(part: Expr, s: Sym, value: Expr) -> dict[Expr, Expr]:
    """A simple number ``s`` for which ``part`` is not much larger than
    ``value``, so that the series converges."""
    with mpmath.workdps(30):
        most = 2 * abs(mp_value(value, {}) or 0)
        for q in _SIMPLE:
            v = mp_value(substitute(part, {s: num(q)}), {})
            if v is not None and mpmath.isfinite(v) and not mpmath.im(v) and 0 < abs(v) <= most:
                return {s: num(q)}
    return {}


_SIMPLE: Final = (
    *(Fraction(*q) for q in ((1, 3), (1, 1), (3, 2), (-1, 3), (3, 1), (9, 1))),
    *(Fraction(k, 8) for k in range(1, 81)),
    *(Fraction(-k, 8) for k in range(1, 81)),
)


def _names(goal: Expr, p: Powers) -> _Names | None:
    """New letters for the parts of the base ``g(x)`` that are not letters,
    and for all letters of the problem; ``None`` when ``x`` is also in the
    exponent."""
    assert isinstance(goal, Sum)
    parts: dict[Expr, Expr] = {}
    for part in _parts_of(p.base):
        if not isinstance(part, Sym):
            parts[part] = Sym(f"w_{len(parts)}")
    shorter = substitute(goal, parts)
    if any(not s.free_symbols() for s in parts):
        return None
    used = {s for e in (shorter, *parts) for s in free_letters(e)}
    for s in sorted(free_letters(shorter) - set(parts.values()), key=lambda s: s.name):
        parts[s] = Sym(f"{s.name}_", s.domain)
    renamed = substitute(goal, parts)
    again = read_powers(renamed.expr, goal.var) if isinstance(renamed, Sum) else None
    if again is None or any(not isinstance(e, Sym) for e in _parts_of(again.base)):
        return None
    if any(isinstance(e, Pow) and _moves(e.exp, goal.var) for _, e in renamed.walk()):
        return None
    formula = next((c for c in _LETTERS if c not in {s.name for s in used}), "t")
    return _Names(parts, Sym(formula))


def _moves(exp: Expr, n: Sym) -> bool:
    """``nx``: the index and another letter in one exponent."""
    return not exp.free_of(n) and bool(free_letters(exp) - {n})


def _parts_of(e: Expr) -> list[Expr]:
    """The factors of the base, without their exponents and without
    numbers."""
    if isinstance(e, (Mul, Frac)):
        return [p for c in e.children() for p in _parts_of(c)]
    if isinstance(e, Neg):
        return _parts_of(e.arg)
    if isinstance(e, Pow) and rational_value(e.exp) is not None:
        return _parts_of(e.base)
    return [e] if e.free_symbols() else []


def _exponent(e: Expr, s: Sym) -> int:
    """``k`` for ``c s^k``."""
    if e == s:
        return 1
    if isinstance(e, Neg):
        return _exponent(e.arg, s)
    if isinstance(e, Mul):
        return sum(_exponent(f, s) for f in e.factors)
    if isinstance(e, Frac):
        return _exponent(e.num, s) - _exponent(e.den, s)
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        return int(k) * _exponent(e.base, s) if k is not None and k.denominator == 1 else 0
    return 0


_MESSAGES: Final = {
    "value-geometric": "function-geometric",
    "value-exponential": "function-exponential",
    "value-logarithm-minus": "function-logarithm-minus",
    "value-logarithm-plus": "function-logarithm-plus",
    "value-arctangent": "function-arctangent",
    "value-artanh": "function-artanh",
    "value-binomial": "function-binomial",
    "value-central-binomial": "function-central-binomial",
    "value-reciprocal-binomial": "function-reciprocal-binomial",
    "value-reciprocal-binomial-alternating": "function-reciprocal-binomial-alternating",
    "value-split": "function-split",
}
"""What a message about numbers says about functions."""


# -- the methods -----------------------------------------------------------------------------------
class _Functions(Solver):
    """The methods for numbers, and the derivatives of the geometric series."""

    def methods(self, op: BigOperator) -> tuple[Method, ...]:
        return tuple(
            _derivatives if m.__name__ == "_shift_and_subtract" else m
            for m in methods_for(op)
            if m.__name__ not in _NUMBERS_ONLY
        )

    def close(self, chain: Chain) -> None:
        """The value is brought to its final form once, at the end."""


_NUMBERS_ONLY: Final = ("_zero_powers", "_partial_sums", "_waves", "by_integral")


def _derivatives(_solver: Solver, op: BigOperator, _depth: int) -> Iterable[Chain]:
    """``\\sum n x^{n-1} = \\frac{1}{(1-x)^2}``, the derivative of the geometric
    series; ``n^2 = n(n-1) + n`` gives the second and the first derivative."""
    assert isinstance(op, Sum)
    n = op.var
    m = mixed(op.expr, n)
    lower = rational_value(op.lower)
    if m is None or lower is None or compared(size(m.q), 1) != -1:
        return
    p = read_polynomial(m.p, n)
    front = tidy_term(substitute(m.g, {n: Int(0)}))
    c: Expr = _ONE
    if p is None:
        c, p = _split_polynomial(m.p, n)
    if p is None or poly.degree(p) > MAX_ORDER:
        return
    front = tidy_term(mul(c, front))
    shift, parts = _best_shift(p, int(lower))
    start = int(lower) + shift
    q = m.q
    series: list[tuple[Expr, Expr]] = []
    values: list[Expr] = []
    shown: list[Expr] = []
    for j, d in reversed(parts):
        term = _falling(j, q, n)
        first = max(start, 0)
        missing = [k for k in range(j, first)] if first > j else []
        weight = tidy_term(mul(front, num(d), power(q, num(Fraction(j - shift)))))
        whole = Sum(term, n, num(Fraction(max(first, j))), INF)
        value: Expr = Frac(
            num(Fraction(factorial(j))), power(add(_ONE, neg(q)), num(Fraction(j + 1)))
        )
        for k in missing:
            value = add(value, neg(tidy_term(substitute(term, {n: num(Fraction(k))}))))
        series.append((weight, whole))
        values.append(value)
        shown.append(_formula(j))
    chain = Chain(op)
    written = with_factors([(w, s) for w, s in series], lambda e: e)
    params: dict[str, Param] = {"n": n}
    if shift or len(parts) > 1:
        pieces = [mul(*([num(d)] if d != 1 or not j else []), *_factors(j, n)) for j, d in parts]
        if shift:
            params["old"] = add(n, num(Fraction(shift)))
            params["start"] = num(Fraction(start))
        polynomial = known.polynomial(_shifted(p, -shift), n)
        params["identity"] = Eq(polynomial, add(*reversed(pieces)))
    name = "derivatives" if len(parts) > 1 else "derivative"
    chain.go(written, "sum.standard_form", f"function-{name}{'-moved' if shift else ''}", params)
    after = with_factors([(w, v) for (w, _), v in zip(series, values, strict=True)], lambda e: e)
    known_ones: dict[str, Param] = {"x": q, "formula": shown[0]}
    message = "function-derivative-known"
    if len(shown) > 1:
        known_ones["others"] = shown[1]
        message = "function-derivatives-known"
    chain.go(after, "sum.known_series", message, known_ones, cost=1.5)
    yield chain


def _split_polynomial(e: Expr, n: Sym) -> tuple[Expr, poly.Poly | None]:
    """``a n (n+1)`` as ``a`` and ``n^2 + n``."""
    factors = e.factors if isinstance(e, Mul) else (e,)
    fixed = [f for f in factors if f.free_of(n)]
    moving = [f for f in factors if not f.free_of(n)]
    return mul(*fixed) if fixed else _ONE, read_polynomial(mul(*moving), n) if moving else None


def _factors(j: int, n: Sym) -> list[Expr]:
    return [add(n, num(Fraction(-i))) if i else n for i in range(j)]


def _falling(j: int, q: Expr, n: Sym) -> Expr:
    """``n(n-1)\\dots(n-j+1)\\,q^{n-j}``."""
    exponent = add(n, num(Fraction(-j))) if j else n
    return mul(*_factors(j, n), Pow(q, exponent))


def _formula(j: int) -> Expr:
    """The ``j``-th derivative of the geometric series."""
    below = add(_ONE, neg(known.X))
    value = Frac(num(Fraction(factorial(j))), power(below, num(Fraction(j + 1))))
    return Eq(value, Sum(_falling(j, known.X, known.N), known.N, num(Fraction(j)), INF))


def _shifted(p: poly.Poly, s: int) -> poly.Poly:
    """``p(n + s)``."""
    out: poly.Poly = ()
    line = (Fraction(s), Fraction(1))
    for c in reversed(p):
        out = poly.add(poly.mul(out, line), (c,))
    return out


def _best_shift(p: poly.Poly, lower: int) -> tuple[int, list[tuple[int, Fraction]]]:
    """``s`` for which ``p(n - s)`` has the fewest terms in ``1, n, n(n-1),
    …``, and these: ``n + 1`` is one term for ``s = 1``."""
    best: tuple[int, list[tuple[int, Fraction]]] | None = None
    for s in (0, 1, -1, *range(2, MAX_ORDER + 1), -2, -3):
        if lower + s < 0:
            continue
        parts = _newton(_shifted(p, -s))
        if best is None or len(parts) < len(best[1]):
            best = s, parts
    assert best is not None
    return best


def _newton(p: poly.Poly) -> list[tuple[int, Fraction]]:
    """``(j, d_j)`` with ``p(n) = \\sum d_j n(n-1)\\dots(n-j+1)``."""
    values = [poly.value(p, Fraction(i)) for i in range(len(p))]
    out: list[tuple[int, Fraction]] = []
    for j in range(len(p)):
        if values[0]:
            out.append((j, values[0] / factorial(j)))
        values = [b - a for a, b in pairwise(values)]
    return out


# -- the final form -------------------------------------------------------------------------------
def _close(chain: Chain) -> None:
    """The function as a textbook writes it: over one denominator when it is
    rational, with factors that are positive near the middle of the interval
    (``1 - x``, not ``x - 1``)."""
    e = _minus_first(_worked_inside(chain.current))
    if not _is_simple(e):
        probe = Chain(e)
        finish(probe)
        forms = [_collected(e), probe.current, tidy(e), e]
        if _is_rational(e):
            forms = [closed_form(e), *([] if isinstance(e, Add) else [e])]
        done = [_flat(_worked_inside(_positive(v))) for v in forms if v is not None]
        best = min(done, key=_length)
        e = _flat(_positive(e)) if canonical_key(best) == canonical_key(e) else best
    chain.go(_turned_logarithm(e), "sum.collect", "sum-collect", level=Level.MINOR)


def _length(e: Expr) -> int:
    """The number of nodes, and more for a fraction inside a fraction."""
    inner = sum(isinstance(e, Frac) and _nested(e) for _, e in e.walk())
    return sum(1 for _ in e.walk()) + NESTED * inner


NESTED: Final = 10


def _nested(e: Frac) -> bool:
    if rational_value(e) is not None:
        return False
    return any(_has_fraction(c) for c in e.children())


def _has_fraction(e: Expr) -> bool:
    """``e`` is or has a fraction with a letter, not counting those inside a
    function."""
    if isinstance(e, Frac) and _free(e):
        return True
    return not isinstance(e, Apply) and any(_has_fraction(c) for c in e.children())


def _without_logarithm(e: Expr) -> Expr:
    """``e^{\\ln x}`` as ``x``, and ``e^{x \\ln a}`` as ``a^x``."""
    kids = e.children()
    new = tuple(_without_logarithm(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not (isinstance(out, Pow) and out.base == known.E):
        return out
    factors = out.exp.factors if isinstance(out.exp, Mul) else (out.exp,)
    logs = [f for f in factors if isinstance(f, Apply) and f.fn == "ln"]
    if len(logs) != 1:
        return out
    rest = [f for f in factors if f is not logs[0]]
    return Pow(logs[0].args[0], mul(*rest)) if rest else logs[0].args[0]


def _minus_first(e: Expr) -> Expr:
    """``-\\frac{1}{4}\\ln x`` for ``\\frac{1}{4}(-\\ln x)``."""
    if isinstance(e, Mul) and len(e.factors) == 2 and isinstance(e.factors[1], Neg):
        return neg(mul(e.factors[0], e.factors[1].arg))
    return e


def _is_simple(e: Expr) -> bool:
    """``\\frac{1}{2}\\ln\\frac{1+x}{1-x}``: a number times one function."""
    if isinstance(e, Neg):
        return _is_simple(e.arg)
    if isinstance(e, Mul):
        return len(e.factors) == 2 and _is_simple(e.factors[1]) and not _free(e.factors[0])
    return isinstance(e, Apply)


def _free(e: Expr) -> bool:
    return bool(e.free_symbols())


def _is_rational(e: Expr) -> bool:
    """Only sums, products, quotients and whole powers."""
    if isinstance(e, (Apply, Root)):
        return False
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        return k is not None and k.denominator == 1 and _is_rational(e.base)
    return all(_is_rational(c) for c in e.children())


def _collected(e: Expr) -> Expr | None:
    """``1 + \\frac{(1-x)\\ln(1-x)}{x}``: one term for each logarithm or
    exponential, with its factor worked out."""
    groups: dict[Expr, list[Expr]] = {}
    for t in read_sum(expand(e), COMBINED):
        other = tuple(f for f in t.factors if not _is_rational(write_sum([Term(_Q1, (f,))])))
        rest = tuple(f for f in t.factors if f not in other)
        key = write_sum([Term(_Q1, other)]) if other else _ONE
        groups.setdefault(key, []).append(write_sum([Term(t.coef, rest)]))
    if set(groups) == {_ONE} or len(groups) > MAX_GROUPS:
        return None
    terms: list[Expr] = []
    for key, factors in groups.items():
        c = _positive(closed_form(add(*factors)))
        minus, c = (True, c.arg) if isinstance(c, Neg) else (False, c)
        if key == _ONE:
            term = c
        elif isinstance(c, Frac):
            term = Frac(key if c.num == _ONE else mul(c.num, key), c.den)
        else:
            term = key if c == _ONE else mul(c, key)
        terms.append(neg(term) if minus else term)
    terms.sort(key=lambda t: any(isinstance(n, Apply) for _, n in t.walk()))
    return add(*positive_first(terms))


def _turned_logarithm(e: Expr) -> Expr:
    """``-\\ln\\frac{5-x}{3}`` as ``\\ln\\frac{3}{5-x}``."""
    inner = e.arg if isinstance(e, Neg) else None
    if isinstance(inner, Apply) and inner.fn == "ln" and isinstance(inner.args[0], Frac):
        u = inner.args[0]
        return Apply("ln", (u.num if u.den == _ONE else Frac(u.den, u.num),))
    return e


def _worked_inside(e: Expr) -> Expr:
    """``\\ln(1 - \\frac{x-2}{3})`` as ``\\ln\\frac{5-x}{3}``: the arguments and
    the exponents worked out."""
    kids = e.children()
    new = tuple(_worked_inside(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Apply) and len(out.args) == 1:
        inner = _positive(closed_form(out.args[0]))
        return Apply(out.fn, (min(inner, out.args[0], key=_length),))
    if isinstance(out, Root) and rational_value(out.index) == 2:
        return _root_worked(out, out.radicand, 1)
    k = rational_value(out.exp) if isinstance(out, Pow) else None
    if isinstance(out, Pow) and k is not None and k.denominator == 2:
        return _root_worked(out, out.base, k.numerator)
    if isinstance(out, Pow) and isinstance(out.base, Const):
        return Pow(out.base, min(tidy_term(out.exp), out.exp, key=_length))
    return out


def _root_worked(e: Expr, u: Expr, k: int) -> Expr:
    """``\\frac{1}{2}\\sqrt{5-x}`` for ``\\sqrt{1 - \\frac{x-1}{4}}``: the root
    ``u^{k/2}`` with the square numbers taken out."""
    inner = _positive(closed_form(u))
    if isinstance(inner, Neg):
        return e
    above, below = (inner.num, inner.den) if isinstance(inner, Frac) else (inner, _ONE)
    c = rational_value(below)
    side = None if c is None else surd(Root(num(c), Int(2)))
    root = None if side is None else rational_value(surd_expr(side))
    if root is None:
        above, root = inner, Fraction(1)
    out = power(above, num(Fraction(k, 2)))
    if root != 1:
        out = mul(num(root**-k), out) if k < 0 else Frac(out, num(root**k))
    return min(out, e, key=_length)


def _flat(e: Expr) -> Expr:
    """``\\frac{a}{2b}`` for ``\\frac{\\frac{a}{b}}{2}``, and numbers in one
    place."""
    kids = e.children()
    new = tuple(_flat(c) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if not isinstance(out, (Mul, Frac)):
        return out
    coef, above, below = _quotient(out)
    top = [*([num(Fraction(coef.numerator))] if coef.numerator != 1 or not above else []), *above]
    low = [*([num(Fraction(coef.denominator))] if coef.denominator != 1 else []), *below]
    flat = Frac(mul(*top), mul(*low)) if low else mul(*top)
    return min(out, flat, key=_length)


def _quotient(e: Expr) -> tuple[Fraction, list[Expr], list[Expr]]:
    """The number, the factors above and the factors below."""
    q = rational_value(e)
    if q is not None:
        return q, [], []
    if isinstance(e, Neg):
        c, above, below = _quotient(e.arg)
        return -c, above, below
    if isinstance(e, Mul):
        whole = [_quotient(f) for f in e.factors]
        c = Fraction(1)
        for part in whole:
            c *= part[0]
        return c, [f for p in whole for f in p[1]], [f for p in whole for f in p[2]]
    if isinstance(e, Frac):
        (c, a, b), (d, p, q_) = _quotient(e.num), _quotient(e.den)
        return (c / d, a + q_, b + p) if d else (Fraction(1), [e], [])
    return Fraction(1), [e], []


def _positive(e: Expr) -> Expr:
    """``-\\frac{x}{x-1}`` as ``\\frac{x}{1-x}``."""
    if isinstance(e, Add):
        return add(*positive_first([_positive(t) for t in e.terms]))
    turned, out = _turned(e)
    return neg(out) if turned else out


def _turned(e: Expr) -> tuple[bool, Expr]:
    """``e = \\pm f`` with factors ``f`` that are positive for the sample."""
    if isinstance(e, Neg):
        minus, out = _turned(e.arg)
        return not minus, out
    if isinstance(e, (Mul, Frac)):
        parts = [_turned(c) for c in e.children()]
        odd = sum(m for m, _ in parts) % 2 == 1
        return odd, e.rebuild(tuple(f for _, f in parts))
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1 and isinstance(e.base, Add):
            minus, base = _turned(e.base)
            return minus and k % 2 == 1, Pow(base, e.exp)
        return False, e
    if isinstance(e, Add):
        negative = [isinstance(t, Neg) or (rational_value(t) or 0) < 0 for t in e.terms]
        if all(negative) or (any(negative) and sign(e) == -1):  # x + 1 stays for x < -1
            return True, add(*positive_first([tidy_term(neg(t)) for t in e.terms]))
        return False, add(*positive_first(list(e.terms)))
    return False, e


def part_with_sign(goal: Sum, x: Sym) -> Expr | None:
    """``x - 1`` for ``\\frac{(x-1)^n}{(2n)!}``: the part of the base with
    ``x``, when its sign is the sign of the odd powers."""
    found = read_powers(goal.expr, goal.var)
    parts = [] if found is None else [p for p in _parts_of(found.base) if not p.free_of(x)]
    if found is None or len(parts) != 1:
        return None
    w = Sym("w_")
    odd = _exponent(substitute(found.base, {parts[0]: w}), w) % 2 == 1
    return parts[0] if odd else None


__all__ = ["part_with_sign", "solve_function"]
