r"""Generating functions of linear recurrences with constant coefficients (P5.7).

``a_{n+2} = 5a_{n+1} - 6a_n`` in the way of a textbook:

1. ``G(x) = \sum a_n x^n`` (``gen.define``);
2. the recurrence times ``x^{n+2}``, added up for all ``n`` (``gen.add``);
3. every sum written with ``G(x)``, the right side as a known series
   (``gen.with-g``);
4. solved for ``G(x)`` (``gen.collect``, ``gen.divide``);
5. partial fractions (``gen.fractions``), each of them a known series
   (``gen.expand``);
6. ``a_n`` is the number in front of ``x^n`` (``gen.read``).

Numbers are the exact ones of :mod:`incal.verify.constants`. First elements that
are not given, and other letters, stand next to them (:class:`Form`). When a
letter is in a coefficient, or the right side has another kind of series
(``-\ln(1-x)``), ``G(x)`` is found in the same way, and ``a_n`` from the
recurrence itself.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from fractions import Fraction
from math import comb, factorial, gcd, lcm
from typing import Final

from incal.algebra import poly
from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Step, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    REALS,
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
    Lt,
    Meta,
    Mul,
    Neg,
    Pow,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import CALL
from incal.ir.subst import substitute
from incal.solvers.recurrences.common import (
    Linear,
    Names,
    Solution,
    fact,
    flat,
    formula,
    listed,
    positive_first,
    problem_of,
    system,
    times,
    worked,
)
from incal.solvers.recurrences.exact import (
    Radical,
    constant_of,
    expression,
    factors,
    inverse_matrix,
    is_plain,
    roots,
    with_letters,
)
from incal.solvers.recurrences.linear import (
    UNKNOWNS,
    angle_times,
    collected,
    solved_for,
)
from incal.solvers.sums.forms import size as size_of_expression
from incal.verify.check import equivalent
from incal.verify.constants import ONE, ZERO, Num, UndecidedError, UnsupportedError, inverse, of
from incal.verify.exponential_polynomials import Complex, ExpPoly, Letters, read
from incal.verify.generating import last_index, radius_of
from incal.verify.recurrences import Initial, Recurrence, one_fraction

INF: Final = Const(ConstKind.INF)
MOST_UNKNOWNS: Final = 5
"""The system for more unknown numbers is not shown."""
_UNDECIDED: Final = (UndecidedError, UnsupportedError)

type Summed = Callable[[Sum, Sym], tuple[Expr, tuple[Step, ...], tuple[Expr, ...]] | None]
"""The sum of a power series as a function, with steps, and where it holds."""
type SolveRecurrence = Callable[[Recurrence, Names, Context], Solution | None]


@dataclass(frozen=True)
class Generated:
    """``G(x)`` and ``a_n`` with the steps to them."""

    call: Apply
    function: Expr
    formula: Expr | None
    steps: tuple[Step, ...]
    where: Expr | None = None
    """The numbers ``x`` near 0 for which the series is the function."""
    conditions: tuple[Expr, ...] = ()
    without: tuple[Expr, ...] = ()
    """``x \\neq 0``, when the function has no value there."""
    near: bool = False
    """There are such numbers, but the largest interval is not known."""


def new_call(names: Names) -> Apply:
    """``G(x)`` with letters that are not in use."""
    x = Sym(names.new("x z t u s"))
    return Apply(names.new("G A F H P"), (x,), Meta(hints=(CALL,)))


# -- numbers with letters --------------------------------------------------------------------------
@dataclass(frozen=True)
class Form:
    """``3a_0 - 2 + d``: numbers in front of products of letters."""

    parts: Mapping[Letters, Num] = field(default_factory=dict)

    def plus(self, other: Form, c: Num = ONE) -> Form:
        out = dict(self.parts)
        for k, v in other.parts.items():
            out[k] = out.get(k, ZERO) + v * c
        return Form({k: v for k, v in out.items() if not v.is_nothing})

    def scaled(self, c: Num) -> Form:
        return Form().plus(self, c)

    @property
    def is_nothing(self) -> bool:
        return not self.parts

    @property
    def number(self) -> Num | None:
        """Without letters."""
        if set(self.parts) <= {()}:
            return self.parts.get((), ZERO)
        return None

    @property
    def rational(self) -> Fraction | None:
        c = self.number
        return None if c is None else c.rational

    def terms(self) -> list[Expr]:
        """``-5a_0``, ``a_1``: the later elements first, a number last."""
        keys = sorted(self.parts, key=lambda k: [(s.name, q) for s, q in k], reverse=True)
        return [
            times(expression(self.parts[k]), _monomial(k)) if k else expression(self.parts[k])
            for k in keys
        ]

    def expression(self) -> Expr:
        return with_letters(self.parts)


def _monomial(k: Letters) -> Expr:
    return mul(*(s if q == 1 else Pow(s, num(q)) for s, q in k))


def form_of(e: Expr, n: Sym) -> Form:
    """A value without ``n``."""
    return Form(_real_parts(read(e, n), n, 0))


def _real_parts(p: ExpPoly, n: Sym, at: int) -> dict[Letters, Num]:
    """The value of ``p`` at ``n = at``."""
    out: dict[Letters, Num] = {}
    for (rho, letters), c in p.parts.items():
        known = dict(letters)
        k = known.pop(n, 0)
        v = c * rho.power(at) if at else c
        size = v.re.scaled(Fraction(at) ** k) if k else v.re
        rest = tuple((s, q) for s, q in letters if s != n)
        out[rest] = out.get(rest, ZERO) + size
    return {k: v for k, v in out.items() if not v.is_nothing}


# -- polynomials in x ------------------------------------------------------------------------------
type Row = list[Form]


def product_with(p: Sequence[Num], values: Sequence[Form], size: int) -> Row:
    """The first coefficients of the polynomial ``p`` times a series."""
    out: Row = []
    for i in range(size):
        total = Form()
        for j, c in enumerate(p[: i + 1]):
            total = total.plus(values[i - j], c)
        out.append(total)
    return trimmed(out)


def trimmed(p: Row) -> Row:
    out = list(p)
    while out and out[-1].is_nothing:
        out.pop()
    return out


def divided(p: Row, d: Sequence[Num]) -> Row | None:
    """``p`` over ``d``, whose first coefficient is 1; ``None`` when there is
    a remainder."""
    out: Row = []
    for i, c in enumerate(p):
        total = c
        for j in range(1, min(i, len(d) - 1) + 1):
            total = total.plus(out[i - j], -d[j])
        out.append(total)
    keep = len(p) - (len(d) - 1)
    if any(not c.is_nothing for c in out[max(keep, 0) :]):
        return None
    return trimmed(out[: max(keep, 0)])


def times_polynomials(ps: Iterable[Sequence[Num]]) -> list[Num]:
    out = [ONE]
    for p in ps:
        new = [ZERO] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                new[i + j] = new[i + j] + a * b
        out = new
    return out


def written(p: Row, x: Expr, more: int = 0) -> Expr:
    """``1 - 4x + (a_1 - 5a_0)x^2``, from the lowest power on, times
    ``x^{more}``."""
    out: list[Expr] = []
    for i, c in enumerate(p):
        if c.is_nothing:
            continue
        power = _power(x, i + more)
        terms = c.terms()
        if power == Int(1):
            out += terms
        elif c.number is not None:
            out.append(times(expression(c.number), power))
        elif len(terms) == 1:
            front = terms[0]
            minus = isinstance(front, Neg)
            whole = mul(front.arg if isinstance(front, Neg) else front, power)
            out.append(neg(whole) if minus else whole)
        else:
            out.append(mul(c.expression(), power))
    return positive_first(add(*out)) if out else Int(0)


def _power(x: Expr, k: int) -> Expr:
    return Int(1) if not k else x if k == 1 else Pow(x, Int(k))


def plain(p: Sequence[Num]) -> Row:
    return [Form({(): c}) if not c.is_nothing else Form() for c in p]


# -- the factors of the denominator ----------------------------------------------------------------
@dataclass(frozen=True)
class Factor:
    """``(1 - 5x + 6x^2)^{times}`` with the numbers ``\\rho`` for which it is a
    product of ``1 - \\rho x``."""

    p: tuple[Num, ...]
    times: int
    roots: tuple[Radical, ...] | None

    @property
    def degree(self) -> int:
        return (len(self.p) - 1) * self.times


def denominator_factors(c: Sequence[Num]) -> list[Factor]:
    """The factors of ``c_k + c_{k-1} x + … + c_0 x^k``, where ``c_k = 1`` and
    ``c_0 + c_1 r + …`` is the characteristic polynomial."""
    rational = [x.rational for x in c]
    if any(q is None for q in rational):
        found = roots(c)
        if found is not None and len(found) == 1 and found[0].times == 2 and found[0].is_real:
            root = Radical(found[0].value, 1)
            return [Factor((ONE, -root.value.re), 2, (root,))]
        return [Factor(tuple(reversed(c)), 1, None if found is None else tuple(found))]
    p = poly.monic(poly.trim([q for q in rational if q is not None]))
    out = []
    for f, count in factors(p):
        found = roots([of(q) for q in f])
        kept = None if found is None or any(r.times > 1 for r in found) else tuple(found)
        out.append(Factor(tuple(of(q) for q in reversed(f)), count, kept))
    return sorted(out, key=lambda f: (len(f.p), [float(v.value()) for v in reversed(f.p)]))


def factor_for(rho: Complex, count: int) -> Factor:
    """The denominator for ``n^{count-1} \\rho^n``."""
    root = Radical(rho, 1)
    if root.is_real:
        return Factor((ONE, -rho.re), count, (root,))
    size = rho.re * rho.re + rho.im * rho.im
    return Factor((ONE, rho.re.scaled(Fraction(-2)), size), count, (root,))


def together(found: Iterable[Factor]) -> list[Factor] | None:
    """Equal factors counted together; ``None`` when two different ones have a
    root in common."""
    out: list[Factor] = []
    for f in found:
        i = next((i for i, g in enumerate(out) if _same_polynomial(f.p, g.p)), None)
        if i is not None:
            out[i] = replace(out[i], times=out[i].times + f.times)
            continue
        if any(_common(f, g) for g in out):
            return None
        out.append(f)
    return out


def _same_polynomial(p: Sequence[Num], q: Sequence[Num]) -> bool:
    return len(p) == len(q) and all((a - b).is_nothing for a, b in zip(p, q, strict=True))


def _common(f: Factor, g: Factor) -> bool:
    return any(
        (a.value.re - b.value.re).is_nothing and (a.value.im - b.value.im).is_nothing
        for a in f.roots or ()
        for b in g.roots or ()
    )


# -- G(x) ------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class Quotient:
    """``x^s \\frac{N(x)}{\\prod f_i}``"""

    s: int
    top: Row
    below: tuple[Factor, ...]

    def reduced(self) -> Quotient:
        """Without common factors."""
        top, out = self.top, []
        for f in self.below:
            count = f.times
            while count and (q := divided(top, f.p)) is not None:
                top, count = q, count - 1
            if count:
                out.append(replace(f, times=count))
        return replace(self, top=top, below=tuple(out))

    @property
    def size(self) -> int:
        return sum(f.degree for f in self.below)

    def denominator(self, x: Expr) -> list[Expr]:
        return [
            _raised(linear_factor(-f.p[1], x) if len(f.p) == 2 else written(plain(f.p), x), f.times)
            for f in self.below
        ]

    def expression(self, x: Expr, whole: Expr | None = None) -> Expr:
        """The fraction, with ``whole`` for its denominator when it is
        given."""
        below = [whole] if whole is not None else self.denominator(x)
        sizes = [q for c in self.top for v in c.parts.values() for _, q in v.parts]
        q = Fraction(1)
        top = self.top
        if sizes:
            q = Fraction(gcd(*(c.numerator for c in sizes)), lcm(*(c.denominator for c in sizes)))
            top = [c.scaled(of(1 / q)) for c in self.top]
        single = sum(not c.is_nothing for c in top) == 1
        above = written(top, x, self.s) if single or not self.s else None
        if above is None:
            inner = written(top, x)
            front = [num(Fraction(q.numerator))] if q.numerator != 1 else []
            above = mul(*front, _power(x, self.s), inner)
        elif q.numerator != 1:
            above = (
                times(num(Fraction(q.numerator)), above) if single else mul(Int(q.numerator), above)
            )
        if q.denominator != 1:
            below = [Int(q.denominator), *below]
        if not below:
            return above
        minus = isinstance(above, Neg)
        out = Frac(above.arg if isinstance(above, Neg) else above, mul(*below))
        return neg(out) if minus else out


def _row_of(e: Expr, x: Sym) -> Row | None:
    """A polynomial in ``x`` with letters in its coefficients."""
    try:
        parts = read(e, Sym("n#")).parts
    except _UNDECIDED:
        return None
    out: dict[int, dict[Letters, Num]] = {}
    for (_, letters), c in parts.items():
        k = dict(letters).get(x, 0)
        rest = tuple((s, j) for s, j in letters if s != x)
        if k < 0 or not c.im.is_nothing:
            return None
        out.setdefault(k, {})[rest] = c.re
    return trimmed([Form(out.get(k, {})) for k in range(max(out, default=-1) + 1)])


def _raised(e: Expr, k: int) -> Expr:
    return e if k == 1 else Pow(e, Int(k))


# -- the pieces and their series -------------------------------------------------------------------
@dataclass(frozen=True)
class Piece:
    """``\\frac{1}{(1 - \\rho x)^j}``; for complex ``\\rho`` the real fractions with
    the coefficients ``\\operatorname{Re} \\rho^n`` and ``\\operatorname{Im} \\rho^n``."""

    root: Radical
    j: int = 1
    wave: str = ""

    def at(self, m: int) -> Num:
        """The coefficient of ``x^m``."""
        v = self.root.value.power(m)
        if self.wave:
            return v.re if self.wave == "cos" else v.im
        return v.re.scaled(Fraction(comb(m + self.j - 1, self.j - 1)))

    def fraction(self, x: Expr) -> Expr:
        v = self.root.value
        if not self.wave:
            return Frac(Int(1), _raised(linear_factor(v.re, x), self.j))
        top = (ONE, -v.re) if self.wave == "cos" else (v.im,)
        return Quotient(int(self.wave == "sin"), plain(top), (factor_for(v, 1),)).expression(x)

    def term(self, n: Expr) -> Expr:
        """The coefficient of ``x^n`` as a formula."""
        size = expression(self.root.size if self.wave else self.root.value.re)
        power = Int(1) if size == Int(1) else Pow(size, n)
        if self.wave:
            from incal.solvers.recurrences.exact import angle  # noqa: PLC0415

            return _times(power, Apply(self.wave, (angle_times(angle(self.root), n),)))
        if self.j == 1:
            return power
        front = [_plus(n, i) for i in range(1, self.j)]
        whole = mul(*front) if len(front) > 1 else front[0]
        if self.j > 2:
            whole = Frac(whole, Int(factorial(self.j - 1)))
        return _times(whole, power)


def _plus(n: Expr, i: int) -> Expr:
    """``n + i``, also for ``n - 1`` in the place of ``n``."""
    if isinstance(n, Sym):
        return shifted(n, i)
    return worked(add(n, Int(i)))


def _times(a: Expr, b: Expr) -> Expr:
    return b if a == Int(1) else a if b == Int(1) else mul(a, b)


def _falling(f: Factor) -> tuple[Radical, ...]:
    """The roots from the largest one on."""
    return tuple(reversed(f.roots or ()))


def linear_factor(rho: Num, x: Expr) -> Expr:
    """``1 - 3x``, ``1 - \\frac{1 + \\sqrt{5}}{2}x``"""
    if rho.rational is not None:
        return written(plain((ONE, -rho)), x)
    value = expression(rho)
    if isinstance(value, Neg):
        return add(Int(1), times(value.arg, x))
    return sub(Int(1), times(value, x))


def pieces_of(q: Quotient) -> list[Piece] | None:
    """The fractions that add up to the quotient."""
    out: list[Piece] = []
    for f in q.below:
        if f.roots is None:
            return None
        for r in _falling(f):
            if r.is_real:
                out += [Piece(r, j) for j in range(1, f.times + 1)]
            elif f.times == 1:
                out += [Piece(r, 1, "cos"), Piece(r, 1, "sin")]
            else:
                return None
    return out


# -- the method ------------------------------------------------------------------------------------
def solve_generating(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence,
    lin: Linear,
    names: Names,
    ctx: Context,
    summed: Summed,
    other: SolveRecurrence,
) -> Generated | None:
    """The generating function of a linear recurrence with constant
    coefficients, and the elements read off from it."""
    if any(not c.free_of(rec.n) for c in lin.coefficients.values()) or lin.order < 1:
        return None
    try:
        return _Method(rec, lin, names, ctx, summed, other).solve()
    except _UNDECIDED:
        return None


@dataclass
class _Method:
    rec: Recurrence
    lin: Linear
    names: Names
    ctx: Context
    summed: Summed
    other: SolveRecurrence
    steps: list[Step] = field(default_factory=list)
    conditions: tuple[Expr, ...] = ()
    without: list[Expr] = field(default_factory=list)

    def __post_init__(self) -> None:
        self.call = new_call(self.names)
        (x,) = self.call.args
        assert isinstance(x, Sym)
        self.x = x
        self.n = self.rec.n
        self.s = self.rec.start
        lin = self.lin
        front = lin.coefficients[lin.high]
        self.slopes = {
            j: worked(Frac(neg(c), front)) for j, c in lin.coefficients.items() if j != lin.high
        }
        """``q_j`` in ``a_{n+high} = \\sum_j q_j a_{n+j} + g(n)``."""
        self.right = worked(Frac(lin.right, front))
        self.first = self.s - lin.low
        """The first ``n`` of the recurrence."""

    # -- the first elements
    def firsts(self) -> dict[int, Expr] | None:
        """The first elements, given or as letters; ``None`` when others are
        given."""
        given = {i.place: i.value for i in self.rec.initial}
        places = range(self.s, self.s + self.lin.order)
        if not set(given) <= set(places):
            return None
        return {m: given.get(m, self.rec.element(self.lin.name, Int(m))) for m in places}

    def lost(self, j: int) -> list[tuple[int, Expr]]:
        """The elements of ``G(x)`` that ``\\sum a_{n+j} x^{n+j}`` does not
        have."""
        return [(m, self.known[m]) for m in range(self.s, self.first + j)]

    def solve(self) -> Generated | None:
        known = self.firsts()
        if known is None or self.s < 0:
            return None
        self.known = known
        x, n = self.x, self.n
        whole = Sum(mul(self.rec.element(self.lin.name, n), Pow(x, n)), n, Int(self.s), INF)
        defined = Eq(self.call, whole)
        params: dict[str, Expr | str | int] = {
            "call": self.call,
            "element": self.rec.element(self.lin.name, n),
            "power": Pow(x, n),
        }
        self.steps.append(fact("gen.define", "gen-define", problem_of(self.rec), defined, params))
        relation = self._relation()
        added = self._added(relation)
        put = self._with_g(added)
        if put is None:
            return None
        equation, right, holds = put
        return self._solved(equation, right, holds)

    def _relation(self) -> Eq:
        """``a_{n+2} = 5a_{n+1} - 6a_n + g(n)``"""
        lin, n = self.lin, self.n
        terms = [
            times(self.slopes[j], self.rec.element(lin.name, shifted(n, j)))
            for j in sorted(self.slopes, reverse=True)
        ]
        said = Eq(self.rec.element(lin.name, shifted(n, lin.high)), flat(*terms, self.right))
        (eq,) = self.rec.equations
        if eq != said:
            if _same_terms(eq, said):
                return eq
            self.steps.append(fact("rec.standard", "rec-solved", eq, said))
        return said

    def _sum(self, e: Expr) -> Sum:
        return Sum(e, self.n, Int(self.first), INF)

    def _added(self, relation: Eq) -> Eq:
        """The recurrence times ``x^{n+high}``, added up."""
        lin, n = self.lin, self.n
        power = Pow(self.x, shifted(n, lin.high))
        self.sums = {
            j: self._sum(mul(self.rec.element(lin.name, shifted(n, j)), power))
            for j in sorted(lin.coefficients, reverse=True)
        }
        terms = [times(self.slopes[j], self.sums[j]) for j in sorted(self.slopes, reverse=True)]
        self.right_sum = None if self.right == Int(0) else self._sum(with_power(self.right, power))
        if self.right_sum is not None:
            minus = isinstance(self.right_sum.expr, Neg)
            inner = self.right_sum.expr
            shown = replace(self.right_sum, expr=inner.arg) if isinstance(inner, Neg) else None
            terms.append(neg(shown) if minus and shown is not None else self.right_sum)
        after = Eq(self.sums[lin.high], add(*terms))
        params: dict[str, Expr | str | int] = {"power": power, "from": Int(self.first)}
        self.steps.append(fact("gen.add", "gen-add", relation, after, params))
        return after

    def _with_g(self, added: Eq) -> tuple[Eq, Expr, Expr | None] | None:
        """Every sum written with ``G(x)``."""
        lin, x = self.lin, self.x
        children: list[Step] = []
        values: dict[int, Expr] = {}
        for j, s in self.sums.items():
            gone = self.lost(j)
            lost = [times_power(v, _power(x, m)) for m, v in gone if v != Int(0)]
            inner = flat(self.call, *(neg(t) if not isinstance(t, Neg) else t.arg for t in lost))
            by = lin.high - j
            values[j] = _times(_power(x, by), inner)
            key = "gen-part-both" if gone and by else "gen-part-first" if gone else "gen-part-power"
            if not gone and not by:
                key = "gen-part-same"
            params: dict[str, Expr | str | int] = {
                "call": self.call,
                "power": _power(x, by),
                "gone": listed(
                    with_power(self.rec.element(lin.name, Int(m)), _power(x, m)) for m, _ in gone
                )
                if gone
                else Int(0),
            }
            children.append(fact("gen.part", key, s, values[j], params))
        right: Expr = Int(0)
        holds: Expr | None = None
        if self.right_sum is not None:
            found = self._right_side(self.right_sum)
            if found is None:
                return None
            right, step, holds = found
            children.append(step)
        terms = [times(self.slopes[j], values[j]) for j in sorted(self.slopes, reverse=True)]
        after = Eq(values[lin.high], flat(*terms, right) if right != Int(0) else add(*terms))
        self.steps.append(
            fact(
                "gen.with-g",
                "gen-with-g",
                added,
                after,
                {"call": self.call},
                children=tuple(children),
            )
        )
        return after, right, holds

    # -- the right side
    def _right_side(self, s: Sum) -> tuple[Expr, Step, Expr | None] | None:
        """``\\sum 4n x^{n+2} = \\frac{4x^3}{(1-x)^2}``"""
        self.quotients: list[Quotient] | None = None
        try:
            self.quotients = self._quotients(read(self.right, self.n))
        except _UNDECIDED:
            self.quotients = None
        if self.quotients is not None:
            value = flat(*(q.expression(self.x) for q in self.quotients))
            (first, *others) = self.quotients
            key = "gen-known-several" if others else _known_key(first)
            return value, fact("gen.known", key, s, value), None
        found = self.summed(s, self.x)
        if found is None:
            return None
        value, steps, (where, *self.without) = found
        return value, fact("gen.sum", "gen-sum", s, value, children=steps), where

    def _quotients(self, g: ExpPoly) -> list[Quotient]:
        """The sums for each ``\\rho`` in ``g(n)``."""
        out = []
        for rho, most, parts in groups_of(g, self.n):
            f = factor_for(rho, most + 1)
            values = [
                Form(_real_parts(ExpPoly(parts), self.n, self.first + m)) for m in range(f.degree)
            ]
            top = product_with(times_polynomials([f.p] * f.times), values, f.degree)
            low = next((i for i, c in enumerate(top) if not c.is_nothing), 0)
            q = Quotient(self.first + self.lin.high + low, top[low:], (f,))
            out.append(q.reduced())
        return out

    # -- solved for G(x)
    def _solved(self, equation: Eq, right: Expr, holds: Expr | None) -> Generated | None:
        lin, x = self.lin, self.x
        slopes = {j: constant_of(q, self.n) for j, q in self.slopes.items()}
        exact = self.right_sum is None or self.quotients is not None
        numbers = {j: q for j, q in slopes.items() if q is not None}
        d = [ONE, *[ZERO] * lin.order]
        front: Expr = Int(1)
        if len(numbers) == len(slopes):
            for j, q in numbers.items():
                d[lin.high - j] = d[lin.high - j] - q
            front = written(plain(d), x)
        else:
            exact = False
            front = flat(
                Int(1), *(neg(with_power(q, _power(x, lin.high - j))) for j, q in self._falling())
            )
        start = self._constants()
        rest = flat(start, right) if start != Int(0) else right
        if not exact:
            rest = min(rest, worked(rest), key=size_of_expression)
        left: Expr = mul(front, self.call)
        collected_ = Eq(left, rest)
        if collected_ != equation:
            self.steps.append(
                fact("gen.collect", "gen-collect", equation, collected_, {"call": self.call})
            )
        if not exact:
            return self._loosely(collected_, front, (rest, right), holds, numbers)
        quotients = self.quotients if self.right_sum is not None else []
        assert quotients is not None
        own = denominator_factors(self._characteristic(numbers))
        below = together([*own, *(f for q in quotients for f in q.below)])
        if below is None:
            return self._loosely(collected_, front, (rest, right), holds, numbers)
        size = sum(f.degree for f in below)
        values = self._values(numbers, size)
        whole = times_polynomials(f.p for f in below for _ in range(f.times))
        found = Quotient(self.s, product_with(whole, values, size), tuple(below)).reduced()
        same = not quotients and found.size == size
        value = self._back(found.expression(x, front if same else None)) if found.top else Int(0)
        after = Eq(self.call, value)
        if after != collected_:
            self.steps.append(
                fact("gen.divide", "gen-divide", collected_, after, {"divisor": front})
            )
        if not found.top:
            return self._result(value, Int(0), In(x, REALS))
        return self._read(found, value, values, interval(found, x))

    def _falling(self) -> list[tuple[int, Expr]]:
        return sorted(self.slopes.items(), reverse=True)

    def _characteristic(self, numbers: Mapping[int, Num]) -> list[Num]:
        """``c_0 + c_1 r + … + r^k``"""
        lin = self.lin
        return [*(-numbers.get(lin.low + i, ZERO) for i in range(lin.order)), ONE]

    def _constants(self) -> Expr:
        """What the first elements leave: ``a_0 + (a_1 - 5a_0)x``."""
        lin, x = self.lin, self.x
        rows: dict[int, list[Expr]] = {}
        for m, v in self.lost(lin.high):
            rows.setdefault(m, []).append(v)
        for j, q in self._falling():
            for m, v in self.lost(j):
                rows.setdefault(m + lin.high - j, []).append(neg(mul(q, v)))
        back = self._letters()
        try:
            forms = {
                m: form_of(substitute(add(*vs), back), self.n) for m, vs in sorted(rows.items())
            }
            most = max(forms, default=-1)
            found = written([forms.get(m, Form()) for m in range(most + 1)], x)
        except _UNDECIDED:
            found = flat(*(times_power(worked(add(*vs)), _power(x, m)) for m, vs in rows.items()))
        return self._back(found)

    def _letters(self) -> dict[Expr, Expr]:
        """Letters for the first elements that are not given."""
        name = self.lin.name
        return {v: Sym(f"{name}_{m}") for m, v in self.known.items() if isinstance(v, Apply)}

    def _back(self, e: Expr) -> Expr:
        return substitute(e, {v: k for k, v in self._letters().items()})

    def _values(self, numbers: Mapping[int, Num], size: int) -> list[Form]:
        """The first elements, one after the other."""
        lin, back = self.lin, self._letters()
        g = read(self.right, self.n)
        out: dict[int, Form] = {
            m: form_of(substitute(v, back), self.n) for m, v in self.known.items()
        }
        for m in range(self.s + lin.order, self.s + max(size, lin.order)):
            i = m - lin.high
            total = Form(_real_parts(g, self.n, i))
            for j, q in numbers.items():
                total = total.plus(out[i + j], q)
            out[m] = total
        return [out[self.s + i] for i in range(max(size, lin.order))]

    # -- the elements
    def _read(
        self, q: Quotient, value: Expr, values: list[Form], where: Expr | None
    ) -> Generated | None:
        every = coefficients_of(q, values)
        plain_ = every is not None and all(is_plain(v) for c, _ in every for v in c.parts.values())
        if every is None or not plain_:
            return self._from_recurrence(value, where)
        kept = _present(every)
        n, x = self.n, self.x
        before = Eq(self.call, value)
        fractions = [self._back(_front(c, p.fraction(x))) for c, p in kept]
        front = _power(x, self.s)
        apart = _times(front, positive_first(add(*fractions)))
        if len(kept) > 1 or apart != value:
            after = Eq(self.call, apart)
            children = self._parts(q, value, every)
            key = "gen-fractions" if len(every) > 1 else "gen-fraction-one"
            self.steps.append(fact("gen.fractions", key, before, after, children=children))
            before = after
        index = shifted(n, -self.s)
        raw = positive_first(
            flat(*(self._back(_front(c, p.term(index), below=False)) for c, p in kept))
        )
        series = Eq(self.call, Sum(with_power(raw, Pow(x, n)), n, Int(self.s), INF))
        table = [table_step(p, x, n) for p in dict.fromkeys(p for _, p in kept)]
        key = "gen-expand-shifted" if self.s else "gen-expand"
        params: dict[str, Expr | str | int] = {"front": front}
        self.steps.append(fact("gen.expand", key, before, series, params, children=tuple(table)))
        letters = self._letters()
        short = collected(substitute(raw, letters), n)
        final = raw if short is None else self._back(short)
        said = formula(self.rec, self.lin.name, final)
        self.steps.append(
            fact(
                "gen.read",
                "gen-read",
                series,
                said,
                {"element": said.lhs, "power": Pow(x, n)},
            )
        )
        return self._result(value, final, where)

    def _parts(self, q: Quotient, value: Expr, kept: list[tuple[Form, Piece]]) -> tuple[Step, ...]:
        """How the partial fractions are found."""
        x = self.x
        out: list[Step] = []
        inner = replace(q, s=0).expression(x)
        linear = [
            _raised(linear_factor(r.value.re, x), f.times)
            for f in q.below
            for r in _falling(f)
            if r.is_real
        ]
        if any(len(f.p) > 2 and f.roots and f.roots[0].is_real for f in q.below) or (
            isinstance(value, Frac) and _expanded(value, q, x)
        ):
            below = value.den if isinstance(value, Frac) else Int(1)
            others = [
                e
                for f, e in zip(q.below, q.denominator(x), strict=True)
                if f.roots and not f.roots[0].is_real
            ]
            product = mul(*linear, *others)
            if below != product:
                out.append(fact("gen.factor", "gen-factor", below, product, {"x": x}))
        letters = [Sym(self.names.new(UNKNOWNS)) for _ in kept]
        unknown = add(
            *(_front_letter(c, p.fraction(x)) for c, (_, p) in zip(letters, kept, strict=True))
        )
        if len(kept) < 2:
            return tuple(out)
        form = Eq(self._back(inner), unknown)
        repeated = any(p.j > 1 for _, p in kept)
        waves = any(p.wave for _, p in kept)
        key = "gen-form-wave" if waves else "gen-form-powers" if repeated else "gen-form"
        out.append(fact("gen.form", key, self._back(inner), unknown))
        rational = all(c.rational is not None for c, _ in kept) and all(
            p.root.is_rational for _, p in kept
        )
        found = [Eq(s, self._back(c.expression())) for s, (c, _) in zip(letters, kept, strict=True)]
        steps = (
            self._compared(q, kept, letters, form)
            if rational and len(kept) <= MOST_UNKNOWNS and len(kept) == q.size
            else None
        )
        if steps is None:
            key = "gen-values-compared" if waves or repeated else "gen-values"
            steps = [fact("gen.values", key, form, system(found))]
        return (*out, *steps)

    def _compared(
        self, q: Quotient, kept: list[tuple[Form, Piece]], letters: list[Sym], form: Eq
    ) -> list[Step] | None:
        """The fractions multiplied out, and the numbers in front of the powers
        of ``x`` compared."""
        x = self.x
        parts: list[Expr] = []
        lines: list[Form] = [Form() for _ in range(q.size)]
        for s, (_, p) in zip(letters, kept, strict=True):
            rest = [
                (f, f.times - (p.j if f.roots and f.roots[0] == p.root else 0)) for f in q.below
            ]
            left = [_raised(written(plain(f.p), x), k) for f, k in rest if k]
            parts.append(mul(s, *left) if left else s)
            numbers = times_polynomials(f.p for f, k in rest for _ in range(k))
            for i, c in enumerate(numbers):
                if not c.is_nothing:
                    lines[i] = lines[i].plus(Form({((s, 1),): c}))
        inner = written(q.top, x)
        cleared = Eq(inner, add(*parts))
        tops = [*q.top, *[Form()] * (q.size - len(q.top))]
        equations: list[Expr] = [
            Eq(_line(line, letters), c.expression()) for line, c in zip(lines, tops, strict=True)
        ]
        solved = solved_for(equations, letters, self.ctx)
        if solved is None:
            return None
        values, step = solved
        if any(
            rational_value(values[s]) != c.rational for s, (c, _) in zip(letters, kept, strict=True)
        ):
            return None
        out = [
            fact("gen.clear", "gen-clear", form, cleared),
            fact("gen.compare", "gen-compare", cleared, system(equations), {"x": x}),
        ]
        return [*out, *([step] if step is not None else [])]

    def _loosely(
        self,
        before: Eq,
        front: Expr,
        sides: tuple[Expr, Expr],
        holds: Expr | None,
        numbers: Mapping[int, Num],
    ) -> Generated | None:
        """``G(x)`` for a series that is not a quotient of polynomials, or with
        letters in the coefficients."""
        rest, right = sides
        value = self._with_letters(front, right)
        if value is None:
            top, below = one_fraction(Frac(rest, front))
            value = worked(Frac(top, below))
        after = Eq(self.call, value)
        if after != before:
            self.steps.append(fact("gen.divide", "gen-divide", before, after, {"divisor": front}))
        return self._from_recurrence(value, self._where(holds, numbers))

    def _with_letters(self, front: Expr, right: Expr) -> Expr | None:
        """``\\frac{c + (1 - c)x}{(1 - x)(1 - rx)}`` for ``a_{n+1} = ra_n + 1``."""
        quotients = self.quotients if self.right_sum is not None else []
        x = self.x
        if quotients is not None:
            sums = [(written(q.top, x, q.s), q.denominator(x)) for q in quotients]
        elif isinstance(right, Frac):
            den = right.den
            sums = [(right.num, list(den.factors) if isinstance(den, Mul) else [den])]
        else:
            return None
        below = [own for _, own in sums]
        terms = [mul(self._constants(), *(e for own in below for e in own))]
        for i, (top, _) in enumerate(sums):
            others = [e for j, own in enumerate(below) if j != i for e in own]
            terms.append(mul(top, *others))
        row = _row_of(substitute(add(*terms), self._letters()), x)
        if not row:
            return None
        above = self._back(written(row, x))
        whole = mul(*(e for own in below for e in own), front)
        return neg(Frac(above.arg, whole)) if isinstance(above, Neg) else Frac(above, whole)

    def _where(self, holds: Expr | None, numbers: Mapping[int, Num]) -> Expr | None:
        """The zeros of the denominator, and where the right side
        converges."""
        found = roots(self._characteristic(numbers)) if len(numbers) == len(self.slopes) else None
        r = ZERO if holds is None else radius_of(holds, self.x)
        if found is None or r is None:
            return None
        return _between([*(x.size for x in found), *([inverse(r)] if r != ZERO else [])], self.x)

    def _from_recurrence(self, value: Expr, where: Expr | None) -> Generated | None:
        """The elements from the recurrence itself."""
        name = self.lin.name
        back = self._letters()
        letters = [Initial(name, m, back[v]) for m, v in self.known.items() if v in back]
        given = tuple(sorted((*self.rec.initial, *letters), key=lambda i: i.place))
        found = self.other(replace(self.rec, initial=given), self.names, self.ctx)
        if found is None or found.constants:
            return self._result(value, None, where)
        self.conditions = found.conditions
        elements_ = self._back(found.formulas[name])
        said = formula(self.rec, name, elements_)
        self.steps.append(
            fact(
                "gen.elements",
                "gen-elements",
                problem_of(self.rec),
                said,
                {"call": self.call, "element": said.lhs},
                children=found.steps,
            )
        )
        return self._result(value, elements_, where)

    def _result(self, value: Expr, elements: Expr | None, where: Expr | None) -> Generated:
        near = where is None
        where = None if where == In(self.x, REALS) else where
        return Generated(
            self.call,
            value,
            elements,
            tuple(self.steps),
            where,
            self.conditions,
            tuple(self.without),
            near,
        )


def interval(q: Quotient, x: Sym) -> Expr | None:
    """``-\\frac{1}{3} < x < \\frac{1}{3}``"""
    sizes: list[Num] = []
    for f in q.below:
        if f.roots is None:
            return None
        sizes += [r.size for r in f.roots]
    return _between(sizes, x) if sizes else In(x, REALS)


def _size(c: Num) -> Num:
    return -c if c.sign() < 0 else c


def _between(sizes: Sequence[Num], x: Sym) -> Expr:
    """``-R < x < R`` for the smallest ``R = \\frac{1}{|\\rho|}``."""
    most = sizes[0]
    for c in sizes[1:]:
        most = c if (c - most).sign() > 0 else most
    end = inverse(most)
    low = expression(-end) if len(end.parts) > 1 else neg(expression(end))
    return And((Lt(low, x), Lt(x, expression(end))))


# -- the elements have a formula -------------------------------------------------------------------
def is_geometric(f: Expr, n: Sym) -> bool:
    """``2^n - 1``: a sum of powers without ``n`` in front."""
    try:
        return all(not dict(k).get(n, 0) for _, k in read(f, n).parts)
    except _UNDECIDED:
        return False


def by_binomial(call: Apply, f: Expr, n: Sym, start: int) -> Generated | None:
    """``\\sum \\binom{N}{n} r^n x^n = (1 + rx)^N`` for a whole number ``N``."""
    (x,) = call.args
    assert isinstance(x, Sym)
    factors_ = f.factors if isinstance(f, Mul) else (f,)
    rest = [e for e in factors_ if not (isinstance(e, Apply) and e.fn == "binomial")]
    if len(rest) != len(factors_) - 1 or start:
        return None
    found = next(e for e in factors_ if isinstance(e, Apply) and e.fn == "binomial")
    last: int | Expr | None = last_index(f, n)
    if last is None and isinstance(found.args[0], Sym) and found.args == (found.args[0], n):
        last = found.args[0]
    if last is None:
        return None
    try:
        parts = read(mul(*rest) if rest else Int(1), n).parts
    except _UNDECIDED:
        return None
    if len(parts) != 1:
        return None
    (((rho, letters), c),) = parts.items()
    if letters or not rho.im.is_nothing or not c.im.is_nothing:
        return None
    line = written(plain((ONE, rho.re)), x)
    value = _raised(line, last) if isinstance(last, int) else Pow(line, last)
    value = value if c.re.rational == 1 else times(expression(c.re), value)
    said = Eq(call, Sum(with_power(f, Pow(x, n)), n, Int(0), INF))
    size = Int(last) if isinstance(last, int) else last
    params: dict[str, Expr | str | int] = {"n": n, "last": size, "element": f}
    key = "gen-binomial" if isinstance(last, int) else "gen-binomial-letter"
    step = fact("gen.binomial", key, said, Eq(call, value), params)
    where = In(x, REALS) if isinstance(last, int) else _between([_size(rho.re)], x)
    return Generated(call, value, None, (step,), where)


def by_waves(call: Apply, f: Expr, n: Sym, start: int) -> Generated | None:
    """``\\sum \\sin(n\\theta) x^n = \\frac{x\\sin\\theta}{1 - 2x\\cos\\theta + x^2}``,
    also with a number and a power ``r^n`` in front."""
    (x,) = call.args
    assert isinstance(x, Sym)
    factors_ = f.factors if isinstance(f, Mul) else (f,)
    waves = [e for e in factors_ if isinstance(e, Apply) and e.fn in ("sin", "cos")]
    if len(waves) != 1 or start:
        return None
    (wave,) = waves
    turn = angle_of(wave.args[0], n)
    rest = [e for e in factors_ if e != wave]
    if turn is None:
        return None
    try:
        parts = read(mul(*rest) if len(rest) > 1 else rest[0] if rest else Int(1), n).parts
    except _UNDECIDED:
        return None
    if len(parts) != 1:
        return None
    (((rho, letters), c),) = parts.items()
    size, number = rho.re.rational, c.re.rational
    if letters or not rho.im.is_nothing or not c.im.is_nothing or not size or not number:
        return None
    cos, sin = Apply("cos", (turn,)), Apply("sin", (turn,))
    twice = times(times(num(2 * size), x), cos)
    square = times(num(size * size), Pow(x, Int(2)))
    under = add(Int(1), *((neg(twice),) if not isinstance(twice, Neg) else (twice.arg,)), square)
    line = times(times(num(size), x), sin if wave.fn == "sin" else cos)
    above = line if wave.fn == "sin" else sub(Int(1), line)
    if isinstance(line, Neg) and wave.fn == "cos":
        above = add(Int(1), line.arg)
    value: Expr = Frac(above.arg if isinstance(above, Neg) else above, under)
    if isinstance(above, Neg):
        value = neg(value)
    if number != 1:
        value = (
            _front(Form({(): c.re}), value)
            if isinstance(value, Frac)
            else times(num(number), value)
        )
    said = Eq(call, Sum(with_power(f, Pow(x, n)), n, Int(0), INF))
    step = fact("gen.known-series", "gen-known-angle", said, Eq(call, value), {"angle": turn})
    return Generated(call, value, None, (step,), _between([_size(rho.re)], x))


def angle_of(e: Expr, n: Sym) -> Expr | None:
    """``\\theta`` for ``n\\theta``."""
    if e.free_of(n):
        return None
    one = worked(substitute(e, {n: Int(1)}))
    nothing = rational_value(worked(substitute(e, {n: Int(0)})))
    if nothing != 0 or not one.free_symbols():
        return None
    return one if equivalent(e, mul(n, one)).status is VStatus.PASSED else None


def by_known_series(call: Apply, f: Expr, n: Sym, start: int) -> Generated | None:
    """``\\sum f(n) x^n`` for a sum of ``n^k \\rho^n``: written with the numbers
    in front of ``x^n`` in known series."""
    if f == Int(0):
        said = Eq(call, Sum(with_power(f, Pow(call.args[0], n)), n, Int(start), INF))
        step = fact("gen.known-series", "gen-all-zero", said, Eq(call, f))
        return Generated(call, f, None, (step,), In(call.args[0], REALS))
    try:
        parts = read(f, n)
        return _by_known_series(call, f, parts, n, start)
    except _UNDECIDED:
        return None


def _by_known_series(call: Apply, f: Expr, parts: ExpPoly, n: Sym, start: int) -> Generated | None:
    (x,) = call.args
    assert isinstance(x, Sym)
    below = tuple(factor_for(rho, most + 1) for rho, most, _ in groups_of(parts, n))
    size = sum(b.degree for b in below)
    values = [Form(_real_parts(parts, n, start + m)) for m in range(size)]
    whole = times_polynomials(b.p for b in below for _ in range(b.times))
    q = Quotient(start, product_with(whole, values, size), below).reduced()
    kept = _present(coefficients_of(q, values) or ())
    if not kept:
        return None
    front = _power(x, start)
    index = shifted(n, -start)
    said = Eq(call, Sum(with_power(f, Pow(x, n)), n, Int(start), INF))
    steps = []
    raw = _added([_front(c, p.term(index), below=False) for c, p in kept])
    before = said
    if raw != f:
        before = Eq(call, Sum(with_power(raw, Pow(x, n)), n, Int(start), INF))
        steps.append(fact("gen.apart", "gen-apart", said, before, {"f": f, "power": Pow(x, n)}))
    apart = Eq(call, _times(front, _added([_front(c, p.fraction(x)) for c, p in kept])))
    key = "gen-known-series-shifted" if start else "gen-known-series"
    table = tuple(table_step(p, x, n, back=True) for p in dict.fromkeys(p for _, p in kept))
    steps.append(fact("gen.known-series", key, before, apart, {"front": front}, children=table))
    value = q.expression(x)
    if apart.rhs != value:
        steps.append(fact("gen.together", "gen-together", apart, Eq(call, value)))
    return Generated(call, value, None, tuple(steps), interval(q, x))


def _added(terms: Sequence[Expr]) -> Expr:
    return positive_first(flat(*terms))


def table_step(p: Piece, x: Sym, n: Sym, *, back: bool = False) -> Step:
    """``\\frac{1}{1 - 2x} = \\sum 2^n x^n``"""
    one, other = p.fraction(x), Sum(with_power(p.term(n), Pow(x, n)), n, Int(0), INF)
    if back:
        one, other = other, one
    return fact("gen.table", _table_key(p), one, other)


def coefficients_of(q: Quotient, values: Sequence[Form]) -> list[tuple[Form, Piece]] | None:
    """The numbers in front of the pieces of ``q``, also 0, whose series
    begins with ``values``."""
    found = pieces_of(q)
    back = (
        None if not found else inverse_matrix([[p.at(m) for p in found] for m in range(len(found))])
    )
    if found is None or back is None:
        return None
    out = []
    for row, p in zip(back, found, strict=True):
        total = Form()
        for c, v in zip(row, values, strict=False):
            total = total.plus(v, c)
        out.append((total, p))
    return out


def _present(found: Iterable[tuple[Form, Piece]]) -> list[tuple[Form, Piece]]:
    return [(c, p) for c, p in found if not c.is_nothing]


def groups_of(
    g: ExpPoly, n: Sym
) -> list[tuple[Complex, int, dict[tuple[Complex, Letters], Complex]]]:
    """The parts of ``g(n)`` for each ``\\rho`` (a pair counts once), with the
    highest power of ``n``."""
    out: dict[Complex, dict[tuple[Complex, Letters], Complex]] = {}
    for (rho, letters), c in g.parts.items():
        up = rho if rho.im.sign() >= 0 else Complex(rho.re, -rho.im)
        own = next((r for r in out if _same(r, up)), up)
        out.setdefault(own, {})[rho, letters] = c
    return [
        (rho, max(dict(letters).get(n, 0) for _, letters in parts), parts)
        for rho, parts in out.items()
    ]


def _same(a: Complex, b: Complex) -> bool:
    return (a.re - b.re).is_nothing and (a.im - b.im).is_nothing


def _same_terms(a: Eq, b: Eq) -> bool:
    """``a_n = a_{n-1} + 1`` and ``a_n = 1 + a_{n-1}``."""

    def terms(e: Expr) -> set[Expr]:
        return set(e.terms) if isinstance(e, Add) else {e}

    return a.lhs == b.lhs and terms(a.rhs) == terms(b.rhs)


def with_power(c: Expr, power: Expr) -> Expr:
    """``c x^n``, with the sign in front."""
    if power == Int(1):
        return c
    if c == Int(1):
        return power
    if isinstance(c, Neg):
        return neg(with_power(c.arg, power))
    if isinstance(c, Mul):
        return mul(*c.factors, power)
    return mul(c, power)


def times_power(c: Expr, power: Expr) -> Expr:
    """``c x^m`` for a value ``c``."""
    return c if power == Int(1) else times(c, power)


def _front(c: Form, e: Expr, *, below: bool = True) -> Expr:
    """``c`` times a fraction, as one fraction, or times a formula."""
    q = c.rational
    value = c.expression()
    if e == Int(1):
        return value
    if below and isinstance(e, Frac):
        inner = value.arg if isinstance(value, Neg) else value
        top, under = (inner.num, inner.den) if isinstance(inner, Frac) else (inner, Int(1))
        whole = Frac(_joined(top, e.num), _joined(under, e.den))
        return neg(whole) if isinstance(value, Neg) else whole
    if q is not None:
        return times(value, e)
    return neg(mul(value.arg, e)) if isinstance(value, Neg) else mul(value, e)


def _joined(a: Expr, b: Expr) -> Expr:
    """``ab`` as one product."""
    if a == Int(1) or b == Int(1):
        return b if a == Int(1) else a
    return mul(*(f for e in (a, b) for f in (e.factors if isinstance(e, Mul) else (e,))))


def _front_letter(s: Sym, e: Expr) -> Expr:
    assert isinstance(e, Frac)
    return Frac(_joined(s, e.num), e.den)


def _line(form: Form, letters: Sequence[Sym]) -> Expr:
    """``-3A - 2B``"""
    terms = []
    for s in letters:
        c = form.parts.get(((s, 1),))
        if c is not None:
            terms.append(times(expression(c), s))
    return add(*terms) if terms else Int(0)


def _expanded(value: Frac, q: Quotient, x: Expr) -> bool:
    """The denominator is multiplied out."""
    return len(q.denominator(x)) > 1 and value.den == written(
        plain(times_polynomials(f.p for f in q.below for _ in range(f.times))), x
    )


def _known_key(q: Quotient) -> str:
    (f, *_) = q.below
    if len(f.p) > 2:
        return "gen-known-wave"
    return "gen-known" if f.times == 1 else "gen-known-power"


def _table_key(p: Piece) -> str:
    if p.wave:
        return "gen-table-wave"
    return "gen-table" if p.j == 1 else "gen-table-power"


__all__ = [
    "Generated",
    "Summed",
    "by_binomial",
    "by_known_series",
    "is_geometric",
    "new_call",
    "solve_generating",
    "with_power",
]
