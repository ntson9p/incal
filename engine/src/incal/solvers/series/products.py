r"""The value of an infinite product, with steps (P5.3).

In this order: a factor 0; powers of one number (``\prod 2^{1/2^n} =
2^{\sum 1/2^n}``); the limit of the partial products, when these have a
formula (a telescoping product); and rational factors whose zeros are
``-b`` and ``b`` up to whole numbers. Those lead to Euler's products

.. math:: \prod_{n=1}^{\infty} \left(1 - \frac{x^2}{n^2}\right) =
          \frac{\sin \pi x}{\pi x}, \qquad
          \prod_{n=0}^{\infty} \left(1 - \frac{x^2}{(2n+1)^2}\right) =
          \cos \frac{\pi x}{2}

and the same with ``+``, ``\sinh`` and ``\cosh``; what is left of the factor
telescopes. ``\prod \frac{4n^2}{4n^2-1} = \frac{\pi}{2}`` (Wallis) is
``\frac{1}{\sin(\pi/2) / (\pi/2)}``.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, field, replace
from fractions import Fraction
from typing import TYPE_CHECKING, Final

from incal.algebra import poly
from incal.algebra.closed_form import closed_form, read_form
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Msg, Param, Step, StepKind
from incal.ir.build import add, mul, neg, num
from incal.ir.nodes import (
    Claim,
    Domain,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Pow,
    Product,
    Root,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.integral.rational import factor
from incal.solvers.series.convergence import Integrate, solve_convergence, steps_to_limit
from incal.solvers.series.general import General, read_general, square_root
from incal.solvers.series.known import (
    MAX_FIRST,
    N,
    X,
    fn,
    polynomial,
    same_term,
    tidy_or_kept,
    turned_by_pi,
)
from incal.solvers.series.terms import INF, PI, factors_of, tidy_term
from incal.solvers.sums import solve_sums
from incal.solvers.sums.common import Chain, term_at
from incal.verify.constants import ONE, UndecidedError, UnsupportedError
from incal.verify.convergence import constant_value, sequence_limit
from incal.verify.series_values import vanishes, zero_product
from incal.verify.tendency import sign_at

if TYPE_CHECKING:
    from incal.solvers.series.values import Solver

_ONE: Final = Int(1)
_TWO: Final = Int(2)
_NOTHING_LEFT: Final = ((Fraction(1),), (Fraction(1),))
_HALF: Final = Fraction(1, 2)
MAX_ZERO: Final = 60


def zero_factor(_solver: Solver, op: Product, _depth: int) -> Iterable[Chain]:
    lower = rational_value(op.lower)
    if lower is None:
        return
    for i in range(MAX_ZERO):
        at = num(lower + i)
        if vanishes(term_at(op, at)):
            chain = Chain(op)
            params: dict[str, Param] = {"index": op.var, "value": at}
            chain.go(Int(0), "product.zero_factor", "value-product-zero", params)
            yield chain
            return


def exponents(_solver: Solver, op: Product, _depth: int) -> Iterable[Chain]:
    """``\\prod c^{f(n)} = c^{\\sum f(n)}``."""
    found = factors_of(_plain_roots(op.expr, op))
    if found is None or found[0] != 1 or len(found[1]) != 1:
        return
    base, exp = found[1][0]
    if not base.free_of(op.var) or exp.free_of(op.var):
        return
    chain = Chain(op)
    after = Pow(base, Sum(exp, op.var, op.lower, INF))
    chain.go(after, "product.exponents", "value-product-exponents", {"base": base})
    yield chain


def _plain_roots(e: Expr, op: Product) -> Expr:
    """``\\sqrt[n^2]{2}`` as ``2^{1/n^2}``."""
    kids = e.children()
    new = tuple(_plain_roots(c, op) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Root) and not out.index.free_of(op.var):
        return Pow(out.radicand, Frac(_ONE, out.index))
    return out


def partial_products(solver: Solver, op: Product, _depth: int) -> Iterable[Chain]:
    from incal.solvers.series.values import by_partial  # noqa: PLC0415 - cycle

    chain = by_partial(solver, op)
    if chain is not None:
        yield chain


# -- Euler's products ----------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class _Known:
    """``\\prod_{n=first}^{\\infty} term(n) = value``."""

    term: Callable[[Expr], Expr]
    first: int
    value: Expr
    params: dict[str, Param]
    message: str = "value-euler-product"


def _sine(s: Fraction) -> _Known:
    """``1 + \\frac{s}{n^2}``."""
    a = square_root(num(abs(s)))
    plus = s > 0

    def term(n: Expr, square: Expr | None = None) -> Expr:
        part = (
            tidy_term(Frac(num(abs(s)), Pow(n, _TWO)))
            if square is None
            else Frac(square, Pow(n, _TWO))
        )
        return add(_ONE, part if plus else neg(part))

    def value(at: Expr) -> Expr:
        angle = turned_by_pi(at)
        return Frac(fn("sinh" if plus else "sin", angle), angle)

    formula = Eq(Product(term(N, Pow(X, _TWO)), N, _ONE, INF), value(X))
    return _Known(term, 1, value(a), {"formula": formula, "x": a})


def _cosine(s: Fraction) -> _Known:
    """``1 + \\frac{s}{(2n+1)^2}``."""
    a = square_root(num(abs(s)))
    plus = s > 0

    def term(n: Expr, square: Expr | None = None) -> Expr:
        odd = Pow(add(mul(_TWO, n), _ONE), _TWO)
        part = tidy_term(Frac(num(abs(s)), odd)) if square is None else Frac(square, odd)
        return add(_ONE, part if plus else neg(part))

    def value(at: Expr) -> Expr:
        return fn("cosh" if plus else "cos", tidy_or_kept(Frac(turned_by_pi(at), _TWO)))

    formula = Eq(Product(term(N, Pow(X, _TWO)), N, Int(0), INF), value(X))
    return _Known(term, 0, value(a), {"formula": formula, "x": a})


def _fourth(s: Fraction) -> _Known:
    """``1 + \\frac{s}{n^4}`` for ``s > 0``."""
    a = square_root(square_root(num(s)))

    def term(n: Expr, top: Expr | None = None) -> Expr:
        above = num(s) if top is None else top
        return add(_ONE, tidy_or_kept(Frac(above, Pow(n, Int(4)))))

    def value(at: Expr) -> Expr:
        angle = tidy_or_kept(
            mul(Root(_TWO, _TWO), PI, at) if at != _ONE else mul(Root(_TWO, _TWO), PI)
        )
        below = mul(_TWO, Pow(PI, _TWO), Pow(at, _TWO)) if at != _ONE else mul(_TWO, Pow(PI, _TWO))
        return Frac(add(fn("cosh", angle), neg(fn("cos", angle))), below)

    formula = Eq(Product(term(N, Pow(X, Int(4))), N, _ONE, INF), value(X))
    return _Known(term, 1, value(a), {"formula": formula, "x": a}, "value-fourth-product")


@dataclass
class _Parts:
    """The factor as a product: Euler's factors with a shifted index, and a
    quotient ``top / below`` that telescopes."""

    euler: list[tuple[_Known, int, int]] = field(default_factory=list)
    """The known product, the shift of the index, and 1 or -1."""
    top: poly.Poly = (Fraction(1),)
    below: poly.Poly = (Fraction(1),)

    def times(self, line: poly.Poly, k: int) -> None:
        """Times ``line^k``."""
        if k > 0:
            self.top = poly.mul(self.top, poly.power(line, k))
        else:
            self.below = poly.mul(self.below, poly.power(line, -k))

    def reduced(self) -> tuple[poly.Poly, poly.Poly]:
        shared = poly.gcd(self.top, self.below)
        return poly.divide(self.top, shared)[0], poly.divide(self.below, shared)[0]


def euler_products(_solver: Solver, op: Product, _depth: int) -> Iterable[Chain]:
    whole = closed_form(op.expr) if read_form(op.expr) is not None else op.expr
    g = read_general(whole, op.var)
    lower = rational_value(op.lower)
    if g is None or lower is None or not g.is_rational or g.r != _ONE:
        return
    first = int(lower)
    parts = _parts(g)
    if parts is None or not parts.euler:
        return
    start = max(first, *(1 - shift for known, shift, _ in parts.euler if known.first == 1), first)
    if start - first > MAX_FIRST:
        return
    chain = Chain(op)
    if start > first:
        ahead = [term_at(op, num(Fraction(i))) for i in range(first, start)]
        whole = replace(op, lower=num(Fraction(start)))
        chain.go(mul(*ahead, whole), "product.first_factors", "value-first-factors", {"n": op.var})
        op = whole
    if len(parts.euler) == 1 and parts.reduced() == _NOTHING_LEFT and parts.euler[0][2] == 1:
        known, shift, _ = parts.euler[0]
        _through(chain, op, op, known, shift)
        yield chain
        return
    n = op.var
    shown: list[tuple[Product, int, _Known | None, int]] = []
    for known, shift, k in parts.euler:
        term = known.term(add(n, num(Fraction(shift))) if shift else n)
        shown.append((replace(op, expr=term), k, known, shift))
    top, below = parts.reduced()
    if (top, below) != _NOTHING_LEFT:
        rest = tidy_term(Frac(polynomial(top, n), polynomial(below, n)))
        shown.append((replace(op, expr=rest), 1, None, 0))
    pieces = [(p.expr, k) for p, k, _, _ in shown]
    identity = Eq(op.expr, _quotient(pieces))
    after = _quotient([(p, k) for p, k, _, _ in shown])
    path = next(p for p, e in chain.current.walk() if e == op)
    chain.go(
        chain.current.replace_at(path, after),
        "product.split",
        "value-product-split",
        {"identity": identity},
    )
    for p, _, made, shift in shown:
        if made is not None:
            _through(chain, op, p, made, shift)
    yield chain


def _quotient(pieces: list[tuple[Expr, int]]) -> Expr:
    above = [e for e, k in pieces if k == 1]
    under = [e for e, k in pieces if k == -1]
    top = (above[0] if len(above) == 1 else Mul(tuple(above))) if above else _ONE
    if not under:
        return top
    return Frac(top, under[0] if len(under) == 1 else Mul(tuple(under)))


def _parts(g: General) -> _Parts | None:
    """The factor in Euler's factors and a quotient of lines."""
    out = _Parts()
    c = rational_value(g.c)
    if c is None:
        return None
    if (whole := _whole_fourth(g, c)) is not None:
        return whole
    lines: list[tuple[Fraction, int]] = []
    squares: list[tuple[Fraction, Fraction, int]] = []
    for p, k in ((g.top, 1), *((q, -k) for q, k in g.below)):
        if poly.degree(p) < 1:
            c *= p[0] ** k
            continue
        found = factor(p)
        if found is None:
            return None
        c *= found[0] ** k
        for f in found[1]:
            q, m = f.p, f.multiplicity
            c *= q[-1] ** (m * k)
            if len(q) == 2:
                lines += [(q[0] / q[1], 1 if k > 0 else -1)] * (m * abs(k))
            else:
                h = q[1] / (2 * q[2])
                squares += [(h, q[0] / q[2] - h * h, 1 if k > 0 else -1)] * (m * abs(k))
    balance = sum(k for _, k in lines) + 2 * sum(k for *_, k in squares)
    if c != 1 or balance != 0:
        return None
    return out if _squares(out, squares) and _lines(out, lines, squares) else None


def _whole_fourth(g: General, c: Fraction) -> _Parts | None:
    """``\\frac{n^4 + s}{n^4}``, which has no real factors."""
    if len(g.top) != 5 or any(g.top[1:4]) or g.top[0] <= 0 or len(g.below) != 1:
        return None
    if g.below[0] != ((Fraction(0), Fraction(1)), 4) or c * g.top[4] != 1:
        return None
    s = g.top[0] / g.top[4]
    if factor(g.top) is not None and s == 4:
        return None  # n^4 + 4 has rational factors
    return _Parts([(_fourth(s), 0, 1)])


def _squares(out: _Parts, squares: list[tuple[Fraction, Fraction, int]]) -> bool:
    """``(n + h)^2 + s`` for a whole ``2h``."""
    left = list(squares)
    while left:
        h, s, k = left.pop(0)
        partner = next(
            (o for o in left if o[1] == s and o[2] == -k and (o[0] - h).denominator == 1), None
        )
        if partner is not None:  # \\frac{(n+1)^2 + 1}{n^2 + 1} telescopes
            left.remove(partner)
            for centre, way in ((h, k), (partner[0], partner[2])):
                out.times((centre * centre + s, 2 * centre, Fraction(1)), way)
            continue
        if (2 * h).denominator != 1:
            return False
        out.times((h, Fraction(1)), 2 * k)
        if h.denominator == 1:
            out.euler.append((_sine(s), int(h), k))
        else:
            out.euler.append((_cosine(4 * s), int(h - _HALF), k))
    return True


def _lines(
    out: _Parts, lines: list[tuple[Fraction, int]], squares: list[tuple[Fraction, Fraction, int]]
) -> bool:
    """``n + b``: whole ``b`` telescope; the others go in pairs whose ``b``
    add up to a whole number."""
    left = sorted(lines)
    halves = sum(k for b, k in left if b % 1 == _HALF)
    halves += 2 * sum(k for h, _, k in squares if h.denominator == 2)
    while left:
        b, k = left.pop(0)
        if b.denominator == 1:
            out.times((b, Fraction(1)), k)
            continue
        same = next((o for o in left if o[1] == -k and (o[0] - b).denominator == 1), None)
        if same is not None:
            left.remove(same)
            out.times((b, Fraction(1)), k)
            out.times((same[0], Fraction(1)), -k)
            continue
        other = next((o for o in left if o[1] == k and (o[0] + b).denominator == 1), None)
        if other is None:
            return False
        left.remove(other)
        c = other[0]
        odd = b % 1 != _HALF and halves * k < 0  # against (2n+1)^2
        if odd:
            halves += 2 * k
        if ((b + c) % 2 == 0) == odd or b == c:  # the centre has to be whole, or a half
            out.times((c, Fraction(1)), k)
            out.times((c - 1, Fraction(1)), -k)
            c -= 1
        h, s = (b + c) / 2, -(((b - c) / 2) ** 2)
        out.times((h, Fraction(1)), 2 * k)
        if h.denominator == 1:
            out.euler.append((_sine(s), int(h), k))
        else:
            out.euler.append((_cosine(4 * s), int(h - _HALF), k))
    return True


def _through(chain: Chain, op: Product, part: Product, known: _Known, shift: int) -> None:
    """The steps from ``part``, a known product with another first index, to
    its value."""
    n = op.var
    lower = rational_value(op.lower)
    assert lower is not None
    start = int(lower) + shift
    term = known.term(n)
    here = part
    if shift or not same_term(term, part.expr):
        moved = Product(term, n, num(Fraction(start)), INF)
        message, params = "value-standard-form", {}
        if shift:
            old = add(n, num(Fraction(shift)))
            message, params = (
                "value-shifted-form",
                {"index": n, "old": old, "start": num(Fraction(start))},
            )
        chain.go(substitute(chain.current, {here: moved}), "product.standard_form", message, params)
        here = moved
    if start != known.first:
        whole = Product(term, n, num(Fraction(known.first)), INF)
        between = range(known.first, start) if start > known.first else range(start, known.first)
        factors = [term_at(whole, num(Fraction(i))) for i in between]
        ahead = factors[0] if len(factors) == 1 else Mul(tuple(factors))
        after = Frac(whole, ahead) if start > known.first else mul(ahead, whole)
        message = "value-first-factors-less" if start > known.first else "value-first-factors"
        chain.go(
            substitute(chain.current, {here: after}),
            "product.first_factors",
            message,
            {"n": n, "first": num(Fraction(known.first))},
        )
        here = whole
    chain.go(
        substitute(chain.current, {here: known.value}),
        "product.known",
        known.message,
        known.params,
    )


# -- without a value ------------------------------------------------------------------------------
def tends_to_zero(solver: Solver, op: Product, _depth: int) -> Iterable[Chain]:
    """The factors tend to a number between -1 and 1, or the series of the
    logarithms diverges to ``-\\infty``."""
    if zero_product(op) is None:
        return
    chain = Chain(op)
    params: dict[str, Param]
    found = steps_to_limit(op.expr, op.var, solver.ctx, solver.integrate)
    if found is not None and _size_and_one(found[0]) == -1:
        params = {"factor": op.expr, "n": op.var, "L": found[0]}
        chain.go(Int(0), "product.tends_to_zero", "value-product-small-factors", params)
        chain.steps[-1] = replace(chain.steps[-1], children=tuple(found[1]))
        yield chain
        return
    series = log_series(op)
    d = solve_convergence(series, solver.ctx, solver.integrate)
    params = {"series": series}
    chain.go(Int(0), "product.tends_to_zero", "value-product-tends-to-zero", params)
    chain.steps[-1] = replace(chain.steps[-1], children=() if d is None else d.steps)
    yield chain


def _size_and_one(limit: Expr) -> int | None:
    """The sign of ``|L| - 1``."""
    try:
        value = constant_value(limit)
    except (UndecidedError, UnsupportedError):
        return None
    if value is None or value[0]:
        return None if value is None else 1
    size = value[1] if value[1].sign() >= 0 else -value[1]
    return (size - ONE).sign()


def log_series(op: Product) -> Sum:
    """``\\sum \\ln a_n``, from the first index on where the factors stay
    positive (judged by the first ones)."""
    lower = rational_value(op.lower)
    start = op.lower
    if lower is not None:
        signs = [sign_at(op.expr, op.var, int(lower) + i) for i in range(MAX_ZERO)]
        last = max((i for i, s in enumerate(signs) if s != 1), default=-1)
        if last < MAX_ZERO // 2:
            start = num(lower + last + 1)
    return Sum(fn("ln", op.expr), op.var, start, op.upper)


def solve_product(goal: Product, ctx: Context, integrate: Integrate) -> Derivation | None:
    """The steps to "converges" or "diverges" for an infinite product of
    numbers without a known value."""
    last = Sym("N" if goal.var.name != "N" else "M", Domain.INTEGER)
    finite = replace(goal, upper=last)
    from incal.solvers.series.values import without_conditions  # noqa: PLC0415 - cycle

    partial = solve_sums(finite, ctx)
    if partial is not None:
        value = far_value(partial.result, last)
        if value != "finite":
            step = _claim(
                goal,
                "conv.partial_products",
                f"conv-partial-products-{value}",
                "diverges",
                {"P_N": partial.result, "N": last},
                {"partial": Eq(finite, partial.result), "N": last},
            )
            children = without_conditions(partial).steps
            return Derivation(goal, step.after, (replace(step, children=children),), 1.0)
    found = steps_to_limit(goal.expr, goal.var, ctx, integrate)
    if found is not None and not _is_one(found[0]):
        shown: dict[str, Param] = {"factor": goal.expr, "n": goal.var, "L": found[0]}
        step = _claim(
            goal, "conv.factors", "conv-product-factors", "diverges", {"L": found[0]}, shown
        )
        return Derivation(goal, step.after, (replace(step, children=tuple(found[1])),), 1.0)
    series = log_series(goal)
    d = solve_convergence(series, ctx, integrate)
    if d is None or not isinstance(d.result, Claim):
        return None
    kind = "diverges" if d.result.kind == "diverges" else "converges"
    named: dict[str, Expr] = {"series": series}
    late = "" if series.lower == goal.lower else "-late"
    params: dict[str, Param] = {"series": series, "n": goal.var, "first": series.lower}
    step = _claim(goal, "conv.product", f"conv-product-{kind}{late}", kind, named, params)
    return Derivation(goal, step.after, (replace(step, children=d.steps),), 1.0 + d.cost)


def _is_one(limit: Expr) -> bool:
    return rational_value(limit) == 1 or (
        _size_and_one(limit) == 0 and sign_at(limit, Sym("n", Domain.INTEGER), 1) == 1
    )


def far_value(partial: Expr, last: Sym) -> str:
    """How ``partial`` ends for a large ``last``: "finite", "infinite" or
    "none"."""
    try:
        value = sequence_limit(partial, last)
    except (UndecidedError, UnsupportedError):
        return "finite"
    if value is None:
        return "none"
    return "infinite" if value[0] else "finite"


def _claim(  # noqa: PLR0917 - the parts of a step
    goal: Product,
    rule_id: str,
    message: str,
    kind: str,
    named: dict[str, Expr],
    params: dict[str, Param],
) -> Step:
    return Step(
        rule_id=rule_id,
        kind=StepKind.REWRITE,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title", params),
        explanation=Msg.of(message, params),
        before=goal,
        after=Claim(kind, ()),
        focus_before=((),),
        focus_after=((),),
        bindings=tuple(named.items()),
        cost=1.0,
    )


METHODS: Final = (zero_factor, exponents, partial_products, euler_products, tends_to_zero)


__all__ = ["METHODS", "solve_product"]
