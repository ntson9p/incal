r"""The characteristic equation of a linear equation, its roots, and the solutions that they
give (P5.11).

``y = e^{rx}`` in ``y'' - 3y' + 2y = 0`` leaves ``r^2 - 3r + 2 = 0``; ``y = |x|^r`` does the
same for a Cauchy-Euler equation. A root ``r`` that counts ``m`` times gives ``x^k e^{rx}``
for ``k < m``, a pair ``a \pm bi`` gives ``e^{ax}\cos bx`` and ``e^{ax}\sin bx``.

With letters the main case is solved, and its condition is said: in ``my'' + ky = 0`` the
letters are taken to be positive numbers, so ``\frac{k}{m} > 0``; for ``my'' + cy' + ky = 0``
the roots are real for ``c^2 - 4km > 0``."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm
from typing import Final

from incal.algebra import poly
from incal.algebra.terms import Term, expand, read_sum, write_sum
from incal.algebra.values import times_sqrt
from incal.core.steps import Step
from incal.ir.build import num, power
from incal.ir.nodes import (
    Add,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Gt,
    Int,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.solvers.equation.literal import square_base
from incal.solvers.equation.solver import solve_equation
from incal.solvers.odes.common import (
    ONE,
    ZERO,
    Question,
    factors_of,
    minus,
    neat,
    product,
    quotient,
    same,
    terms_of,
    total,
)
from incal.solvers.odes.letters import plain_condition
from incal.solvers.odes.waves import (
    Form,
    Line,
    Wave,
    World,
    in_front,
    is_negative,
    plus,
    same_number,
    times,
    worked,
)
from incal.solvers.recurrences.exact import Radical, constant_of, expression, factors
from incal.solvers.recurrences.exact import roots as exact_roots
from incal.verify.check import conditions_hold
from incal.verify.constants import UndecidedError, UnsupportedError
from incal.verify.evaluate import exact_value, mp_value
from incal.verify.odes import draws
from incal.verify.positive import sign_where

IMAGINARY: Final = Const(ConstKind.I)
LARGEST: Final = 4
"""The largest number, and the highest power of a letter, that is tried as a root."""
MANY: Final = 12
"""Values of the letters with which a condition of the question decides a sign."""


@dataclass(frozen=True)
class Zero:
    """A root ``a``, or the pair ``a \\pm bi`` with ``b > 0``."""

    a: Expr
    b: Expr
    times: int

    @property
    def is_real(self) -> bool:
        return self.b == ZERO

    def values(self) -> tuple[Expr, ...]:
        if self.is_real:
            return (self.a,)
        return _with_i(self.a, self.b), _with_i(self.a, minus(self.b))


@dataclass(frozen=True)
class Zeros:
    """The roots, what the letters need for them, and the steps to them."""

    items: tuple[Zero, ...]
    conditions: tuple[Expr, ...] = ()

    @property
    def count(self) -> int:
        return sum(z.times * (1 if z.is_real else 2) for z in self.items)

    def times_of(self, a: Expr, b: Expr) -> int:
        """How often a number is a root."""
        found = (z.times for z in self.items if same_number(z.a, a) and same_number(z.b, b))
        return next(found, 0)


def _with_i(a: Expr, b: Expr) -> Expr:
    """``1 + 2i``, ``\\frac{-1 + \\sqrt 3\\,i}{2}``"""
    sign, size = (-1, b.arg) if isinstance(b, Neg) else (1, b)
    front = a.arg if isinstance(a, Neg) else a
    if isinstance(size, Frac) and isinstance(front, Frac) and front.den == size.den:
        top = minus(front.num) if isinstance(a, Neg) else front.num
        i = in_front(size.num, IMAGINARY)
        return Frac(total(top, i if sign > 0 else minus(i)), size.den)
    i = in_front(size, IMAGINARY)
    return total(a, i if sign > 0 else minus(i))


# -- the roots -------------------------------------------------------------------------------------
def zeros_of(c: Sequence[Expr], q: Question) -> Zeros | None:
    """The roots of ``c_0 + c_1 r + …``; ``None`` when they have no form."""
    if any(free_letters(e) for e in c):
        return _with_letters(c, q)
    known = [constant_of(e, q.x) for e in c]
    exact = [k for k in known if k is not None]
    if len(exact) < len(known):
        return _by_formula(c, q) if len(c) <= 3 else None
    try:
        found = exact_roots(exact)
        return None if found is None else Zeros(tuple(_zero(r) for r in found))
    except (UndecidedError, UnsupportedError):
        return None


def _zero(r: Radical) -> Zero:
    b = ZERO if r.is_real else expression(r.value.im)
    return Zero(expression(r.value.re), b, r.times)


def _with_letters(c: Sequence[Expr], q: Question) -> Zeros | None:
    low = next(i for i, e in enumerate(c) if e != ZERO)
    rest = c[low:]
    found = _by_formula(rest, q) or _by_trial(rest, q)
    if found is None:
        return None
    if not low:
        return found
    apart = _not_zero(rest[0]) if len(rest) > 1 else ()
    zero = Zero(ZERO, ZERO, low)
    return Zeros((zero, *found.items), _with(found.conditions, apart, q))


def _with(where: tuple[Expr, ...], more: Iterable[Expr], q: Question) -> tuple[Expr, ...]:
    """The conditions with ``a \\ne 0`` where ``a > 0`` is not known."""
    known = (*q.ode.conditions, *where)
    new = (c for c in more if not isinstance(c, Ne) or not sign_where(_gap(c), known))
    return tuple(dict.fromkeys((*where, *new)))


def _gap(c: Ne) -> Expr:
    return c.lhs if c.rhs == ZERO else total(c.lhs, minus(c.rhs))


def _by_trial(c: Sequence[Expr], q: Question) -> Zeros | None:
    """The roots of ``(r + a)^3`` and ``(r - a)(r^2 + 1)``: numbers, letters and products of
    letters that divide the last coefficient are tried, and the polynomial is divided."""
    rest = list(c)
    times: dict[Expr, int] = {}
    for root in _tries(c):
        while len(rest) > 1:
            divided = _divided(rest, root)
            if divided is None:
                break
            rest = divided
            times[root] = times.get(root, 0) + 1
    if not times:
        return None
    left = _by_formula(rest, q) if any(free_letters(e) for e in rest) else zeros_of(rest, q)
    if left is None:
        return None
    more = [
        condition
        for i, one in enumerate(times)
        for two in (*[*times][i + 1 :], *(z.a for z in left.items if z.is_real))
        for condition in _not_zero(total(one, minus(two)))
    ]
    items = (*(Zero(r, ZERO, m) for r, m in times.items()), *left.items)
    return Zeros(items, _with(left.conditions, more, q))


def _tries(c: Sequence[Expr]) -> Iterator[Expr]:
    """What can be a root: ``\\pm 1, \\pm 2, …`` and ``\\pm a, \\pm ab, \\pm a^2, …``."""
    letters = sorted({s for e in c for s in free_letters(e)}, key=lambda s: s.name)
    terms = read_sum(expand(c[0]))
    found: dict[Expr, None] = dict.fromkeys(letters)
    if len(terms) == 1:
        powers: list[Expr] = [ONE]
        for base, exp in terms[0].factors:
            n = exp if isinstance(exp, Fraction) else Fraction(0)
            if n.denominator != 1 or not 0 < n <= LARGEST:
                return
            powers = [product(p, power(base, num(k))) for p in powers for k in range(int(n) + 1)]
        found |= dict.fromkeys(powers)
    numbers = [num(k) for k in range(1, LARGEST + 1)]
    found |= dict.fromkeys(numbers)
    found |= dict.fromkeys(product(k, s) for k in numbers[1:] for s in letters)
    for e in found:
        yield worked(e)
        yield worked(minus(e))


def _divided(c: Sequence[Expr], root: Expr) -> list[Expr] | None:
    """The polynomial divided by ``r - r_0``, when ``r_0`` is a root."""
    out: list[Expr] = []
    last: Expr = ZERO
    for e in reversed(c):
        last = worked(expand(total(e, product(last, root))))
        out.append(last)
    if last != ZERO and not same(last, ZERO):
        return None
    return out[-2::-1]


def _by_formula(c: Sequence[Expr], q: Question) -> Zeros | None:
    """Degree 2 at most, or ``r^4 + br^2 + c`` through ``t = r^2``, or ``r^n = c``."""
    if len(c) == 1:
        return Zeros(())
    if len(c) == 2:
        return Zeros((Zero(worked(minus(quotient(c[0], c[1]))), ZERO, 1),))
    if len(c) == 3:
        return _quadratic(c, q)
    if len(c) == 5 and c[1] == c[3] == ZERO:
        inner = _quadratic((c[0], c[2], c[4]), q)
        return None if inner is None else _square_roots(inner, q)
    return None


def _quadratic(c: Sequence[Expr], q: Question) -> Zeros:
    c0, b, a = c
    if b == ZERO:  # r^2 = -c/a
        square = Zeros((Zero(worked(minus(quotient(c0, a))), ZERO, 1),))
        return _square_roots(square, q) or Zeros(())
    d = worked(expand(total(product(b, b), minus(product(Int(4), a, c0)))))
    middle = worked(minus(quotient(b, product(Int(2), a))))
    if d == ZERO or same(d, ZERO):
        return Zeros((Zero(middle, ZERO, 2),))
    base = root_of_square(d)
    if base is not None:
        sign, where = 1, () if not free_letters(base) else _not_zero(base)
    else:
        sign, where = sign_of(d, q)
    base = base or (None if sign > 0 else root_of_square(worked(minus(d))))
    if sign < 0 and base is not None:
        where = _not_zero(base)
    root = base or square_root(d if sign > 0 else minus(d))
    if sign < 0:
        size = worked(quotient(root, product(Int(2), a)))
        size = worked(minus(size)) if is_negative(size) else size
        return Zeros((Zero(middle, size, 1),), where)
    below = worked(product(Int(2), a))
    ends = [worked(quotient(total(minus(b), s), below)) for s in (root, minus(root))]
    return Zeros(tuple(Zero(e, ZERO, 1) for e in ends), where)


def _not_zero(base: Expr) -> tuple[Expr, ...]:
    """``\\omega \\ne 0``, ``a \\ne b``"""
    out = []
    base = worked(base)
    for f in factors_of(base.arg if isinstance(base, Neg) else base):
        inner = f.base if isinstance(f, Pow) and rational_value(f.exp) is not None else f
        if free_letters(inner) and not isinstance(inner, Root):
            out.append(plain_condition(Ne(inner, ZERO)))
    return tuple(dict.fromkeys(out))


def _square_roots(inner: Zeros, q: Question) -> Zeros | None:
    """The solutions of ``r^2 = t``"""
    out: list[Zero] = []
    where = list(inner.conditions)
    for z in inner.items:
        if not z.is_real:
            return None
        if z.a == ZERO:
            out.append(Zero(ZERO, ZERO, 2 * z.times))
            continue
        base = root_of_square(z.a)
        sign, more = (1, _not_zero(base)) if base is not None else sign_of(z.a, q)
        if base is None and sign < 0:
            base = root_of_square(worked(minus(z.a)))
            more = _not_zero(base) if base is not None else more
        root = base or square_root(z.a if sign > 0 else minus(z.a))
        where += [c for c in more if not _is_said(c, where)]
        if sign > 0:
            out += [Zero(root, ZERO, z.times), Zero(worked(minus(root)), ZERO, z.times)]
        else:
            out.append(Zero(ZERO, root, z.times))
    return Zeros(tuple(out), tuple(dict.fromkeys(where)))


def _is_said(c: Expr, where: Iterable[Expr]) -> bool:
    """``\\sqrt k > 0`` next to ``k > 0``"""
    return isinstance(c, Gt) and isinstance(c.lhs, Root) and Gt(c.lhs.radicand, ZERO) in where


def root_of_square(e: Expr) -> Expr | None:
    """``\\omega`` for ``\\omega^2``, ``a - b`` for ``a^2 - 2ab + b^2``: a square root
    without a root in it, whatever the sign of the letters is."""
    q = rational_value(e)
    if q is not None and q > 0:
        found = neat(Root(e, Int(2)))
        return None if any(isinstance(n, Root) for _, n in found.walk()) else found
    if isinstance(e, Neg):
        return None
    if not isinstance(e, Add):
        return square_base(e) if free_letters(e) else None
    if len(e.terms) != 3:
        return None
    squares = [(t, b) for t in e.terms if (b := square_base(t)) is not None]
    for i, (_, one) in enumerate(squares):
        for _, two in squares[i + 1 :]:
            for base in (total(one, minus(two)), total(one, two)):
                if same(e, power(base, num(2))):
                    return base
    return None


def sign_of(e: Expr, q: Question) -> tuple[int, tuple[Expr, ...]]:
    """The sign of an expression in the main case, and the condition for it."""
    if not free_letters(e):
        v = mp_value(e, {})
        return (1 if v is None or v > 0 else -1), ()
    own = tuple(c for c in q.ode.conditions if free_letters(c) <= free_letters(e))
    proven = sign_where(e, q.ode.conditions)
    if proven:
        return proven, ()
    if own:
        signs = set()
        places = (p for p in draws(e, ZERO, 0, *own) if conditions_hold(own, p))
        for _, place in zip(range(MANY), places, strict=False):
            v = exact_value(e, place)
            signs.add(0 if v is None else 1 if v > 0 else -1)
        if len(signs) == 1 and signs != {0}:
            sign = signs.pop()
            return sign, (_positive(e if sign > 0 else worked(minus(e))),)
    negatives = [is_negative(t) for t in terms_of(e)]
    sign = -1 if all(negatives) else 1
    return sign, (_positive(e if sign > 0 else worked(minus(e))),)


def _positive(e: Expr) -> Expr:
    """``k > 0`` for ``4k > 0``"""
    number, rest = _without_number(e)
    return Gt(rest if number else e, ZERO)


def _without_number(e: Expr) -> tuple[Fraction, Expr]:
    """The number in all the terms, and ``e`` without it: ``4`` and ``\\omega^2 - \\gamma^2`` for
    ``-4(\\gamma^2 - \\omega^2)``, with a positive term in front."""
    terms = read_sum(e)
    if len(terms) == 1 and terms[0].coef < 0:
        terms = read_sum(expand(e))
    parts = [t.coef for t in terms if t.coef]
    if not parts:
        return Fraction(0), e
    number = Fraction(gcd(*(c.numerator for c in parts)), lcm(*(c.denominator for c in parts)))
    ordered = sorted(terms, key=lambda t: t.coef < 0) if terms[0].coef < 0 else terms
    return number, write_sum([Term(t.coef / number, t.factors) for t in ordered])


def square_root(e: Expr) -> Expr:
    """``2\\sqrt k`` for ``\\sqrt{4k}``, and ``2\\sqrt{\\omega^2 - \\gamma^2}``"""
    if not free_letters(e):
        return worked(Root(worked(e), Int(2)))
    number, rest = _without_number(e)
    if not number:
        return Root(e, Int(2))
    front, under = times_sqrt(Fraction(1), number.numerator, number.denominator)
    inside = rest if under == 1 else product(num(under), rest)
    return product(num(front), Root(inside, Int(2)))


# -- the equation ----------------------------------------------------------------------------------
def polynomial(c: Sequence[Expr], r: Sym) -> Expr:
    """``mr^2 + cr + k``"""
    terms = [
        in_front(e, _power(r, k)) if k else e for k, e in reversed(list(enumerate(c))) if e != ZERO
    ]
    return total(*terms)


def _power(r: Expr, k: int) -> Expr:
    return r if k == 1 else Pow(r, Int(k))


def said(zeros: Iterable[Zero], r: Sym) -> Expr:
    """``r = 1 \\text{ or } r = 2``"""
    found = tuple(Eq(r, v) for z in zeros for v in z.values())
    return found[0] if len(found) == 1 else Or(found)


def root_steps(
    q: Question, c: Sequence[Expr], equation: Eq, zeros: Zeros, r: Sym
) -> tuple[Zeros, Step]:
    """The step from the characteristic equation to its roots. The real ones come in the
    order in which the equation solver finds them."""
    children: tuple[Step, ...] = ()
    solved = solve_equation(equation, r, q.ctx)
    items = zeros.items
    if solved is not None and all(z.is_real for z in items):
        named = solved.result.items if isinstance(solved.result, Or) else (solved.result,)
        order = [z for n in named if isinstance(n, Eq) for z in items if same_number(z.a, n.rhs)]
        if len(order) == len(items) == len(set(order)):
            items = tuple(order)
        if said(items, r) == solved.result:
            children = solved.steps
    if not children and any(not z.is_real for z in items):
        children = tuple(_complex_steps(q, c, equation, items, r))
    ordered = Zeros(items, zeros.conditions)
    key, params = _roots_key(ordered)
    step = q.fact(
        "roots",
        equation,
        said(items, r),
        {"r": r, **params},
        children,
        key=key,
        conditions=zeros.conditions,
    )
    return ordered, step


def _roots_key(zeros: Zeros) -> tuple[str, dict[str, Expr | str | int]]:
    items = zeros.items
    several = [z for z in items if z.times > 1]
    params: dict[str, Expr | str | int] = {}
    if any(not z.is_real for z in items):
        if several:
            z = several[0]
            params = {"root": z.values()[0], "times": z.times}
            key = "roots-complex-repeated" if not z.is_real else "roots-complex-and-repeated"
            return key, params
        return ("roots-complex-pair" if len(items) == 1 else "roots-complex"), params
    if several:
        z = several[0]
        params = {"root": z.a, "times": z.times}
        if len(items) == 1:
            return ("roots-double" if z.times == 2 else "roots-one"), params
        return "roots-repeated", params
    return "roots", params


def _complex_steps(
    q: Question, c: Sequence[Expr], equation: Eq, items: Sequence[Zero], r: Sym
) -> Iterator[Step]:
    """The polynomial as a product, and the formula for the factors without real roots."""
    parts = _factors(c, items, r)
    if len(items) > 1 or items[0].times > 1:
        whole = Eq(product(*(p if m == 1 else Pow(p, Int(m)) for p, m, _ in parts)), ZERO)
        if c[-1] != ONE:
            whole = Eq(product(c[-1], whole.lhs), ZERO)
        if whole != equation:
            yield q.fact("char-factor", equation, whole, {"r": r})
    for p, _, z in parts:
        if z is None or z.is_real:
            continue
        own = Eq(p, ZERO) if len(items) > 1 or items[0].times > 1 else equation
        b, a = (ONE, *c)[-2:] if own == equation else (minus(times(num(2), z.a)), ONE)
        c0 = c[0] if own == equation else plus(times(z.a, z.a), times(z.b, z.b))
        b = c[1] if own == equation else b
        if b == ZERO:
            square = Eq(_power(r, 2), worked(minus(quotient(c0, a))))
            yield q.fact("char-square", own, square, {"r": r, "root": said((z,), r)})
        else:
            d = worked(total(product(b, b), minus(product(Int(4), a, c0))))
            params: dict[str, Expr | str | int] = {"r": r, "d": d, "a": a, "b": b, "c": c0}
            yield q.fact("char-formula", own, said((z,), r), params)


def _factors(
    c: Sequence[Expr], items: Sequence[Zero], r: Sym
) -> list[tuple[Expr, int, Zero | None]]:
    """The factors of the polynomial, one for each real root or pair: ``r^2 - 5`` for the
    roots ``\\pm\\sqrt 5``."""
    out: list[tuple[Expr, int, Zero | None]] = []
    known = [rational_value(e) for e in c]
    rational = [e for e in known if e is not None]
    left = list(items)
    if len(rational) == len(known):
        for p, m in factors(poly.monic(poly.trim(rational))):
            own = [z for z in left if z.times == m and _is_root(p, z)]
            if sum(1 if z.is_real else 2 for z in own) == poly.degree(p) and len(p) == 3:
                out.append((_written(p, r), m, own[0] if not own[0].is_real else None))
                left = [z for z in left if z not in own]
    for z in left:
        if z.is_real:
            out.append((total(r, worked(minus(z.a))), z.times, z))
        else:
            middle, last = times(num(-2), z.a), plus(times(z.a, z.a), times(z.b, z.b))
            out.append((polynomial((last, middle, ONE), r), z.times, z))
    return out


def _written(p: poly.Poly, r: Sym) -> Expr:
    return polynomial([num(v) for v in p], r)


def _is_root(p: poly.Poly, z: Zero) -> bool:
    values = [mp_value(e, {}) for e in (z.a, z.b)]
    a, b = (v for v in values if v is not None)
    root = complex(a, b)
    return abs(sum(complex(Fraction(v)) * root**k for k, v in enumerate(p))) < 1e-9


# -- the solutions ---------------------------------------------------------------------------------
def solutions_of(zeros: Zeros, constants: Sequence[Sym]) -> tuple[Wave, ...]:
    """The general solution as waves with the constants as unknown letters."""
    left = iter(constants)
    out = []
    for z in zeros.items:
        cos = _line_of(left, z.times)
        out.append(Wave(z.a, z.b, cos, () if z.is_real else _line_of(left, z.times)))
    return tuple(out)


def _line_of(constants: Iterator[Sym], count: int) -> Line:
    """``C_1 + C_2 x``"""
    found: list[Form] = [{next(constants): ONE} for _ in range(count)]
    return tuple(found)


def basis_of(zeros: Zeros, world: World) -> tuple[Expr, ...]:
    """The independent solutions one by one: ``e^x``, ``xe^x``."""
    out: list[Expr] = []
    for z in zeros.items:
        for kind in ("cos", "sin") if not z.is_real else ("cos",):
            for k in range(z.times):
                line = (*({} for _ in range(k)), {None: ONE})
                empty = ()
                pair = (line, empty) if kind == "cos" else (empty, line)
                out.append(world.written(Wave(z.a, z.b, *pair)))
    return tuple(out)


__all__ = [
    "Zero",
    "Zeros",
    "basis_of",
    "polynomial",
    "root_of_square",
    "root_steps",
    "said",
    "sign_of",
    "solutions_of",
    "zeros_of",
]
