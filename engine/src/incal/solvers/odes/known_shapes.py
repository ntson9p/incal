r"""Solutions of the form ``h(x)P(x)`` with a polynomial ``P`` for linear equations of order 2
with polynomials as factors (P5.13): ``\frac{x - 2}{x}`` and ``\frac{(x + 2)e^{-x}}{x}`` for
``x^2y'' + x^2y' - 2y = 0``, ``\sin x - x\cos x`` for ``xy'' - 2y' + xy = 0``.

Two things leave only a few candidates for ``h``:

* At a place where the factor of ``y''`` is 0, a solution is like ``(x - a)^\rho``, and
  ``\rho`` solves an equation of degree 2.
* For large ``x`` a solution is like ``e^{\int w\,dx}``. In ``p_2y'' + p_1y' + p_0y = 0`` the
  slope ``w`` is a polynomial, the front part of
  ``\frac{-p_1 \pm \sqrt{p_1^2 + 2(p_1'p_2 - p_1p_2') - 4p_0p_2}}{2p_2}``. When the root is
  not real, sines and cosines take the place of the exponential function.

For each candidate the numbers in ``P`` solve linear equations. The same is done in
``t = \sqrt{mx}`` and in ``t = \sqrt m\,x``, for a whole number ``m`` that makes the
square root a number."""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
from itertools import product as choices
from math import gcd
from typing import Final

from incal.algebra import poly
from incal.algebra.poly import Poly
from incal.algebra.values import times_sqrt
from incal.ir.build import num
from incal.ir.nodes import Apply, Expr, Int, Pow, Root, Sym
from incal.solvers.odes.common import ONE, E, minus, product, quotient, total
from incal.solvers.odes.waves import in_front
from incal.verify.intervals import UnsupportedError
from incal.verify.series_strands import rational_of

HIGHEST: Final = 12
"""The degree of the polynomials that are tried."""
MOST_PLACES: Final = 3
HALF: Final = Fraction(1, 2)
NO: Final[Poly] = ()
UNIT: Final[Poly] = (Fraction(1),)

type Pair = tuple[Poly, Poly]
"""A polynomial with complex numbers: its real part and the one with ``i``."""
type Coefficients = tuple[Poly, Poly, Poly]
"""``p_0, p_1, p_2``"""


@dataclass(frozen=True)
class Shapes:
    """Solutions, and the form in which each of them was found, ``\\frac{P(x)e^{-x}}{x}``."""

    solutions: tuple[Expr, ...]
    forms: tuple[Expr, ...]


def shapes(a: Sequence[Expr], x: Sym) -> Shapes | None:
    """Up to two independent solutions of ``a_2y'' + a_1y' + a_0y = 0``"""
    p = _polynomials(a, x)
    if p is None:
        return None
    best: Shapes | None = None
    for letter in _letters(p, x):
        found = _solutions(letter)
        if len(found.solutions) == 2:
            return found
        if found.solutions and best is None:
            best = found
    return best


def _polynomials(a: Sequence[Expr], x: Sym) -> Coefficients | None:
    try:
        parts = [rational_of(e, x) for e in a]
    except UnsupportedError:
        return None
    below = reduce(poly.mul, (r.below for r in parts))
    if poly.degree(below) > HIGHEST:
        return None
    tops = [poly.divide(poly.mul(r.top, below), r.below)[0] for r in parts]
    shared = reduce(poly.gcd, (t for t in tops if t))
    p0, p1, p2 = (poly.divide(t, shared)[0] for t in tops)
    return (p0, p1, p2) if p0 and len(p2) else None


# -- the letter in which the polynomials are written -----------------------------------------------
@dataclass(frozen=True)
class Letter:
    """``t = x``, ``t = \\sqrt{m}\\,x`` or ``t = \\sqrt{mx}``, and the equation in it"""

    x: Sym
    p: Coefficients
    m: int = 1
    root: bool = False

    @property
    def shown(self) -> Expr:
        """What the polynomials are said to be polynomials of"""
        return Root(self.x, Int(2)) if self.root else self.x

    def power(self, k: int) -> Expr:
        """``t^k``"""
        if not k:
            return ONE
        front = num(self.m ** (k // 2))
        if self.root:
            whole = product(front, _power(self.x, Fraction(k // 2)))
            under = self.x if self.m == 1 else product(num(self.m), self.x)
            return product(whole, Root(under, Int(2))) if k % 2 else whole
        root = Root(num(self.m), Int(2)) if k % 2 and self.m > 1 else ONE
        return product(front, root, _power(self.x, Fraction(k)))

    def written(self, c: Poly) -> Expr:
        """``x^2 - 4x + 6``"""
        terms = [_with_number(v, self.power(k)) for k, v in enumerate(c) if v]
        return total(*reversed(terms))


def _with_number(v: Fraction, e: Expr) -> Expr:
    size = num(abs(v)) if e == ONE else in_front(num(abs(v)), e)
    return minus(size) if v < 0 else size


def _power(x: Expr, r: Fraction) -> Expr:
    if r == 1:
        return x
    if r == HALF:
        return Root(x, Int(2))
    return Pow(x, num(r)) if r else ONE


def _letters(p: Coefficients, x: Sym) -> Iterator[Letter]:
    lead, d = _under_root(p)
    if d % 2 == 0 or d < 0:
        m = _without_squares(lead) if d >= 0 else 1
        if m == 1:
            yield Letter(x, p)
        elif (new := _scaled(p, m)) is not None:
            yield Letter(x, new, m)
        if d >= 0:
            return
    lead, d = _under_root(_in_root(p, 1))
    if d >= 0 and d % 2 == 0:
        m = _without_squares(lead)
        yield Letter(x, _in_root(p, m), m, root=True)


def _under_root(p: Coefficients) -> tuple[Fraction, int]:
    """The first factor and the degree of ``\\frac{p_1^2 + … - 4p_0p_2}{4p_2^2}``"""
    top = _discriminant(p)
    if not top:
        return Fraction(0), -2
    p2 = p[2]
    return top[-1] / (4 * p2[-1] ** 2), poly.degree(top) - 2 * poly.degree(p2)


def _discriminant(p: Coefficients) -> Poly:
    p0, p1, p2 = p
    rates = poly.sub(poly.mul(poly.derivative(p1), p2), poly.mul(p1, poly.derivative(p2)))
    whole = poly.add(poly.mul(p1, p1), poly.scale(rates, Fraction(2)))
    return poly.sub(whole, poly.scale(poly.mul(p0, p2), Fraction(4)))


def _without_squares(v: Fraction) -> int:
    """``m`` with ``\\sqrt{|v|} = c\\sqrt m``"""
    return times_sqrt(Fraction(1), abs(v).numerator * v.denominator, 1)[1]


def _scaled(p: Coefficients, m: int) -> Coefficients | None:
    """The equation in ``t = \\sqrt m\\,x``, when no root is left in it"""
    p0, p1, p2 = p
    sides = [{k % 2 for k, v in enumerate(c) if v} for c in (p2, p0, tuple([Fraction(0), *p1]))]
    kinds = set().union(*sides)
    if len(kinds) != 1:
        return None
    (odd,) = kinds
    new = [
        tuple(v * Fraction(m) ** ((i - k + odd) // 2) for k, v in enumerate(c))
        for i, c in enumerate(p)
    ]
    return new[0], new[1], new[2]


def _in_root(p: Coefficients, m: int) -> Coefficients:
    """The equation in ``t = \\sqrt{mx}``: ``4t^3`` times
    ``\\frac{m^2p_2}{4t^2}(y'' - \\frac{y'}{t}) + \\frac{mp_1}{2t}y' + p_0y``"""
    p0, p1, p2 = (_at_square(c, m) for c in p)
    t: Poly = (Fraction(0), Fraction(1))
    square = poly.scale(p2, Fraction(m * m))
    first = poly.sub(poly.scale(poly.mul(poly.power(t, 2), p1), Fraction(2 * m)), square)
    return poly.scale(poly.mul(poly.power(t, 3), p0), Fraction(4)), first, poly.mul(t, square)


def _at_square(c: Poly, m: int) -> Poly:
    """``c(\\frac{t^2}{m})``"""
    out = [Fraction(0)] * (2 * len(c))
    for k, v in enumerate(c):
        out[2 * k] = v / Fraction(m) ** k
    return poly.trim(out)


# -- the candidates --------------------------------------------------------------------------------
@dataclass(frozen=True)
class Place:
    """``f(t) = 0``, and what the powers of ``f`` can be"""

    f: Poly
    powers: tuple[Fraction, ...]


def _solutions(s: Letter) -> Shapes:
    places = _places(s)
    slopes = _slopes(s.p)
    found: list[Expr] = []
    forms: list[Expr] = []
    if places is None or slopes is None:
        return Shapes((), ())
    middle, side, real = slopes
    signs = (1, -1) if side and real else (1,)
    ways = [
        (sign, powers) for sign in signs for powers in choices(*(place.powers for place in places))
    ]
    for sign, powers in ways:
        front = [(place.f, r) for place, r in zip(places, powers, strict=True)]
        w = poly.add(middle, poly.scale(side, Fraction(sign))) if real else middle
        turn = NO if real else side
        for a, b in _tops(s.p, front, w, turn):
            for e, form in _written(s, front, w, turn, (a, b)):
                found.append(e)
                forms.append(form)
                if len(found) == 2:
                    return Shapes(tuple(found), tuple(forms))
    return Shapes(tuple(found), tuple(forms))


def _places(s: Letter) -> list[Place] | None:
    """Where the factor of ``y''`` is 0; ``None`` when a solution there is of another kind."""
    _, p1, p2 = s.p
    zeros = poly.rational_roots(p2)
    if zeros is None or len(zeros) > MOST_PLACES:
        return None
    out = []
    rest = p2
    for a in zeros:
        line: Poly = (-a, Fraction(1))
        while not poly.divide(rest, line)[1]:
            rest = poly.divide(rest, line)[0]
        if a and (s.root or s.m > 1):
            continue
        powers = _powers_at(s.p, line)
        if powers is None:
            return None
        out.append(Place(line, powers))
    rest = poly.squarefree(rest) if len(rest) > 1 else rest
    if len(rest) > 1 and not (s.root or s.m > 1):
        shared = _share(poly.divide(p1, rest)[1], poly.divide(poly.derivative(p2), rest)[1])
        if shared is not None and (r := 1 - shared) not in (0, 1):
            out.append(Place(rest, _least((Fraction(0), r))))
    return out


def _share(a: Poly, b: Poly) -> Fraction | None:
    """``c`` with ``a = cb``"""
    if not b:
        return None
    c = a[-1] / b[-1] if a else Fraction(0)
    return c if not poly.sub(a, poly.scale(b, c)) else None


def _powers_at(p: Coefficients, line: Poly) -> tuple[Fraction, ...] | None:
    """The powers ``\\rho`` with ``\\rho(\\rho - 1) + a\\rho + b = 0``"""
    p0, p1, p2 = p
    square = poly.mul(line, line)
    a, b = _limit(poly.mul(p1, line), p2, line), _limit(poly.mul(p0, square), p2, line)
    if a is None or b is None:
        return (Fraction(0),)  # a solution can still be a polynomial there
    roots = poly.rational_roots((b, a - 1, Fraction(1)))
    return _least(roots) if roots else None


def _limit(top: Poly, below: Poly, line: Poly) -> Fraction | None:
    """The value of ``\\frac{top}{below}`` where the line is 0"""
    at = -line[0]
    while not poly.value(below, at):
        below = poly.divide(below, line)[0]
        top, left = poly.divide(top, line)
        if left:
            return None
    return poly.value(top, at) / poly.value(below, at)


def _least(powers: Sequence[Fraction]) -> tuple[Fraction, ...]:
    """The least of the powers that differ by a whole number: the polynomial has the rest."""
    kinds: dict[Fraction, Fraction] = {}
    for r in sorted(powers):
        kinds.setdefault(r % 1, r)
    return tuple(Fraction(0) if r > 0 and r.denominator == 1 else r for r in kinds.values())


def _slopes(p: Coefficients) -> tuple[Poly, Poly, bool] | None:
    """``u``, ``v`` for the slopes ``u \\pm v`` of the exponent, or for ``u \\pm iv``"""
    _, p1, p2 = p
    middle = poly.scale(poly.divide(p1, p2)[0], -HALF)
    lead, d = _under_root(p)
    if d < 0:
        return middle, NO, True
    if d % 2:
        return None
    root = _front_of_root(_discriminant(p), p2, d // 2)
    return None if root is None else (middle, root, lead > 0)


def _front_of_root(top: Poly, below: Poly, d: int) -> Poly | None:
    """The polynomial in front of ``\\frac{\\sqrt{|top|}}{2\\,below}``, of degree ``d``"""
    size = abs(top[-1])
    first, left = times_sqrt(Fraction(1, size.denominator), size.numerator, size.denominator)
    if left != 1:
        return None
    n = d + 1
    a = [top[-1 - k] / top[-1] if k < len(top) else Fraction(0) for k in range(n)]
    r = [Fraction(1)]
    for k in range(1, n):  # r^2 = a
        r.append((a[k] - sum((r[i] * r[k - i] for i in range(1, k)), Fraction(0))) / 2)
    b = [below[-1 - k] if k < len(below) else Fraction(0) for k in range(n)]
    out: list[Fraction] = []
    for k in range(n):  # out * 2b = first * r
        rest = sum((out[i] * b[k - i] for i in range(k)), Fraction(0))
        out.append((first * r[k] / 2 - rest) / b[0])
    return poly.trim(tuple(reversed(out)))


# -- the polynomials -------------------------------------------------------------------------------
def _tops(
    p: Coefficients, front: Sequence[tuple[Poly, Fraction]], w: Poly, turn: Poly
) -> Iterator[Pair]:
    """``P`` for ``y = Ph`` with ``\\frac{h'}{h} = w + i\\,turn + \\sum\\frac{\\rho f'}{f}``"""
    q = _for_polynomial(p, front, w, turn)
    steps = [_falling(q, j) for j in range(HIGHEST + 1)]
    end = max(poly.degree(c) - i for i, pair in enumerate(q) for c in pair if c)
    known: list[int] = []
    for n in range(HIGHEST + 1):
        if any(len(c) > n + end for c in steps[n]):
            continue  # x^n leaves a power that nothing else has
        free = [j for j in range(n) if j not in known]
        found = _numbers(steps, free, n, real=not turn)
        if found is None:
            continue
        known.append(n)
        yield found
        if len(known) == 2 or turn:
            return


def _for_polynomial(
    p: Coefficients, front: Sequence[tuple[Poly, Fraction]], w: Poly, turn: Poly
) -> tuple[Pair, Pair, Pair]:
    """The factors of ``P, P', P''``"""
    p0, p1, p2 = p
    below = reduce(poly.mul, (f for f, r in front if r), UNIT)
    u = poly.mul(w, below)
    for f, r in front:
        if r:
            u = poly.add(u, poly.scale(_over(poly.mul(poly.derivative(f), below), f), r))
    v = poly.mul(turn, below)
    square = poly.mul(below, below)
    slope = poly.derivative(below)
    # h'/h = (u + iv)/below
    second: Pair = (
        poly.add(
            poly.sub(poly.mul(u, u), poly.mul(v, v)),
            poly.sub(poly.mul(poly.derivative(u), below), poly.mul(u, slope)),
        ),
        poly.add(
            poly.scale(poly.mul(u, v), Fraction(2)),
            poly.sub(poly.mul(poly.derivative(v), below), poly.mul(v, slope)),
        ),
    )
    first = poly.mul(p1, below)
    q0: Pair = (
        poly.add(poly.add(poly.mul(p2, second[0]), poly.mul(first, u)), poly.mul(p0, square)),
        poly.add(poly.mul(p2, second[1]), poly.mul(first, v)),
    )
    twice = poly.scale(poly.mul(p2, below), Fraction(2))
    q1: Pair = (poly.add(poly.mul(twice, u), poly.mul(p1, square)), poly.mul(twice, v))
    return q0, q1, (poly.mul(p2, square), NO)


def _over(a: Poly, b: Poly) -> Poly:
    return poly.divide(a, b)[0]


def _falling(q: tuple[Pair, Pair, Pair], j: int) -> Pair:
    """What the equation makes of ``x^j``"""
    out = []
    for part in range(2):
        whole = NO
        front = Fraction(1)
        for i, pair in enumerate(q):
            if front:
                moved = (Fraction(0),) * (j - i) + pair[part] if pair[part] else NO
                whole = poly.add(whole, poly.scale(moved, front))
            front *= j - i
        out.append(poly.trim(whole))
    return out[0], out[1]


def _numbers(steps: Sequence[Pair], free: Sequence[int], n: int, *, real: bool) -> Pair | None:
    """``P = x^n + \\sum c_jx^j`` for the powers that are free"""
    columns = [steps[j] for j in free]
    if not real:  # i times x^j
        columns += [(poly.scale(b, Fraction(-1)), a) for a, b in columns]
    columns.append(steps[n])
    long = max((len(c) for pair in columns for c in pair), default=0)
    rows = [
        [pair[part][k] if k < len(pair[part]) else Fraction(0) for pair in columns]
        for part in range(1 if real else 2)
        for k in range(long)
    ]
    found = nullvector(rows) if rows else [Fraction(0)] * (len(columns) - 1) + [Fraction(1)]
    if found is None:
        return None
    a, b = [Fraction(0)] * (n + 1), [Fraction(0)] * (n + 1)
    for i, j in enumerate(free):
        a[j] = found[i]
        if not real:
            b[j] = found[len(free) + i]
    a[n] = Fraction(1)
    return tuple(a), poly.trim(b)


def nullvector(rows: Sequence[Sequence[Fraction]]) -> list[Fraction] | None:
    """The numbers ``c`` with ``\\sum c_j r_j = 0`` for every row, the last of them 1."""
    left = [list(row) for row in rows]
    n = len(rows[0]) - 1
    for j in range(n):
        best = next((i for i in range(j, len(left)) if left[i][j]), None)
        if best is None:
            return None
        left[j], left[best] = left[best], left[j]
        left[j] = [v / left[j][j] for v in left[j]]
        for i, row in enumerate(left):
            if i != j and row[j]:
                left[i] = [v - row[j] * w for v, w in zip(row, left[j], strict=True)]
    if any(row[n] for row in left[n:]):
        return None
    return [*(-left[j][n] for j in range(n)), Fraction(1)]


# -- as expressions --------------------------------------------------------------------------------
def _written(
    s: Letter, front: Sequence[tuple[Poly, Fraction]], w: Poly, turn: Poly, top: Pair
) -> Iterator[tuple[Expr, Expr]]:
    """The solutions, and their form with a letter for the polynomial"""
    if turn:
        top, front = _without_shared(top, front)
    above, under = _around(s, front)
    if w:
        above.append(Pow(E, s.written(_integral(w))))
    if not turn:
        letter = Apply("P", (s.shown,))
        yield _joined(s.written(_whole(top)[0]), above, under), _joined(letter, above, under)
        return
    angle = s.written(_integral(turn))
    if angle == s.written(poly.scale(_integral(turn), Fraction(-1))):
        return
    a, b = _whole(top)
    flipped = poly.scale(b, Fraction(-1))
    cos, sin = (Apply(fn, (angle,)) for fn in ("cos", "sin"))
    letters = (Apply(name, (s.shown,)) for name in ("P", "Q"))
    form = total(*(in_front(p, wave) for p, wave in zip(letters, (cos, sin), strict=True)))
    for c, d in ((a, flipped), (b, a)):  # (a + bi)(\cos + i\sin)
        waves = [in_front(s.written(e), wave) for e, wave in ((c, cos), (d, sin)) if e]
        whole = [
            quotient(reduce(lambda e, f: in_front(f, e), reversed(above), top), product(*under))
            for top in (total(*waves), form)
        ]
        yield whole[0], whole[1]


def _without_shared(
    top: Pair, front: Sequence[tuple[Poly, Fraction]]
) -> tuple[Pair, Sequence[tuple[Poly, Fraction]]]:
    """The power of ``t`` that both polynomials have goes to the front."""
    a, b = top
    k = min(next(i for i, v in enumerate(c) if v) for c in (a, b) if c)
    if not k:
        return top, front
    line: Poly = (Fraction(0), Fraction(1))
    old = next((r for f, r in front if f == line), Fraction(0))
    return (a[k:], b[k:]), [(line, old + k), *((f, r) for f, r in front if f != line)]


def _whole(top: Pair) -> Pair:
    """The polynomials with whole numbers and without a common factor"""
    a, b = top
    every = [v for v in (*a, *b) if v]
    size = reduce(gcd, (v.numerator for v in every)), reduce(_lcm, (v.denominator for v in every))
    c = Fraction(size[1], size[0])
    return poly.scale(a, c), poly.scale(b, c)


def _lcm(a: int, b: int) -> int:
    return a * b // gcd(a, b)


def _integral(c: Poly) -> Poly:
    return poly.trim((Fraction(0), *(v / (k + 1) for k, v in enumerate(c))))


def _around(s: Letter, front: Sequence[tuple[Poly, Fraction]]) -> tuple[list[Expr], list[Expr]]:
    """The powers above and below the line"""
    above: list[Expr] = []
    below: list[Expr] = []
    for f, r in front:
        if not r:
            continue
        if f == (Fraction(0), Fraction(1)):
            e = _power(s.x, abs(r) / (2 if s.root else 1))
        else:
            e = _power(s.written(f), abs(r))
        (above if r > 0 else below).append(e)
    return above, below


def _joined(top: Expr, above: Sequence[Expr], below: Sequence[Expr]) -> Expr:
    out = reduce(in_front, above, top)
    return quotient(out, product(*below)) if below else out


__all__ = ["Shapes", "nullvector", "shapes"]
