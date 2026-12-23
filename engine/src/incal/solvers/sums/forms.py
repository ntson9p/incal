r"""The final form of a value with powers: ``\\frac{x(1 - (n+1)x^n +
nx^{n+1})}{(1-x)^2}`` over one denominator, and ``2^{1001} - 2`` for a
number with very many digits."""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra.closed_form import letters_of, read_form, write_form
from incal.algebra.simplify import tidy
from incal.algebra.terms import Options, Term, normalize, read_sum, write_sum
from incal.ir.build import add, mul, num
from incal.ir.nodes import Add, Const, ConstKind, Domain, Expr, Frac, Int, Mul, Neg, Pow, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute

COMBINED: Final = Options(expand=True, combine=True)


def combined(e: Expr) -> Expr:
    """``e`` with its products multiplied out and like terms combined:
    ``n + 1 - 1`` is ``n``."""
    return normalize(e, COMBINED)


def whole_number(e: Expr) -> int | None:
    """``e`` as a whole number."""
    v = rational_value(e)
    return int(v) if v is not None and v.denominator == 1 else None


def size(e: Expr) -> int:
    """The number of nodes of ``e``."""
    return sum(1 for _ in e.walk())


LONG: Final = 40
"""A number with more digits keeps its powers: ``2^{1001} - 2``."""


NEAR: Final = 3
"""The exponents ``1000`` and ``1001`` are ``N`` and ``N + 1``."""


def _general(e: Expr, shortest: int) -> tuple[Expr, Sym, int] | None:
    """``e`` with a letter ``N`` for its highest exponent (without its
    sign), when that is more than ``shortest``, and the exponent."""
    exponents = [
        abs(m) for _, n in e.walk() if isinstance(n, Pow) and (m := whole_number(n.exp)) is not None
    ]
    if not exponents or (top := max(exponents)) <= shortest:
        return None
    letter = Sym("N", Domain.INTEGER)

    def general(e: Expr) -> Expr:
        m = whole_number(e.exp) if isinstance(e, Pow) else None
        if isinstance(e, Pow) and m is not None and abs(abs(m) - top) <= NEAR:
            exponent = add(letter, num(abs(m) - top))
            return Pow(general(e.base), exponent if m > 0 else Neg(exponent))
        kids = e.children()
        new = tuple(general(c) for c in kids)
        return e if new == kids else e.rebuild(new)

    return general(e), letter, top


def _special(e: Expr, letter: Sym, top: int) -> Expr:
    """``e`` with the exponent ``top`` in place of ``N``."""
    if isinstance(e, Pow) and not e.exp.free_of(letter):
        m = whole_number(combined(substitute(e.exp, {letter: Int(top)})))
        base = rational_value(e.base)
        if m is None:
            return e
        if base is None or base >= 0:
            return Pow(e.base, num(m))
        power = Pow(num(-base), num(m))
        return Neg(power) if m % 2 else power
    kids = e.children()
    new = tuple(_special(c, letter, top) for c in kids)
    if isinstance(e, Neg) and isinstance(new[0], Neg):
        return new[0].arg
    return e if new == kids else e.rebuild(new)


def with_powers(e: Expr) -> Expr | None:
    """``2(2^{1000} - 1)`` as ``2^{1001} - 2``: the exponents as ``N + d``
    for a letter ``N``, simplified, then with the number put back."""
    found = _general(e, LONG)
    if found is None:
        return None
    general, letter, top = found
    f = read_form(general, (*letters_of(e), letter))
    if f is None:
        return None
    out = _special(write_form(f), letter, top)
    return out if out.free_of(letter) else None


def is_long(e: Expr) -> bool:
    """A number with more than :data:`LONG` digits is in ``e``."""
    return any(isinstance(n, Int) and abs(n.value) >= 10**LONG for _, n in e.walk())


MAX_DIGITS: Final = 100
"""The longest number that the parser reads."""


def is_readable(e: Expr) -> bool:
    return all(abs(n.value) < 10**MAX_DIGITS for _, n in e.walk() if isinstance(n, Int))


def gentle(e: Expr) -> Expr:
    """``e`` tidied, except where that works out a large power: ``200 \\cdot
    2^{201}`` stays, and ``3^{2^{11}}`` is ``3^{2048}``."""
    out = tidy(e)
    if not is_long(out):
        return out
    kids = e.children()
    new = tuple(gentle(c) for c in kids)
    return e if new == kids else e.rebuild(new)


def tidied(e: Expr) -> Expr:
    """``e`` tidied, with very long numbers left as they are."""
    out = tidy(e)
    return unworked(e) if is_long(out) else out


def unworked(e: Expr) -> Expr:
    """One fraction for each term of ``e``, with the numbers that would get
    very long left as they are: ``\\frac{\\frac{304!}{4!}}{n!}`` is
    ``\\frac{304!}{24 n!}``."""
    if isinstance(e, Add):
        return add(*(unworked(t) for t in e.terms))
    above: list[Expr] = []
    below: list[Expr] = []
    coef = _split_up(e, above, below, 1)
    if max(abs(coef.numerator), coef.denominator) >= 10**LONG:
        return e
    top = [num(Fraction(abs(coef.numerator)))] if abs(coef.numerator) != 1 else []
    low = [num(Fraction(coef.denominator))] if coef.denominator != 1 else []
    out = mul(*top, *above) if top or above else Int(1)
    if low or below:
        out = Frac(out, mul(*low, *below))
    return Neg(out) if coef < 0 else out


def _split_up(e: Expr, above: list[Expr], below: list[Expr], power: int) -> Fraction:
    """The factors of ``e^{power}`` (1 or -1) sorted into the two lists, and
    the product of its short numbers."""
    if isinstance(e, Mul):
        out = Fraction(1)
        for f in e.factors:
            out *= _split_up(f, above, below, power)
        return out
    if isinstance(e, Frac):
        return _split_up(e.num, above, below, power) * _split_up(e.den, above, below, -power)
    if isinstance(e, Neg):
        return -_split_up(e.arg, above, below, power)
    if isinstance(e, Pow) and isinstance(e.base, (Mul, Frac)):
        n = whole_number(e.exp)
        if n is not None and 0 < n < LONG:
            inner: tuple[list[Expr], list[Expr]] = ([], [])
            c = _split_up(e.base, *inner, power)
            for mine, theirs in zip(inner, (above, below), strict=True):
                theirs += [Pow(b, e.exp) for b in mine]
            return c**n
    short = gentle(e)
    v = None if is_long(short) else rational_value(short)
    if v and max(abs(v.numerator), v.denominator) < 10**LONG:
        return v**power
    (above if power == 1 else below).append(short)
    return Fraction(1)


def positive_first(terms: Sequence[Expr]) -> list[Expr]:
    """``1 - \\frac{1}{2}`` rather than ``-\\frac{1}{2} + 1``."""
    first = next((i for i, t in enumerate(terms) if not isinstance(t, Neg)), 0)
    return [*terms[first : first + 1], *terms[:first], *terms[first + 1 :]]


# -- one denominator, in the powers of one base ----------------------------------------------
_ONE: Final = Int(1)


@dataclass(frozen=True)
class _Unit:
    """What the powers in an expression are powers of: ``base^{step rate}``
    (``x``, ``x^2``, ``e``, ``e^{2x}``), written ``letter`` meanwhile."""

    letter: Sym
    base: Expr
    rate: Expr = _ONE
    step: int = 1

    def back(self, e: Expr) -> Expr:
        """``e`` with ``e^{(n+1)x}`` for the powers of the letter."""
        if e.free_of(self.letter):
            return e
        if e == self.letter:
            return self._power(Int(1))
        if isinstance(e, Pow) and e.base == self.letter:
            return self._power(e.exp)
        return e.rebuild(tuple(self.back(c) for c in e.children()))

    def _power(self, exponent: Expr) -> Expr:
        if self.step != 1:
            exponent = combined(mul(Int(self.step), exponent))
        if self.rate != Int(1):
            exponent = self.rate if exponent == Int(1) else mul(exponent, self.rate)
        return self.base if exponent == Int(1) else Pow(self.base, exponent)


def _step(e: Expr, x: Sym) -> int:
    """The greatest common divisor of the numbers in the exponents of ``x``:
    2 for ``\\frac{x^2 (1 - x^{2n})}{1 - x^2}``."""
    if e == x:
        return 1
    if isinstance(e, Pow) and e.base == x:
        coefficients = [t.coef for t in read_sum(e.exp, COMBINED)]
        if any(c.denominator != 1 for c in coefficients):
            return 1
        return math.gcd(*(int(c) for c in coefficients))
    return math.gcd(*(_step(c, x) for c in e.children()))


def _divided(e: Expr, x: Sym, step: int) -> Expr:
    """``e`` with every exponent of ``x`` divided by ``step``."""
    if isinstance(e, Pow) and e.base == x:
        exponent = combined(mul(num(Fraction(1, step)), e.exp))
        return x if exponent == Int(1) else Pow(x, exponent)
    kids = e.children()
    new = tuple(_divided(c, x, step) for c in kids)
    return e if new == kids else e.rebuild(new)


def gathered(e: Expr) -> Expr | None:
    r"""``\frac{x(1 - x^n)}{(1-x)^2} - \frac{n x^{n+1}}{1-x}`` over one
    denominator: ``\frac{x(1 - (n+1)x^n + nx^{n+1})}{(1-x)^2}``. The same for
    powers of ``e`` and ``e^x``, for ``(\frac{1}{x})^n``, and with a number
    from :data:`LARGE` on in place of ``n``. ``None`` when ``e`` is not built
    from powers of one such base."""
    found = _general(e, LARGE)
    plain = e if found is None else found[0]
    units: dict[Expr, _Unit] = {}
    renamed = _renamed(plain, units)
    if renamed is None or len(units) != 1:
        return None
    ((_, unit),) = units.items()
    step = _step(renamed, unit.letter)
    if step > 1:
        renamed, unit = _divided(renamed, unit.letter, step), replace(unit, step=step)
    marks: dict[Expr, Sym] = {}
    marked = _marked(renamed, marks)
    if marked is None or len(marks) != 1:
        return None
    ((power, mark),) = marks.items()
    if not (isinstance(power, Pow) and power.base == unit.letter):
        return None
    letters = (*letters_of(renamed), mark)
    f = read_form(marked, letters)
    if f is None:
        return None
    written = write_form(replace(f, grouped=(letters.index(unit.letter), len(letters) - 1)))
    out = _merged(substitute(written, {mark: power}), unit.letter)
    if found is not None:
        out = _special(out, *found[1:])
        if not out.free_of(found[1]):
            return None
    return unit.back(_without_minus(out))


def _without_minus(e: Expr) -> Expr:
    """``-\\frac{1 - x^n}{x - 1}`` with the minus sign in the numerator, when
    that leaves a positive term there."""
    if not (isinstance(e, Neg) and isinstance(e.arg, Frac) and isinstance(e.arg.num, Add)):
        return e
    terms = [t.arg if isinstance(t, Neg) else Neg(t) for t in e.arg.num.terms]
    if all(isinstance(t, Neg) for t in terms):
        return e
    return Frac(add(*positive_first(terms)), e.arg.den)


LARGE: Final = 12
"""``x^{100}`` is treated as ``x^N``."""


def _renamed(e: Expr, units: dict[Expr, _Unit]) -> Expr | None:
    """``e`` with ``x^{-n}`` for ``(\\frac{1}{x})^n`` and with a letter for
    ``e`` or ``e^x``; the bases that occur are added to ``units``."""
    base: Expr = e.base if isinstance(e, Pow) else e
    exponent: Expr = e.exp if isinstance(e, Pow) else Int(1)
    while isinstance(base, (Pow, Frac)):
        if isinstance(base, Pow):
            exponent = mul(base.exp, exponent)
            base = base.base
        elif base.num == Int(1) and isinstance(e, Pow):
            exponent = mul(Neg(Int(1)), exponent)
            base = base.den
        else:
            break
    if isinstance(base, Const) and base.kind is ConstKind.E:
        return _exponential(exponent, units)
    if isinstance(e, Pow) and isinstance(base, Sym) and base.domain is not Domain.INTEGER:
        if exponent.free_symbols():
            units.setdefault(base, _Unit(base, base))
        return Pow(base, combined(exponent))
    kids = e.children()
    new = []
    for c in kids:
        m = _renamed(c, units)
        if m is None:
            return None
        new.append(m)
    return e if tuple(new) == kids else e.rebuild(tuple(new))


def _exponential(exponent: Expr, units: dict[Expr, _Unit]) -> Expr | None:
    """``e^{nx + x}`` as ``E^{n+1}`` for the letter ``E = e^x``."""
    rates: set[Expr] = set()
    whole: list[Term] = []
    for t in read_sum(exponent, COMBINED):
        if t.coef.denominator != 1:
            return None
        letters = [(b, x) for b, x in t.factors if isinstance(b, Sym) and b.domain is not INTEGER]
        rates.add(write_sum([Term(Fraction(1), tuple(letters))]))
        whole.append(Term(t.coef, tuple(f for f in t.factors if f not in letters)))
    if len(rates) != 1:
        return None
    (rate,) = rates
    base = Const(ConstKind.E)
    unit = units.setdefault(Pow(base, rate), _Unit(Sym("exponential"), base, rate))
    return Pow(unit.letter, combined(write_sum(whole)))


INTEGER: Final = Domain.INTEGER


def _merged(e: Expr, x: Sym) -> Expr:
    """``x \\cdot x^n`` as ``x^{n+1}`` in each product, the rest as it is."""
    kids = e.children()
    new = tuple(_merged(c, x) for c in kids)
    out = e if new == kids else e.rebuild(new)
    if isinstance(out, Pow) and isinstance(out.base, Pow):
        return Pow(out.base.base, combined(mul(out.exp, out.base.exp)))
    if isinstance(out, Frac):
        return _less_below(out, x)
    if not isinstance(out, Mul):
        return out
    powers = [f for f in out.factors if f == x or (isinstance(f, Pow) and f.base == x)]
    if len(powers) < 2:
        return out
    exponent = combined(add(*(f.exp if isinstance(f, Pow) else Int(1) for f in powers)))
    at = out.factors.index(powers[0])
    rest = [f for f in out.factors if f not in powers]
    return mul(*rest[:at], Pow(x, exponent), *rest[at:])


def _less_below(e: Frac, x: Sym) -> Expr:
    """``\\frac{x A}{x^{n+1} B}`` as ``\\frac{A}{x^n B}``."""
    above, below = _factors(e.num), _factors(e.den)
    i = next((i for i, f in enumerate(above) if f == x or _whole_power(f, x)), None)
    j = next((j for j, f in enumerate(below) if isinstance(f, Pow) and f.base == x), None)
    if i is None or j is None:
        return e
    top, under = above[i], below[j]
    assert isinstance(under, Pow)
    exponent = combined(add(under.exp, Neg(top.exp if isinstance(top, Pow) else Int(1))))
    power = [] if exponent == Int(0) else [x if exponent == Int(1) else Pow(x, exponent)]
    return Frac(mul(*above[:i], *above[i + 1 :]), mul(*below[:j], *power, *below[j + 1 :]))


def _factors(e: Expr) -> list[Expr]:
    return list(e.factors) if isinstance(e, Mul) else [e]


def _whole_power(e: Expr, x: Sym) -> bool:
    return isinstance(e, Pow) and e.base == x and isinstance(e.exp, Int)


def _marked(e: Expr, marks: dict[Expr, Sym]) -> Expr | None:
    """``e`` with ``x^{an+b}`` written ``X^a x^b`` for a letter ``X = x^n``."""
    if isinstance(e, Pow) and isinstance(e.base, Sym) and e.exp.free_symbols():
        out: Expr = Int(1)
        for t in read_sum(e.exp, Options(expand=True, combine=True)):
            if not t.factors:
                out = mul(out, Pow(e.base, write_sum([t])))
                continue
            if t.coef.denominator != 1:
                return None
            power = Pow(e.base, write_sum([Term(Fraction(1), t.factors)]))
            mark = marks.setdefault(power, Sym(f"power_{len(marks)}"))
            out = mul(out, Pow(mark, write_sum([Term(t.coef)])))
        return tidy(out)
    kids = e.children()
    new = []
    for c in kids:
        m = _marked(c, marks)
        if m is None:
            return None
        new.append(m)
    return e if tuple(new) == kids else e.rebuild(tuple(new))


__all__ = [
    "COMBINED",
    "LONG",
    "combined",
    "gathered",
    "gentle",
    "is_long",
    "is_readable",
    "positive_first",
    "size",
    "tidied",
    "unworked",
    "whole_number",
    "with_powers",
]
