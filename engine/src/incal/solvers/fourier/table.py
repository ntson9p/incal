r"""Known pairs: the value for one function, and the general rule that the step shows.

Written for ``\mathcal{F}`` (``A = b = \sigma = 1``); the values here hold for all definitions
and for the inverse transform.

==============================  ===============================================
``1``                           ``2\pi\delta(\omega)``
``t^n``                         ``2\pi i^n\delta^{(n)}(\omega)``
``e^{iat}``                     ``2\pi\delta(\omega - a)``
``\cos at``, ``\sin at``        ``\pi(\delta(\omega-a) \pm \delta(\omega+a))``
``u(t)``, ``\sgn t``            ``\pi\delta(\omega) + \frac{1}{i\omega}``
``\frac{1}{t^n}``, ``|t|``      ``-i\pi\sgn\omega``, ``-\frac{2}{\omega^2}``
``e^{-at}u(t)``                 ``\frac{1}{a+i\omega}``
``e^{-a|t|}``                   ``\frac{2a}{a^2+\omega^2}``
``e^{-at^2}``                   ``\sqrt{\frac{\pi}{a}}e^{-\omega^2/(4a)}``
``\frac{1}{t^2+a^2}``           ``\frac{\pi}{a}e^{-a|\omega|}``
``\frac{\sin at}{t}``           ``\pi(u(\omega+a) - u(\omega-a))``
``\frac{1}{\cosh at}``          ``\frac{\pi}{a\cosh\frac{\pi\omega}{2a}}``
``|t|^{-1/2}``                  ``\sqrt{\frac{2\pi}{|\omega|}}``
``\cos at^2``, ``\sin at^2``    ``\sqrt{\frac{\pi}{a}}\cos(\frac{\omega^2}{4a}-\frac{\pi}{4})``
==============================  ===============================================
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial
from typing import Final

from incal.core.steps import Param
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Eq, Expr, Frac, Int, Meta, Mul, Neg, Pow, Root, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.ir.transforms import impulse
from incal.ir.transforms import step as unit_step
from incal.solvers.fourier.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Found,
    I,
    Work,
    complex_parts,
    depends,
    fold,
    less,
    minus,
    one_step,
    product,
    quotient,
    root,
    surd,
    surd_power,
    tidy,
    times_i,
    total,
    turned,
)
from incal.solvers.fourier.forms import nice, settled, with_front
from incal.solvers.laplace.fractions import square_root
from incal.solvers.odes.common import factors_of
from incal.verify.constants import UnsupportedError
from incal.verify.transform_terms import Reader

MAX_POWER: Final = 12


@dataclass(frozen=True)
class Row:
    """One use of the table: the value, the general rule and its letters."""

    value: Expr
    key: str
    rule: tuple[Expr, Expr] | None = None
    where: tuple[Sym, Expr] | None = None
    spread: bool = False
    """The value is a generalized function."""
    second: tuple[Sym, Expr] | None = None


# -- values -----------------------------------------------------------------------------------
def out(w: Work, e: Expr) -> Expr:
    """``A`` times the value ``e`` of the integral, in its short form"""
    return settled(with_front(w.front, e), w.s)


def one_over_turning(w: Work, power: int = 1) -> Expr:
    """``\\frac{1}{(iW)^n}``"""
    below = w.speed if power == 1 else Pow(w.speed, Int(power))
    e = quotient(ONE, product(I, below)) if power % 2 else quotient(ONE, below)
    sign = {1: 1, 2: -1, 3: -1, 0: 1}[power % 4] * (w.sign if power % 2 else 1)
    return minus(e) if sign < 0 else e


def constant(w: Work) -> Expr:
    """1: ``K\\delta(y)``"""
    return product(*_unless_one(w.mass), impulse(w.s))


def _unless_one(e: Expr) -> list[Expr]:
    return [] if e == ONE else [e]


def power(w: Work, n: int) -> Expr:
    """``x^n``: ``K\\left(\\frac{i}{\\sigma b}\\right)^n\\delta^{(n)}(y)``"""
    front = quotient(w.mass, Pow(w.rate, Int(n))) if w.rate != ONE else w.mass
    e = product(*_unless_one(tidy(front)), impulse(w.s, n))
    e = turned(e, n)
    return minus(e) if w.sign < 0 and n % 2 else e


def turning_wave(w: Work, a: Expr) -> Expr:
    """``e^{iax}``: ``K\\delta(y - \\frac{\\sigma a}{b})``"""
    return product(*_unless_one(w.mass), w.spike(a))


def wave(w: Work, fn: str, a: Expr) -> Expr:
    """``\\cos ax`` and ``\\sin ax`` for ``a > 0``"""
    half = tidy(quotient(w.mass, TWO))
    at = tidy(quotient(a, w.rate))
    left, right = impulse(less(w.s, at)), impulse(total(w.s, at))
    if fn == "cos":
        return product(*_unless_one(half), total(left, right))
    both = total(right, minus(left)) if w.sign > 0 else total(left, minus(right))
    return times_i(product(*_unless_one(half), both))


def unit(w: Work, side: int) -> Expr:
    """``u(x)`` and ``u(-x)``"""
    half = tidy(quotient(w.mass, TWO))
    more = out(w, one_over_turning(w))
    return total(product(*_unless_one(half), impulse(w.s)), more if side > 0 else minus(more))


def sign(w: Work) -> Expr:
    """``\\operatorname{sgn} x``: ``\\frac{2A}{iW}``"""
    if w.sign < 0:  # -\frac{2}{ix} = \frac{2i}{x}
        return out(w, times_i(quotient(TWO, w.speed)))
    return out(w, _times(TWO, one_over_turning(w)))


def _times(c: Expr, e: Expr) -> Expr:
    if isinstance(e, Neg):
        return minus(_times(c, e.arg))
    if isinstance(e, Frac):
        return quotient(c if e.num == ONE else product(c, e.num), e.den)
    return product(c, e)


def one_over_power(w: Work, n: int) -> Expr:
    """``\\frac{1}{x^n}``: ``-i\\pi\\frac{(-iW)^{n-1}}{(n-1)!}\\operatorname{sgn} W``"""
    size: Expr = Apply("sgn", (w.s,))
    c = quotient(PI, Int(factorial(n - 1))) if n > 2 else PI
    speed = [] if n == 1 else [Pow(w.speed, Int(n - 1)) if n > 2 else w.speed]
    if (n - 1) % 2:  # W sgn W = |W|
        speed, size = _with_bar(w, n - 1), ONE
    # -i · (-i)^{n-1} = (-i)^n = i^{3n}
    e = turned(product(c, *speed, *([] if size == ONE else [size])), 3 * n)
    return out(w, w.with_sign(e) if n % 2 else e)


def _with_bar(w: Work, n: int) -> list[Expr]:
    """``|y|^n`` for an odd ``n``: ``W^n \\operatorname{sgn} W``"""
    bar = Apply("abs", (w.s,))
    rate = [] if w.rate == ONE else [Pow(w.rate, Int(n)) if n > 1 else w.rate]
    return [*rate, Pow(bar, Int(n)) if n > 1 else bar]


def bar_power(w: Work, p: Fraction) -> Expr | None:
    """``|x|^p``: ``-\\frac{2\\sin(\\pi p/2)\\Gamma(p+1)}{|W|^{p+1}}`` for ``p = 1, 3`` and
    ``-\\frac12``"""
    if p.denominator == 1 and p > 0 and p % 2:
        n = int(p)
        c = 2 * factorial(n) * (-1 if n % 4 == 1 else 1)
        return out(w, quotient(Int(c), Pow(w.speed, Int(n + 1))))
    if p == Fraction(-1, 2):
        size = Apply("abs", (w.s,))
        if w.kind == "fourier":
            return root(quotient(product(TWO, PI), size))
        return quotient(ONE, root(product(TWO, PI, size) if w.kind == "inverse_fourier" else size))
    return None


def one_sided(w: Work, a: Expr, n: int, side: int) -> Expr:
    """``x^n e^{-ax}u(x)`` and ``x^n e^{ax}u(-x)`` for ``a > 0``"""
    base = total(a, w.turning if side > 0 else minus(w.turning))
    below = base if n == 0 else Pow(base, Int(n + 1))
    e = quotient(Int(factorial(n)), below)
    return out(w, minus(e) if side < 0 and n % 2 else e)


def damped_wave(w: Work, fn: str, a: Expr, k: Expr, side: int) -> Expr:
    """``e^{-ax}\\cos(kx)u(x)``, ``e^{ax}\\sin(kx)u(-x)`` and the like"""
    base = total(a, w.turning if side > 0 else minus(w.turning))
    below = total(Pow(base, TWO), tidy(Pow(k, TWO)))
    e = quotient(base if fn == "cos" else k, below)
    return out(w, minus(e) if side < 0 and fn == "sin" else e)


def one_sided_wave(w: Work, fn: str, k: Expr) -> Expr:
    """``\\cos(kx)u(x)``: ``\\frac{K}{4}(\\delta + \\delta) + \\frac{iAW}{k^2-W^2}``"""
    waves = wave(w, fn, k)
    half = tidy(quotient(w.mass, Int(4)))
    at = tidy(quotient(k, w.rate))
    left, right = impulse(less(w.s, at)), impulse(total(w.s, at))
    if fn == "cos":
        waves = product(*_unless_one(half), total(left, right))
    else:
        both = total(right, minus(left)) if w.sign > 0 else total(left, minus(right))
        waves = times_i(product(*_unless_one(half), both))
    below = total(tidy(Pow(k, TWO)), minus(tidy(Pow(w.speed, TWO))))
    return total(waves, out(w, quotient(w.turning if fn == "cos" else k, below)))


def two_sided(w: Work, a: Expr) -> Expr:
    """``e^{-a|x|}``: ``\\frac{2aA}{a^2+W^2}``"""
    below = total(tidy(Pow(a, TWO)), tidy(Pow(w.speed, TWO)))
    return out(w, quotient(product(TWO, a), below))


def bell(w: Work, a: Expr) -> Expr:
    """``e^{-ax^2}``: ``A\\sqrt{\\frac{\\pi}{a}}e^{-W^2/(4a)}``"""
    u = tidy(quotient(Pow(w.speed, TWO), product(Int(4), a)))
    e = Pow(E, minus(u))
    if w.kind.endswith("unitary"):
        front = root(tidy(quotient(ONE, product(TWO, a))))
    elif w.kind == "inverse_fourier":
        front = quotient(ONE, product(TWO, root(tidy(product(PI, a)))))
    else:
        front = root(tidy(quotient(PI, a)))
    front = _root_out(front)
    if isinstance(front, Frac):
        return quotient(e if front.num == ONE else product(front.num, e), front.den)
    return e if front == ONE else product(front, e)


def _root_out(e: Expr) -> Expr:
    """``\\frac{\\sqrt\\pi}{2}`` for ``\\sqrt{\\frac{\\pi}{4}}`` and 1 for ``\\sqrt{1}``"""
    if isinstance(e, Frac) and isinstance(e.den, Root):
        inner = _root_out(e.den)
        return e if inner == e.den else tidy(quotient(e.num, inner))
    if not isinstance(e, Root):
        return tidy(e) if not isinstance(e, Frac) else _parts(e)
    inside = e.radicand
    top, below = (inside.num, inside.den) if isinstance(inside, Frac) else (inside, ONE)
    (a, up), (b, low) = _squares_out(top), _squares_out(below)
    if a == b == ONE and up != ONE:
        return e
    if up == ONE and low != ONE:
        return tidy(quotient(a, product(b, root(low))))
    if low == ONE:
        return tidy(quotient(a if up == ONE else product(a, root(up)), b))
    return tidy(product(quotient(a, b), root(quotient(up, low))))


def _squares_out(e: Expr) -> tuple[Expr, Expr]:
    r"""``\sigma`` and ``2\pi`` for ``2\pi\sigma^2``"""
    out: list[Expr] = []
    inside: list[Expr] = []
    for f in factors_of(e):
        r = _square_root(f)
        (inside if r is None else out).append(f if r is None else r)
    return tidy(product(*out)), tidy(product(*inside))


def _parts(e: Frac) -> Expr:
    factors = [_root_out(f) if isinstance(f, Root) else f for f in factors_of(e.den)]
    return tidy(quotient(e.num, product(*factors)))


def _square_root(e: Expr) -> Expr | None:
    """``2a`` for ``4a^2``"""
    done: list[Expr] = []
    for f in factors_of(e):
        q = rational_value(f)
        if q is not None and q > 0:
            r = Fraction(round(q.numerator**0.5), round(q.denominator**0.5))
            if r * r != q:
                return None
            done.append(num(r))
        elif isinstance(f, Pow) and rational_value(f.exp) == 2:
            done.append(f.base)
        else:
            return None
    return tidy(product(*done))


def squared(e: Expr) -> Expr:
    """``\\sin^2 ax``"""
    return Pow(e, TWO, Meta(hints=("fn_power",)))


def fall(w: Work, a: Expr) -> Expr:
    """``e^{-a|W|}``"""
    size = Apply("abs", (w.s,))
    return Pow(E, minus(tidy(product(a, w.rate, size) if w.rate != ONE else product(a, size))))


def square_below(w: Work, a: Expr, m: int, *, over_x: bool) -> Expr:
    """``\\frac{1}{(x^2+a^2)^m}`` and ``\\frac{x}{(x^2+a^2)^m}`` for ``a > 0``"""
    if over_x and m == 1:
        e = product(PI, Apply("sgn", (w.s,)), fall(w, a))
        return out(w, w.with_sign(minus(times_i(e))))
    if over_x:  # x/(x^2+a^2)^m = -\\frac{1}{2(m-1)}\\frac{d}{dx}\\frac{1}{(x^2+a^2)^{m-1}}
        front, bracket = _bracket(w, a, m - 1)
        inner = product(front, w.speed, *bracket, fall(w, a))
        e = quotient(inner, Int(2 * (m - 1)))
        return out(w, w.with_sign(minus(times_i(tidy(e)))))
    front, bracket = _bracket(w, a, m)
    return out(w, _times(front, product(*bracket, fall(w, a))))


def _bracket(w: Work, a: Expr, m: int) -> tuple[Expr, list[Expr]]:
    """``\\frac{\\pi}{2a^3}`` and ``1 + a|W|`` for ``m = 2``"""
    size = Apply("abs", (w.s,))
    unit_ = product(a, w.rate, size) if w.rate != ONE else product(a, size)
    numbers = [Fraction(comb(2 * m - 2 - k, m - 1) * 2**k, factorial(k)) for k in range(m)]
    lead = numbers[0]
    terms: list[Expr] = []
    c = [v / lead for v in numbers]
    scale = 1
    for v in c:
        scale = scale * v.denominator // Fraction(scale, v.denominator).denominator or 1
    while any((v * scale).denominator != 1 for v in c):
        scale += 1
    for k, v in enumerate(c):
        n = num(v * scale)
        if k == 0:
            terms.append(n)
            continue
        p = tidy(unit_ if k == 1 else Pow(unit_, Int(k)))
        terms.append(p if n == ONE else tidy(product(n, p)))
    front = Fraction(2) * lead / scale / 2 ** (2 * m - 1)
    below = surd_power(a, 2 * m - 1)
    return tidy(quotient(product(num(front), PI), below)), [total(*terms)] if m > 1 else []


def window(w: Work, low: Expr, high: Expr) -> Expr:
    """``u(y - low) - u(y - high)``"""
    a, b = (_place(w, u) for u in (low, high))
    return total(a, minus(b))


def _place(w: Work, u: Expr) -> Expr:
    style = w.style or ("step-u",)
    return unit_step(less(w.s, u), style)


def sine_over(w: Work, a: Expr) -> Expr:
    """``\\frac{\\sin ax}{x}`` for ``a > 0``: ``A\\pi`` where ``|W| < a``"""
    at = tidy(quotient(a, w.rate))
    front = settled(with_front(w.front, PI), w.s)
    body = window(w, minus(at), at)
    return _times(front, body) if front != ONE else body


def sine_over_squared(w: Work, a: Expr) -> Expr:
    """``\\frac{\\sin^2 ax}{x^2}``: ``\\frac{A\\pi}{2}(2a - |W|)`` where ``|W| < 2a``"""
    at = tidy(quotient(product(TWO, a), w.rate))
    size = Apply("abs", (w.s,))
    front = settled(with_front(w.front, tidy(product(quotient(PI, TWO), w.rate))), w.s)
    return _times(front, product(less(at, size), window(w, minus(at), at)))


def secant(w: Work, a: Expr, n: int) -> Expr:
    """``\\frac{1}{\\cosh ax}`` and ``\\frac{1}{\\cosh^2 ax}`` for ``a > 0``"""
    u = tidy(quotient(product(PI, w.speed), product(TWO, a)))
    if n == 1:
        return out(w, quotient(PI, product(*_unless_one(a), Apply("cosh", (u,)))))
    below = product(*_unless_one(tidy(Pow(a, TWO))), Apply("sinh", (u,)))
    return out(w, quotient(product(PI, w.speed), below))


def chirp(w: Work, fn: str, a: Expr) -> Expr:
    """``\\cos ax^2`` and ``\\sin ax^2`` for ``a > 0``"""
    u = tidy(quotient(Pow(w.speed, TWO), product(Int(4), a)))
    quarter = quotient(PI, Int(4))
    inner: Expr = Apply("cos", (total(u, minus(quarter)),))
    if fn == "sin":
        inner = minus(Apply("sin", (total(u, minus(quarter)),)))
    front = bell(w, a)
    body = replace_power(front, inner.arg if isinstance(inner, Neg) else inner)
    return minus(body) if isinstance(inner, Neg) else body


def replace_power(e: Expr, new: Expr) -> Expr:
    """``\\sqrt{\\frac{\\pi}{a}} \\cdot new`` for ``\\sqrt{\\frac{\\pi}{a}}e^{\\dots}``"""
    if isinstance(e, Pow) and e.base == E:
        return new
    children = e.children()
    return e.rebuild(tuple(replace_power(c, new) for c in children)) if children else e


# -- reading a function -----------------------------------------------------------------------
_OF_A_LINE: Final = (Sym, Add, Neg, Mul, Frac, Pow)


def line(w: Work, u: Expr) -> tuple[Expr, Expr] | None:
    """``k`` and ``b`` for ``kx + b``"""
    return line_in(w.t, u)


def line_in(x: Sym, u: Expr) -> tuple[Expr, Expr] | None:
    """``k`` and ``b`` for ``kx + b``.

    The reader is made for ``x \\ge 0``, where ``|x|`` is ``x`` and ``u(x)`` is 1. Here ``x``
    is any real number, so a function of ``x`` is never a line."""
    if any(depends(n, x) and not isinstance(n, _OF_A_LINE) for _, n in u.walk()):
        return None
    try:
        k, b = Reader(x).line(u)
    except UnsupportedError:
        return None
    return tidy(k), tidy(b)


def quadratic(w: Work, u: Expr) -> tuple[Expr, Expr, Expr] | None:
    """``a``, ``b`` and ``c`` for ``ax^2 + bx + c`` with ``a \\ne 0``"""
    from incal.algebra.terms import expand  # noqa: PLC0415 - next to its use
    from incal.solvers.laplace.fractions import polynomial  # noqa: PLC0415

    if any(depends(n, w.t) and not isinstance(n, _OF_A_LINE) for _, n in u.walk()):
        return None
    p = polynomial(expand(u), w.t, Reader(w.t))
    if p is None or len(p) != 3:
        return None
    return p[2], p[1], p[0]


def letter_for(w: Work, a: Expr, choices: str = "a b c k") -> tuple[Sym, bool]:
    """A letter for the general rule, and whether it stands for something else here"""
    if isinstance(a, Sym):
        return a, False
    return w.new_letter(choices), True


def _with_letter(
    w: Work, key: str, a: Expr, pair: Callable[[Expr], tuple[Expr, Expr]], *, spread: bool = False
) -> Row:
    """The row for the number ``a``, with its rule for a letter"""
    letter, other = letter_for(w, a)
    return Row(pair(a)[1], key, pair(letter), (letter, a) if other else None, spread)


def row(w: Work, f: Expr) -> Row | None:
    """The row of the table for ``f``, which has no number in front"""
    x = w.t
    if f == ONE:
        return Row(constant(w), "one", spread=True)
    if f == x:
        return _power_row(w, 1)
    if isinstance(f, Pow):
        return _power(w, f)
    if isinstance(f, Frac) and f.num == ONE:
        if f.den in (product(I, x), product(x, I)):
            half = quotient(ONE, I)
            value = tidy(fold(product(half, one_over_power(w, 1))))
            return Row(value, "table", (f, value), spread=True)
        return _one_over(w, f.den)
    if isinstance(f, Apply):
        return _function(w, f)
    if isinstance(f, Frac):
        return _sines(w, f)
    if isinstance(f, Mul):
        return _products(w, f)
    return None


def _power_row(w: Work, n: int) -> Row:
    letter = w.new_letter("n m k")
    general = product(*_unless_one(w.mass), Pow(I, letter), impulse(w.s))
    del general
    return Row(power(w, n), "power", None, (letter, Int(n)), spread=True)


def _power(w: Work, f: Pow) -> Row | None:
    x = w.t
    n = rational_value(f.exp)
    if f.base == x and n is not None and n.denominator == 1:
        if 0 < n <= MAX_POWER:
            return _power_row(w, int(n))
        if -MAX_POWER <= n < 0:
            return _one_over(w, x if n == -1 else Pow(x, num(-n)))
        return None
    if f.base == Apply("abs", (x,)) and n is not None:
        value = bar_power(w, n)
        return None if value is None else Row(value, "bar", spread=n > 0)
    if f.base != E:
        return None
    if isinstance(f.exp, Add):
        return None
    parts = complex_parts(f.exp)
    if parts is None:
        return None
    if parts[0] == ZERO:
        found = line(w, parts[1])
        if found is None or found[1] != ZERO or found[0] == ZERO:
            return None
        return _with_letter(
            w,
            "wave-complex",
            found[0],
            lambda a: (Pow(E, times_i(tidy(product(a, x)))), turning_wave(w, a)),
            spread=True,
        )
    if parts[1] != ZERO:
        return None
    a = _bar_rate(w, parts[0])
    if a is not None:
        return _with_letter(w, "table", a, lambda a: (_two_sided_function(w, a), two_sided(w, a)))
    q = quadratic(w, parts[0])
    if q is not None and q[1] == q[2] == ZERO and w.is_positive(tidy(minus(q[0]))):
        c = tidy(minus(q[0]))
        return _with_letter(
            w, "bell", c, lambda a: (Pow(E, minus(tidy(product(a, Pow(x, TWO))))), bell(w, a))
        )
    return None


def _bar_rate(w: Work, u: Expr) -> Expr | None:
    """``a > 0`` for ``-a|x|``"""
    bar = Apply("abs", (w.t,))
    letter = Sym("~v")
    from incal.ir.subst import substitute  # noqa: PLC0415 - next to its use

    v = substitute(u, {bar: letter})
    if depends(v, w.t):
        return None
    found = line_in(letter, v)
    if found is None:
        return None
    k, b = found
    a = tidy(minus(k))
    return a if tidy(b) == ZERO and k != ZERO and w.is_positive(a) else None


def _two_sided_function(w: Work, a: Expr) -> Expr:
    return Pow(E, minus(tidy(product(a, Apply("abs", (w.t,))))))


def _one_over(w: Work, below: Expr) -> Row | None:
    x = w.t
    base, n = (below.base, below.exp) if isinstance(below, Pow) else (below, ONE)
    k = rational_value(n)
    is_root = (isinstance(below, Root) and below.index == TWO) or k == Fraction(1, 2)
    inside = below.radicand if isinstance(below, Root) else base
    if is_root and inside == Apply("abs", (x,)):
        value = bar_power(w, Fraction(-1, 2))
        return None if value is None else Row(value, "bar")
    if k is None or k.denominator != 1 or not 0 < k <= MAX_POWER:
        return None
    m = int(k)
    if base == x:
        return Row(one_over_power(w, m), "one-over" if m == 1 else "one-over-power", spread=True)
    if isinstance(base, Apply) and base.fn == "cosh" and m <= 2:
        found = line(w, base.args[0])
        if found is None or found[1] != ZERO or not w.is_positive(found[0]):
            return None

        def pair(a: Expr) -> tuple[Expr, Expr]:
            inner = Apply("cosh", (tidy(product(a, x)),))
            return quotient(ONE, inner if m == 1 else squared(inner)), secant(w, a, m)

        return _with_letter(w, "table-long", found[0], pair)
    return _squares(w, base, m, over_x=False)


def _squares(w: Work, base: Expr, m: int, *, over_x: bool) -> Row | None:
    """``\\frac{1}{(x^2+a^2)^m}``, ``\\frac{x}{(x^2+a^2)^m}`` and ``\\frac{1}{x^2-a^2}``"""
    q = quadratic(w, base) if isinstance(base, Add) else None
    if q is None or q[0] != ONE or q[1] != ZERO or m > 4:
        return None
    is_far = w.is_positive(q[2])
    if not is_far and (m > 1 or not w.is_positive(tidy(minus(q[2])))):
        return None
    size = q[2] if is_far else tidy(minus(q[2]))
    a = square_root(size)
    if a is None:
        a = surd(size)
    elif free_letters(a) and not w.is_positive(a):
        return None
    x = w.t

    def pair(a: Expr) -> tuple[Expr, Expr]:
        square = tidy(Pow(a, TWO))
        inner = total(Pow(x, TWO), square if is_far else minus(square))
        f = quotient(x if over_x else ONE, inner if m == 1 else Pow(inner, Int(m)))
        if is_far:
            return f, square_below(w, a, m, over_x=over_x)
        return f, two_poles(w, a, over_x=over_x)

    return _with_letter(w, "table" if is_far else "table-poles", a, pair, spread=not is_far)


def two_poles(w: Work, a: Expr, *, over_x: bool) -> Expr:
    """``\\frac{1}{x^2-a^2}``: ``-\\frac{\\pi A}{a}\\sin(a|W|)``, the principal value"""
    size = Apply("abs", (w.s,))
    if over_x:
        wave_ = Apply("cos", (tidy(product(a, w.speed)),))
        return out(w, w.with_sign(minus(times_i(product(PI, Apply("sgn", (w.s,)), wave_)))))
    wave_ = Apply("sin", (tidy(product(a, w.rate, size) if w.rate != ONE else product(a, size)),))
    return out(w, minus(product(quotient(PI, a), wave_)))


def _function(w: Work, f: Apply) -> Row | None:
    x = w.t
    if f.fn == "abs" and f.args[0] == x:
        value = bar_power(w, Fraction(1))
        return None if value is None else Row(value, "bar", spread=True)
    if f.fn == "sgn" and f.args[0] == x:
        return Row(sign(w), "sign", spread=True)
    if f.fn in ("sin", "cos"):
        found = line(w, f.args[0])
        if found is not None and found[1] == ZERO and w.is_positive(found[0]):
            return _with_letter(
                w,
                "wave-" + f.fn,
                found[0],
                lambda a: (Apply(f.fn, (tidy(product(a, x)),)), wave(w, f.fn, a)),
                spread=True,
            )
        q = quadratic(w, f.args[0])
        if q is not None and q[1] == q[2] == ZERO and w.is_positive(q[0]):
            return _with_letter(
                w,
                "table-long",
                q[0],
                lambda a: (
                    Apply(f.fn, (tidy(product(a, Pow(x, TWO))),)),
                    chirp(w, f.fn, a),
                ),
            )
        return None
    if f.fn == "step":
        if f.args[0] == x:
            return Row(unit(w, 1), "step", spread=True)
        if tidy(f.args[0]) == Neg(x):
            return Row(unit(w, -1), "step-left", spread=True)
    if f.fn == "sinc":
        found = line(w, f.args[0])
        if found is not None and found[1] == ZERO and w.is_positive(found[0]):
            u = tidy(quotient(w.speed, product(TWO, PI, found[0])))
            value = settled(with_front(w.front, quotient(ONE, found[0])), w.s)
            body = Apply("rect", (u,))
            whole = body if value == ONE else _times(value, body)
            return Row(whole, "sinc")
    return None


def _sines(w: Work, f: Frac) -> Row | None:
    """``\\frac{\\sin ax}{x}``, ``\\frac{\\sin^2 ax}{x^2}`` and ``\\frac{x}{x^2+a^2}``"""
    x = w.t
    if f.num == x:
        base, power_ = (f.den.base, f.den.exp) if isinstance(f.den, Pow) else (f.den, ONE)
        n_ = rational_value(power_)
        if n_ is not None and n_.denominator == 1 and n_ > 0:
            return _squares(w, base, int(n_), over_x=True)
        return None
    n = 1 if f.den == x else 2 if f.den == Pow(x, TWO) else 0
    top = f.num.base if n == 2 and isinstance(f.num, Pow) and f.num.exp == TWO else f.num
    if not n or (n == 2 and top == f.num) or not (isinstance(top, Apply) and top.fn == "sin"):
        return None
    found = line(w, top.args[0])
    if found is None or found[1] != ZERO or not w.is_positive(found[0]):
        return None

    def pair(a: Expr) -> tuple[Expr, Expr]:
        inner: Expr = Apply("sin", (tidy(product(a, x)),))
        if n == 1:
            return quotient(inner, x), sine_over(w, a)
        return quotient(squared(inner), Pow(x, TWO)), sine_over_squared(w, a)

    return _with_letter(w, "sine-over" if n == 1 else "sine-over-squared", found[0], pair)


def _products(w: Work, f: Mul) -> Row | None:
    """``x^n e^{-ax}\\cos(kx)u(x)`` and the mirrored function"""
    x = w.t
    jumps = [g for g in f.factors if isinstance(g, Apply) and g.fn == "step"]
    if len(jumps) != 1:
        return None
    side = 1 if jumps[0].args[0] == x else -1 if tidy(jumps[0].args[0]) == Neg(x) else 0
    if not side:
        return None
    jump = jumps[0]
    rest = [g for g in f.factors if g is not jump]
    n, rate, waves = 0, ZERO, []
    for g in rest:
        if g == x:
            n += 1
        elif isinstance(g, Pow) and g.base == x and isinstance(g.exp, Int) and g.exp.value > 0:
            n += g.exp.value
        elif isinstance(g, Pow) and g.base == E:
            found = line(w, g.exp)
            if found is None or found[1] != ZERO or complex_parts(found[0]) is None:
                return None
            rate = total(rate, found[0]) if rate != ZERO else found[0]
        elif isinstance(g, Apply) and g.fn in ("sin", "cos"):
            waves.append(g)
        else:
            return None
    if n > MAX_POWER or len(waves) > 1 or (n and waves):
        return None
    a = tidy(minus(rate) if side > 0 else rate)
    if a == ZERO:
        if n or not waves:
            return None
        found = line(w, waves[0].args[0])
        if found is None or found[1] != ZERO or not w.is_positive(found[0]) or side < 0:
            return None
        fn = waves[0].fn
        return _with_letter(
            w,
            "table",
            found[0],
            lambda k: (
                product(Apply(fn, (tidy(product(k, x)),)), jump),
                one_sided_wave(w, fn, k),
            ),
            spread=True,
        )
    if any(g == I for _, g in a.walk()) or not w.is_positive(a):
        return None
    letter, other = letter_for(w, a)
    if waves:
        return _damped_row(w, waves[0], a, side, jump)
    if n == 0:
        rule = (product(_falling(w, letter, side), jump), one_sided(w, letter, 0, side))
        return Row(one_sided(w, a, 0, side), "table", rule, (letter, a) if other else None)
    p = Pow(x, Int(n)) if n > 1 else x
    rule = (product(p, _falling(w, letter, side), jump), one_sided(w, letter, n, side))
    return Row(one_sided(w, a, n, side), "table", rule, (letter, a) if other else None)


def _falling(w: Work, a: Expr, side: int) -> Expr:
    """``e^{-ax}`` on the right, ``e^{ax}`` on the left"""
    u = tidy(product(a, w.t))
    return Pow(E, minus(u) if side > 0 else u)


def _damped_row(w: Work, wave_: Apply, a: Expr, side: int, jump: Expr) -> Row | None:
    found = line(w, wave_.args[0])
    if found is None or found[1] != ZERO or not w.is_positive(found[0]):
        return None
    k = found[0]
    letter, _ = letter_for(w, a)
    names = [n for n in ("b", "c", "k", "d") if n not in w.used and n != letter.name]
    second = k if isinstance(k, Sym) else Sym(names[0])
    f = product(_falling(w, letter, side), Apply(wave_.fn, (tidy(product(second, w.t)),)), jump)
    rule = (f, damped_wave(w, wave_.fn, letter, second, side))
    value = damped_wave(w, wave_.fn, a, k, side)
    return Row(value, "table-two", rule, (letter, a), second=(second, k))


_OTHER_WAY: Final = ("one", "power", "wave-cos", "wave-sin", "wave-complex")
"""Rows with other words for an inverse transform"""


def from_table(w: Work, f: Expr) -> Found | None:
    """The transform of ``f`` by one row of the table"""
    e = row(w, f)
    if e is None:
        return None
    w.spread = w.spread or e.spread
    value = nice(e.value, w.s)
    params: dict[str, Param] = {"f": f, "x": w.t}
    key = "table-" + e.key.removeprefix("table-") if e.key != "table" else "table"
    if e.rule is not None:
        params["rule"] = Eq(w.goal(fold(e.rule[0])), nice(e.rule[1], w.s))
    if e.where is not None and e.rule is not None:
        params |= {"a": e.where[0], "value": e.where[1]}
        key += "-with"
        if e.second is not None:
            key = "table-with-two"
            params |= {"b": e.second[0], "speed": e.second[1]}
    elif e.where is not None:
        params["n"] = e.where[1]
    if w.sign < 0 and e.key in _OTHER_WAY:
        key = key.replace(e.key, f"{e.key}-inverse")
    return one_step(w, f, value, key, params)


__all__ = [
    "Row",
    "damped_wave",
    "fall",
    "from_table",
    "line",
    "one_over_power",
    "one_sided",
    "out",
    "quadratic",
    "row",
    "square_below",
    "window",
]
