r"""One form for products of ``\Gamma(ks+m)``, sines of ``\pi(ks+m)`` and lines in ``s``.

``\frac{\pi}{\sin\pi s}`` and ``\Gamma(s)\Gamma(1-s)`` are the same function, and so are
``\Gamma(s)\sin\frac{\pi s}{2}`` and
``2^{s-1}\sqrt\pi\,\Gamma(\frac{s+1}{2})/\Gamma(1-\frac s2)``. With

* ``\sin\pi z = \frac{\pi}{\Gamma(z)\Gamma(1-z)}``,
* ``\Gamma(z+n) = \Gamma(z)\,z(z+1)\cdots(z+n-1)`` and
* ``\Gamma(nz) = (2\pi)^{(1-n)/2}n^{nz-1/2}\prod_j\Gamma(z+\frac jn)``

every such product is ``c\,B^s`` times gammas ``\Gamma(ks+m)`` with one ``|k|`` and
``0 \le m < 1`` and lines ``s - r``, in only one way. Two functions differ by ``c\,B^s`` when
their quotient has no gammas and no lines.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd, lcm

from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Derivative, Expr, Frac, Int, Mul, Neg, Pow, Root
from incal.ir.normal import rational_value
from incal.ir.subst import free_letters
from incal.solvers.mellin.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Work,
    less,
    minus,
    neat,
    product,
    quotient,
    root,
    tidy,
    total,
)
from incal.solvers.mellin.settled import line

type Slope = Fraction
type Place = tuple[Slope, Expr]
"""``ks + m``"""


@dataclass(frozen=True)
class Wave:
    """``\\sin(\\theta s + \\varphi)`` where ``\\frac\\theta\\pi`` is not a known fraction"""

    theta: Expr
    phi: Expr


@dataclass(frozen=True)
class Gap:
    """``1 - b^{ks+m}`` with ``k < 0``"""

    b: Expr
    k: Expr
    m: Expr


@dataclass(frozen=True)
class Name:
    """``F(ks+m)``, or its derivative of this order"""

    name: str
    k: Slope
    m: Expr
    order: int = 0


@dataclass
class Form:
    """A product; every table has the exponent for its key"""

    numbers: dict[Expr, Fraction] = field(default_factory=dict)
    """The constant: primes, ``\\pi``, letters and other constants"""
    sign: int = 1
    scale: dict[Expr, Expr] = field(default_factory=dict)
    """``b^{ks}``: ``k`` for ``b``"""
    gammas: dict[Place, int] = field(default_factory=dict)
    lines: dict[Expr, int] = field(default_factory=dict)
    """``s - r``: the exponent for ``r``"""
    others: dict[object, int] = field(default_factory=dict)
    """Waves, gaps, names and ``\\zeta(ks+m)`` as ``("zeta", k, m)``"""
    square: Expr = ZERO
    """``c`` in ``e^{cs^2}``"""

    # building
    def number(self, c: Expr, n: Fraction = Fraction(1)) -> None:
        """Multiply by ``c^n``."""
        q = rational_value(c)
        if q is not None:
            if q == 0:
                raise ValueError("a product that is 0")
            if q < 0:
                if n.denominator != 1:
                    raise ValueError("a root of a negative number")
                self.sign *= -1 if n % 2 else 1
            for p, k in _primes(abs(q)):
                _add(self.numbers, Int(p), k * n)
            return
        if isinstance(c, Neg):
            self.number(Int(-1), n)
            self.number(c.arg, n)
        elif isinstance(c, Mul):
            for x in c.factors:
                self.number(x, n)
        elif isinstance(c, Frac):
            self.number(c.num, n)
            self.number(c.den, -n)
        elif isinstance(c, Root) and rational_value(c.index) is not None:
            r = rational_value(c.index)
            assert r is not None
            self.number(c.radicand, n / r)
        elif isinstance(c, Pow) and rational_value(c.exp) is not None:
            r = rational_value(c.exp)
            assert r is not None
            self.number(c.base, n * r)
        else:
            _add(self.numbers, c, n)

    def raised(self, b: Expr, k: Expr, n: int = 1) -> None:
        """Multiply by ``b^{nks}``."""
        q = rational_value(b)
        if q is not None:
            for p, j in _primes(q):
                self._raise(Int(p), _times(num(j * n), k))
        elif isinstance(b, Root) and rational_value(b.index) is not None:
            self.raised(b.radicand, neat(quotient(k, b.index)), n)
        elif isinstance(b, Pow) and rational_value(b.exp) is not None:
            self.raised(b.base, neat(product(k, b.exp)), n)
        elif isinstance(b, Frac):
            self.raised(b.num, k, n)
            self.raised(b.den, k, -n)
        elif isinstance(b, Mul):
            for x in b.factors:
                self.raised(x, k, n)
        elif b != ONE:
            self._raise(b, _times(Int(n), k))

    def _raise(self, b: Expr, k: Expr) -> None:
        new = _plus(self.scale.get(b, ZERO), k)
        if new == ZERO:
            self.scale.pop(b, None)
        else:
            self.scale[b] = new

    def gamma(self, k: Slope, m: Expr, n: int = 1) -> None:
        """Multiply by ``\\Gamma(ks+m)^n``."""
        whole, start = parted(m)
        _add(self.gammas, (k, start), n)
        for j in range(min(whole, 0), max(whole, 0)):
            # \Gamma(z+3) = z(z+1)(z+2)\Gamma(z), \Gamma(z-2) = \Gamma(z)/((z-2)(z-1))
            self.line(num(k), _plus(start, Int(j)), n if whole > 0 else -n)

    def line(self, k: Expr, m: Expr, n: int = 1) -> None:
        """Multiply by ``(ks+m)^n``."""
        self.number(k, Fraction(n))
        p, q = rational_value(k), rational_value(m)
        at = num(-q / p) if p and q is not None else neat(minus(quotient(m, k)))
        _add(self.lines, at, n)

    def sine(self, k: Slope, m: Expr, n: int = 1) -> None:
        """Multiply by ``\\sin^n(\\pi(ks+m))``."""
        self.number(PI, Fraction(n))
        self.gamma(k, m, -n)
        self.gamma(-k, _plus(ONE, _times(Int(-1), m)), -n)

    # results
    def at(self, k: Slope, m: Expr) -> Form:
        """The product with ``ks+m`` in place of ``s``"""
        out = Form(dict(self.numbers), self.sign)
        for b, rate in self.scale.items():
            out.raised(b, _times(rate, num(k)))
            q = rational_value(_times(rate, m))
            if q is not None:
                out.number(b, q)
            else:
                out.number(Pow(b, _times(rate, m)))
        for (j, start), n in self.gammas.items():
            out.gamma(j * k, _plus(_times(num(j), m), start), n)
        for place, n in self.lines.items():
            out.line(num(k), _plus(m, _times(Int(-1), place)), n)
        for key, n in self.others.items():
            if isinstance(key, Wave):
                theta = _times(key.theta, num(abs(k)))
                phi = _plus(key.phi, _times(key.theta, m))
                if k < 0:
                    phi = _times(Int(-1), phi)
                    out.number(Int(-1), Fraction(n))
                _add(out.others, Wave(theta, phi), n)
            elif isinstance(key, Gap):
                out.gap(key.b, _times(key.k, num(k)), _plus(_times(key.k, m), key.m), n)
            elif isinstance(key, Name):
                inner = _plus(_times(num(key.k), m), key.m)
                _add(out.others, Name(key.name, key.k * k, inner, key.order), n)
            else:
                assert isinstance(key, tuple)
                _add(out.others, (key[0], key[1] * k, _plus(_times(num(key[1]), m), key[2])), n)
        if self.square != ZERO:
            raise ValueError("a square in the exponent")
        return out

    def gap(self, b: Expr, k: Expr, m: Expr, n: int = 1) -> None:
        """Multiply by ``(1 - b^{ks+m})^n``."""
        q = rational_value(k)
        if q is not None and q > 0:  # 1 - b^u = -b^u(1 - b^{-u})
            self.number(Int(-1), Fraction(n))
            self.raised(b, k, n)
            p = rational_value(m)
            if p is not None:
                self.number(b, p * n)
            else:
                self.number(Pow(b, m), Fraction(n))
            k, m = num(-q), _times(Int(-1), m)
        _add(self.others, Gap(b, k, m), n)

    def over(self, other: Form) -> Form:
        """The quotient, with all gammas of one ``|k|``"""
        out = Form(
            dict(self.numbers),
            self.sign * other.sign,
            dict(self.scale),
            dict(self.gammas),
            dict(self.lines),
            dict(self.others),
            _plus(self.square, _times(Int(-1), other.square)),
        )
        for mine, theirs in (
            (out.numbers, other.numbers),
            (out.gammas, other.gammas),
            (out.lines, other.lines),
            (out.others, other.others),
        ):
            for key, n in theirs.items():
                _add(mine, key, -n)  # type: ignore[misc]
        for b, k in other.scale.items():
            out._raise(b, _times(Int(-1), k))
        out.split()
        return out

    def split(self) -> None:
        """``\\Gamma(2z)`` as ``\\Gamma(z)\\Gamma(z+\\frac12)`` until all ``|k|`` are the same"""
        slopes = {abs(k) for k, _ in self.gammas}
        if len(slopes) < 2:
            return
        below = lcm(*(k.denominator for k in slopes))
        unit = Fraction(gcd(*(int(k * below) for k in slopes)), below)
        for (k, m), e in list(self.gammas.items()):
            n = int(abs(k) / unit)
            if n == 1:
                continue
            _add(self.gammas, (k, m), -e)
            self.number(product(TWO, PI), Fraction(e * (1 - n), 2))
            q = rational_value(m)
            self.raised(Int(n), num(k), e)
            if q is not None:
                self.number(Int(n), e * (q - Fraction(1, 2)))
            else:
                self.number(Int(n), Fraction(-e, 2))
                self.number(Pow(Int(n), m), Fraction(e))
            for j in range(n):
                self.gamma(k / n, _times(_plus(m, Int(j)), num(Fraction(1, n))), e)

    def shown(self, e: Expr) -> tuple[int, int]:
        """How many gammas ``e`` shows, and how many lines in a denominator"""
        gammas = sum(isinstance(n, Apply) and n.fn == "Gamma" for _, n in e.walk())
        return gammas, 0 if gammas else sum(-n for n in self.lines.values() if n < 0)

    def shortest(self, s: Expr) -> tuple[Expr, tuple[int, int]]:
        """The product with ``z\\Gamma(z)`` and ``\frac{\\Gamma(z)}{z-1}`` as one gamma, and its
        :meth:`shown`. No other factors are there."""
        lines = dict(self.lines)
        sign, gammas, under = 1, 0, 0
        out: list[Expr] = [self.constant(), Pow(self.base(), s)]
        for (k, start), n in self.gammas.items():
            m = start
            gammas += abs(n)
            if abs(k) == 1 and n in (1, -1):
                m, turns = _absorbed(lines, k, m, n)
                sign *= turns
            z = neat(total(product(num(k), s), m))
            out.append(Pow(Apply("Gamma", (z,)), Int(n)) if n != 1 else Apply("Gamma", (z,)))
        for r, n in lines.items():
            under += max(-n, 0)
            out.append(Pow(neat(less(s, r)), Int(n)) if n != 1 else neat(less(s, r)))
        above = [e for e in out if not (isinstance(e, Pow) and _is_negative(e.exp))]
        below = [
            e.base if e.exp == Int(-1) else Pow(e.base, neat(minus(e.exp)))
            for e in out
            if isinstance(e, Pow) and _is_negative(e.exp)
        ]
        value = quotient(product(*above), product(*below))
        return tidy(value if sign > 0 else minus(value)), (gammas, under)

    def is_plain(self) -> bool:
        """Only ``c\\,B^s``"""
        return not self.gammas and not self.lines and not self.others and self.square == ZERO

    def constant(self) -> Expr:
        above: list[Expr] = []
        below: list[Expr] = []
        q = Fraction(self.sign)
        roots = Fraction(1)
        for b, n in self.numbers.items():
            p = rational_value(b)
            if p is not None and n.denominator in (1, 2):
                whole = n.numerator // n.denominator
                q *= p**whole
                roots *= p if n.denominator == 2 else 1
                continue
            (above if n > 0 else below).append(_powered(b, abs(n)))
        if roots != 1:
            above.append(root(num(roots)))
        return tidy(product(num(q), quotient(product(*above), product(*below))))

    def base(self) -> Expr:
        """``B``"""
        above: list[Expr] = []
        below: list[Expr] = []
        for b, k in self.scale.items():
            q = rational_value(k)
            if q is not None:
                (above if q > 0 else below).append(_powered(b, abs(q)))
            else:
                above.append(Pow(b, k))
        return tidy(quotient(product(*above), product(*below)))


def _is_negative(e: Expr) -> bool:
    q = rational_value(e)
    return q is not None and q < 0


def _absorbed(lines: dict[Expr, int], k: Slope, m: Expr, n: int) -> tuple[Expr, int]:
    """``m`` of the gamma that takes in the lines ``z``, ``z+1``, … or ``z-1``, ``z-2``, …,
    and the sign that comes out of ``m - s = -(s - m)``"""
    sign = 1
    for step_, use in ((1, n), (-1, -n)):
        while True:
            at = m if step_ > 0 else _plus(m, Int(-1))
            r = at if k < 0 else neat(minus(at))
            if lines.get(r, 0) * use <= 0:
                break
            _add(lines, r, -use)
            sign *= -1 if k < 0 else 1
            m = _plus(m, Int(step_))
    return m, sign


def _plus(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    return num(p + q) if p is not None and q is not None else neat(total(a, b))


def _times(a: Expr, b: Expr) -> Expr:
    p, q = rational_value(a), rational_value(b)
    return num(p * q) if p is not None and q is not None else neat(product(a, b))


def _powered(b: Expr, n: Fraction) -> Expr:
    if n == 1:
        return b
    if n.denominator == 1:
        return Pow(b, Int(int(n)))
    if n.denominator == 2:
        inner = root(b)
        whole = n.numerator // 2
        return inner if whole == 0 else product(Pow(b, Int(whole)) if whole > 1 else b, inner)
    return Pow(b, num(n))


def _add[K, N: (int, Fraction)](table: dict[K, N], key: K, n: N) -> None:
    new = table.get(key, type(n)(0)) + n
    if new == 0:
        table.pop(key, None)
    else:
        table[key] = new


def _primes(q: Fraction) -> Iterator[tuple[int, int]]:
    for whole, sign in ((q.numerator, 1), (q.denominator, -1)):
        n, p = whole, 2
        while n > 1:
            if p * p > n or p > 1000:
                p = n
            k = 0
            while n % p == 0:
                n //= p
                k += 1
            if k:
                yield p, sign * k
            p += 1


def parted(m: Expr) -> tuple[int, Expr]:
    """The whole number in ``m``, and the rest: 2 and ``a + \\frac12`` for ``a + \\frac52``"""
    q = rational_value(m)
    if q is not None:
        whole = q.numerator // q.denominator
        return whole, num(q - whole)
    if not isinstance(m, Add):
        return 0, m
    free = sum((v for t in m.terms if (v := rational_value(t)) is not None), Fraction(0))
    whole = free.numerator // free.denominator
    return whole, neat(less(m, Int(whole)))


# -- reading ---------------------------------------------------------------------------------------
def read_form(w: Work, e: Expr) -> Form | None:
    """``None`` when a factor is of another kind"""
    out = Form()
    try:
        return out if _read(w, e, out, 1) else None
    except (ValueError, ZeroDivisionError):
        return None


def _read(w: Work, e: Expr, out: Form, n: int) -> bool:
    if w.s not in free_letters(e):
        out.number(e, Fraction(n))
        return True
    if isinstance(e, Neg):
        out.number(Int(-1), Fraction(n))
        return _read(w, e.arg, out, n)
    if isinstance(e, Mul):
        return all(_read(w, x, out, n) for x in e.factors)
    if isinstance(e, Frac):
        return _read(w, e.num, out, n) and _read(w, e.den, out, -n)
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1:
            return _read(w, e.base, out, n * int(k))
        return w.s not in free_letters(e.base) and _exponential(w, e.base, e.exp, out, n)
    if isinstance(e, Root):
        q = rational_value(e.index)
        return (
            q is not None
            and isinstance(e.radicand, Pow)
            and w.s not in free_letters(e.radicand.base)
            and _exponential(w, e.radicand.base, neat(quotient(e.radicand.exp, e.index)), out, n)
        )
    if isinstance(e, Apply):
        return _call(w, e, out, n)
    if isinstance(e, Derivative):  # F'(s)
        inner = e.expr
        if e.var != w.s or not isinstance(inner, Apply) or inner.is_known or inner.args != (w.s,):
            return False
        _add(out.others, Name(inner.fn, Fraction(1), ZERO, e.order), n)
        return True
    return _sum(w, e, out, n)


def _exponential(w: Work, b: Expr, u: Expr, out: Form, n: int) -> bool:
    found = line(u, w.s)
    if found is not None:
        k, m = found
        out.raised(b, k, n)
        if m != ZERO:
            q = rational_value(m)
            if q is not None:
                out.number(b, q * n)
            else:
                out.number(Pow(b, m), Fraction(n))
        return True
    if b != E:
        return False
    # e^{cs^2 + ks + m}
    from incal.solvers.mellin.common import at  # noqa: PLC0415 - only here

    m, one, two = (neat(at(u, w.s, Int(j))) for j in (0, 1, 2))
    c = neat(quotient(total(two, minus(product(TWO, one)), m), TWO))
    k = neat(less(less(one, m), c))
    again = total(product(c, Pow(w.s, TWO)), product(k, w.s), m)
    if w.s in free_letters(c) or w.s in free_letters(k) or neat(less(u, again)) != ZERO:
        return False
    out.square = neat(total(out.square, product(Int(n), c)))
    if k != ZERO:
        out.raised(E, k, n)
    if m != ZERO:
        out.number(Pow(E, m), Fraction(n))
    return True


def _call(w: Work, e: Apply, out: Form, n: int) -> bool:
    if len(e.args) != 1:
        return False
    if e.fn in ("sin", "cos", "tan", "cot"):
        return _wave(w, e, out, n)
    found = line(e.args[0], w.s)
    if found is None:
        return False
    k = rational_value(found[0])
    if k is None:
        return False
    m = found[1]
    if e.fn == "Gamma":
        out.gamma(k, m, n)
    elif e.fn == "zeta":
        _add(out.others, ("zeta", k, m), n)
    elif e.fn == "exp":
        return _exponential(w, E, e.args[0], out, n)
    elif not e.is_known:
        _add(out.others, Name(e.fn, k, m), n)
    else:
        return False
    return True


def _wave(w: Work, e: Apply, out: Form, n: int) -> bool:
    found = line(e.args[0], w.s)
    if found is None:
        return False
    theta, phi = found
    k, m = rational_value(neat(quotient(theta, PI))), rational_value(neat(quotient(phi, PI)))
    half = Fraction(1, 2)
    if k is None or m is None:
        if e.fn == "cos":
            phi = neat(total(phi, quotient(PI, TWO)))
        elif e.fn != "sin":
            return False
        if w.side(theta) < 0:
            theta, phi = neat(minus(theta)), neat(minus(phi))
            out.number(Int(-1), Fraction(n))
        _add(out.others, Wave(theta, phi), n)
        return True
    if e.fn in ("sin", "tan", "cot"):
        out.sine(k, num(m), -n if e.fn == "cot" else n)
    if e.fn in ("cos", "tan", "cot"):
        out.sine(k, num(m + half), -n if e.fn == "tan" else n)
    return True


def _sum(w: Work, e: Expr, out: Form, n: int) -> bool:
    if not isinstance(e, Add):
        if e == w.s:
            out.line(ONE, ZERO, n)
            return True
        return False
    found = line(e, w.s)
    if found is not None:
        out.line(found[0], found[1], n)
        return True
    return _gap(w, e, out, n) or _polynomial(w, e, out, n)


def _gap(w: Work, e: Add, out: Form, n: int) -> bool:
    """``c(1 - b^{ks+m})``"""
    if len(e.terms) != 2:
        return False
    free = [t for t in e.terms if w.s not in free_letters(t)]
    rest = [t for t in e.terms if w.s in free_letters(t)]
    if len(free) == 1:
        c, other = free[0], neat(minus(quotient(rest[0], free[0])))
    else:
        c, other = rest[0], neat(minus(quotient(rest[1], rest[0])))
    inner = read_form(w, other)
    if inner is None or inner.gammas or inner.lines or inner.others or inner.square != ZERO:
        return False
    front = inner.constant()
    if len(inner.scale) != 1 or inner.sign < 0:
        return False
    ((b, k),) = inner.scale.items()
    m = _log(front, b)
    if m is None:
        return False
    if rational_value(k) is None:
        return False
    out.gap(b, k, m, n)
    return _read(w, c, out, n)


def _log(c: Expr, b: Expr) -> Expr | None:
    """``m`` for ``c = b^m``"""
    if c == ONE:
        return ZERO
    table = Form()
    table.number(c)
    if table.sign < 0 or set(table.numbers) != {b}:
        return None
    return num(table.numbers[b])


def _polynomial(w: Work, e: Add, out: Form, n: int) -> bool:
    """A polynomial in ``s`` with real roots"""
    from incal.solvers.laplace.common import Work as LaplaceWork  # noqa: PLC0415
    from incal.solvers.laplace.fractions import read_fraction  # noqa: PLC0415

    found = read_fraction(LaplaceWork(w.x, w.s, w.ctx, w.conditions, needs=w.needs), Frac(ONE, e))
    if found is None or len(found.top) != 1 or any(x.gamma is not None for x in found.factors):
        return False
    out.number(quotient(found.lead, found.top[0]), Fraction(n))
    for x in found.factors:
        _add(out.lines, neat(x.at), n * x.times)
    return True


def letters_of(form: Form) -> list[str]:
    return sorted({k.name for k in form.others if isinstance(k, Name)})


__all__ = ["Form", "Gap", "Name", "Place", "Wave", "letters_of", "parted", "read_form"]
