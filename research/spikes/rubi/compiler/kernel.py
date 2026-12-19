"""A tiny Mathematica-like evaluation kernel on :class:`mma.Ex` trees.

Rubi's rules assume Mathematica's *automatic* evaluation: ``Plus`` and
``Times`` are flat and orderless, numbers fold, like terms and equal bases
combine, ``Sqrt[8]`` is ``2 Sqrt[2]``. incal's IR never simplifies
automatically (ADR-0004), so the compiled rules work on this kernel form and
convert to and from incal IR at the boundary (:func:`from_ir`,
:func:`to_ir`). The canonical order here approximates Mathematica's
(numbers, then symbols alphabetically, then compound expressions; terms of
a sum ordered by their non-numeric part).
"""

from __future__ import annotations

import functools
import math
import random
from collections.abc import Callable, Iterable
from fractions import Fraction

import mpmath

from mma import Ex, Str, fullform

F = Fraction
ZERO = F(0)
ONE = F(1)
MONE = F(-1)
HALF = F(1, 2)


class Indeterminate(ArithmeticError):
    pass


def is_num(e: object) -> bool:
    return isinstance(e, Fraction)


def is_int(e: object) -> bool:
    return isinstance(e, Fraction) and e.denominator == 1


def head(e: object) -> object:
    if isinstance(e, Ex):
        return e.h
    if isinstance(e, Fraction):
        return "Integer" if e.denominator == 1 else "Rational"
    if isinstance(e, Str):
        return "String"
    return "Symbol"


# -- ordering ------------------------------------------------------------------------
@functools.lru_cache(maxsize=200_000)
def sort_key(e: object) -> tuple[object, ...]:
    if isinstance(e, Fraction):
        return (0, e, "")
    if isinstance(e, str):
        return (2, 0, e.lower() + "\x00" + e.swapcase())
    if isinstance(e, Ex) and e.h == "Times":
        rest = [a for a in e.args if not is_num(a)]
        if len(rest) == 1:
            k = sort_key(rest[0])
            return (k[0], k[1], k[2] + "\x01")
        return (3, len(rest), fullform(Ex("Times", tuple(rest))))
    if isinstance(e, Ex) and e.h == "Power":
        k = sort_key(e.args[0])
        if k[0] == 0:
            return (1, 0, fullform(e))
        if k[0] == 2:
            return (2, 1, k[2] + "^" + fullform(e.args[1]))
        return (3, 1, fullform(e))
    return (3, 0, fullform(e))


def _sorted(items: Iterable[object]) -> tuple[object, ...]:
    return tuple(sorted(items, key=sort_key))


# -- arithmetic ------------------------------------------------------------------------
def coef_rest(e: object) -> tuple[Fraction, object]:
    """``e = c * rest`` with ``c`` the numeric factor."""
    if is_num(e):
        return e, ONE  # type: ignore[return-value]
    if isinstance(e, Ex) and e.h == "Times" and is_num(e.args[0]):
        rest = e.args[1:]
        return e.args[0], (rest[0] if len(rest) == 1 else Ex("Times", rest))  # type: ignore[return-value]
    return ONE, e


def plus(*args: object) -> object:
    flat: list[object] = []
    for a in args:
        if isinstance(a, Ex) and a.h == "Plus":
            flat.extend(a.args)
        else:
            flat.append(a)
    num = ZERO
    terms: dict[object, Fraction] = {}
    order: list[object] = []
    for a in flat:
        if is_num(a):
            num += a  # type: ignore[operator]
            continue
        c, r = coef_rest(a)
        if r in terms:
            terms[r] += c
        else:
            terms[r] = c
            order.append(r)
    out: list[object] = []
    for r in _sorted(order):
        c = terms[r]
        if c == 0:
            continue
        out.append(r if c == 1 else times(c, r))
    if num != 0:
        out.insert(0, num)
    if not out:
        return ZERO
    if len(out) == 1:
        return out[0]
    return Ex("Plus", tuple(out))


def _base_exp(e: object) -> tuple[object, object]:
    if isinstance(e, Ex) and e.h == "Power":
        return e.args[0], e.args[1]
    return e, ONE


def times(*args: object) -> object:
    flat: list[object] = []
    for a in args:
        if isinstance(a, Ex) and a.h == "Times":
            flat.extend(a.args)
        else:
            flat.append(a)
    for _ in range(4):
        num = ONE
        bases: dict[object, list[object]] = {}
        order: list[object] = []
        orig: dict[object, object] = {}
        for a in flat:
            if is_num(a):
                num *= a  # type: ignore[operator]
                continue
            b, x = _base_exp(a)
            if b in bases:
                bases[b].append(x)
            else:
                bases[b] = [x]
                orig[b] = a
                order.append(b)
        if num == 0:
            if any(isinstance(b, str) and b == "ComplexInfinity" for b in order):
                raise Indeterminate("0*ComplexInfinity")
            return ZERO
        again: list[object] = []
        rest: list[object] = []
        changed = False
        for b in order:
            xs = bases[b]
            if len(xs) == 1:
                p = orig[b]
            else:
                p = power(b, plus(*xs))
                changed = True
            if isinstance(p, Ex) and p.h == "Times":
                again.extend(p.args)
                changed = True
            elif is_num(p):
                num *= p  # type: ignore[operator]
            else:
                rest.append(p)
        num, rest = _numeric_radicals(num, rest)
        if not changed:
            break
        flat = [num, *rest, *again]
    if num == 0:
        return ZERO
    out = list(_sorted(rest))
    if num != 1 or not out:
        out.insert(0, num)
    if len(out) == 1:
        return out[0]
    return Ex("Times", tuple(out))


def _numeric_radicals(num: Fraction, rest: list[object]) -> tuple[Fraction, list[object]]:
    """``2/Sqrt[2] → Sqrt[2]``, ``Sqrt[2]/2 → 1/Sqrt[2]`` (Mathematica's
    normalization of rational multiples of radicals)."""
    out: list[object] = []
    for p in rest:
        if isinstance(p, Ex) and p.h == "Power" and is_int(p.args[0]) and is_num(p.args[1]) and p.args[0] > 1:
            b = int(p.args[0])  # type: ignore[arg-type]
            r: Fraction = p.args[1]  # type: ignore[assignment]
            while r < 0 and num.numerator % b == 0:
                num /= b
                r += 1
            while r > 0 and num.denominator % b == 0:
                num *= b
                r -= 1
            if r == 0:
                continue
            out.append(Ex("Power", (p.args[0], r)))
        else:
            out.append(p)
    return num, out


def _int_root(n: int, q: int) -> tuple[int, int]:
    """``n = a^q * b`` with ``b`` free of q-th powers (trial division)."""
    a, b = 1, 1
    m = n
    p = 2
    while p * p <= m and p < 20000:
        k = 0
        while m % p == 0:
            m //= p
            k += 1
        if k:
            a *= p ** (k // q)
            b *= p ** (k % q)
        p += 1
    # m is 1, a prime, or has large factors
    r = round(m ** (1 / q)) if m < 10**30 else 0
    for cand in (r - 1, r, r + 1):
        if cand > 1 and cand**q == m:
            return a * cand, b
    return a, b * m


def _rational_power(n: Fraction, r: Fraction) -> object:
    """``n^r`` for rationals, ``r`` not an integer."""
    if n == 0:
        if r > 0:
            return ZERO
        raise Indeterminate("0^negative")
    if n == 1:
        return ONE
    if n < 0:
        if n == -1:
            if r.denominator == 2:
                return times(power("I", F(r.numerator)))
            # (-1)^r with r in (-1, 1]
            rr = r - 2 * math.floor((r + 1) / 2)
            if rr <= -1:
                rr += 2
            return Ex("Power", (MONE, rr)) if rr != 1 else MONE
        return times(_rational_power(MONE, r), _rational_power(-n, r))
    if n.denominator != 1:
        return times(_rational_power(F(n.numerator), r), _rational_power(F(n.denominator), -r))
    k = math.floor(r)
    f = r - k
    out: list[object] = [n**k] if k else []
    p, q = f.numerator, f.denominator
    base = int(n) ** p
    if base > 10**60:
        return times(*out, Ex("Power", (n, f)))
    a, b = _int_root(base, q)
    out.append(F(a))
    if b != 1:
        # b^(1/q) with b q-th-power free; write as b'^(p'/q) when b is a power of n's radical
        out.append(Ex("Power", (F(b), F(1, q))))
    return times(*out)


def power(b: object, x: object) -> object:
    if x == ZERO:
        if b == ZERO:
            raise Indeterminate("0^0")
        return ONE
    if x == ONE:
        return b
    if b == ONE:
        return ONE
    if is_num(b) and is_num(x):
        if x.denominator == 1:  # type: ignore[union-attr]
            if b == 0 and x < 0:  # type: ignore[operator]
                raise Indeterminate("1/0")
            return b**int(x)  # type: ignore[operator, arg-type]
        return _rational_power(b, x)  # type: ignore[arg-type]
    if b == "I" and is_int(x):
        k = int(x) % 4  # type: ignore[arg-type]
        return [ONE, "I", MONE, Ex("Times", (MONE, "I"))][k]
    if b == "E" and isinstance(x, Ex) and x.h == "Log" and len(x.args) == 1:
        return x.args[0]
    if isinstance(b, Ex) and b.h == "Power":
        b0, e1 = b.args
        if is_int(x) or (is_num(e1) and -1 < e1 <= 1):  # type: ignore[operator]
            return power(b0, times(e1, x))
    if isinstance(b, Ex) and b.h == "Times":
        if is_int(x):
            return times(*(power(f, x) for f in b.args))
        c = b.args[0]
        if is_num(c) and c != MONE:
            rest = times(*b.args[1:])
            if c > 0:  # type: ignore[operator]
                return times(power(c, x), power(rest, x))
            return times(power(-c, x), power(times(MONE, rest), x))  # type: ignore[operator]
    if b == ZERO:
        if is_num(x) and x > 0:  # type: ignore[operator]
            return ZERO
    return Ex("Power", (b, x))


def neg(e: object) -> object:
    return times(MONE, e)


def div(a: object, b: object) -> object:
    return times(a, power(b, MONE))


def sub(a: object, b: object) -> object:
    return plus(a, neg(b))


# -- structural helpers ----------------------------------------------------------------
def free_of(e: object, x: object) -> bool:
    if e == x:
        return False
    if isinstance(e, Ex):
        return free_of(e.h, x) and all(free_of(a, x) for a in e.args)
    return True


def leaf_count(e: object) -> int:
    if isinstance(e, Ex):
        return leaf_count(e.h) + sum(leaf_count(a) for a in e.args)
    if isinstance(e, Fraction) and e.denominator != 1:
        return 3
    return 1


def replace_all(e: object, rules: dict[object, object]) -> object:
    """Structural replacement (no evaluation)."""
    if e in rules:
        return rules[e]
    if isinstance(e, Ex):
        return Ex(replace_all(e.h, rules), tuple(replace_all(a, rules) for a in e.args))
    return e


def symbols(e: object, out: set[str] | None = None) -> set[str]:
    out = set() if out is None else out
    if isinstance(e, str):
        if e not in CONSTANTS:
            out.add(e)
    elif isinstance(e, Ex):
        if not isinstance(e.h, str):
            symbols(e.h, out)
        for a in e.args:
            symbols(a, out)
    return out


CONSTANTS = {"Pi", "E", "I", "True", "False", "Null", "ComplexInfinity"}


# -- re-evaluation ------------------------------------------------------------------------
Builtin = Callable[..., object]
BUILTINS: dict[str, Builtin] = {}


def builtin(name: str) -> Callable[[Builtin], Builtin]:
    def deco(fn: Builtin) -> Builtin:
        BUILTINS[name] = fn
        return fn

    return deco


def reval(e: object) -> object:
    """Evaluate a tree whose leaves are already evaluated (bottom-up)."""
    if not isinstance(e, Ex):
        return e
    h = e.h if isinstance(e.h, str) else reval(e.h)
    args = tuple(reval(a) for a in e.args)
    return apply(h, args)


def apply(h: object, args: tuple[object, ...]) -> object:
    if h == "Plus":
        return plus(*args)
    if h == "Times":
        return times(*args)
    if h == "Power":
        if len(args) != 2:
            return Ex("Power", args)
        return power(*args)
    if isinstance(h, str):
        fn = BUILTINS.get(h)
        if fn is not None:
            out = fn(*args)
            if out is not NotImplemented:
                return out
    return Ex(h, args)


@builtin("Sqrt")
def _sqrt(u: object) -> object:
    return power(u, HALF)


@builtin("Exp")
def _exp(u: object) -> object:
    return power("E", u)


@builtin("Log")
def _log(*a: object) -> object:
    if len(a) == 2:
        return div(_log(a[1]), _log(a[0]))
    (u,) = a
    if u == ONE:
        return ZERO
    if u == "E":
        return ONE
    if isinstance(u, Ex) and u.h == "Power" and u.args[0] == "E" and is_num(u.args[1]):
        return u.args[1]
    return NotImplemented


@builtin("Subtract")
def _subtract(a: object, b: object) -> object:
    return sub(a, b)


# -- numeric values -------------------------------------------------------------------------
_MPF: dict[str, Callable[..., object]] = {
    "Sin": mpmath.sin, "Cos": mpmath.cos, "Tan": mpmath.tan, "Cot": mpmath.cot,
    "Sec": mpmath.sec, "Csc": mpmath.csc, "Sinh": mpmath.sinh, "Cosh": mpmath.cosh,
    "Tanh": mpmath.tanh, "Coth": mpmath.coth, "Sech": mpmath.sech, "Csch": mpmath.csch,
    "ArcSin": mpmath.asin, "ArcCos": mpmath.acos, "ArcTan": mpmath.atan,
    "ArcSinh": mpmath.asinh, "ArcCosh": mpmath.acosh, "ArcTanh": mpmath.atanh,
    "Log": mpmath.log, "Exp": mpmath.exp, "Abs": abs,
    "ArcCot": lambda z: mpmath.atan(1 / z), "ArcCoth": lambda z: mpmath.atanh(1 / z),
}


def nvalue(e: object, env: dict[str, object] | None = None) -> mpmath.mpc:
    """Numeric value (mpmath, complex) with symbols from ``env``."""
    if isinstance(e, Fraction):
        return mpmath.mpf(e.numerator) / e.denominator
    if isinstance(e, str):
        if e == "Pi":
            return mpmath.pi
        if e == "E":
            return mpmath.e
        if e == "I":
            return mpmath.mpc(0, 1)
        if env is not None and e in env:
            return env[e]  # type: ignore[return-value]
        raise ValueError(f"symbol {e}")
    if isinstance(e, Ex):
        h = e.h
        if h == "Plus":
            return mpmath.fsum(nvalue(a, env) for a in e.args)
        if h == "Times":
            v = mpmath.mpf(1)
            for a in e.args:
                v *= nvalue(a, env)
            return v
        if h == "Power":
            b, x = nvalue(e.args[0], env), nvalue(e.args[1], env)
            if b == 0:
                if mpmath.re(x) > 0:
                    return mpmath.mpf(0)
                raise ValueError("0^-")
            return mpmath.power(b, x)
        if isinstance(h, str) and h in _MPF and len(e.args) == 1:
            return _MPF[h](nvalue(e.args[0], env))  # type: ignore[return-value]
    raise ValueError(f"no numeric value for {fullform(e)[:80]}")


def is_numeric(e: object) -> bool:
    """No free symbols (Mathematica's NumericQ, roughly)."""
    return not symbols(e)


_ENVS: list[dict[str, object]] = []


def _envs(names: set[str]) -> list[dict[str, object]]:
    rng = random.Random(20261219)
    out = []
    for _ in range(3):
        out.append({n: mpmath.mpf(rng.randint(5, 29)) / rng.randint(3, 11) for n in sorted(names)})
    return out


def possible_zero(e: object) -> bool:
    """Mathematica's PossibleZeroQ, numerically: zero at three seeded points
    (symbols drawn positive, as Rubi's syntactic positivity assumes)."""
    if is_num(e):
        return e == 0
    names = symbols(e)
    with mpmath.workdps(40):
        try:
            for env in _envs(names):
                v = nvalue(e, env)
                if abs(v) > mpmath.mpf(10) ** -25 * (1 + _scale(e, env)):
                    return False
        except (ValueError, ZeroDivisionError, OverflowError):
            return False
    return True


def _scale(e: object, env: dict[str, object]) -> mpmath.mpf:
    if isinstance(e, Ex) and e.h == "Plus":
        try:
            return max(abs(nvalue(a, env)) for a in e.args)
        except (ValueError, ZeroDivisionError):
            return mpmath.mpf(1)
    return mpmath.mpf(1)


def real_value(e: object) -> Fraction | float | None:
    """The real value of a numeric expression (exact when rational)."""
    if is_num(e):
        return e  # type: ignore[return-value]
    if not is_numeric(e):
        return None
    with mpmath.workdps(30):
        try:
            v = nvalue(e)
        except (ValueError, ZeroDivisionError, OverflowError):
            return None
        if abs(mpmath.im(v)) > mpmath.mpf(10) ** -25 * (1 + abs(v)):
            return None
        return float(mpmath.re(v))
