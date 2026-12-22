r"""Linear equations whose numbers are real but not all rational
(``2x + \sqrt{3} = 5``, ``\pi - 2y = 1``, ``\sqrt{2}y + y = 1``): the steps
of :mod:`.isolate`, with each number kept as it is written.

The steps, each only when it changes something:

1. collect like terms on each side (``eq.simplify_sides``);
2. swap the sides when only the right one has the unknown
   (``eq.swap_sides``);
3. move the term with the unknown to the left (``eq.move_unknown``);
4. move the numbers to the right (``eq.move_number``);
5. divide by the coefficient (``eq.divide``): a real number whose sign is
   clear (exactly for a surd ``p + q\sqrt{d}``, else at 50 digits), so it
   is not 0;
6. a denominator ``p + q\sqrt{d}`` or ``q\sqrt{d}`` is rationalized: the
   top and the bottom are multiplied by its conjugate
   (``eq.rationalize``), then multiplied out (``eq.simplify_sides``).

When the unknown cancels, the numbers decide: written the same once
multiplied out, every real number is a solution; a difference with a
clear sign, none is.
"""

from __future__ import annotations

from fractions import Fraction

from incal.algebra.terms import expand, read_sum
from incal.core.rules import Context
from incal.core.steps import Derivation, Level
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import EMPTY_SET, REALS, Add, Eq, Expr, Frac, In, Int, Mul, Neg, Root, Sym
from incal.ir.normal import rational_value
from incal.solvers.equation.common import Steps, is_polynomial, one_fraction
from incal.solvers.integral.common import EXPANDED, PAREN, constant_coefficients
from incal.verify.signs import number_sign, surd


def solve_real_linear(goal: Eq, x: Sym, ctx: Context) -> Derivation | None:
    """Steps for ``a x + b = c x + d`` with real numbers ``a``, ``b``,
    ``c``, ``d`` that are not all rational, else ``None`` (rational ones
    are :func:`.isolate.solve_linear`'s)."""
    if any(s != x for s in goal.free_symbols()):
        return None
    if not (is_polynomial(goal.lhs, x) and is_polynomial(goal.rhs, x)):
        return None
    left, right = _coefficients(goal.lhs, x), _coefficients(goal.rhs, x)
    if left is None or right is None:
        return None
    (b, a), (d, c) = left, right
    if all(rational_value(v) is not None for v in (a, b, c, d)):
        return None
    if any(_sign(v) is None and not _is_zero(v) for v in (a, b, c, d)):
        return None  # a number that is not real, or too close to 0 to tell
    s = Steps(goal)
    collected = Eq(linear_side(a, b, x), linear_side(c, d, x))
    if collected != goal and not (is_collected(goal.lhs, x) and is_collected(goal.rhs, x)):
        s.go(collected, "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)
    if _is_zero(a) and not _is_zero(c):
        a, b, c, d = c, d, a, b
        s.go(
            Eq(linear_side(a, b, x), linear_side(c, d, x)),
            "eq.swap_sides",
            "eq-swap-sides",
            level=Level.MINOR,
        )
    if not _is_zero(c):
        a = expand(sub(a, c))
        moved, message = _moved(c)
        c = Int(0)
        s.go(
            Eq(linear_side(a, b, x), d),
            "eq.move_unknown",
            message,
            {"term": times_unknown(moved, x)},
        )
    if _is_zero(a):
        rest = expand(sub(b, d))
        if _is_zero(rest):
            s.go(In(x, REALS), "eq.identity", "eq-identity", {"x": x})
        elif _sign(rest) is not None:
            s.go(In(x, EMPTY_SET), "eq.contradiction", "eq-contradiction", {"x": x})
        else:
            return None
        return s.derivation()
    if _sign(a) is None:
        return None
    if not _is_zero(b):
        moved, message = _moved(b)
        d = expand(sub(d, b))
        s.go(Eq(times_unknown(a, x), d), "eq.move_number", message, {"term": moved})
    if rational_value(a) != 1:
        value, message, by = (Int(0), "eq-divide", a) if _is_zero(d) else _divided(d, a)
        s.go(Eq(x, value), "eq.divide", message, {"c": by})
        _rationalize(s, x, value)
    return s.derivation()


def _coefficients(side: Expr, x: Sym) -> tuple[Expr, Expr] | None:
    """The number and the coefficient of ``x`` of a side of degree at most 1."""
    found = constant_coefficients(side, x)
    if found is None or len(found) > 2:
        return None
    padded = [*found, Int(0), Int(0)]
    return padded[0], padded[1]


def _is_zero(e: Expr) -> bool:
    return rational_value(e) == 0


def _sign(e: Expr) -> int | None:
    """The sign of a real number when it is clearly not 0."""
    found = number_sign(e)
    if found is None or found[0] == 0:
        return None
    return found[0]


def is_collected(side: Expr, x: Sym) -> bool:
    """A side with nothing to collect: at most one term with ``x``, written
    ``x``, ``c x`` or ``\\frac{c x}{d}``, and numbers that do not combine."""
    terms = side.terms if isinstance(side, Add) else (side,)
    with_x = [t for t in terms if not t.free_of(x)]
    if len(with_x) > 1 or (with_x and not _monomial(with_x[0], x)):
        return False
    numbers = [t for t in terms if t.free_of(x)]
    return len(numbers) < 2 or len(read_sum(expand(add(*numbers)), EXPANDED)) == len(numbers)


def _monomial(t: Expr, x: Sym) -> bool:
    if t == x:
        return True
    if isinstance(t, Neg):
        return _monomial(t.arg, x)
    if isinstance(t, Frac):
        return t.den.free_of(x) and _monomial(t.num, x)
    if isinstance(t, Mul):
        rest = [f for f in t.factors if f != x]
        return len(rest) == len(t.factors) - 1 and all(f.free_of(x) for f in rest)
    return False


def times_unknown(a: Expr, x: Expr) -> Expr:
    """``a x``: ``x``, ``-x``, ``2x``, ``\\sqrt{2}x``, ``-\\sqrt{2}x``,
    ``\\left(\\sqrt{2} + 1\\right)x``."""
    q = rational_value(a)
    if q == 1:
        return x
    if q == -1:
        return Neg(x)
    if isinstance(a, Neg):
        return Neg(times_unknown(a.arg, x))
    return mul(a, x)


def linear_side(a: Expr, b: Expr, x: Sym) -> Expr:
    """``a x + b``, the term with ``x`` first."""
    if _is_zero(a):
        return b
    if _is_zero(b):
        return times_unknown(a, x)
    return add(times_unknown(a, x), b)


def _moved(e: Expr) -> tuple[Expr, str]:
    """What is subtracted from both sides to move ``e`` (or added, when
    ``e`` is negative), and the message."""
    if _sign(e) == -1:
        return expand(neg(e)), "eq-add"
    return e, "eq-subtract"


def _divided(d: Expr, a: Expr) -> tuple[Expr, str, Expr]:
    """``d`` divided by ``a``: the value, the message and the number named
    in it. A rational ``a`` gives the value worked out (a fraction ``a`` is
    multiplied by its reciprocal, as in :mod:`.isolate`); so does a
    fraction ``\\frac{p}{q}`` of other numbers (times ``\\frac{q}{p}``);
    another number gives ``\\frac{d}{a}``, the minus sign of ``a = -b`` moved
    to the top."""
    q = rational_value(a)
    if q is not None:
        reciprocal = Fraction(1) / q
        value = one_fraction(expand(mul(num(reciprocal), d)))
        if q.denominator == 1 and q != -1:
            return value, "eq-divide", num(q)
        return value, "eq-multiply", num(reciprocal)
    negative = isinstance(a, Neg)
    b = a.arg if isinstance(a, Neg) else a
    top = expand(neg(d)) if negative else d
    if isinstance(b, Frac):
        by: Expr = b.den if rational_value(b.num) == 1 else Frac(b.den, b.num)
        value = _over(expand(mul(bracketed(top), b.den)), b.num)
        return value, "eq-multiply", Neg(by) if negative else by
    return _over(top, b), "eq-divide", a


def _over(top: Expr, bottom: Expr) -> Expr:
    """``\\frac{top}{bottom}``: worked out over a rational ``bottom``, and
    ``-\\frac{4}{\\sqrt{2}}`` rather than ``\\frac{-4}{\\sqrt{2}}``."""
    if rational_value(bottom) is not None:
        return one_fraction(expand(Frac(top, bottom)))
    if not isinstance(top, Add) and _sign(top) == -1:
        return Neg(Frac(expand(neg(top)), bottom))
    return Frac(top, bottom)


def _rationalize(s: Steps, x: Sym, value: Expr) -> None:
    """``x = \\frac{n}{p + q\\sqrt{d}}`` (or minus such a fraction): the top
    and the bottom times the conjugate, then multiplied out; nothing when
    the denominator has no conjugate that makes it rational."""
    negative = isinstance(value, Neg)
    fraction = value.arg if isinstance(value, Neg) else value
    if not isinstance(fraction, Frac):
        return
    top, bottom = fraction.num, fraction.den
    conjugate = _conjugate(bottom)
    if conjugate is None:
        return
    times = conjugate if rational_value(top) == 1 else mul(bracketed(top), bracketed(conjugate))
    product = Mul((bracketed(bottom), bracketed(conjugate)))
    after: Expr = Frac(times, product)
    s.go(
        Eq(x, Neg(after) if negative else after),
        "eq.rationalize",
        "eq-rationalize",
        {"c": conjugate},
    )
    worked = one_fraction(expand(Frac(expand(times), expand(product))))
    if negative:
        worked = one_fraction(expand(neg(worked)))
    s.go(Eq(x, worked), "eq.simplify_sides", "eq-simplify-sides", level=Level.MINOR)


def bracketed(e: Expr) -> Expr:
    return Add(e.terms, PAREN) if isinstance(e, Add) else e


def _conjugate(a: Expr) -> Expr | None:
    """What a denominator ``p + q\\sqrt{d}`` (``p - q\\sqrt{d}``) or
    ``q\\sqrt{d}`` (``\\sqrt{d}``) is multiplied by to leave a rational
    number, or ``None``."""
    found = surd(a)
    if not isinstance(found, tuple):
        return None
    p, _, d = found
    if p == 0:
        conjugate: Expr = Root(num(d))
    elif isinstance(a, Add) and len(a.terms) == 2:
        conjugate = add(a.terms[0], expand(neg(a.terms[1])))
    else:
        return None
    product = rational_value(expand(mul(bracketed(a), bracketed(conjugate))))
    return conjugate if product else None
