r"""Equal functions on a set that is cut into pieces.

``|x - 3| = 3 - x`` holds for ``x \le 3`` and not for all ``x``, which values at a
few places may not show. A function made of powers, roots, logarithms, absolute
values and the like is the same formula between two neighbours of the numbers at
which one of its parts turns (:func:`turning_numbers`): the zeros of ``u`` in ``|u|``,
``\sqrt{u}`` and ``\ln u``, and those of ``1 - u^2`` for ``\arcsin u``. Two such functions
that agree close to one number of a piece agree on all of it, poles included. So
every piece is looked at by itself, and so is every number between two of them.
"""

from __future__ import annotations

import random
from collections.abc import Iterator, Sequence
from fractions import Fraction
from typing import Any, Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import num
from incal.ir.nodes import Apply, Claim, Eq, Expr, Root, Sym, Tuple
from incal.verify.check import equivalent, seed_for
from incal.verify.defined import Line, is_met, requirements, zeros
from incal.verify.power_series import ends_of, is_true
from incal.verify.real_values import Need, undefined_part
from incal.verify.series_functions import at_number, check_at

_DRAWS: Final = 16
"""So many numbers of a piece are tried, until enough have values."""
_SAMPLES: Final = 6
_FEWEST: Final = 3
_REACH: Final = 6
"""How far from its end a half-line is looked at, in sizes of the end."""
_PARTS: Final = 64
_TURN_AT_ZERO: Final = ("abs", "arccot")
_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def turning_numbers(f: Expr, x: Sym, where: Expr, holes: Sequence[Expr] = ()) -> list[Expr] | None:
    """The numbers at which ``f`` may turn into another formula; ``None``:
    not known. Poles are none of them."""
    out: list[Expr] = []
    for u in _turning_parts(f, x):
        here = zeros(u, x)
        if here is None:
            # no zeros on the set at all: \\sqrt{2 + \\sin x}
            if is_met(Need("not zero", u, "division"), x, where, holes) is not True:
                return None
            continue
        out += here
    return list(dict.fromkeys(out))


def _turning_parts(f: Expr, x: Sym) -> Iterator[Expr]:
    for need in requirements(f, x):
        if need.kind != "not zero":
            yield need.expr
    for _, n in f.walk():
        u: Expr | None = None
        if isinstance(n, Apply) and n.fn in _TURN_AT_ZERO:
            u = n.args[0]
        elif isinstance(n, Root):
            u = n.radicand
        if u is not None and not u.free_of(x):
            yield u


def _cut(
    functions: Sequence[Expr], x: Sym, where: Expr, holes: Sequence[Expr]
) -> tuple[Line, list[bool]] | None:
    """The numbers in order, and for each number and each piece in between
    whether it belongs to the set."""
    cuts = [*ends_of(where, x), *holes]
    for f in functions:
        found = turning_numbers(f, x, where, holes)
        if found is None:
            return None
        cuts += found
    line = Line.of(x, cuts)
    if line is None:
        return None
    inside: list[bool] = []
    for v in line.numbers():
        here = is_true(where, x, v)
        if here is None:
            return None
        inside.append(here and not any(is_true(Eq(x, h), x, v) for h in holes))
    return line, inside


def same_on(f: Expr, g: Expr, x: Sym, where: Expr, holes: Sequence[Expr] = ()) -> Verification:
    """``f = g`` for all ``x`` in the set ``where`` without the ``holes`` for
    which they have a value."""
    if f == g:
        return Verification(VStatus.PASSED, "identical")
    found = _cut((f, g), x, where, holes)
    if found is None:
        return Verification(VStatus.UNKNOWN, "the numbers where the formula changes")
    line, inside = found
    rng = random.Random(seed_for(f, g))
    worst, pieces = VStatus.PASSED, 0
    for i, v in enumerate(line.numbers()):
        if not inside[i]:
            continue
        pieces += 1
        if i % 2:
            looked = _at((v,), f, g, x, 1)
        else:
            looked = _at(_numbers_in(line, i // 2, rng), f, g, x, _FEWEST)
        if looked.status is VStatus.FAILED:
            return looked
        if looked.status is VStatus.UNKNOWN and i % 2 and _has_no_value((f, g), x, v):
            continue
        worst = min(worst, looked.status, key=_RANK.index)
    if not pieces:
        return Verification(VStatus.UNKNOWN, "no numbers in the set")
    return Verification(worst, f"values on every piece of the set ({pieces})")


def _at(numbers: Sequence[Expr], f: Expr, g: Expr, x: Sym, enough: int) -> Verification:
    agreed, status = 0, VStatus.PASSED
    for v in numbers:
        if _has_no_value((f, g), x, v):
            continue
        found = equivalent(at_number(f, {x: v}), at_number(g, {x: v}))
        if found.status is VStatus.FAILED:
            return found
        if found.status is VStatus.UNKNOWN:
            continue
        status = min(status, found.status, key=_RANK.index)
        agreed += 1
        if agreed == _SAMPLES:
            break
    if agreed < enough:
        return Verification(VStatus.UNKNOWN, "too few values on a piece of the set")
    return Verification(status, "values")


def _has_no_value(functions: Sequence[Expr], x: Sym, v: Expr) -> bool:
    return any(undefined_part(at_number(e, {x: v})) is not None for e in functions)


def _numbers_in(line: Line, i: int, rng: random.Random) -> list[Expr]:
    """Different numbers of the piece ``i``, all over it."""
    low, high = _ends(line, i)
    length = high - low
    parts = rng.sample(range(1, _PARTS), _DRAWS)
    with mpmath.workdps(_DIGITS):
        return [num(_near(low + length * k / _PARTS, length)) for k in parts]


_DIGITS: Final = 40


def _ends(line: Line, i: int) -> tuple[Any, Any]:
    if not line.values:
        return mpmath.mpf(-_REACH), mpmath.mpf(_REACH)
    if i == 0:
        high = line.values[0]
        return high - _REACH * max(1, abs(high)), high
    low = line.values[i - 1]
    if i == len(line.values):
        return low, low + _REACH * max(1, abs(low))
    return low, line.values[i]


def _near(v: Any, length: Any) -> Fraction:
    """A fraction with a power of 2 below the line, closer than the next of
    the numbers."""
    q = 1
    while abs(mpmath.nint(v * q) / q - v) > length / (4 * _PARTS):
        q *= 2
    return Fraction(int(mpmath.nint(v * q)), q)


def one_in_each(f: Expr, x: Sym, where: Expr, holes: Sequence[Expr] = ()) -> list[Expr] | None:
    """A number of the set in every piece on which ``f`` is one formula, and
    those between two pieces; none when the set is one piece. ``None``: not
    known."""
    found = _cut((f,), x, where, holes)
    if found is None:
        return None
    line, inside = found
    numbers = line.numbers()
    kept = [v for v, here in zip(numbers, inside, strict=True) if here]
    return [] if sum(inside[::2]) < 2 else kept


def is_cut_off(f: Expr, series: Expr, x: Sym, where: Expr, whole: Expr) -> bool:
    """``where`` is the part of ``whole``, on which the series converges, that
    has its value: ``x \\le 1`` for ``|x-1|e^x`` and the series of ``(1-x)e^x``. On
    every other piece the function has another value, or none."""
    inner = _cut((f,), x, where, ())
    outer = _cut((f,), x, whole, ())
    if inner is None or outer is None:
        return False
    line = Line.of(x, [*inner[0].cuts, *outer[0].cuts])
    if line is None:
        return False
    for v in line.numbers():
        said, converges = is_true(where, x, v), is_true(whole, x, v)
        if said is None or converges is None or (said and not converges):
            return False
        if said or not converges or _has_no_value((f,), x, v):
            continue
        if check_at(f, series, [{x: v}]).status is not VStatus.FAILED:
            return False
    return True


def differs_on_a_piece(
    answer: Expr, f: Expr, x: Sym, where: Expr, holes: Sequence[Expr] = ()
) -> bool:
    """The function is another one on some piece of the set: ``\\operatorname{arccot}
    x`` jumps at 0, and its series at 1 does not."""
    said = answer.items[0] if isinstance(answer, Tuple) else answer
    if not isinstance(said, Claim) or said.kind != "expansion":
        return False
    for v in one_in_each(f, x, where, holes) or ():
        if check_at(f, said.items[1], [{x: v}]).status is VStatus.FAILED:
            return True
    return False


__all__ = ["differs_on_a_piece", "is_cut_off", "one_in_each", "same_on", "turning_numbers"]
