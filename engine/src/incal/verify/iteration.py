r"""Checking the steps of a named numerical method (ADR-0017 §9, P4.8c).

The steps of Newton's method, the secant method, a fixed-point iteration or
bisection state values: ``x_1 = 2 - \frac{2^3 - 2 \cdot 2 - 5}{3 \cdot 2^2
- 2}`` becomes ``x_1 = 2.1``, or ``x_2 \approx 2.094568`` when the value is
rounded. Such a step does not keep the solutions of an equation; it states
a number. It is checked as one, without knowing which method made it:

* **Value.** ``L = E`` becomes ``L = D`` or ``L \approx D`` with the same
  left side and right sides that are numbers (no letters): ``E ≡ D``
  (exactly, by the usual comparison) for ``=``; for ``\approx`` with ``D``
  written to ``k`` decimal places, interval arithmetic (outward rounding)
  puts ``E`` within ``\tfrac{1}{2} 10^{-k}`` of ``D``. An ``and`` of such
  statements is checked item by item.
* **Table.** A table lists the values of the statements before it: the
  cells after the first column, row by row, are the right sides of the
  ``and`` of statements before, in order (the first column counts the
  rows: ``0, 1, 2, …``).

The answer of a method is checked on its own (:mod:`.relations`, the
numerical-root certificate of ADR-0017 §7): one root within the rounding.
"""

from __future__ import annotations

from fractions import Fraction

from incal.core.steps import Verification, VStatus
from incal.ir.nodes import And, Approx, Dec, Eq, Expr, Int, Neg, Sym, Table, Tuple
from incal.ir.normal import rational_value
from incal.present.text import to_text
from incal.verify import intervals

_ANY = Sym("_")
"""The variable :func:`intervals.enclose` needs; the values have none."""


def value_step(before: Expr, after: Expr, unknowns: tuple[Sym, ...] = ()) -> Verification | None:
    """The certificate of a step between statements of values, or ``None``
    when the step is not one (another certificate decides it). A statement
    about one of the ``unknowns`` (``x = 2``) is left to the certificates
    of equations."""
    if isinstance(after, Table):
        return _table(before, after, unknowns)
    a, b = _items(before, unknowns), _items(after, unknowns)
    if a is None or b is None or len(a) != len(b):
        return None
    methods: list[str] = []
    statuses: list[VStatus] = []
    for p, q in zip(a, b, strict=True):
        found = _value(p, q)
        if found is None:
            return None
        if found.status is VStatus.FAILED:
            return found
        statuses.append(found.status)
        methods.append(found.method)
    worst = VStatus.NUMERIC if VStatus.NUMERIC in statuses else VStatus.PASSED
    return Verification(worst, "; ".join(dict.fromkeys(methods)))


def _items(s: Expr, unknowns: tuple[Sym, ...]) -> tuple[Expr, ...] | None:
    """The statements ``L = E`` (or ``L \\approx E``) of ``s``, alone, in an
    ``and`` or in a list, with numbers ``E``."""
    items: tuple[Expr, ...] = (s,)
    if isinstance(s, And) or (isinstance(s, Tuple) and "bare" in s.hints()):
        items = s.items
    for i in items:
        if not isinstance(i, (Eq, Approx)) or i.rhs.free_symbols() or i.lhs in unknowns:
            return None
    return items


def _value(p: Expr, q: Expr) -> Verification | None:
    assert isinstance(p, (Eq, Approx)) and isinstance(q, (Eq, Approx))
    if p.lhs != q.lhs:
        return None
    if p == q:
        return Verification(VStatus.PASSED, "the same value")
    if isinstance(p, Approx):
        return None  # a rounded value is not made exact again
    if isinstance(q, Eq):
        return _exact(p.rhs, q.rhs)
    return _rounding(p.rhs, q.rhs)


def _exact(e: Expr, d: Expr) -> Verification | None:
    a, b = rational_value(e), rational_value(d)
    if a is None or b is None:
        return None
    if a != b:
        return Verification(VStatus.FAILED, f"the value is {a}, not {b}")
    return Verification(VStatus.PASSED, "exact rational arithmetic")


def places_of(d: Expr) -> tuple[Fraction, int] | None:
    """A decimal ``D`` (``Dec``, or its negative) and its decimal places."""
    sign = 1
    if isinstance(d, Neg):
        sign, d = -1, d.arg
    if isinstance(d, Int):
        return Fraction(sign * d.value), 0
    if not isinstance(d, Dec):
        return None
    text = d.text
    places = len(text.split(".")[1]) if "." in text else 0
    return sign * Fraction(text), places


def _rounding(e: Expr, d: Expr) -> Verification | None:
    found = places_of(d)
    if found is None:
        return None
    value, places = found
    h = Fraction(1, 2 * 10**places)
    exact = rational_value(e)
    if exact is not None:
        if abs(exact - value) > h:
            return Verification(
                VStatus.FAILED, f"the value is not {to_text(d)} to {places} decimal places"
            )
        return Verification(VStatus.PASSED, "exact rational arithmetic, then rounding")
    try:
        with intervals.precision():
            bound = intervals.enclose(e, _ANY, intervals.point(Fraction(0)))
            if bound is None:
                return None
            lo, hi = intervals.point(value - h), intervals.point(value + h)
            inside = bool(bound.a >= lo.a and bound.b <= hi.b)
            outside = bool(bound.b < lo.a or bound.a > hi.b)
    except intervals.UnsupportedError:
        return None
    if outside:
        return Verification(
            VStatus.FAILED, f"the value is not {to_text(d)} to {places} decimal places"
        )
    if not inside:
        return None
    return Verification(
        VStatus.PASSED, f"interval arithmetic puts the value within {h} of the decimal"
    )


def _table(before: Expr, after: Table, unknowns: tuple[Sym, ...]) -> Verification | None:
    items = _items(before, unknowns)
    if items is None:
        return None
    cells = [c for row in after.rows for c in row[1:]]
    counts = [row[0] for row in after.rows]
    if counts != [Int(i) for i in range(len(after.rows))]:
        counts_from_one = [Int(i + 1) for i in range(len(after.rows))]
        if counts != counts_from_one:
            return None
    if len(cells) != len(items):
        return None
    for cell, item in zip(cells, items, strict=True):
        assert isinstance(item, (Eq, Approx))
        if cell != item.rhs:
            return Verification(VStatus.FAILED, "a cell of the table differs from its value")
    return Verification(VStatus.PASSED, "the table lists the values found")


__all__ = ["places_of", "value_step"]
