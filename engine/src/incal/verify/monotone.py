r"""Inequalities without an outer monotone function (ADR-0017 §3, P4.6).

:func:`reduce_statement` rewrites each inequality ``L < R`` (also ``≤``,
``>``, ``≥``) of a statement whose side has an increasing or decreasing
function outside into a statement with the same real solutions without it:

* ``a^u ⋚ a^v`` ⇔ ``u ⋚ v`` for a base ``a > 1``, reversed for
  ``0 < a < 1`` (``a`` rational or ``e``);
* ``a^u ⋚ c`` for a number ``c > 0``: ``u ⋚ \log_a c`` (reversed for
  ``a < 1``); for ``c ≤ 0`` the positive ``a^u`` is above ``c`` wherever
  ``u`` is defined, and never below it;
* ``\log_a u ⋚ \log_a w`` ⇔ ``u ⋚ w`` with ``u > 0`` and ``w > 0``
  (reversed for ``a < 1``);
* ``\log_a u ⋚ c`` for a number ``c``: ``u ⋚ a^c`` with ``u > 0``
  (reversed for ``a < 1``);
* an odd root: ``\sqrt[n]{A} ⋚ B`` ⇔ ``A ⋚ B^n``;
* an even root: ``\sqrt[n]{A} < B`` ⇔ ``A ≥ 0``, ``B > 0`` and ``A < B^n``;
  ``\sqrt[n]{A} > B`` ⇔ ``A ≥ 0`` and ``B < 0``, or ``B ≥ 0`` and
  ``A > B^n`` (likewise ``≤`` and ``≥``); ``\sqrt[n]{A} ⋚ \sqrt[n]{C}`` ⇔
  ``A ⋚ C`` with ``A ≥ 0`` and ``C ≥ 0``;
* an absolute value: ``|u| < c`` ⇔ ``-c < u`` and ``u < c``; ``|u| > c`` ⇔
  ``u < -c`` or ``u > c`` (likewise ``≤`` and ``≥``), for any ``c``.

Each rule is a theorem about real numbers, with the conditions under which
the left side is defined kept on the right. The sign of a number (``c``, or
a base against 1) is read exactly for rationals and ``p + q\sqrt{d}``, else
at 50 digits (then the result is only ``numeric``). The statement that is
left is compared with the other one by the remaining certificates, mostly
:mod:`.signs`.
"""

from __future__ import annotations

from fractions import Fraction

from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Const,
    ConstKind,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.verify.signs import RELATIONS, number_sign

ORDER = {"lt": Lt, "le": Le, "gt": Gt, "ge": Ge}
_FLIP = {"lt": "gt", "le": "ge", "gt": "lt", "ge": "le"}
E = Const(ConstKind.E)
MAX_POWER = 64
"""Integer powers of a rational base up to this exponent are computed."""


def reduce_statement(s: Expr, x: Sym) -> tuple[Expr, bool] | None:
    """``s`` with each inequality rewritten without its outer monotone
    function (one layer), and whether a sign was read at 50 digits;
    ``None`` when no inequality of ``s`` has one."""
    return _Reducer(x).statement(s)


class _Reducer:
    def __init__(self, x: Sym) -> None:
        self.x = x
        self.numeric = False
        self.changed = False

    def statement(self, s: Expr) -> tuple[Expr, bool] | None:
        new = self._walk(s)
        return (new, self.numeric) if self.changed else None

    def _walk(self, s: Expr) -> Expr:
        if isinstance(s, (And, Or)):
            return type(s)(tuple(self._walk(i) for i in s.items))
        rel = RELATIONS.get(type(s))
        if rel in ORDER:
            assert isinstance(s, (Lt, Le, Gt, Ge))
            found = self._relation(rel, s.lhs, s.rhs)
            if found is None:
                found = self._relation(_FLIP[rel], s.rhs, s.lhs)
            if found is not None:
                self.changed = True
                return found
        return s

    def _relation(self, rel: str, left: Expr, right: Expr) -> Expr | None:
        """``left rel right`` without the outer function of ``left``."""
        x = self.x
        if left.free_of(x):
            return None
        for method in (self._power, self._logarithm, self._root, self._absolute):
            found = method(rel, left, right)
            if found is not None:
                return found
        return None

    # a^u ----------------------------------------------------------------------------
    def _power(self, rel: str, left: Expr, right: Expr) -> Expr | None:
        found = _power_parts(left)
        if found is None:
            return None
        base, u = found
        direction = self._direction(base)
        if direction is None:
            return None
        other = _power_parts(right)
        if other is not None and _same_number(other[0], base):
            return _relation(rel if direction > 0 else _FLIP[rel], u, other[1])
        if right.free_symbols():
            return None
        sign = self._sign(right)
        if sign is None:
            return None
        if sign > 0:
            return _relation(rel if direction > 0 else _FLIP[rel], u, _logarithm(base, right))
        # a positive number is above c ≤ 0, wherever it is defined
        if rel in ("gt", "ge"):
            return _defined(u, self.x)
        return In(self.x, EMPTY_SET)  # never below c

    # log_a u ------------------------------------------------------------------------
    def _logarithm(self, rel: str, left: Expr, right: Expr) -> Expr | None:
        found = _logarithm_parts(left)
        if found is None:
            return None
        base, u = found
        direction = self._direction(base)
        if direction is None:
            return None
        turned = rel if direction > 0 else _FLIP[rel]
        other = _logarithm_parts(right)
        if other is not None and _same_number(other[0], base):
            w = other[1]
            return And((_relation(turned, u, w), Gt(u, Int(0)), Gt(w, Int(0))))
        if right.free_symbols():
            return None
        return And((_relation(turned, u, _power(base, right)), Gt(u, Int(0))))

    # roots --------------------------------------------------------------------------
    def _root(self, rel: str, left: Expr, right: Expr) -> Expr | None:
        if not isinstance(left, Root):
            return None
        n = rational_value(left.index)
        if n is None or n.denominator != 1 or n < 2:
            return None
        index = int(n)
        a = left.radicand
        if isinstance(right, Root) and right.index == left.index:
            c = right.radicand
            if index % 2:
                return _relation(rel, a, c)
            return And((_relation(rel, a, c), Ge(a, Int(0)), Ge(c, Int(0))))
        power = _power_of(right, index)
        if index % 2:
            return _relation(rel, a, power)
        if rel in ("lt", "le"):
            strict = Gt(right, Int(0)) if rel == "lt" else Ge(right, Int(0))
            return And((Ge(a, Int(0)), strict, _relation(rel, a, power)))
        return Or(
            (
                And((Ge(a, Int(0)), Lt(right, Int(0)))),
                And((Ge(right, Int(0)), _relation(rel, a, power))),
            )
        )

    # |u| ----------------------------------------------------------------------------
    def _absolute(self, rel: str, left: Expr, right: Expr) -> Expr | None:
        if not (isinstance(left, Apply) and left.fn == "abs" and len(left.args) == 1):
            return None
        u = left.args[0]
        minus = _negative(right)
        if rel in ("lt", "le"):
            return And((_relation(rel, minus, u), _relation(rel, u, right)))
        return Or((_relation(_FLIP[rel], u, minus), _relation(rel, u, right)))

    # numbers ------------------------------------------------------------------------
    def _sign(self, c: Expr) -> int | None:
        found = number_sign(c)
        if found is None:
            return None
        self.numeric = self.numeric or found[1]
        return found[0]

    def _direction(self, base: Expr) -> int | None:
        """1 for a base above 1 (increasing), -1 for one in ``(0, 1)``."""
        if base == E:
            return 1
        q = rational_value(base)
        if q is None or q <= 0 or q == 1:
            return None
        return 1 if q > 1 else -1


def _relation(rel: str, a: Expr, b: Expr) -> Expr:
    return ORDER[rel](a, b)


def _power_parts(e: Expr) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``a^u`` or ``\\exp u`` with ``a`` a rational base or
    ``e`` (``u`` may be anything)."""
    if (
        isinstance(e, Pow)
        and not e.base.free_symbols()
        and (e.base == E or rational_value(e.base) is not None)
        and rational_value(e.exp) is None
    ):
        return e.base, e.exp
    if isinstance(e, Apply) and e.fn == "exp" and len(e.args) == 1:
        return E, e.args[0]
    return None


def _logarithm_parts(e: Expr) -> tuple[Expr, Expr] | None:
    """``(a, u)`` for ``\\ln u`` (``a = e``) or ``\\log_a u`` with a constant
    base."""
    if not isinstance(e, Apply):
        return None
    if e.fn == "ln" and len(e.args) == 1:
        return E, e.args[0]
    if e.fn == "log" and len(e.args) == 2 and not e.args[0].free_symbols():
        return e.args[0], e.args[1]
    return None


def _same_number(a: Expr, b: Expr) -> bool:
    if a == b:
        return True
    qa, qb = rational_value(a), rational_value(b)
    return qa is not None and qa == qb


def _logarithm(base: Expr, c: Expr) -> Expr:
    """``\\log_{base} c``, as an integer when ``c`` is a whole power of a
    rational base (or 1, or a power of ``e``)."""
    q = rational_value(c)
    if q == 1:
        return Int(0)
    if base == E:
        if c == E:
            return Int(1)
        if isinstance(c, Pow) and c.base == E and rational_value(c.exp) is not None:
            return c.exp
        return Apply("ln", (c,))
    b = rational_value(base)
    if b is not None and q is not None and q > 0:
        for k in range(1, MAX_POWER + 1):
            for sign in (1, -1):
                if b ** (sign * k) == q:
                    return _number(Fraction(sign * k))
    return Apply("log", (base, c))


def _power(base: Expr, c: Expr) -> Expr:
    """``base^c``, as a rational number for a rational base and a small
    integer ``c``."""
    k = rational_value(c)
    if k == 0:
        return Int(1)
    if k == 1:
        return base
    b = rational_value(base)
    if b is not None and k is not None and k.denominator == 1 and abs(k) <= MAX_POWER:
        return _number(b ** int(k))
    return Pow(base, c)


def _power_of(b: Expr, n: int) -> Expr:
    q = rational_value(b)
    if q is not None:
        return _number(q**n)
    return Pow(b, Int(n))


def _negative(c: Expr) -> Expr:
    q = rational_value(c)
    if q is not None:
        return _number(-q)
    return c.arg if isinstance(c, Neg) else Neg(c)


def _number(q: Fraction) -> Expr:
    from incal.ir.build import num  # noqa: PLC0415 - a small helper

    return num(q)


def _defined(u: Expr, x: Sym) -> Expr | None:
    """The statement "``u`` is defined" (its domain conditions), or ``None``
    when they are not known."""
    from incal.verify.relations import domain_conditions  # noqa: PLC0415 - circular

    conditions = domain_conditions(u, x)
    if conditions is None:
        return None
    if not conditions:
        return In(x, REALS)
    return conditions[0] if len(conditions) == 1 else And(conditions)


__all__ = ["ORDER", "reduce_statement"]
