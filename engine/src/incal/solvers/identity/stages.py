r"""The rewriting stages of an identity proof (ADR-0018 §7).

Each stage rewrites a whole side once, as one step a reader can follow, and
returns its moves: none when it does not apply, several when there is a
choice (``\cos 2u`` is ``\cos^2 u - \sin^2 u``, ``2\cos^2 u - 1`` or ``1 -
2\sin^2 u``). Every move is an identity wherever the side is defined, so a
chain of moves can also be read backwards (the ``back`` message), which is
how a proof ends at the other side.

The stages, in the order :mod:`incal.solvers.identity.prove` runs them:

* ``id.values``: exact values of functions of numbers (``\cos\frac{\pi}{3}
  = \frac{1}{2}``);
* ``id.reduction``: shifts by multiples of ``\frac{\pi}{2}`` and negative
  angles (``\sin(\frac{\pi}{2} - x) = \cos x``, ``\cos(-x) = \cos x``);
* ``id.shift``: other shifts by the sum formulas with exact values
  (``\sin(x + \frac{\pi}{4})``);
* ``id.pythagorean``: two terms into one by ``\sin^2 u + \cos^2 u = 1`` and
  its relatives (``\sec^2 u - \tan^2 u = 1``, ``1 - \cos^2 u = \sin^2 u``);
* ``id.sin-cos``: ``\tan``, ``\cot``, ``\sec``, ``\csc`` in sines and cosines;
* ``id.double-angle`` and ``id.sum-angle``: multiple angles down to the
  smallest angle of the identity;
* ``id.one-fraction``, ``id.expand``, ``id.factor`` (only where a factor
  then cancels or a Pythagorean pair appears), ``id.cancel``,
  ``id.simplify``;
* at the end, as other branches: ``id.conjugate`` (``\frac{\sin x}{1 - \cos
  x}`` times ``\frac{1 + \cos x}{1 + \cos x}``) and ``id.substitute``
  (``\sin^2 u = 1 - \cos^2 u``, to leave one function).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from functools import reduce
from math import gcd, isqrt, lcm
from typing import Final

from incal.algebra.terms import Exponent, Options, Term, expand, normalize, read_sum, write_sum
from incal.algebra.values import evaluate
from incal.core.rules import Context
from incal.core.search import best
from incal.core.steps import Level, Param
from incal.ir.build import mul, num
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Meta,
    Mul,
    Neg,
    Pow,
    Sym,
    Tuple,
)
from incal.ir.normal import canonical_key, is_numeric

TRIG: Final = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})
PI: Final = Const(ConstKind.PI)
_COMBINE: Final = Options(combine=True)
MAX_PASSES: Final = 6


def tidy(e: Expr) -> Expr:
    """The display normal form: numbers folded, like terms and powers of
    equal bases merged (no trigonometric identity used)."""
    return normalize(e, _COMBINE)


def key(e: Expr) -> str:
    """Equal for sides that are the same once tidied."""
    return canonical_key(tidy(e))


def spread(e: Expr) -> Expr:
    r"""``e`` with a fraction over a number written as a sum of fractions over
    it, ``\frac{a + b}{2} \to \frac{a}{2} + \frac{b}{2}`` (the whole side or
    a term of it): the two ways of writing such a sum are the same."""
    terms = e.terms if isinstance(e, Add) else (e,)
    out: list[Expr] = []
    for t in terms:
        sign, u = (True, t.arg) if isinstance(t, Neg) else (False, t)
        if isinstance(u, Frac) and isinstance(u.num, Add) and is_numeric(u.den):
            parts = [Frac(p, u.den) for p in u.num.terms]
            out.extend(Neg(p) if sign else p for p in parts)
        else:
            out.append(t)
    return out[0] if len(out) == 1 else Add(tuple(out))


def meet_key(e: Expr) -> str:
    """Equal for sides that are the same once tidied, with fractions over a
    number split (:func:`spread`)."""
    return canonical_key(tidy(spread(tidy(e))))


@dataclass(frozen=True)
class Move:
    """One rewrite of a whole side."""

    after: Expr
    rule: str
    message: str
    back: str
    params: dict[str, Param] = field(default_factory=dict, compare=False)
    level: Level = Level.MAJOR
    optional: bool = False
    """The search also goes on from the form before the move."""


def listed(items: list[Expr]) -> Expr:
    """One formula, or several separated by commas (each once, in order)."""
    seen: list[Expr] = []
    for item in items:
        if item not in seen:
            seen.append(item)
    return seen[0] if len(seen) == 1 else Tuple(tuple(seen), Meta(hints=("bare",)))


def rewrite(e: Expr, f: Callable[[Expr], Expr | None]) -> Expr:
    """``e`` with ``f`` applied bottom-up (``None``: the node is kept)."""
    kids = e.children()
    if kids:
        new = tuple(rewrite(k, f) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    out = f(e)
    return e if out is None else out


# -- angles -----------------------------------------------------------------------------------
def angle_parts(arg: Expr, x: Sym) -> tuple[Fraction, Fraction] | None:
    """``(q, r)`` when ``arg = q x + r π`` with rational ``q`` and ``r``."""
    q = r = Fraction(0)
    for term in read_sum(arg):
        if not term.factors:
            if term.coef:
                return None
            continue
        if len(term.factors) != 1 or term.factors[0][1] != 1:
            return None
        base = term.factors[0][0]
        if base == x:
            q += term.coef
        elif base == PI:
            r += term.coef
        else:
            return None
    return q, r


def trig_atoms(e: Expr) -> list[Apply]:
    return [n for _, n in e.walk() if isinstance(n, Apply) and n.fn in TRIG and len(n.args) == 1]


def smallest_angle(exprs: tuple[Expr, ...], x: Sym) -> Fraction:
    """The greatest common divisor of the multiples of ``x`` in the
    arguments (``1`` when there are none)."""
    top, bottom = 0, 1
    for e in exprs:
        for n in trig_atoms(e):
            parts = angle_parts(n.args[0], x)
            if parts is not None and parts[0]:
                top = gcd(top, abs(parts[0].numerator))
                bottom = lcm(bottom, parts[0].denominator)
    return Fraction(top, bottom) if top else Fraction(1)


@dataclass(frozen=True)
class Setting:
    """The variable and the smallest angle ``w = unit · x`` of the identity."""

    x: Sym
    unit: Fraction
    ctx: Context

    def of(self, q: Fraction) -> Expr:
        """The angle ``q x``."""
        return self.x if q == 1 else tidy(mul(num(q), self.x))

    def multiple(self, arg: Expr) -> Fraction | None:
        """``m`` when ``arg = m w`` (no shift)."""
        parts = angle_parts(arg, self.x)
        if parts is None or parts[1] != 0 or parts[0] == 0:
            return None
        return parts[0] / self.unit


def _f(fn: str, u: Expr) -> Expr:
    return Apply(fn, (u,))


FN_POWER: Final = Meta(hints=("fn_power",))


def power(e: Expr, n: int) -> Expr:
    """``e^n`` (``\\sin^2 x`` for a function)."""
    return Pow(e, Int(n), FN_POWER) if isinstance(e, Apply) else Pow(e, Int(n))


def _sq(e: Expr) -> Expr:
    return power(e, 2)


# -- values and shifts --------------------------------------------------------------------------
def _has_trig(e: Expr) -> bool:
    return bool(trig_atoms(e))


def _value(n: Expr, ctx: Context) -> Expr | None:
    d = best(evaluate, n, ctx)
    if d is None or not d.steps or _has_trig(d.result):
        return None
    return d.result


def values_stage(e: Expr, s: Setting) -> list[Move]:
    found: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if isinstance(n, Apply) and n.fn in TRIG and not n.free_symbols():
            v = _value(n, s.ctx)
            if v is not None:
                found.append(Eq(n, v))
                return v
        return None

    after = rewrite(e, f)
    if not found:
        return []
    return [Move(after, "id.values", "id-values", "id-values-back", {"values": listed(found)})]


_SHIFT: Final = {
    "sin": ((1, "sin"), (1, "cos"), (-1, "sin"), (-1, "cos")),
    "cos": ((1, "cos"), (-1, "sin"), (-1, "cos"), (1, "sin")),
    "tan": ((1, "tan"), (-1, "cot"), (1, "tan"), (-1, "cot")),
    "cot": ((1, "cot"), (-1, "tan"), (1, "cot"), (-1, "tan")),
    "sec": ((1, "sec"), (-1, "csc"), (-1, "sec"), (1, "csc")),
    "csc": ((1, "csc"), (1, "sec"), (-1, "csc"), (-1, "sec")),
}
"""``f(v + n\\frac{π}{2})`` for ``n = 0, 1, 2, 3``: a sign and a function of ``v``."""
_ODD: Final = {"sin": -1, "cos": 1, "tan": -1, "cot": -1, "sec": 1, "csc": -1}
"""``f(-v) = ±f(v)``."""


def reduction_stage(e: Expr, s: Setting) -> list[Move]:
    found: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if not (isinstance(n, Apply) and n.fn in TRIG and len(n.args) == 1):
            return None
        parts = angle_parts(n.args[0], s.x)
        if parts is None or parts[0] == 0:
            return None
        q, r = parts
        if (r == 0 and q > 0) or (2 * r).denominator != 1:
            return None
        sign, fn = _SHIFT[n.fn][int(2 * r) % 4]
        if q < 0:
            sign *= _ODD[fn]
            q = -q
        out: Expr = _f(fn, s.of(q))
        if sign < 0:
            out = Neg(out)
        found.append(Eq(n, out))
        return out

    after = rewrite(e, f)
    if not found:
        return []
    return [
        Move(
            after,
            "id.reduction",
            "id-reduction",
            "id-reduction-back",
            {"identities": listed(found)},
        )
    ]


def shift_stage(e: Expr, s: Setting) -> list[Move]:
    """``\\sin(v + c)``, ``\\cos(v + c)``, ``\\tan(v + c)`` by the sum
    formulas when ``c`` is a multiple of π whose values are known."""
    found: list[Expr] = []
    failed = False

    def f(n: Expr) -> Expr | None:
        nonlocal failed
        if not (isinstance(n, Apply) and n.fn in ("sin", "cos", "tan") and len(n.args) == 1):
            return None
        parts = angle_parts(n.args[0], s.x)
        if parts is None or parts[0] == 0 or parts[1] == 0 or (2 * parts[1]).denominator == 1:
            return None
        v, c = s.of(parts[0]), tidy(mul(num(parts[1]), PI))
        values = {fn: _value(_f(fn, c), s.ctx) for fn in ("sin", "cos", "tan")}
        if n.fn == "tan":
            tc = values["tan"]
            if tc is None:
                failed = True
                return None
            out: Expr = Frac(Add((_f("tan", v), tc)), Add((Int(1), Neg(Mul((tc, _f("tan", v)))))))
        else:
            sc, cc = values["sin"], values["cos"]
            if sc is None or cc is None:
                failed = True
                return None
            if n.fn == "sin":
                out = Add((Mul((cc, _f("sin", v))), Mul((sc, _f("cos", v)))))
            else:
                out = Add((Mul((cc, _f("cos", v))), Neg(Mul((sc, _f("sin", v))))))
        out = tidy(out)
        found.append(Eq(n, out))
        return out

    after = rewrite(e, f)
    if failed or not found:
        return []
    return [Move(after, "id.shift", "id-shift", "id-shift-back", {"identities": listed(found)})]


# -- Pythagorean identities -----------------------------------------------------------------
_FAMILIES: Final = (("sin", "cos", 1), ("sec", "tan", -1), ("csc", "cot", -1))
"""``A^2 + s B^2 = 1``."""


def _squares(t: Term, fn: str) -> list[tuple[str, Expr, tuple[tuple[Expr, Exponent], ...]]]:
    out: list[tuple[str, Expr, tuple[tuple[Expr, Exponent], ...]]] = []
    for i, (b, e) in enumerate(t.factors):
        if isinstance(b, Apply) and b.fn == fn and len(b.args) == 1 and e == 2:
            out.append((canonical_key(b.args[0]), b.args[0], t.factors[:i] + t.factors[i + 1 :]))
    return out


def _rest_key(rest: tuple[tuple[Expr, Exponent], ...]) -> str:
    return Term(Fraction(1), rest).key()


def _instance(a: str, b: str, s: int, pattern: int, u: Expr) -> Expr:
    """The identity used, in the form a reader knows: ``(i)`` the sum of the
    squares, ``(ii)`` one minus ``A^2`` (``A^2`` minus one for
    ``\\sec``, ``\\csc``), ``(iii)`` one minus ``B^2`` (one plus for
    ``\\tan``, ``\\cot``)."""
    sa, sb = _sq(_f(a, u)), _sq(_f(b, u))
    one = Int(1)
    if pattern == 1:
        return Eq(Add((sa, sb)) if s > 0 else Add((sa, Neg(sb))), one)
    if pattern == 2:
        return Eq(Add((one, Neg(sa))), sb) if s > 0 else Eq(Add((sa, Neg(one))), sb)
    return Eq(Add((one, Neg(sb))), sa) if s > 0 else Eq(Add((one, sb)), sa)


def pythagorean_pair(terms: list[Term]) -> tuple[list[Term], Expr] | None:
    """Two terms of a sum made one: ``c A^2 R + s c B^2 R = c R``,
    ``c A^2 R - c R = -s c B^2 R``, ``s c B^2 R - c R = -c A^2 R``."""

    def replaced(i: int, j: int, new: Term) -> list[Term]:
        return [new if k == i else u for k, u in enumerate(terms) if k != j]

    for a, b, s in _FAMILIES:
        for i, ti in enumerate(terms):
            for k, u, rest in _squares(ti, a):
                for j, tj in enumerate(terms):
                    if j == i:
                        continue
                    for k2, _u2, rest2 in _squares(tj, b):
                        if (
                            k2 == k
                            and tj.coef == s * ti.coef
                            and _rest_key(rest2) == _rest_key(rest)
                        ):
                            return replaced(i, j, Term(ti.coef, rest)), _instance(a, b, s, 1, u)
                    if tj.key() == _rest_key(rest) and tj.coef == -ti.coef:
                        square = (_f(b, u), Fraction(2))
                        new = Term(-s * ti.coef, (*rest, square))
                        return replaced(i, j, new), _instance(a, b, s, 2, u)
        for j, tj in enumerate(terms):
            for _k, u, rest in _squares(tj, b):
                c = s * tj.coef
                for k3, tk in enumerate(terms):
                    if k3 != j and tk.key() == _rest_key(rest) and tk.coef == -c:
                        square = (_f(a, u), Fraction(2))
                        new = Term(-c, (*rest, square))
                        return replaced(j, k3, new), _instance(a, b, s, 3, u)
    return None


def pythagorean_stage(e: Expr, s: Setting) -> list[Move]:
    used: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if not isinstance(n, Add):
            return None
        terms = read_sum(n)
        changed = False
        for _ in range(len(terms)):
            got = pythagorean_pair(terms)
            if got is None:
                break
            terms, instance = got
            used.append(instance)
            changed = True
        return tidy(write_sum(terms)) if changed else None

    after = rewrite(e, f)
    if not used:
        return []
    return [
        Move(
            after,
            "id.pythagorean",
            "id-pythagorean",
            "id-pythagorean-back",
            {"identities": listed(used)},
        )
    ]


# -- sines and cosines ------------------------------------------------------------------------
def _in_sin_cos(fn: str, u: Expr) -> Expr:
    sin, cos = _f("sin", u), _f("cos", u)
    return {
        "tan": Frac(sin, cos),
        "cot": Frac(cos, sin),
        "sec": Frac(Int(1), cos),
        "csc": Frac(Int(1), sin),
    }[fn]


def sin_cos_stage(e: Expr, s: Setting) -> list[Move]:
    found: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if isinstance(n, Apply) and n.fn in ("tan", "cot", "sec", "csc") and len(n.args) == 1:
            out = _in_sin_cos(n.fn, n.args[0])
            found.append(Eq(n, out))
            return out
        if (
            isinstance(n, Pow)
            and isinstance(n.exp, Int)
            and n.exp.value > 1
            and isinstance(n.base, Frac)
            and n.base in written
        ):
            # \tan^2 x: \frac{\sin^2 x}{\cos^2 x}, not (\frac{\sin x}{\cos x})^2
            k = n.exp.value
            top = n.base.num if n.base.num == Int(1) else power(n.base.num, k)
            return Frac(top, power(n.base.den, k))
        return None

    written = {
        _in_sin_cos(n.fn, n.args[0]) for n in trig_atoms(e) if n.fn in ("tan", "cot", "sec", "csc")
    }
    after = merged(rewrite(e, f))
    if not found:
        return []
    return [
        Move(after, "id.sin-cos", "id-sin-cos", "id-sin-cos-back", {"identities": listed(found)})
    ]


def merged(e: Expr) -> Expr:
    r"""Every product with a fraction in it written as one fraction, its
    numerator and denominator tidied apart (``\sin x \cdot \frac{\sin x}{\cos x}
    = \frac{\sin^2 x}{\cos x}``; nothing cancels across the bar)."""

    def f(n: Expr) -> Expr | None:
        if not (isinstance(n, Mul) and any(isinstance(g, Frac) for g in n.factors)):
            return None
        tops: list[Expr] = []
        bottoms: list[Expr] = []
        for g in n.factors:
            if isinstance(g, Frac):
                tops.append(g.num)
                bottoms.append(g.den)
            else:
                tops.append(g)
        tops = [t for t in tops if t != Int(1)]
        top: Expr = Int(1) if not tops else tops[0] if len(tops) == 1 else Mul(tuple(tops))
        bottom: Expr = bottoms[0] if len(bottoms) == 1 else Mul(tuple(bottoms))
        return Frac(tidy(top), tidy(bottom))

    return rewrite(e, f)


# -- multiple angles --------------------------------------------------------------------------
COS_FORMS: Final = ("squares", "cos", "sin")
"""``\\cos 2u = \\cos^2 u - \\sin^2 u``, ``2\\cos^2 u - 1``, ``1 - 2\\sin^2 u``."""


def _cos_double(a: Expr, form: str) -> Expr:
    c2, s2 = _sq(_f("cos", a)), _sq(_f("sin", a))
    if form == "cos":
        return Add((Mul((Int(2), c2)), Neg(Int(1))))
    if form == "sin":
        return Add((Int(1), Neg(Mul((Int(2), s2)))))
    return Add((c2, Neg(s2)))


def _double(n: Apply, a: Expr, form: str) -> Expr | None:
    if n.fn == "sin":
        return Mul((Int(2), _f("sin", a), _f("cos", a)))
    if n.fn == "cos":
        return _cos_double(a, form)
    if n.fn == "tan":
        t = _f("tan", a)
        return Frac(Mul((Int(2), t)), Add((Int(1), Neg(_sq(t)))))
    return None


def _sum(n: Apply, a: Expr, b: Expr) -> Expr | None:
    sa, ca, sb, cb = _f("sin", a), _f("cos", a), _f("sin", b), _f("cos", b)
    if n.fn == "sin":
        return Add((Mul((sa, cb)), Mul((ca, sb))))
    if n.fn == "cos":
        return Add((Mul((ca, cb)), Neg(Mul((sa, sb)))))
    if n.fn == "tan":
        ta, tb = _f("tan", a), _f("tan", b)
        return Frac(Add((ta, tb)), Add((Int(1), Neg(Mul((ta, tb))))))
    return None


def _cos_preference(e: Expr, s: Setting) -> tuple[str, ...]:
    """The forms of ``\\cos 2u`` in the order to try: the one that cancels a
    ``1`` beside it (``1 - \\cos 2u = 2\\sin^2 u``), else the one with the
    function the side already has, else the difference of squares."""
    for _, n in e.walk():
        if not isinstance(n, Add):
            continue
        terms = read_sum(n)
        constant = sum((t.coef for t in terms if not t.factors), Fraction(0))
        for t in terms:
            if len(t.factors) == 1 and t.factors[0][1] == 1:
                b = t.factors[0][0]
                m = s.multiple(b.args[0]) if isinstance(b, Apply) and b.fn == "cos" else None
                if m is not None and m.denominator == 1 and m % 2 == 0 and constant:
                    first = "cos" if constant == t.coef else "sin" if constant == -t.coef else None
                    if first:
                        return (first, *(f for f in COS_FORMS if f != first))
    fns = {n.fn for n in trig_atoms(e) if s.multiple(n.args[0]) == 1}
    if fns == {"sin"}:
        return ("sin", "squares", "cos")
    if fns == {"cos"}:
        return ("cos", "squares", "sin")
    return COS_FORMS


def multiple_stage(e: Expr, s: Setting, *, via_sum: bool = False) -> list[Move]:
    """One level of multiple angles: ``\\sin 2u``, ``\\cos 2u``, ``\\tan 2u``
    by the double-angle formulas, an odd multiple ``(m - 1)u + u`` by the sum
    formulas (``via_sum``: every multiple that way, for a proof of a
    double-angle formula itself)."""
    atoms = [(n, m) for n in trig_atoms(e) if (m := s.multiple(n.args[0])) is not None and m > 1]
    atoms = [(n, m) for n, m in atoms if m.denominator == 1 and n.fn in ("sin", "cos", "tan")]
    if not atoms:
        return []
    even = any(m % 2 == 0 for _, m in atoms) and not via_sum
    has_cos = any(n.fn == "cos" and m % 2 == 0 for n, m in atoms)
    forms = _cos_preference(e, s) if even and has_cos else ("squares",)
    moves: list[Move] = []
    for form in forms:
        used: list[Expr] = []

        def f(n: Expr, form: str = form, used: list[Expr] = used) -> Expr | None:
            if not (isinstance(n, Apply) and n.fn in ("sin", "cos", "tan")):
                return None
            m = s.multiple(n.args[0])
            if m is None or m <= 1 or m.denominator != 1:
                return None
            if even:
                if m % 2:
                    return None
                out = _double(n, s.of(m / 2 * s.unit), form)
            else:
                out = _sum(n, s.of((m - 1) * s.unit), s.of(s.unit))
            if out is not None:
                used.append(Eq(n, out))
            return out

        after = rewrite(e, f)
        if not used:
            continue
        if even:
            moves.append(
                Move(
                    after,
                    "id.double-angle",
                    "id-double-angle",
                    "id-double-angle-back",
                    {"identities": listed(used)},
                )
            )
        else:
            moves.append(
                Move(
                    after,
                    "id.sum-angle",
                    "id-sum-angle",
                    "id-sum-angle-back",
                    {"identities": listed(used)},
                )
            )
    return moves


# -- fractions, products, factors -------------------------------------------------------------
def _negative(t: Term) -> bool:
    return any(isinstance(e, Fraction) and e < 0 for _, e in t.factors)


def split(e: Expr) -> tuple[Expr, Expr]:
    """``(N, D)`` of a side that is one term ``\\frac{N}{D}`` (``D = 1``
    for a sum)."""
    terms = read_sum(e)
    if len(terms) != 1:
        return e, Int(1)
    t = terms[0]
    top = Term(
        Fraction(t.coef.numerator),
        tuple((b, x) for b, x in t.factors if not (isinstance(x, Fraction) and x < 0)),
    )
    bottom = Term(
        Fraction(t.coef.denominator),
        tuple((b, -x) for b, x in t.factors if isinstance(x, Fraction) and x < 0),
    )
    return write_sum([top]), write_sum([bottom])


def _join(n: Expr, d: Expr) -> Expr:
    return n if d == Int(1) else Frac(n, d)


def _inner(e: Expr, lcd: dict[str, tuple[Expr, Fraction]]) -> list[Term] | None:
    """The terms of ``e``, the denominators among their factors added to ``lcd``."""
    terms = read_sum(e)
    for t in terms:
        for b, x in t.factors:
            if not isinstance(x, Fraction):
                return None
            if x < 0:
                if x.denominator != 1:
                    return None
                k = canonical_key(b)
                lcd[k] = (b, max(lcd.get(k, (b, Fraction(0)))[1], -x))
    return terms


def clear_stage(e: Expr, s: Setting) -> list[Move]:
    """A fraction with fractions in its numerator or denominator: both
    multiplied by the common denominator of the fractions inside."""
    if not isinstance(e, Frac):
        return []
    lcd: dict[str, tuple[Expr, Fraction]] = {}
    tops, bottoms = _inner(e.num, lcd), _inner(e.den, lcd)
    if tops is None or bottoms is None or not lcd:
        return []
    factor = Term(Fraction(1), tuple(lcd.values()))
    shown = write_sum([factor])

    def cleared(part: Expr, terms: list[Term]) -> Expr:
        if any(isinstance(x, Fraction) and x < 0 for t in terms for _, x in t.factors):
            return tidy(write_sum([t.times(factor) for t in terms]))
        return tidy(Mul((part, shown)))  # no fraction inside: it stays a product

    top, bottom = cleared(e.num, tops), cleared(e.den, bottoms)
    return [
        Move(
            _join(top, bottom),
            "id.clear",
            "id-clear",
            "id-clear-back",
            {"factor": shown},
        )
    ]


def one_fraction_stage(e: Expr, s: Setting) -> list[Move]:
    dens: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if not isinstance(n, Add):
            return None
        terms = read_sum(n)
        if len(terms) < 2 or not any(_negative(t) for t in terms):
            return None
        if any(
            not isinstance(x, Fraction) or (x < 0 and x.denominator != 1)
            for t in terms
            for _, x in t.factors
        ):
            return None
        lcd: dict[str, tuple[Expr, Fraction]] = {}
        for t in terms:
            for b, x in t.factors:
                assert isinstance(x, Fraction)
                if x < 0:
                    k = canonical_key(b)
                    lcd[k] = (b, max(lcd.get(k, (b, Fraction(0)))[1], -x))
        tops = []
        for t in terms:
            own = {canonical_key(b): -x for b, x in t.factors if isinstance(x, Fraction) and x < 0}
            mine = Term(
                t.coef, tuple((b, x) for b, x in t.factors if isinstance(x, Fraction) and x > 0)
            )
            extra = tuple(
                (b, ex - own.get(k, Fraction(0)))
                for k, (b, ex) in lcd.items()
                if ex - own.get(k, Fraction(0)) > 0
            )
            tops.append(mine.times(Term(Fraction(1), extra)))
        bottom = write_sum([Term(Fraction(1), tuple(lcd.values()))])
        dens.append(bottom)
        return Frac(tidy(write_sum(tops)), bottom)

    after = rewrite(e, f)
    if not dens:
        return []
    return [
        Move(
            tidy(after),
            "id.one-fraction",
            "id-one-fraction",
            "id-one-fraction-back",
            {"denominator": dens[-1]},
        )
    ]


def _has_product_of_sums(e: Expr) -> bool:
    for _, n in e.walk():
        if isinstance(n, Mul) and any(isinstance(f, Add) for f in n.factors):
            return True
        if isinstance(n, Pow) and isinstance(n.base, Add):
            return True
        if isinstance(n, Neg) and isinstance(n.arg, Add):
            return True
    return False


def expand_stage(e: Expr, s: Setting) -> list[Move]:
    terms = read_sum(e)
    if len(terms) > 1 and any(_negative(t) for t in terms):
        return []
    top, bottom = split(e)
    new_top = expand(top) if _has_product_of_sums(top) else top
    new_bottom = expand(bottom) if _has_product_of_sums(bottom) else bottom
    moves: list[Move] = []
    if key(new_top) != key(top):
        # a factored denominator stays factored: its factors may cancel
        moves.append(Move(_join(new_top, bottom), "id.expand", "id-expand", "id-expand-back"))
    if key(new_bottom) != key(bottom):
        moves.append(
            Move(
                _join(new_top, new_bottom),
                "id.expand",
                "id-expand",
                "id-expand-back",
                optional=not moves,
            )
        )
    return moves


def _bases(e: Expr) -> dict[str, Expr]:
    """The factors of the one-term ``e`` (by key)."""
    terms = read_sum(e)
    if len(terms) != 1:
        return {canonical_key(e): e}
    return {canonical_key(b): b for b, _ in terms[0].factors}


def _pythagorean_sum(e: Expr) -> bool:
    return isinstance(e, Add) and pythagorean_pair(read_sum(e)) is not None


def _common_factor(e: Expr) -> tuple[Expr, Expr] | None:
    """``e = m · (rest)`` for the monomial ``m`` all the terms share."""
    terms = read_sum(e)
    if len(terms) < 2:
        return None
    shared: dict[str, tuple[Expr, Fraction]] = {}
    first = True
    for t in terms:
        mine = {
            canonical_key(b): (b, x)
            for b, x in t.factors
            if isinstance(x, Fraction) and x > 0 and x.denominator == 1
        }
        if first:
            shared = mine
            first = False
        else:
            shared = {k: (b, min(x, mine[k][1])) for k, (b, x) in shared.items() if k in mine}
    number = 1
    if all(t.coef.denominator == 1 for t in terms):
        number = reduce(gcd, (abs(t.coef.numerator) for t in terms))
    if not shared and number == 1:
        return None
    common = Term(Fraction(number), tuple(shared.values()))
    inverse = Term(Fraction(1, number), tuple((b, -x) for b, x in shared.values()))
    rest = [t.times(inverse) for t in terms]
    return write_sum([common]), tidy(write_sum(rest))


def _square_root(t: Term) -> Term | None:
    if t.coef <= 0:
        return None
    n, d = t.coef.numerator, t.coef.denominator
    rn, rd = isqrt(n), isqrt(d)
    if rn * rn != n or rd * rd != d:
        return None
    out = []
    for b, x in t.factors:
        if not isinstance(x, Fraction) or x.denominator != 1 or x.numerator % 2:
            return None
        out.append((b, x / 2))
    return Term(Fraction(rn, rd), tuple(out))


def _difference_of_squares(e: Expr) -> tuple[Expr, Expr] | None:
    """``A^2 - B^2 = (A - B)(A + B)`` for a sum of two square terms."""
    terms = read_sum(e)
    if len(terms) != 2:
        return None
    p, q = terms
    if p.coef < 0:
        p, q = q, p
    if q.coef >= 0:
        return None
    a, b = _square_root(p), _square_root(Term(-q.coef, q.factors))
    if a is None or b is None:
        return None
    big, small = write_sum([a]), write_sum([b])
    return tidy(Add((big, Neg(small)))), tidy(Add((big, small)))


def factor_stage(e: Expr, s: Setting) -> list[Move]:
    """Factor the numerator or the denominator where it helps: a factor
    that then cancels, or a sum that is a Pythagorean pair."""
    top, bottom = split(e)
    for part, other, at_top in ((top, bottom, True), (bottom, top, False)):
        if not isinstance(part, Add):
            continue
        others = _bases(other)
        candidates: list[tuple[Expr, ...]] = []
        common = _common_factor(part)
        if common is not None:
            candidates.append(common)
        squares = _difference_of_squares(part)
        if squares is not None:
            candidates.append(squares)
        for factors in candidates:
            helps = any(_pythagorean_sum(f) or canonical_key(f) in others for f in factors)
            if not helps:
                continue
            factored = Mul(tuple(f for f in factors if f != Int(1)))
            after = _join(factored, bottom) if at_top else _join(top, factored)
            return [
                Move(
                    after,
                    "id.factor",
                    "id-factor",
                    "id-factor-back",
                    {"factored": Eq(part, factored)},
                )
            ]
    return []


def _as_term(e: Expr) -> Term:
    """``e`` as one term (a sum is one factor of itself)."""
    terms = read_sum(e)
    return terms[0] if len(terms) == 1 else Term(Fraction(1), ((e, Fraction(1)),))


def _common(top: Expr, bottom: Expr) -> Term | None:
    """The common factor of a numerator and a denominator (a sum is one
    factor of itself; the number is the greatest common divisor of theirs)."""
    ta, tb = _as_term(top), _as_term(bottom)
    theirs = {canonical_key(base): (base, x) for base, x in tb.factors}
    shared = []
    for base, x in ta.factors:
        k = canonical_key(base)
        their = theirs.get(k, (base, Int(0)))[1]
        if isinstance(x, Fraction) and isinstance(their, Fraction):
            low = min(x, their)
            if low > 0:
                shared.append((base, low))
    coef = Fraction(1)
    if ta.coef.denominator == 1 and tb.coef.denominator == 1:
        coef = Fraction(gcd(ta.coef.numerator, tb.coef.numerator))
    if not shared and coef == 1:
        return None
    return Term(coef, tuple(shared))


def cancel_stage(e: Expr, s: Setting) -> list[Move]:
    if not isinstance(e, Frac):
        return []
    common = _common(e.num, e.den)
    if common is None:
        return []
    after = tidy(e)
    if after == e:
        return []
    return [
        Move(after, "id.cancel", "id-cancel", "id-cancel-back", {"factor": write_sum([common])})
    ]


def simplify_stage(e: Expr, s: Setting) -> list[Move]:
    """Tidy the numerator and the denominator of a fraction (a common factor
    is left for :func:`cancel_stage`), or the whole side."""
    after: Expr = tidy(e)
    if isinstance(e, Frac):
        top, bottom = tidy(e.num), tidy(e.den)
        if _common(top, bottom) is not None:
            after = Frac(top, bottom)
    if canonical_key(after) == canonical_key(e):
        return []  # only the order of terms or factors would change
    return [Move(after, "id.simplify", "id-simplify", "id-simplify-back", level=Level.MINOR)]


# -- other branches ---------------------------------------------------------------------------
def _conjugate_of(b: Expr) -> tuple[Expr, Expr] | None:
    """For ``b = 1 \\pm f(u)`` (``f`` sine or cosine): the conjugate ``1 \\mp
    f(u)`` and the product ``1 - f(u)^2``."""
    if not isinstance(b, Add):
        return None
    terms = read_sum(b)
    if len(terms) != 2:
        return None
    one = [t for t in terms if not t.factors]
    other = [t for t in terms if t.factors]
    if len(one) != 1 or len(other) != 1 or abs(one[0].coef) != 1 or abs(other[0].coef) != 1:
        return None
    t = other[0]
    if len(t.factors) != 1 or t.factors[0][1] != 1:
        return None
    base = t.factors[0][0]
    if not (isinstance(base, Apply) and base.fn in ("sin", "cos")):
        return None
    conj = tidy(write_sum([one[0], Term(-t.coef, t.factors)]))
    product = tidy(Add((Int(1), Neg(_sq(base)))))
    return conj, product


def conjugate_stage(e: Expr, s: Setting) -> list[Move]:
    """Multiply a fraction above and below by the conjugate of a factor
    ``1 \\pm \\sin u`` or ``1 \\pm \\cos u`` of its denominator (or numerator),
    which makes it ``1 - \\sin^2 u`` (``1 - \\cos^2 u``)."""
    top, bottom = split(e)
    moves: list[Move] = []
    for part, at_top in ((bottom, False), (top, True)):
        terms = read_sum(part)
        factors = terms[0].factors if len(terms) == 1 else ((part, Fraction(1)),)
        for i, (b, x) in enumerate(factors):
            found = _conjugate_of(b)
            if found is None or x != 1:
                continue
            conj, product = found
            rest = Term(
                terms[0].coef if len(terms) == 1 else Fraction(1), factors[:i] + factors[i + 1 :]
            )
            changed = (
                tidy(mul(write_sum([rest]), product)) if rest.factors or rest.coef != 1 else product
            )
            if at_top:
                after = Frac(changed, mul(bottom, conj) if bottom != Int(1) else conj)
            else:
                after = Frac(mul(top, conj) if top != Int(1) else conj, changed)
            params: dict[str, Param] = {"factor": conj, "product": Eq(Mul((b, conj)), product)}
            moves.append(Move(after, "id.conjugate", "id-conjugate", "id-conjugate-back", params))
            break
    return moves


def substitute_stage(e: Expr, s: Setting, fn: str) -> list[Move]:
    """Write every even power of ``fn`` (sine or cosine) of an angle by the
    other function: ``\\sin^{2k} u = (1 - \\cos^2 u)^k``."""
    other = "cos" if fn == "sin" else "sin"
    fns = {(n.fn, canonical_key(n.args[0])) for n in trig_atoms(e)}
    used: list[Expr] = []

    def f(n: Expr) -> Expr | None:
        if not (
            isinstance(n, Pow)
            and isinstance(n.base, Apply)
            and n.base.fn == fn
            and isinstance(n.exp, Int)
        ):
            return None
        k = n.exp.value
        u = n.base.args[0]
        if k < 2 or k % 2 or (other, canonical_key(u)) not in fns:
            return None
        square = Add((Int(1), Neg(_sq(_f(other, u)))))
        used.append(Eq(_sq(n.base), square))
        return square if k == 2 else Pow(square, Int(k // 2))

    after = rewrite(e, f)
    if not used:
        return []
    return [
        Move(
            after,
            "id.substitute",
            "id-substitute",
            "id-substitute-back",
            {"identities": listed(used)},
        )
    ]


__all__ = [
    "COS_FORMS",
    "MAX_PASSES",
    "TRIG",
    "Move",
    "Setting",
    "angle_parts",
    "cancel_stage",
    "clear_stage",
    "conjugate_stage",
    "expand_stage",
    "factor_stage",
    "key",
    "listed",
    "meet_key",
    "merged",
    "multiple_stage",
    "one_fraction_stage",
    "pythagorean_pair",
    "pythagorean_stage",
    "reduction_stage",
    "rewrite",
    "shift_stage",
    "simplify_stage",
    "sin_cos_stage",
    "smallest_angle",
    "split",
    "spread",
    "substitute_stage",
    "tidy",
    "trig_atoms",
    "values_stage",
]
