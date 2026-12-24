r"""The first terms of an expansion, with steps.

The function is a sum, product or quotient of **parts** with an expansion of
their own: ``\sin x``, ``\frac{1}{\sin x}``, ``\sqrt{x^2+x}``, ``\ln(\cos x)``.
A part ``F(w)`` is expanded in one of two ways:

* directly, when ``w`` is simple: ``\sin x``, ``e^{-x^2}``, ``\sqrt{1 +
  \frac{1}{x}}``. These known expansions are listed in one step.
* with ``w = c\,m\,(1 + u)`` or ``w = c + u`` for a ``u`` that tends to 0: the
  largest term is taken out (``\sqrt{x^2+x} = x\sqrt{1 + \frac{1}{x}}``), and
  ``u`` is put into the known expansion ``\sqrt{1+u} = 1 + \frac{u}{2} -
  \dots``.

At the end the parts are multiplied and added. How many terms a part needs
follows from the size of the first term that is left out in the answer: an error
``\delta`` in ``w`` changes ``\frac{1}{w}`` by ``\frac{\delta}{w^2}``, and so on.
The numbers come from the exact expansions of :mod:`incal.verify.expansions`.
"""

from __future__ import annotations

from collections.abc import Callable, Iterator
from dataclasses import dataclass
from fractions import Fraction
from typing import Final, Literal

from incal.core.steps import Param, Step
from incal.ir.build import add, mul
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
    Root,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.solvers.expansions.scale import Scale
from incal.solvers.taylor.derivatives import statement
from incal.verify.constants import ONE, ZERO, Num, UnsupportedError, of
from incal.verify.expansions import ASYMPTOTIC, Reader, coefficients_at
from incal.verify.growth import (
    UNIT,
    Mono,
    MoreTermsError,
    N,
    Series,
    compare,
    constant,
    direction,
    times,
    to_power,
)

_ONE: Final = Int(1)
_E: Final = Const(ConstKind.E)
_BARE: Final = Meta(hints=("bare",))
MOST: Final = 24
"""A power series of ``u`` with more terms is not written."""

type Kind = Literal["power", "log", "exp", "function", "far"]


@dataclass(frozen=True)
class Part:
    """``F(w)``: ``w^r``, ``\\ln w``, ``e^w`` or a function of ``w``."""

    expr: Expr
    """As it stands in the function: ``\\frac{1}{\\sqrt{w}}``."""
    kind: Kind
    arg: Expr
    fn: str = ""
    r: Num = ONE

    def of(self, w: Expr) -> Expr:
        """The same function of another expression."""
        return _with(self.expr, self.arg, w)

    def coefficient(self, middle: Num) -> Callable[[int], Num]:
        """The coefficients of ``F(1+u)`` for a power or a logarithm, of
        ``e^u``, or of ``F(c+u)``."""
        if self.kind == "power":
            return lambda j: _binomial(self.r, j)
        if self.kind == "log":
            return lambda j: of(Fraction((-1) ** (j + 1), j)) if j else ZERO
        if self.kind == "exp":
            return lambda j: of(Fraction(1, _factorial(j)))
        return lambda j: _coefficient_at(self.fn, middle, j)


def _coefficient_at(fn: str, c: Num, j: int) -> Num:
    """The later ones can be very long: they are only found when they are
    asked for."""
    size = next((n for n in (4, 8, 16) if j < n), MOST)
    return coefficients_at(fn, c, size)[j]


def _with(e: Expr, old: Expr, new: Expr) -> Expr:
    """``\\frac{1}{\\sqrt{1+u}}`` for ``\\frac{1}{\\sqrt{w}}``."""
    if e == old:
        return new
    if isinstance(e, Frac):
        return Frac(e.num, _with(e.den, old, new))
    if isinstance(e, Root):
        return Root(_with(e.radicand, old, new), e.index)
    if isinstance(e, Pow):
        if e.base == _E:
            return Pow(_E, new)
        return Pow(_with(e.base, old, new), e.exp)
    assert isinstance(e, Apply)
    return Apply(e.fn, (new,))


def _binomial(r: Num, j: int) -> Num:
    out = ONE
    for i in range(j):
        out = (out * (r - of(i))).scaled(Fraction(1, i + 1))
    return out


def _factorial(j: int) -> int:
    out = 1
    for i in range(2, j + 1):
        out *= i
    return out


# -- the parts of a function -----------------------------------------------------------------------
@dataclass
class Split:
    """``w`` near the point: ``front`` and what tends to 0."""

    front: Series
    """``(c\\,m)^r``, ``\\ln(c\\,m)`` or ``e^{\\text{large} + c}``; nothing for a
    function of ``c + u``."""
    middle: Num
    u: Series
    whole: Mono
    """An error of this size in ``w`` changes ``u`` by 1."""


class Planner:
    """The parts of ``g`` and how precise each has to be, for one side of the
    point and a number of terms that is kept."""

    def __init__(self, g: Expr, reader: Reader, scale: Scale) -> None:
        self.g = g
        self.reader = reader
        self.scale = scale
        self.x = scale.x
        self.needed: dict[Part, Mono] = {}
        """The largest term that may be left out of a part."""
        self.parts: dict[Expr, Part | None] = {}
        self.splits: dict[Part, Split] = {}

    # -- what is a part? ------------------------------------------------------------------------
    def part(self, e: Expr) -> Part | None:
        """The part ``e``; ``None`` when it is a combination of others, or an
        exact term."""
        if e not in self.parts:
            self.parts[e] = self._part(e)
        return self.parts[e]

    def _part(self, e: Expr) -> Part | None:
        if e.free_of(self.x) or isinstance(e, Sym) or self.is_exact(e):
            return None
        if isinstance(e, Frac):
            if e.num != _ONE:
                return None
            d = e.den
            inner = self._power(d)
            if inner is not None:
                return Part(e, "power", inner[0], r=-inner[1])
            return Part(e, "power", d, r=-ONE)
        inner = self._power(e)
        if inner is not None:
            q = inner[1].rational
            if q is not None and q.denominator == 1 and q > 0:
                return None  # a product
            return Part(e, "power", inner[0], r=inner[1])
        if isinstance(e, Pow):
            return Part(e, "exp", e.exp)
        if not isinstance(e, Apply) or len(e.args) != 1:
            return None
        u = e.args[0]
        if e.fn == "ln":
            return Part(e, "log", u)
        s = self.reader.of(u)
        if s.terms and direction(s.terms[0][1]) > 0:
            if e.fn not in ASYMPTOTIC or not self.is_exact(u):
                raise UnsupportedError(f"{e.fn} of a large argument")
            return Part(e, "far", u, e.fn)
        return Part(e, "function", u, e.fn)

    def _power(self, e: Expr) -> tuple[Expr, Num] | None:
        """``w`` and ``r`` for ``w^r`` with a constant ``r``."""
        if isinstance(e, Root):
            k = rational_value(e.index)
            return None if k is None else (e.radicand, of(1 / k))
        if isinstance(e, Pow) and e.base != _E and e.exp.free_of(self.x):
            s = self.reader.of(e.exp)
            return e.base, s.terms[0][0] if s.terms else ZERO
        return None

    def is_exact(self, e: Expr) -> bool:
        """``e`` is a finite sum of terms: ``x^2 + x``, ``\\frac{1}{x}``."""
        return self.reader.of(e).rest is None

    # -- how precise? -------------------------------------------------------------------------
    def require(self, e: Expr, bound: Mono) -> None:
        """The terms of ``e`` above ``bound`` are needed."""
        if e.free_of(self.x) or self.is_exact(e):
            return
        part = self.part(e)
        if part is not None:
            bound = self._next(e, bound)
            old = self.needed.get(part)
            if old is None or compare(bound, old) < 0:
                self.needed[part] = bound
                self._require_argument(part, bound)
            return
        if isinstance(e, Neg):
            self.require(e.arg, bound)
        elif isinstance(e, Add):
            for t in e.terms:
                self.require(t, bound)
        elif isinstance(e, (Mul, Frac)):
            factors = _factors_of(e)
            tops = [self.top(f) for f in factors]
            for i, f in enumerate(factors):
                here = bound
                for j, m in enumerate(tops):
                    if j != i:
                        here = times(here, to_power(m, -ONE))
                self.require(f, here)
        elif isinstance(e, Pow):
            k = rational_value(e.exp)
            assert k is not None
            self.require(e.base, times(bound, to_power(self.top(e.base), of(1 - k))))
        else:
            raise UnsupportedError(f"{type(e).__name__} is not expanded")

    def _next(self, e: Expr, bound: Mono) -> Mono:
        """The first term of ``e`` that is left out: with ``O(x^5)`` because
        there is no ``x^4``, the parts of ``e`` need their terms with ``x^4``."""
        return next((m for _, m in self.reader.of(e).terms if compare(m, bound) <= 0), bound)

    def top(self, e: Expr) -> Mono:
        return self.reader.of(e).leading[1]

    def _require_argument(self, part: Part, bound: Mono) -> None:
        if part.kind == "far" or self.is_exact(part.arg):
            return
        s = self.split(part)
        relative = self._relative(part, bound)
        if part.kind == "function":
            c = part.coefficient(s.middle)
            first = next((j for j in range(1, MOST) if c(j) != ZERO), None)
            if first is None:
                raise UnsupportedError("a function without a first term")
            relative = times(relative, to_power(s.u.leading[1], of(1 - first)))
        self.require(part.arg, times(relative, s.whole))

    def _relative(self, part: Part, bound: Mono) -> Mono:
        """The bound for the power series in ``u``."""
        if part.kind in ("power", "exp"):
            return times(bound, to_power(self.split(part).front.leading[1], -ONE))
        return bound

    def split(self, part: Part) -> Split:
        if part not in self.splits:
            self.splits[part] = self._split(part)
        return self.splits[part]

    def _split(self, part: Part) -> Split:
        w = self.reader.work
        arg = self.reader.of(part.arg)
        if part.kind in ("power", "log"):
            _, m, u = w.small_part(arg)
            whole = self.reader.of(part.expr)
            if part.kind == "power":
                return Split(Series((whole.leading,)), ONE, u, m)
            large = tuple((c, k) for c, k in whole.terms if direction(k) >= 0)
            if whole.terms and len(large) == len(whole.terms):
                raise MoreTermsError
            return Split(Series(large), ONE, u, m)
        large_, middle, u = w.split(arg)
        if part.kind == "exp":
            return Split(Series((self.reader.of(part.expr).leading,)), ZERO, u, UNIT)
        if large_:
            raise UnsupportedError(f"{part.fn} of a large argument")
        return Split(constant(ZERO), middle, u, UNIT)

    # -- what is written --------------------------------------------------------------------------
    def cut(self, e: Expr, bound: Mono) -> Series:
        """The terms of ``e`` that are larger than ``bound``, at least one."""
        return self.cut_series(self.reader.of(e), bound)

    @staticmethod
    def cut_series(s: Series, bound: Mono) -> Series:
        kept = [(c, m) for c, m in s.terms if compare(m, bound) > 0] or list(s.terms[:1])
        left = s.terms[len(kept) :]
        if not left and s.rest is not None and compare(s.rest, bound) > 0:
            raise MoreTermsError
        if left:
            return Series(tuple(kept), left[0][1])
        return Series(tuple(kept), None if s.rest is None else bound)

    def is_direct(self, part: Part) -> bool:
        """``w`` is ``1 + u`` or ``c + u`` with one term ``u``, or the known
        expansion for large arguments is used."""
        if part.kind == "far":
            return True
        s = self.split(part)
        if s.u.rest is not None or len(s.u.terms) != 1:
            return False
        return part.kind == "function" or self.is_plain(part)

    def is_plain(self, part: Part) -> bool:
        """Nothing can be taken out."""
        if part.kind == "log":
            return not self.split(part).front.terms
        return part.kind == "function" or self.split(part).front == constant(ONE)

    def ordered(self) -> list[Part]:
        """The parts that are needed, the inner ones first."""
        out: dict[Part, None] = {}
        for e in _inner_first(self.g):
            part = self.parts.get(e)
            if part in self.needed:
                assert part is not None
                out[part] = None
        return list(out)

    # -- the steps ------------------------------------------------------------------------------
    def steps(self, bound: Mono, f: Expr, close: Callable[[Expr], Expr]) -> list[Step]:
        """From ``g`` to ``f = \\dots + O(\\dots)``; ``close`` makes the answer
        from this statement."""
        self.require(self.g, bound)
        parts = self.ordered()
        if not parts:
            raise UnsupportedError("nothing to expand")
        result = close(Eq(f, self.scale.written(self.cut(self.g, bound))))
        direct = [p for p in parts if self.is_direct(p)]
        other = [p for p in parts if p not in direct]
        is_whole = self.part(self.g) is not None
        out: list[Step] = []
        if direct:
            out.append(self._known(direct, result if is_whole and not other else None))
        for p in other:
            before = out[-1].after if out else self.g
            out += self._composed(p, before, result if p.expr == self.g else None)
        if not is_whole:
            shown = tuple(self.said(p) for p in parts)
            listed = shown[0] if len(shown) == 1 else Tuple(shown, _BARE)
            key = "series-combine" if isinstance(self.g, Add) else "series-multiply"
            if len(parts) == 1 and self.g == Neg(parts[0].expr):
                key = "series-sign"
            params: dict[str, Param] = {"f": f, "x": self.x}
            out.append(statement("series.combine", key, listed, result, params))
        return out

    def said(self, part: Part) -> Eq:
        """``\\sin x = x - \\frac{x^3}{6} + O(x^5)``."""
        return Eq(part.expr, self.scale.written(self.cut(part.expr, self.needed[part])))

    def _known(self, parts: list[Part], result: Expr | None) -> Step:
        shown = tuple(self.said(p) for p in parts)
        listed = shown[0] if len(shown) == 1 else Tuple(shown, _BARE)
        far = [p for p in parts if p.kind == "far"]
        key = "series-known" if len(parts) > 1 else "series-known-one"
        if far:
            key = "series-known-far" if len(far) == len(parts) else "series-known-both"
        return statement("series.known", key, self.g, result or listed, {"x": self.x})

    def _composed(self, part: Part, before: Expr, result: Expr | None) -> list[Step]:
        """The largest term taken out, and ``u`` put into the series."""
        out: list[Step] = []
        s, bound = self.split(part), self.needed[part]
        relative = self._relative(part, bound)
        plain, exact = self.is_plain(part), self.is_exact(part.arg)
        c = part.coefficient(s.middle)
        if part.kind == "function":
            first = next(j for j in range(1, MOST) if c(j) != ZERO)
            near = times(relative, to_power(s.u.leading[1], of(1 - first)))
        else:
            near = relative
        u = self.cut_series(s.u, near)
        inside = self._inside(part, s, u)
        if not (plain and exact):
            after = Eq(part.expr, self._taken_out(part, s, part.of(inside)))
            key = "series-put-in" if plain else f"series-take-out-{part.kind}"
            params: dict[str, Param] = {"part": part.expr, "x": self.x}
            if not plain:
                params["front"] = self.scale.written(s.front)
                params["largest"] = self._largest(part)
            out.append(statement("series.take_out", key, before, after, params))
            before = after
        letter = _letter(part.expr)
        turned = part.kind in ("power", "log") and u.terms[0][0].sign() < 0
        if turned:  # \\frac{1}{1-u} = 1 + u + u^2 + \\dots
            u = self.reader.work.negative(u)
        most = self._terms_used(c, u.leading[1], relative)
        formula = self._formula(part, letter, most, turned=turned)
        params = {
            "part": part.expr,
            "u": letter,
            "formula": formula,
            "value": Eq(letter, self.scale.written(u)),
            "x": self.x,
        }
        key = "series-formula" if plain else f"series-formula-{part.kind}"
        after_ = result or self.said(part)
        out.append(statement("series.formula", key, before, after_, params))
        return out

    def _inside(self, part: Part, s: Split, u: Series) -> Expr:
        """``1 + u``, ``u`` or ``c + u``."""
        first = s.middle if part.kind == "function" else ZERO if part.kind == "exp" else ONE
        terms = u.terms if first == ZERO else ((first, UNIT), *u.terms)
        return self.scale.plain(Series(terms, u.rest))

    def _taken_out(self, part: Part, s: Split, inner: Expr) -> Expr:
        if self.is_plain(part):
            return inner
        front = self.scale.written(s.front)
        if part.kind == "log":
            return add(*(front.terms if isinstance(front, Add) else (front,)), inner)
        if isinstance(front, Neg):
            return Neg(mul(*_factors(front.arg), inner)) if front.arg != _ONE else Neg(inner)
        return mul(*_factors(front), inner)

    def _largest(self, part: Part) -> Expr:
        """The largest term of ``w``; for ``e^w`` all that do not tend to 0."""
        s = self.reader.of(part.arg)
        if part.kind != "exp":
            return self.scale.written(Series(s.terms[:1]))
        return self.scale.written(Series(tuple(t for t in s.terms if direction(t[1]) >= 0)))

    @staticmethod
    def _terms_used(c: Callable[[int], Num], top: Mono, relative: Mono) -> int:
        """The first power of ``u`` that is left out."""
        some = False
        for j in range(MOST):
            if c(j) == ZERO:
                continue
            if some and compare(to_power(top, of(j)), relative) <= 0:
                return j
            some = True
        raise UnsupportedError("a series with too many terms")

    def _formula(self, part: Part, letter: Sym, end: int, *, turned: bool) -> Expr:
        """``\\sqrt{1+u} = 1 + \\frac{u}{2} - \\frac{u^2}{8} + O(u^3)`` with as
        many terms as are used; ``\\sqrt{1-u}`` when it is ``turned``."""
        middle = self.split(part).middle
        c = part.coefficient(middle)
        values = [-c(j) if turned and j % 2 else c(j) for j in range(end)]
        small = to_power(N, -ONE)
        terms = tuple((v, to_power(small, of(j))) for j, v in enumerate(values) if v != ZERO)
        w: Expr = Neg(letter) if turned else letter
        if part.kind in ("power", "log"):
            w = add(_ONE, w)
        elif part.kind == "function" and middle != ZERO:
            w = add(self.scale.plain(constant(middle)), w)
        own = Scale(letter, 1, infinite=False)
        return Eq(part.of(w), own.plain(Series(terms, to_power(small, of(end)))))


def _letter(e: Expr) -> Sym:
    used = {s.name for s in e.free_symbols()}
    return next(Sym(n) for n in ("u", "v", "w", "z") if n not in used)


def _factors(e: Expr) -> tuple[Expr, ...]:
    return e.factors if isinstance(e, Mul) else (e,)


def _factors_of(e: Mul | Frac) -> list[Expr]:
    """``\\frac{a}{b\\,c}`` as ``a \\cdot \\frac{1}{b} \\cdot \\frac{1}{c}``."""
    if isinstance(e, Mul):
        return list(e.factors)
    top = [] if e.num == _ONE else [e.num]
    return [*top, *(Frac(_ONE, d) for d in _factors(e.den))]


def _inner_first(e: Expr) -> Iterator[Expr]:
    for c in e.children():
        yield from _inner_first(c)
    if isinstance(e, (Mul, Frac)):
        for f in _factors_of(e):
            if f != e:
                yield from _inner_first(f)
    yield e


__all__ = ["Part", "Planner"]
