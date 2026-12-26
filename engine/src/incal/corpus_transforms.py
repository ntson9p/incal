r"""Corpus checks of the answers of transforms and Fourier series (ADR-0021, ADR-0022, P5.16).

A problem of the family ``transform`` or ``fourier_series`` stores numbers that were found
without the engine (``tools/transform_corpus_check.py``), and the printed answer is evaluated
at the same places. What the reference says does not depend on the form of the answer:

* ``oracle_values``: a place and the value there. ``[s, F(s), …]`` for a Laplace or Mellin
  transform, ``[t, f(t), …]`` for an inverse one, ``[n, x[n], …]`` for an inverse Z transform and
  ``[Re z, Im z, Re X, Im X, …]`` for a Z transform;
* ``oracle_weighed``: ``[c, real part, imaginary part, …]`` of a Fourier transform or its
  inverse, the numbers ``\int F(\omega)e^{-(\omega-c)^2/2}\,d\omega``. An impulse picks out a value,
  and at a pole the integral is the mean of the two paths around it;
* ``oracle_impulses``: ``[place, order, weight, …]`` of an inverse Laplace transform;
* ``oracle_from``, ``oracle_radius``, ``oracle_strip``: where the transform exists. The conditions
  of the answer have to end there;
* ``oracle_cos``, ``oracle_sin``: the coefficients ``a_0, a_1, …`` and ``b_1, b_2, …`` of a Fourier
  series, ``oracle_ends`` its interval and ``oracle_jumps`` places at which it has another value
  than the function. The coefficients of the answer are measured on its first terms;
* ``oracle_runs``: ``[t, y(t), …]`` on the solution of a differential or integral equation with all
  its values, or ``[t, x(t), y(t), …]`` for a system. ``oracle_values`` of a recurrence are its
  elements ``[n, y[n], …]``;
* ``oracle_letters``: numbers for the letters of the problem."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, field, replace
from itertools import pairwise
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    Apply,
    BigOperator,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Piecewise,
    Pow,
    Root,
    Sum,
    Sym,
    Transform,
    Tuple,
)
from incal.ir.subst import free_letters
from incal.ir.transforms import is_inverse, opposite
from incal.parse import ParseError, parse_latex
from incal.present.schema import SolutionDoc
from incal.router import route
from incal.router.problem import Problem
from incal.verify.evaluate import mp_piece, mp_value
from incal.verify.odes import Ode
from incal.verify.recurrences import Recurrence

FAMILIES: Final = frozenset({"transform", "fourier_series"})
DIGITS: Final = 30
CLOSE: Final = mpmath.mpf(10) ** -9
NEAR: Final = mpmath.mpf(1) / 50
"""The ends of a set of ``s`` are measured by the reference tool, to about three decimals."""
WIDE: Final = 1000
TERMS: Final = 12
"""The terms of a sum in a Fourier series: no wave with ``n \\le 8`` comes later."""
PLACES: Final = 160
REACH: Final = mpmath.sqrt(150)
"""``e^{-x^2/2}`` is ``10^{-32}`` there."""
SWITCHING: Final = ("abs", "sgn", "step", "rect", "tri")

Oracle = Mapping[str, Any]
Number = Any
Env = dict[Sym, Number]
Functions = Mapping[str, Callable[[Number], Number]]
GAMMA: Final = Sym("gamma")
"""Euler's constant, when it is no letter of the problem."""


class _WrongError(ValueError):
    """What is wrong with an answer."""


@dataclass(frozen=True)
class _Known:
    """What stands for the letters of a problem, and for the coefficients of a series"""

    env: Env
    functions: Functions = field(default_factory=dict)

    def value(self, e: Expr, at: Env | None = None) -> Number:
        return mp_value(e, {**self.env, **(at or {})}, self.functions)


def answer_issue(oracle: Oracle, solution: SolutionDoc) -> str | None:
    """Why the answer is wrong, or ``None``."""
    answer = solution["answer"]
    if answer is None:
        return "no answer"
    where = [c["latex"] for c in solution["conditions"]]
    try:
        with mpmath.workdps(DIGITS):
            known = _known(oracle)
            if "oracle_cos" in oracle:
                _series(oracle, answer["latex"], where, known)
            else:
                problem = _problem(oracle)
                if problem.ode is not None:
                    _equation(oracle, problem.ode, answer["latex"], known)
                elif problem.recurrence is not None:
                    _recurrence(oracle, problem.recurrence, answer["latex"], where, known)
                else:
                    _transform(oracle, problem.goal, answer["latex"], where, known)
    except _WrongError as error:
        return str(error)
    except ParseError as error:
        return f"cannot read the answer {answer['latex']}: {error}"
    return None


# -- reading ---------------------------------------------------------------------------------------
def _stored(text: str) -> Number:
    top, _, below = text.partition("/")
    return mpmath.mpf(top) / mpmath.mpf(below) if below else mpmath.mpf(top)


def _known(oracle: Oracle) -> _Known:
    env: Env = {GAMMA: mpmath.euler}
    return _Known(
        {**env, **{Sym(n): _stored(v) for n, v in oracle.get("oracle_letters", {}).items()}}
    )


def _plain(e: Expr, indices: frozenset[Sym] = frozenset()) -> Expr:
    """``n`` is the same letter as a whole number and as a real one, but the index of a sum"""
    if isinstance(e, Sym):
        return e if e in indices else Sym(e.name)
    if isinstance(e, BigOperator):
        indices |= {e.var}
    kids = tuple(_plain(c, indices) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def _problem(oracle: Oracle) -> Problem:
    task = str(oracle.get("task", "auto"))
    return route(parse_latex(str(oracle["latex"]), task=task).expr, task)


def _read(latex: str, goal: Transform) -> tuple[Expr, Sym]:
    """The right side of the answer, read as it is next to a transform, and its variable"""
    found = parse_latex(latex.rpartition(" = ")[2], task=opposite(goal.kind)).expr
    if not isinstance(goal.target, Sym):
        raise _WrongError("the transform at a number")
    return _plain(found), Sym(goal.target.name)


# -- transforms ------------------------------------------------------------------------------------
def _transform(oracle: Oracle, goal: Expr, latex: str, where: Sequence[str], known: _Known) -> None:
    if not isinstance(goal, Transform):
        raise _WrongError("the problem is not a transform")
    answer, x = _read(latex, goal)
    _no_others(answer, x, latex, known)
    claims = _claims(where)
    if "oracle_weighed" in oracle:
        _weighed(oracle["oracle_weighed"], answer, x, known)
    elif goal.kind == "z_transform":
        _values(oracle["oracle_values"], answer, x, known, pairs=True)
    else:
        if goal.kind == "inverse_laplace":
            answer = _without_impulses(oracle.get("oracle_impulses", []), answer, x, known)
        sequence = goal.kind == "inverse_z_transform"
        _values(oracle["oracle_values"], answer, x, known, sequence=sequence)
    if is_inverse(goal.kind) and "oracle_values" in oracle:
        for at in map(_stored, oracle["oracle_values"][::2]):
            if not all(_holds(c, known, {x: at}) for c in claims if not c.free_of(x)):
                raise _WrongError(f"the conditions leave out {x.name} = {_shown(at)}")
    _set(oracle, claims, x if not is_inverse(goal.kind) else Sym(goal.var.name), known)


def _no_others(answer: Expr, x: Sym, latex: str, known: _Known) -> None:
    others = {s.name for s in free_letters(answer) - {x} - set(known.env)}
    if others:
        raise _WrongError(f"{latex} has the letters {', '.join(sorted(others))}")


def _values(
    stored: Sequence[str],
    answer: Expr,
    x: Sym,
    known: _Known,
    *,
    pairs: bool = False,
    sequence: bool = False,
) -> None:
    size = 4 if pairs else 2
    for k in range(0, len(stored), size):
        row = [_stored(v) for v in stored[k : k + size]]
        at = mpmath.mpc(*row[:2]) if pairs else row[0]
        wanted = mpmath.mpc(*row[2:]) if pairs else row[1]
        found = known.value(_element(answer, x, at, known) if sequence else answer, {x: at})
        _same(found, wanted, f"at {x.name} = {_shown(at)}")


def _element(e: Expr, n: Sym, k: Number, known: _Known) -> Expr:
    r"""Steps and impulses are 0 or 1 here, and ``\frac{1}{n}u[n-1]`` is 0 at 0."""
    if isinstance(e, Apply) and e.fn in ("step", "impulse"):
        u = known.value(e.args[0], {n: k})
        if u is None:
            raise _WrongError("a step without a value")
        return Int(int(u >= 0 if e.fn == "step" else u == 0))
    kids = tuple(_element(c, n, k, known) for c in e.children())
    if isinstance(e, Mul) and Int(0) in kids:
        return Int(0)
    return e if kids == e.children() else e.rebuild(kids)


def _same(found: Number, wanted: Number, where: str) -> None:
    if found is None or not abs(found - wanted) <= CLOSE * max(1, abs(wanted)):
        raise _WrongError(f"{where}: {_shown(found)}, the reference is {_shown(wanted)}")


def _shown(v: Number) -> str:
    return "no value" if v is None else str(mpmath.nstr(v, 12))


# -- equations -------------------------------------------------------------------------------------
def _equation(oracle: Oracle, ode: Ode, latex: str, known: _Known) -> None:
    found: dict[str, Expr] = {}
    x = Sym(ode.x.name)
    for part in latex.split(r"\text{ and }"):
        name, equals, right = part.partition(" = ")
        if not equals:
            raise _WrongError(f"{latex} is not a formula for each function")
        answer = _plain(parse_latex(right, task="laplace").expr)
        _no_others(answer, x, latex, known)
        found[name.strip().removesuffix(f"({x.name})")] = answer
    if sorted(found) != sorted(ode.names):
        raise _WrongError(f"{latex} is not a formula for {', '.join(ode.names)}")
    size = 1 + len(ode.names)
    for run in oracle["oracle_runs"]:
        for k in range(0, len(run), size):
            at, *wanted = (_stored(v) for v in run[k : k + size])
            for name, value in zip(ode.names, wanted, strict=True):
                _same(
                    known.value(found[name], {x: at}), value, f"{name} at {x.name} = {_shown(at)}"
                )


def _recurrence(
    oracle: Oracle, rule: Recurrence, latex: str, where: Sequence[str], known: _Known
) -> None:
    (name,), n = rule.names, Sym(rule.n.name)
    left, _, right = latex.partition(" = ")
    if left not in (f"{name}[{n.name}]", f"{name}_{{{n.name}}}"):
        raise _WrongError(f"{latex} is not a formula for {name}")
    answer = _plain(parse_latex(right, task="z_transform").expr)
    _no_others(answer, n, latex, known)
    stored = oracle["oracle_values"]
    _values(stored, answer, n, known, sequence=True)
    claims = _claims(where)
    for at in map(_stored, stored[::2]):
        if not all(_holds(c, known, {n: at}) for c in claims):
            raise _WrongError(f"the conditions leave out {n.name} = {_shown(at)}")


# -- impulses --------------------------------------------------------------------------------------
@dataclass(frozen=True)
class _Impulse:
    """``front(x) \\delta^{(order)}(x - at)``"""

    front: Expr
    at: Number
    order: int
    size: Number
    """A number for what stood at ``x``: ``\\delta(2x)`` is ``\\frac12\\delta(x)``."""


def _parts(e: Expr) -> Iterator[Expr]:
    """The terms of a sum, with their signs and fronts, when they have an impulse"""
    if not _is_spiky(e):
        yield e
    elif isinstance(e, Add):
        for t in e.terms:
            yield from _parts(t)
    elif isinstance(e, Neg):
        yield from (Neg(t) for t in _parts(e.arg))
    elif isinstance(e, Frac):
        yield from (Frac(t, e.den) for t in _parts(e.num))
    elif isinstance(e, Mul):
        k = next(i for i, f in enumerate(e.factors) if _is_spiky(f))
        for t in _parts(e.factors[k]):
            yield Mul((*e.factors[:k], t, *e.factors[k + 1 :]))
    else:
        yield e


def _is_spiky(e: Expr) -> bool:
    return any(isinstance(n, Apply) and n.fn == "impulse" for _, n in e.walk())


def _split(answer: Expr, x: Sym, known: _Known) -> tuple[list[Expr], list[_Impulse]]:
    """What has a value, and the impulses"""
    rest: list[Expr] = []
    found: list[_Impulse] = []
    for part in _parts(answer):
        spikes = [n for _, n in part.walk() if isinstance(n, Apply) and n.fn == "impulse"]
        if not spikes:
            rest.append(part)
            continue
        spike = spikes[0]
        order = spike.args[1].value if len(spike.args) > 1 and isinstance(spike.args[1], Int) else 0
        front = _swapped(part, {spike: Int(1)})
        for at, slope in _crossings(spike.args[0], x, known):
            found.append(_Impulse(front, at, order, 1 / (abs(slope) * slope**order)))
    return rest, found


def _swapped(e: Expr, new: Mapping[Expr, Expr]) -> Expr:
    if e in new:
        return new[e]
    kids = tuple(_swapped(c, new) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def _crossings(u: Expr, x: Sym, known: _Known) -> list[tuple[Number, Number]]:
    """The zeros of ``ax + b`` or ``1 - |x|``, each with the slope there"""
    bars = [n for _, n in u.walk() if isinstance(n, Apply) and n.fn == "abs" and not n.free_of(x)]
    found = []
    for sign in (1, -1) if bars else (1,):
        line = _swapped(u, {b: b.args[0] if sign > 0 else Neg(b.args[0]) for b in bars})
        b, a, twice = (known.value(line, {x: mpmath.mpf(v)}) for v in (0, 1, 2))
        if None in (a, b, twice) or abs(twice - 2 * a + b) > CLOSE:
            raise _WrongError("an impulse at a place that is not simple")
        if a == b:
            continue
        at = -b / (a - b)
        value = known.value(u, {x: at})
        if value is not None and abs(value) < CLOSE:
            found.append((at, a - b))
    return found


def _without_impulses(stored: Sequence[str], answer: Expr, x: Sym, known: _Known) -> Expr:
    """What is left of the answer when its impulses are the ones of the reference"""
    rest, spikes = _split(answer, x, known)
    found: dict[tuple[str, int], Number] = {}
    for s in spikes:
        weight = known.value(s.front, {x: s.at})
        if weight is None or (s.order and not s.front.free_of(x)):
            raise _WrongError("an impulse with a front that is not a number")
        key = (mpmath.nstr(mpmath.mpf(s.at), 9), s.order)
        found[key] = found.get(key, mpmath.mpf(0)) + weight * s.size
    wanted = {
        (mpmath.nstr(_stored(a), 9), int(q)): _stored(c)
        for a, q, c in zip(stored[::3], stored[1::3], stored[2::3], strict=True)
    }
    for key in sorted({*found, *wanted}):
        _same(found.get(key, mpmath.mpf(0)), wanted.get(key, mpmath.mpf(0)), f"impulse at {key[0]}")
    return _sum(rest)


def _sum(parts: Sequence[Expr]) -> Expr:
    if not parts:
        return Int(0)
    return parts[0] if len(parts) == 1 else Add(tuple(parts))


# -- weighed numbers -------------------------------------------------------------------------------
def _weighed(stored: Sequence[str], answer: Expr, x: Sym, known: _Known) -> None:
    rest, spikes = _split(answer, x, known)
    calm = _Calm.of(_sum(rest), x, known)
    for place, re_, im_ in zip(stored[::3], stored[1::3], stored[2::3], strict=True):
        c = _stored(place)

        def bell(v: Number, c: Number = c) -> Number:
            return mpmath.exp(-((v - c) ** 2) / 2)

        total = calm.area(bell, c)
        for s in spikes:

            def fronted(v: Number, s: _Impulse = s, bell: Callable[..., Number] = bell) -> Number:
                front = known.value(s.front, {x: v})
                return mpmath.nan if front is None else front * bell(v)

            slope = mpmath.diff(fronted, s.at, s.order) if s.order else fronted(s.at)
            total += (-1) ** s.order * slope * s.size
        _same(total, mpmath.mpc(_stored(re_), _stored(im_)), f"weighed at {place}")


@dataclass(frozen=True)
class _Calm:
    """A function without impulses: formulas between the places at which it changes"""

    x: Sym
    known: _Known
    cuts: tuple[Number, ...]
    """Where a bar, a sign, a step or a case changes, and the poles."""
    poles: tuple[Number, ...]
    f: Expr

    @staticmethod
    def of(f: Expr, x: Sym, known: _Known) -> _Calm:
        kinks: list[Number] = []
        poles: list[Number] = []
        for _, n in f.walk():
            if n.free_of(x):
                continue
            if isinstance(n, Apply) and n.fn in SWITCHING:
                for shift in {"rect": (-0.5, 0.5), "tri": (-1, 0, 1)}.get(n.fn, (0,)):
                    kinks += _zeros(n.args[0], x, known, shift)
            elif isinstance(n, (Lt, Le, Gt, Ge, Eq, Ne)):
                kinks += _zeros(Add((n.lhs, Neg(n.rhs))), x, known)
            for below in _denominators(n):
                poles += _zeros(below, x, known)
        cuts = _apart([*kinks, *poles])
        only = tuple(p for p in cuts if not any(abs(p - k) < CLOSE for k in kinks))
        return _Calm(x, known, cuts, only, f)

    def area(self, bell: Callable[[Number], Number], middle: Number) -> Number:
        if self.f == Int(0):
            return mpmath.mpc(0)
        low, high = middle - REACH, middle + REACH
        cuts = [low, *(c for c in self.cuts if low < c < high), high]
        radius = {
            b: min((b - a) / 3, (c - b) / 3, mpmath.mpf(1) / 4)
            for a, b, c in zip(cuts, cuts[1:], cuts[2:], strict=False)
            if b in self.poles
        }
        total = mpmath.mpc(0)
        for a, b in pairwise(cuts):
            formula = _opened(self.f, {**self.known.env, self.x: (a + b) / 2}, self.known.functions)

            def curve(v: Number, formula: Expr = formula) -> Number:
                value = self.known.value(formula, {self.x: v})
                if value is None:
                    raise _WrongError(f"no value at {self.x.name} = {_shown(v)}")
                return value * bell(v)

            start, stop = a + radius.get(a, 0), b - radius.get(b, 0)
            many = int(mpmath.ceil((stop - start) / 2))
            total += mpmath.quad(
                curve, [start + (stop - start) * k / many for k in range(many + 1)]
            )
            for end, left in ((a, True), (b, False)):
                if end in radius:
                    total += _around(curve, end, radius[end], left=left)
        return total


def _around(curve: Callable[[Number], Number], a: Number, r: Number, *, left: bool) -> Number:
    """Half of the way around a pole, the mean of above and below; ``left``: a piece begins"""
    first, last = (mpmath.pi / 2, 0) if left else (mpmath.pi, mpmath.pi / 2)

    def turn(way: int) -> Number:
        def step(v: Number) -> Number:
            out = r * mpmath.expj(way * v)
            return curve(a + out) * mpmath.mpc(0, way) * out

        return mpmath.quad(step, [first, last])

    return (turn(1) + turn(-1)) / 2


def _denominators(n: Expr) -> list[Expr]:
    if isinstance(n, Frac):
        return [n.den]
    negative = isinstance(n, Pow) and (
        isinstance(n.exp, Neg) or (isinstance(n.exp, Int) and n.exp.value < 0)
    )
    return [n.base] if negative and isinstance(n, Pow) else []


def _zeros(u: Expr, x: Sym, known: _Known, shift: float = 0) -> list[Number]:
    """The real zeros of the factors of ``u``, each of them a polynomial"""
    if u.free_of(x):
        return []
    if isinstance(u, Mul):
        return [r for f in u.factors for r in _zeros(f, x, known)]
    if isinstance(u, Pow) and u.exp.free_of(x):
        return [] if isinstance(u.base, Const) else _zeros(u.base, x, known)
    if isinstance(u, (Neg, Root)):
        return _zeros(u.arg if isinstance(u, Neg) else u.radicand, x, known, -shift)
    bars = [n for _, n in u.walk() if isinstance(n, Apply) and n.fn == "abs" and not n.free_of(x)]
    out: list[Number] = []
    for sign in (1, -1) if bars else (1,):
        smooth = _swapped(u, {b: b.args[0] if sign > 0 else Neg(b.args[0]) for b in bars})
        for r in _polynomial_zeros(smooth, x, known, shift):
            value = known.value(u, {x: r})
            if value is not None and abs(value - shift) < CLOSE:
                out.append(r)
    return out


def _polynomial_zeros(u: Expr, x: Sym, known: _Known, shift: float) -> list[Number]:
    """From the values at a few places; a function that is no polynomial has a zero only at 0"""
    size = 9
    nodes = [mpmath.mpf(k) / 2 + mpmath.mpf("0.125") for k in range(-size, size)]
    values = [known.value(u, {x: v}) for v in nodes]
    if None not in values:
        table = [[v**k for k in range(size)] for v in nodes[:size]]
        found = mpmath.lu_solve(mpmath.matrix(table), mpmath.matrix(values[:size]))
        p = [found[k] for k in range(size)]
        p[0] -= shift
        while p and abs(p[-1]) < mpmath.mpf(10) ** -15:
            p.pop()
        fits = all(
            abs(mpmath.polyval(p[::-1], v) + shift - w) < mpmath.mpf(10) ** -12
            for v, w in zip(nodes[size:], values[size:], strict=True)
        )
        if fits:
            roots = mpmath.polyroots(p[::-1], maxsteps=400, extraprec=200) if len(p) > 1 else []
            return [mpmath.re(r) for r in roots if abs(mpmath.im(r)) < mpmath.mpf(10) ** -9]
    at_0 = known.value(u, {x: mpmath.mpf(0)})
    if at_0 is not None and at_0 != 0:
        return []
    return [mpmath.mpf(0)]


def _apart(places: Iterable[Number]) -> tuple[Number, ...]:
    out: list[Number] = []
    for v in sorted(places):
        if not out or v - out[-1] > CLOSE:
            out.append(v)
    return tuple(out)


def _opened(e: Expr, inside: Env, functions: Functions) -> Expr:
    """``e`` near a place, without bars, signs, steps and cases, so that it can be continued"""
    if isinstance(e, Piecewise):
        chosen = mp_piece(e, inside, functions)
        return Int(0) if chosen is None else _opened(chosen, inside, functions)
    if isinstance(e, Apply) and e.fn in SWITCHING:
        u = _opened(e.args[0], inside, functions)
        value = mp_value(u, inside, functions)
        if value is None:
            raise _WrongError("a switch without a value")
        v = mpmath.re(value)
        if e.fn == "abs":
            return u if v > 0 else Neg(u)
        if e.fn == "sgn":
            return Int(1 if v > 0 else -1)
        if e.fn == "step":
            return Int(1 if v > 0 else 0)
        if e.fn == "rect":
            return Int(1 if 2 * abs(v) < 1 else 0)
        return Int(0) if abs(v) > 1 else Add((Int(1), Neg(u) if v > 0 else u))
    kids = tuple(_opened(c, inside, functions) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


# -- where a transform exists ----------------------------------------------------------------------
def _claims(where: Sequence[str]) -> list[Expr]:
    """The conditions without those in words"""
    parts = [p.strip() for latex in where for p in latex.split(r"\text{ and }")]
    return [_plain(parse_latex(p).expr) for p in parts if r"\text" not in p]


def _set(oracle: Oracle, claims: Sequence[Expr], s: Sym, known: _Known) -> None:
    if "oracle_from" in oracle:
        _ends(claims, s, [oracle["oracle_from"], "+inf"], known)
    elif "oracle_radius" in oracle:
        low, *high = str(oracle["oracle_radius"]).split()
        outer = [v for v in high if mpmath.mpf(v) != 0]  # 0: no outer circle
        _ends(claims, s, [low, *(outer or ["+inf"])], known, circle=True)
    elif "oracle_strip" in oracle:
        _ends(claims, s, str(oracle["oracle_strip"]).split(), known)
    else:
        letters = [c for c in claims if free_letters(c) <= set(known.env)]
        if not all(_holds(c, known, {}) for c in letters):
            raise _WrongError("the conditions leave out the numbers of the reference")


def _ends(
    claims: Sequence[Expr], s: Sym, ends: Sequence[str], known: _Known, *, circle: bool = False
) -> None:
    """The conditions hold up to the ends of the set and not behind them."""

    def inside(v: Number) -> bool:
        return all(_holds(c, known, {s: v}) for c in claims)

    for text, way in zip(ends, (1, -1), strict=True):
        end = mpmath.mpf(text)
        if mpmath.isinf(end):
            if not inside(mpmath.mpf(-WIDE * way)):
                raise _WrongError(f"the conditions leave out {s.name} = {-WIDE * way}")
            continue
        room = NEAR * max(1, abs(end))
        if circle and end == 0 and way > 0:
            if not inside(room):
                raise _WrongError(f"the conditions leave out {s.name} = {_shown(room)}")
            continue
        if not inside(end + way * room):
            raise _WrongError(f"the conditions leave out {s.name} = {_shown(end + way * room)}")
        if inside(end - way * room):
            raise _WrongError(f"the conditions allow {s.name} = {_shown(end - way * room)}")


def _holds(claim: Expr, known: _Known, at: Env) -> bool:
    if isinstance(claim, And):
        return all(_holds(c, known, at) for c in claim.items)
    if isinstance(claim, Or):
        return any(_holds(c, known, at) for c in claim.items)
    if not isinstance(claim, (Lt, Le, Gt, Ge, Eq, Ne)):
        raise _WrongError("a condition of another kind")
    a, b = (known.value(e, at) for e in (claim.lhs, claim.rhs))
    if a is None or b is None:
        raise _WrongError("a condition without a value")
    gap = mpmath.re(a - b)
    if isinstance(claim, (Eq, Ne)):
        return bool(abs(a - b) < CLOSE) == isinstance(claim, Eq)
    if abs(gap) < CLOSE:
        return isinstance(claim, (Le, Ge))
    return bool(gap < 0) == isinstance(claim, (Lt, Le))


# -- Fourier series --------------------------------------------------------------------------------
def _series(oracle: Oracle, latex: str, where: Sequence[str], known: _Known) -> None:
    goal = _plain(parse_latex(latex).expr)
    parts: tuple[Expr, ...] = goal.items if isinstance(goal, Tuple) else (goal,)
    equations = [p for p in parts if isinstance(p, Eq)]
    if not equations or not isinstance(equations[0].lhs, Apply):
        raise _WrongError(f"{latex} is not a series")
    series, others = equations[0], equations[1:]
    assert isinstance(series.lhs, Apply)
    (x,) = series.lhs.args
    if not isinstance(x, Sym):
        raise _WrongError(f"{latex} is not a series")
    known = _Known(known.env, _coefficients(others, known))
    low, high = (_stored(v) for v in oracle["oracle_ends"])
    first = _first_terms(series.rhs)
    at = [low + (high - low) * j / PLACES for j in range(PLACES)]
    values = [known.value(first, {x: v}) for v in at]
    if None in values:
        raise _WrongError("the series has no value at some places")
    for name, wave in (("cos", mpmath.cospi), ("sin", mpmath.sinpi)):
        for n, wanted in enumerate(oracle[f"oracle_{name}"], 0 if name == "cos" else 1):
            turned = [wave(2 * n * v / (high - low)) for v in at]
            found = 2 * mpmath.fdot(values, turned) / PLACES
            _same(found, _stored(wanted), f"coefficient {name} {n}")
    _where_equal(oracle, _claims(where), x, known)


def _coefficients(others: Sequence[Expr], known: _Known) -> dict[str, Callable[[Number], Number]]:
    """``c_n = …`` and ``c_0 = …``, written next to the series"""
    special: dict[int, Expr] = {}
    general: dict[str, tuple[Expr, Sym]] = {}
    for eq in others:
        if not isinstance(eq, Eq) or not isinstance(eq.lhs, Apply):
            raise _WrongError("something else next to the series")
        (n,) = eq.lhs.args
        if isinstance(n, Sym):
            general[eq.lhs.fn] = (eq.rhs, n)
        else:
            value = known.value(n)
            special[int(value)] = eq.rhs

    def of(body: Expr, n: Sym) -> Callable[[Number], Number]:
        def c(at: Number) -> Number:
            k = int(mpmath.nint(mpmath.re(at)))
            value = known.value(special[k]) if k in special else known.value(body, {n: at})
            return mpmath.nan if value is None else value

        return c

    return {name: of(*pair) for name, pair in general.items()}


def _first_terms(e: Expr) -> Expr:
    kids = tuple(_first_terms(c) for c in e.children())
    e = e if kids == e.children() else e.rebuild(kids)
    if not isinstance(e, Sum) or e.upper != Const(ConstKind.INF):
        return e
    if isinstance(e.lower, Int):
        return replace(e, upper=num(e.lower.value + 2 * TERMS))
    return replace(e, lower=num(-TERMS), upper=num(TERMS))


def _where_equal(oracle: Oracle, claims: Sequence[Expr], x: Sym, known: _Known) -> None:
    """The conditions leave out the places with another value, and no others."""
    low, high = (_stored(v) for v in oracle["oracle_ends"])
    if oracle.get("oracle_half"):
        low = mpmath.mpf(0)
    jumps = [_stored(v) for v in oracle.get("oracle_jumps", [])]
    for at in jumps:
        if all(_holds(c, known, {x: at}) for c in claims):
            raise _WrongError(f"the series is not the function at {_shown(at)}")
    inside = [low + (high - low) * k / 37 for k in range(1, 37)]
    ends = [low, high, *(_stored(v) for v in oracle.get("oracle_corners", []))]
    for at in (*inside, *ends):
        far = all(abs(at - j) > CLOSE for j in jumps)
        if far and not all(_holds(c, known, {x: at}) for c in claims):
            raise _WrongError(f"the conditions leave out {x.name} = {_shown(at)}")
