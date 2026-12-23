r"""Oracle references for the corpora of ADR-0018 (work package P4.9g).

A development tool, not engine code. For every problem of the corpora of
function analysis, optimization, applications of integrals and identities
(``tests/corpora/analysis_v1.toml``, ``optimization_v1.toml``,
``applications_v1.toml``, ``identities_v1.toml``) it reads the LaTeX with
:func:`incal.parse.parse_latex`, routes it with its task
(:func:`incal.router.route`: the function, its variables and interval, the
constraints, the region), converts the function to SymPy
(:func:`incal.oracle.to_sympy`) and computes the reference with SymPy
alone, by the conventions of ADR-0018 §4 and §8, in the answer language of
§3 (``oracle_answer``):

* ``domain``: ``continuous_domain`` (with the interval);
* ``range``: ``function_range`` on the domain;
* ``intercepts``: ``solveset(f = 0)`` on the domain, and ``f(0)``;
* ``parity``: ``f(-x) ∓ f(x)`` simplified to 0, or a point where neither;
* ``period``: ``periodicity``, then divided by a prime ``p`` while
  ``f(x + T/p) - f(x)`` simplifies to 0 (``periodicity`` answers ``2\pi``
  for ``\sin^2 x``);
* ``asymptotes``: one-sided ``limit`` at the finite boundary points of the
  domain; ``limit`` of ``f``, ``f/x`` and ``f - mx`` at ``±∞``;
* ``critical_points``, ``monotonicity``, ``extrema``, ``concavity``,
  ``inflection_points``: the points inside the domain where ``f'``
  (``f''``) is 0 (``solveset``) or not continuous (``continuous_domain``,
  and the zeros of the arguments of ``|…|``) cut it into open cells; the
  sign of ``f'`` (``f''``) in each cell at a point inside it (50 digits);
  cells of the same sign joined across a point where ``f`` is continuous
  (monotonicity), or where the one-sided limits of ``f'`` do not jump the
  wrong way (concavity, ``limit``); local extrema by the first-derivative
  test, inflection points where the sign of ``f''`` changes. In several
  variables, ``solve`` of the gradient and the Hessian test;
* ``maximize``, ``minimize``: the closed-interval method (values at the
  critical points and closed ends, ``limit`` at the other ends); in several
  variables a quadratic function by its Hessian; a linear constraint by
  substitution into one variable; a constraint on a bounded quadric
  (positive definite) by Lagrange multipliers (``solve``);
* ``area``, ``volume``, ``arc_length``: the crossing points (``solveset``;
  without a closed form, ``minimum`` and ``maximum`` of the difference show
  it keeps one sign) and ``integrate`` of ``|f - g|``, of
  ``π|(f-c)^2 - (g-c)^2|`` or ``2π|x - c|(f - g)``, and of
  ``\sqrt{1 + f'^2}`` (factored, with a positive variable on a positive
  interval, so the root of a square is taken); ``oracle_value`` is
  the value to 40 digits by mpmath's ``quad`` (of the double integral
  ``2π∬ρ\,dA`` for a volume), which must agree with the exact value to
  ``10^{-30}``; without a closed form only ``oracle_value`` is stored;
* ``prove``: the identity holds when ``L - R`` simplifies to 0 (also after
  ``expand_trig`` and rewriting in sines and cosines) and is 0 at 12
  seeded points; it fails when it is not 0 at one of them.

Every reference is confirmed by numbers at 50 digits (mpmath, through
SymPy's ``evalf``): the values of ``f`` inside the domain (for every task:
``continuous_domain`` gives ℝ for ``x^{2/3}``, whose values SymPy does not
take real for ``x < 0``) and just outside it, the
zeros and critical points, values in the range, a scan of ``[-10, 10]``
for sign changes not listed, the limits at points near the asymptotes;
a problem whose numbers disagree is dropped and reported (exit status 1).

``--check`` recomputes every reference and compares it with the stored one
(the same text, or the same claims by :mod:`incal.corpus_claims`; values
to ``10^{-30}``). ``incal corpus run --check-answers`` compares incal's
answers with them.

Runs are deterministic: the tool re-executes itself with
``PYTHONHASHSEED=0`` and works in file order. Engine output is never read
here, and SymPy reads no string: every expression comes from incal's
parser through :func:`incal.oracle.to_sympy`.

Usage (from ``engine/``)::

    python tools/analysis_corpus_check.py CORPUS [--check] [--only ID[,ID...]] [--jobs N] [--quiet]
"""

from __future__ import annotations

import argparse
import os
import random
import re
import sys
import tomllib
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from typing import Any, cast

import mpmath
import sympy
from sympy import S
from sympy.calculus.util import continuous_domain, function_range, maximum, minimum, periodicity

from incal.corpus_claims import answer_issue
from incal.ir.claims import PARTS_LATEX, PHRASES
from incal.ir.nodes import And, Claim, Eq, Expr, Sym
from incal.oracle import OracleError, OracleTimeoutError, from_sympy, time_limit, to_sympy
from incal.parse import parse_latex
from incal.present.latex import CONNECTIVES, to_latex
from incal.present.schema import AnswerDoc
from incal.router import route
from incal.router.problem import Problem as Routed

DPS = 50
DIGITS = 40
CLOSE = mpmath.mpf(10) ** -30
APART = mpmath.mpf(10) ** -20
SECONDS = 120.0
"""SymPy's time for one problem."""
MANAGED = ("oracle_answer", "oracle_value")
OR = f" {CONNECTIVES['Or']} "
AND = f" {CONNECTIVES['And']} "
K = sympy.Symbol("k", integer=True)
"""The integer of a family ``a + p k``."""
LETTERS = {"area": "A", "volume": "V", "arc_length": "L"}

mpmath.mp.dps = DPS


class NoReferenceError(Exception):
    """The oracle gives no reference for this problem."""


# -- problems -----------------------------------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """A corpus problem and its stored keys."""

    id: str
    latex: str
    task: str
    stored: dict[str, Any]


@dataclass
class Reference:
    """A reference: the answer in the language of ADR-0018 §3 and, for an
    application, the value to 40 digits."""

    answer: str | None
    value: str | None = None
    notes: list[str] = field(default_factory=list)


def load(path: Path) -> list[Problem]:
    data = tomllib.loads(path.read_text("utf-8"))
    return [
        Problem(str(raw["id"]), str(raw["latex"]), str(raw.get("task", "auto")), dict(raw))
        for raw in data.get("problem", [])
    ]


@dataclass(frozen=True)
class Reading:
    """A problem as SymPy sees it."""

    routed: Routed
    f: sympy.Expr
    xs: tuple[sympy.Symbol, ...]
    interval: sympy.Set


def read(p: Problem) -> Reading:
    routed = route(parse_latex(p.latex).expr, p.task)
    fn = routed.function
    if fn is None:
        return Reading(routed, S.Zero, (), S.Reals)
    xs = tuple(cast("sympy.Symbol", to_sympy(v)) for v in fn.variables)
    interval = S.Reals if fn.interval is None else statement_set(fn.interval, xs[0])
    return Reading(routed, to_sympy(fn.body), xs, interval)


def statement_set(e: Expr, x: sympy.Symbol) -> sympy.Set:
    """``-2 \\le x \\le 3`` (or one relation) as a SymPy set."""
    parts = e.items if isinstance(e, And) else (e,)
    out: sympy.Set = S.Reals
    for part in parts:
        out = out.intersect(to_sympy(part).as_set())
    return out


# -- numbers ------------------------------------------------------------------------------------
def real_at(e: sympy.Expr, point: dict[sympy.Symbol, sympy.Expr]) -> mpmath.mpf | None:
    """``e`` at ``point`` to 50 digits, if it is a finite real number."""
    try:
        v = sympy.N(e.xreplace(point), DPS)
    except (ZeroDivisionError, ValueError, TypeError):
        return None
    if not v.is_number or v.has(sympy.zoo, sympy.nan, sympy.oo, -sympy.oo, sympy.AccumBounds):
        return None
    re_, im_ = (sympy.Float(c, DPS) for c in v.as_real_imag())
    if abs(im_) > sympy.Float(10) ** -40:
        return None
    return mpmath.mpf(re_._mpf_)


def mp(v: sympy.Expr) -> mpmath.mpf:
    """A real number of SymPy to 50 digits."""
    out = real_at(v, {})
    if out is None:
        raise NoReferenceError(f"{v} is not a real number")
    return out


def same(a: sympy.Expr, b: sympy.Expr) -> bool:
    """Two numbers equal to 30 digits; ``NoReferenceError`` when neither equal
    nor 20 digits apart."""
    if a == b:
        return True
    if a.is_infinite or b.is_infinite:
        return False
    d = abs(mp(a) - mp(b))
    if d < CLOSE:
        return True
    if d > APART:
        return False
    raise NoReferenceError(f"cannot tell {a} and {b} apart")


def tex(v: sympy.Expr) -> str:
    return to_latex(from_sympy(sympy.nsimplify(v) if v.is_Float else v))


def tidy(v: sympy.Expr) -> sympy.Expr:
    """A value in a readable exact form."""
    return sympy.radsimp(sympy.simplify(v))


def seeded(p: Problem) -> random.Random:
    return random.Random(f"{p.id}|{p.latex}|{p.task}")


# -- sets ---------------------------------------------------------------------------------------
def pieces(s: sympy.Set) -> list[sympy.Interval]:
    """The intervals of a set that is a union of intervals."""
    if s is S.EmptySet:
        return []
    if s == S.Reals:
        return [sympy.Interval(-sympy.oo, sympy.oo)]
    if isinstance(s, sympy.Interval):
        return [s]
    if isinstance(s, sympy.Union) and all(isinstance(a, sympy.Interval) for a in s.args):
        return sorted(cast("list[sympy.Interval]", list(s.args)), key=lambda i: _key(i.start))
    raise NoReferenceError(f"not a union of intervals: {s}")


def _key(v: sympy.Expr) -> mpmath.mpf:
    if v == -sympy.oo:
        return -mpmath.inf
    if v == sympy.oo:
        return mpmath.inf
    return mp(v)


def interval_text(i: sympy.Interval) -> str:
    left = "\\left(" if i.left_open or i.start.is_infinite else "\\left["
    right = "\\right)" if i.right_open or i.end.is_infinite else "\\right]"
    return f"{left}{tex(i.start)}, {tex(i.end)}{right}"


def set_text(s: sympy.Set) -> str:
    if s == S.Reals:
        return "\\mathbb{R}"
    if s is S.EmptySet:
        return "\\varnothing"
    if isinstance(s, sympy.FiniteSet):
        return "\\left\\{" + ", ".join(tex(v) for v in sorted(s.args, key=_key)) + "\\right\\}"
    return " \\cup ".join(interval_text(i) for i in pieces(s))


def families(s: sympy.Set) -> tuple[list[sympy.Expr], list[sympy.Expr]]:
    """The numbers and the families ``a + p k`` (in ``k``) of a solution set."""
    parts = list(s.args) if isinstance(s, sympy.Union) else [s]
    numbers: list[sympy.Expr] = []
    fams: list[sympy.Expr] = []
    for part in parts:
        if part is S.EmptySet:
            continue
        if isinstance(part, sympy.FiniteSet):
            numbers += sorted(part.args, key=_key)
        elif isinstance(part, sympy.ImageSet) and part.base_sets == (S.Integers,):
            (n,) = part.lamda.variables
            fams.append(sympy.expand(part.lamda.expr.xreplace({n: K})))
        else:
            raise NoReferenceError(f"not numbers or families: {part}")
    return numbers, sorted(fams, key=lambda e: _key(e.subs(K, 0)))


def interior(s: sympy.Set) -> sympy.Set:
    return sympy.Union(*(sympy.Interval.open(i.start, i.end) for i in pieces(s)))


def label(kind: str, items: Sequence[str]) -> str:
    p = PHRASES[kind]
    if not items:
        return f"\\text{{{p.none}}}"
    return f"\\text{{{p.label(len(items))}}} " + ",\\ ".join(items)


def parts(*texts: str) -> str:
    return PARTS_LATEX.join(texts)


def call(name: str, args: Sequence[sympy.Expr]) -> str:
    inner = ", ".join(tex(a) for a in args)
    if len(args) == 1 and not args[0].is_Atom:
        return f"{name}\\left({inner}\\right)"
    return f"{name}({inner})"


def point_text(coords: Sequence[sympy.Expr]) -> str:
    inner = ", ".join(tex(c) for c in coords)
    if all(c.is_Atom or (c.is_Number and c.is_negative) for c in coords):
        return f"({inner})"
    return f"\\left({inner}\\right)"


# -- one variable: the domain and the cells ----------------------------------------------------
def domain(r: Reading) -> sympy.Set:
    x = r.xs[0]
    try:
        with time_limit(SECONDS):
            d = continuous_domain(r.f, x, S.Reals)
    except NotImplementedError as err:
        raise NoReferenceError("continuous_domain cannot") from err
    d = d.intersect(r.interval)
    confirm_domain(r, d, random.Random(f"{r.f}|{r.interval}"))
    return d


def confirm_domain(r: Reading, d: sympy.Set, rng: random.Random) -> None:
    """``f`` is real inside the domain and not defined just outside it, or
    at the points it leaves out (``continuous_domain`` gives ℝ for
    ``x^{2/3}``, whose values SymPy does not take real for ``x < 0``)."""
    x = r.xs[0]
    if isinstance(d, sympy.Complement) and d.args[0] == S.Reals:
        numbers, fams = families(d.args[1])
        for v in numbers + [f.subs(K, n) for f in fams for n in (-1, 0, 1)]:
            if real_at(r.f, {x: v}) is not None:
                raise NoReferenceError(f"f is defined at {v}, left out of the domain")
        for _ in range(8):
            v = sympy.Rational(rng.randint(-9999, 9999), 1000)
            if real_at(r.f, {x: v}) is None:
                raise NoReferenceError(f"f is not real at {v}, inside the domain {d}")
        return
    for i in pieces(d):
        for v in _inside(i, rng):
            if real_at(r.f, {x: v}) is None:
                raise NoReferenceError(f"f is not real at {v}, inside the domain {d}")
        for end, outside in ((i.start, -1), (i.end, 1)):
            if end.is_infinite:
                continue
            v = end + sympy.Rational(outside, 10**6)
            if v not in d and r.interval.contains(v) is S.true and real_at(r.f, {x: v}) is not None:
                raise NoReferenceError(f"f is real at {v}, outside the domain {d}")


def _pieces_or_none(d: sympy.Set) -> list[sympy.Interval]:
    try:
        return pieces(d)
    except NoReferenceError:
        return []


def _inside(i: sympy.Interval, rng: random.Random) -> list[sympy.Expr]:
    """Points inside an interval (``[-12, 12]`` for an infinite end): 9 evenly
    spaced, then 6 at random."""
    lo = -12 if i.start.is_infinite else mp(i.start)
    hi = 12 if i.end.is_infinite else mp(i.end)
    ts = [mpmath.mpf(n) / 10 for n in range(1, 10)]
    ts += [mpmath.mpf(rng.randint(1, 999)) / 1000 for _ in range(6)]
    out = [sympy.Rational(str(mpmath.nstr(lo + (hi - lo) * t, 20))) for t in ts]
    return [v for v in out if i.contains(v) is S.true]


def kinks(e: sympy.Expr, x: sympy.Symbol, where: sympy.Set) -> sympy.Set:
    """The zeros of the arguments of ``|…|`` and ``sign`` in ``e``."""
    out: sympy.Set = S.EmptySet
    for node in sympy.preorder_traversal(e):
        if isinstance(node, (sympy.Abs, sympy.sign)):
            out = out.union(sympy.solveset(node.args[0], x, where))
    return out


def cut_points(g: sympy.Expr, r: Reading, d: sympy.Set) -> list[sympy.Expr]:
    """The points inside ``d`` where ``g`` is 0 or not continuous, in order."""
    x = r.xs[0]
    inner = interior(d)
    with time_limit(SECONDS):
        zeros = sympy.solveset(g, x, inner)
        try:
            gaps = inner - continuous_domain(g, x, inner)
        except NotImplementedError:
            gaps = S.EmptySet
        found = zeros.union(gaps).union(kinks(r.f, x, inner)).union(kinks(g, x, inner))
    if not isinstance(found, sympy.FiniteSet) and found is not S.EmptySet:
        raise NoReferenceError(f"not finitely many points: {found}")
    return sorted(found.args, key=_key) if found is not S.EmptySet else []


@dataclass(frozen=True)
class Cell:
    lo: sympy.Expr
    hi: sympy.Expr
    sign: int


def cells(g: sympy.Expr, cuts: Sequence[sympy.Expr], r: Reading, d: sympy.Set) -> list[Cell]:
    """The open cells of the inside of ``d`` cut at ``cuts``, with the sign
    of ``g`` in each."""
    x = r.xs[0]
    out: list[Cell] = []
    for i in pieces(d):
        ends = [
            i.start,
            *[c for c in cuts if i.contains(c) is S.true and c not in (i.start, i.end)],
            i.end,
        ]
        for lo, hi in pairwise(ends):
            signs = {_sign(g, x, v) for v in _samples(lo, hi)}
            if len(signs) != 1:
                raise NoReferenceError(f"the sign of {g} changes inside ({lo}, {hi})")
            out.append(Cell(lo, hi, signs.pop()))
    return out


def _samples(lo: sympy.Expr, hi: sympy.Expr) -> list[sympy.Expr]:
    if lo.is_infinite and hi.is_infinite:
        return [sympy.Rational(1, 3), sympy.Rational(-7, 3)]
    if lo.is_infinite:
        return [hi - sympy.Rational(1, 2), hi - 2]
    if hi.is_infinite:
        return [lo + sympy.Rational(1, 2), lo + 2]
    a, b = _rational_near(lo), _rational_near(hi)
    return [a + (b - a) / 2, a + (b - a) / 3]


def _rational_near(v: sympy.Expr) -> sympy.Rational:
    return sympy.Rational(mpmath.nstr(mp(v), 45))


def _sign(g: sympy.Expr, x: sympy.Symbol, v: sympy.Expr) -> int:
    value = real_at(g, {x: v})
    if value is None:
        raise NoReferenceError(f"{g} is not defined at {v}")
    if abs(value) < CLOSE:
        return 0
    if abs(value) < APART:
        raise NoReferenceError(f"the sign of {g} at {v} is too close to 0")
    return 1 if value > 0 else -1


def continuous_at(r: Reading, c: sympy.Expr) -> bool:
    """``f`` is continuous at the point ``c`` (both one-sided limits are ``f(c)``)."""
    x = r.xs[0]
    value = real_at(r.f, {x: c})
    if value is None:
        return False
    with time_limit(SECONDS):
        sides = [sympy.limit(r.f, x, c, d) for d in ("-", "+")]
    return all(s.is_finite and same(s, sympy.Float(value, DPS)) for s in sides)


def runs(cs: Sequence[Cell], join: Callable[[Cell, Cell], bool]) -> list[Cell]:
    """Adjacent cells of one sign joined where ``join`` says."""
    out: list[Cell] = []
    for c in cs:
        if out and out[-1].hi == c.lo and out[-1].sign == c.sign and join(out[-1], c):
            out[-1] = Cell(out[-1].lo, c.hi, c.sign)
        else:
            out.append(c)
    return out


def spans(cs: Sequence[Cell], sign: int) -> list[str]:
    return [interval_text(sympy.Interval.open(c.lo, c.hi)) for c in cs if c.sign == sign]


# -- one variable: the tasks -------------------------------------------------------------------
def domain_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    d = domain(r)
    if isinstance(d, sympy.Complement) and d.args[0] == S.Reals:
        numbers, fams = families(d.args[1])
        left = [*numbers, *fams]
        if not left:
            raise NoReferenceError(f"an empty complement: {d}")
        return AND.join(f"{x.name} \\neq {tex(v)}" for v in left)
    return f"{x.name} \\in {set_text(d)}"


def range_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    d = domain(r)
    with time_limit(SECONDS):
        values = function_range(r.f, x, d)
    for i in _pieces_or_none(d):
        for v in _inside(i, rng):
            y = real_at(r.f, {x: v})
            if y is None or values.contains(sympy.Float(y, DPS)) is not S.true:
                raise NoReferenceError(f"f({v}) = {y} is not in the range {values}")
    for i in pieces(values):
        for end, is_open in ((i.start, i.left_open), (i.end, i.right_open)):
            if end.is_infinite:
                continue
            with time_limit(SECONDS):
                hit = sympy.solveset(r.f - end, x, d)
            if (hit is S.EmptySet) != bool(is_open):
                raise NoReferenceError(
                    f"the end {end} of the range is {'not ' if is_open else ''}attained"
                )
    name = r.routed.function.name if r.routed.function else "f"
    return f"{name}({x.name}) \\in {set_text(values)}"


def intercepts_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    d = domain(r)
    with time_limit(SECONDS):
        zeros = sympy.solveset(r.f, x, d)
    numbers, fams = families(zeros)
    for v in numbers + [f.subs(K, n) for f in fams for n in (-2, 0, 3)]:
        value = real_at(r.f, {x: v})
        if value is None or abs(value) > CLOSE:
            raise NoReferenceError(f"f({v}) is not 0")
    if not fams:
        _scan_zeros(r, d, numbers)
    xs = [point_text((v, S.Zero)) for v in [*numbers, *fams]]
    y = r.f.subs(x, 0) if d.contains(0) is S.true else None
    ys = [] if y is None else [point_text((S.Zero, tidy(y)))]
    return parts(label("x_intercepts", xs), label("y_intercept", ys))


def _scan_zeros(r: Reading, d: sympy.Set, zeros: Sequence[sympy.Expr]) -> None:
    """Every sign change of ``f`` in ``[-10, 10]`` is near a zero listed
    or an end of the domain."""
    x = r.xs[0]
    near = [mp(z) for z in zeros] + [
        mp(e) for i in _pieces_or_none(d) for e in (i.start, i.end) if not e.is_infinite
    ]
    prev: tuple[mpmath.mpf, mpmath.mpf] | None = None
    for n in range(-1000, 1001):
        t = mpmath.mpf(n) / 100 + mpmath.mpf(1) / 7919
        v = real_at(r.f, {x: sympy.Rational(mpmath.nstr(t, 30))})
        if v is None:
            prev = None
            continue
        if (
            prev is not None
            and prev[1] * v < 0
            and not any(prev[0] - 0.02 <= z <= t + 0.02 for z in near)
        ):
            raise NoReferenceError(f"f changes sign near {t}, at no zero listed")
        prev = (t, v)


def parity_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    name = r.routed.function.name if r.routed.function else "f"
    mirrored = r.f.subs(x, -x)
    points = [sympy.Rational(rng.randint(1, 2999), 1000) for _ in range(12)]
    for kind, d in (("even", mirrored - r.f), ("odd", mirrored + r.f)):
        with time_limit(SECONDS):
            zero = sympy.simplify(d) == 0
        if not zero:
            continue
        for v in points:
            a, b = real_at(r.f, {x: v}), real_at(r.f, {x: -v})
            if (a is None) != (b is None):
                raise NoReferenceError(f"the domain is not symmetric at {v}")
            if a is not None and abs(real_at(d, {x: v}) or 0) > CLOSE:
                raise NoReferenceError(f"f is not {kind} at {v}, against simplify")
        return f"{name} \\text{{{PHRASES[kind].one}}}"
    for v in points:
        a, b = real_at(r.f, {x: v}), real_at(r.f, {x: -v})
        if (a is None) != (b is None) or (
            a is not None and b is not None and abs(a - b) > APART and abs(a + b) > APART
        ):
            return f"{name} \\text{{{PHRASES['neither'].one}}}"
    raise NoReferenceError("no point shows f neither even nor odd")


PRIMES = (2, 3, 5, 7, 11, 13)


def period_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    with time_limit(SECONDS):
        t = periodicity(r.f, x)
    if t is None:
        return label("period", [])
    points = [sympy.Rational(rng.randint(-2999, 2999), 1000) for _ in range(12)]

    def is_period(p: sympy.Expr) -> bool:
        with time_limit(SECONDS):
            exact = sympy.simplify(r.f.subs(x, x + p) - r.f) == 0
        apart = [
            abs(a - b)
            for v in points
            if (a := real_at(r.f, {x: v + p})) is not None
            and (b := real_at(r.f, {x: v})) is not None
        ]
        if exact and any(d > CLOSE for d in apart):
            raise NoReferenceError(f"{p} simplifies to a period but is not one at a point")
        if not exact and not any(d > APART for d in apart):
            raise NoReferenceError(f"{p} is a period at every point, not by simplify")
        return exact

    if not is_period(t):
        raise NoReferenceError(f"periodicity's {t} is not a period")
    smaller = True
    while smaller:
        smaller = False
        for p in PRIMES:
            if is_period(t / p):
                t, smaller = t / p, True
                break
    return label("period", [tex(t)])


def asymptotes_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    d = domain(r)
    vertical: list[str] = []
    if isinstance(d, sympy.Complement) and d.args[0] == S.Reals:
        numbers, fams = families(d.args[1])
        with time_limit(SECONDS):
            period = periodicity(r.f, x)
        for fam in fams:
            step = sympy.expand(fam.subs(K, 1) - fam.subs(K, 0))
            if period is None or not (step / period).is_integer:
                raise NoReferenceError(f"a family {fam} that is not a multiple of a period")
            if _infinite_beside(r, fam.subs(K, 0)):
                vertical.append(f"{x.name} = {tex(fam)}")
        ends = numbers
        unbounded = (True, True)
        if period is not None and not _constant(r):
            unbounded = (False, False)  # a periodic function has no limit at ±∞
    else:
        ps = pieces(d)
        ends = sorted({e for i in ps for e in (i.start, i.end) if not e.is_infinite}, key=_key)
        unbounded = (ps[0].start == -sympy.oo, ps[-1].end == sympy.oo) if ps else (False, False)
    for c in ends:
        if _infinite_beside(r, c):
            vertical.append(f"{x.name} = {tex(c)}")
    horizontal: list[sympy.Expr] = []
    slant: list[tuple[sympy.Expr, sympy.Expr]] = []
    for at, ok in ((sympy.oo, unbounded[1]), (-sympy.oo, unbounded[0])):
        if not ok:
            continue
        lim = _limit(r.f, x, at)
        if lim is not None and lim.is_finite:
            if not any(same(lim, h) for h in horizontal):
                horizontal.append(tidy(lim))
            _confirm_line(r, at, S.Zero, lim)
            continue
        m = _limit(r.f / x, x, at)
        if m is None or not m.is_finite or m == 0:
            continue
        b = _limit(r.f - m * x, x, at)
        if b is None or not b.is_finite:
            continue
        _confirm_line(r, at, m, b)
        if not any(same(m, m2) and same(b, b2) for m2, b2 in slant):
            slant.append((tidy(m), tidy(b)))
    return parts(
        label("vertical_asymptotes", vertical),
        label("horizontal_asymptotes", [f"y = {tex(h)}" for h in horizontal]),
        label(
            "slant_asymptotes",
            [f"y = {tex(sympy.expand(m * sympy.Symbol('x') + b))}" for m, b in slant],
        ),
    )


def _constant(r: Reading) -> bool:
    return bool(sympy.diff(r.f, r.xs[0]) == 0)


def _limit(
    e: sympy.Expr, x: sympy.Symbol, at: sympy.Expr, direction: str = "+"
) -> sympy.Expr | None:
    try:
        with time_limit(SECONDS):
            v = sympy.limit(e, x, at, direction)
    except (NotImplementedError, ValueError, TypeError):
        return None
    if v.has(sympy.AccumBounds, sympy.Limit) or not (v.is_extended_real or v.is_infinite):
        return None
    return v


def _infinite_beside(r: Reading, c: sympy.Expr) -> bool:
    """A one-sided limit of ``f`` at ``c`` is ``±∞``, from a side where
    ``f`` is defined, confirmed by values that grow towards ``c``."""
    x = r.xs[0]
    for direction, step in (("-", -1), ("+", 1)):
        near = [real_at(r.f, {x: c + sympy.Rational(step, 10**n)}) for n in (4, 8, 12)]
        if near[-1] is None:
            continue
        lim = _limit(r.f, x, c, direction)
        if lim is not None and lim.is_infinite:
            sizes = [abs(v) if v is not None else mpmath.mpf(0) for v in near]
            if not sizes[0] + 1 < sizes[1] + 1 < sizes[2]:
                raise NoReferenceError(f"f does not grow towards {c}, against limit {lim}")
            return True
    return False


def _confirm_line(r: Reading, at: sympy.Expr, m: sympy.Expr, b: sympy.Expr) -> None:
    x = r.xs[0]
    far = sympy.Integer(10**12) * (1 if at == sympy.oo else -1)
    value = real_at(r.f - m * x - b, {x: far})
    if value is None or abs(value) > mpmath.mpf(10) ** -3:
        raise NoReferenceError(f"f is not close to {m} x + {b} at {far}")


def derivative_cells(r: Reading, order: int) -> tuple[sympy.Set, list[sympy.Expr], list[Cell]]:
    x = r.xs[0]
    d = domain(r)
    g = sympy.diff(r.f, x, order)
    cuts = cut_points(g, r, d)
    if order == 2:
        # f'' is not defined where f' is not
        cuts = sorted(set(cuts) | set(cut_points(sympy.diff(r.f, x), r, d)), key=_key)
    return d, cuts, cells(g, cuts, r, d)


def critical_reference(r: Reading, rng: random.Random) -> str:
    if len(r.xs) > 1:
        return several_critical_reference(r)
    x = r.xs[0]
    d = domain(r)
    fp = sympy.diff(r.f, x)
    inner = d if isinstance(d, sympy.Complement) else interior(d)
    with time_limit(SECONDS):
        zeros = sympy.solveset(fp, x, inner)
    numbers, fams = families(zeros)
    if fams:
        # infinitely many: f' is 0 at each member and defined everywhere
        if d != S.Reals or continuous_domain(fp, x, S.Reals) != S.Reals:
            raise NoReferenceError("families of critical points beside points left out")
        for v in numbers + [f.subs(K, n) for f in fams for n in (-1, 0, 2)]:
            value = real_at(fp, {x: v})
            if value is None or abs(value) > CLOSE:
                raise NoReferenceError(f"f'({v}) is not 0")
        found = [*numbers, *fams]
    else:
        found = cut_points(fp, r, d)
    if not found:
        return f"{x.name} \\in \\varnothing"
    return OR.join(f"{x.name} = {tex(v)}" for v in found)


def monotonicity_reference(r: Reading, rng: random.Random) -> str:
    _, _, cs = derivative_cells(r, 1)

    def join(a: Cell, b: Cell) -> bool:
        return a.sign != 0 and continuous_at(r, a.hi)

    joined = runs(cs, join)
    out = [label("increasing", spans(joined, 1)), label("decreasing", spans(joined, -1))]
    if any(c.sign == 0 for c in joined):
        out.append(label("constant", spans(joined, 0)))
    return parts(*out)


def extrema_reference(r: Reading, rng: random.Random) -> str:
    if len(r.xs) > 1:
        return several_extrema_reference(r)
    x = r.xs[0]
    name = r.routed.function.name if r.routed.function else "f"
    _, cuts, cs = derivative_cells(r, 1)
    maxima: list[str] = []
    minima: list[str] = []
    for c in cuts:
        left = next(cell for cell in cs if cell.hi == c)
        right = next(cell for cell in cs if cell.lo == c)
        if not continuous_at(r, c) or left.sign == right.sign or 0 in (left.sign, right.sign):
            continue
        item = f"{call(name, [c])} = {tex(tidy(r.f.subs(x, c)))}"
        (maxima if left.sign > 0 else minima).append(item)
    return parts(label("local_max", maxima), label("local_min", minima))


def concavity_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    _, _, cs = derivative_cells(r, 2)
    fp = sympy.diff(r.f, x)

    def join(a: Cell, b: Cell) -> bool:
        c = a.hi
        if a.sign == 0 or not continuous_at(r, c):
            return False
        left, right = _limit(fp, x, c, "-"), _limit(fp, x, c, "+")
        if left is None or right is None:
            raise NoReferenceError(f"no one-sided slopes at {c}")
        if left == right:
            return True
        if left.is_infinite or right.is_infinite:
            return bool((a.sign > 0 and (left == -sympy.oo or right == sympy.oo)) and left != right)
        return mp(left) <= mp(right) if a.sign > 0 else mp(left) >= mp(right)

    joined = runs(cs, join)
    return parts(label("concave_up", spans(joined, 1)), label("concave_down", spans(joined, -1)))


def inflection_reference(r: Reading, rng: random.Random) -> str:
    x = r.xs[0]
    _, cuts, cs = derivative_cells(r, 2)
    found: list[str] = []
    for c in cuts:
        left = next(cell for cell in cs if cell.hi == c)
        right = next(cell for cell in cs if cell.lo == c)
        if left.sign * right.sign < 0 and continuous_at(r, c):
            found.append(point_text((c, tidy(r.f.subs(x, c)))))
    return label("inflection_points", found)


# -- several variables --------------------------------------------------------------------------
def gradient_zeros(r: Reading) -> list[dict[sympy.Symbol, sympy.Expr]]:
    grad = [sympy.diff(r.f, v) for v in r.xs]
    with time_limit(SECONDS):
        sols = sympy.solve(grad, list(r.xs), dict=True)
    out = []
    for s in sols:
        if set(s) != set(r.xs):
            raise NoReferenceError(f"a critical point with a free variable: {s}")
        if all(real_at(v, {}) is not None for v in s.values()):
            for g in grad:
                value = real_at(g, s)
                if value is None or abs(value) > CLOSE:
                    raise NoReferenceError(f"the gradient is not 0 at {s}")
            out.append({v: tidy(s[v]) for v in r.xs})
    return sorted(out, key=lambda s: [_key(s[v]) for v in r.xs])


def solution_text(s: dict[sympy.Symbol, sympy.Expr], xs: Sequence[sympy.Symbol]) -> str:
    return AND.join(f"{v.name} = {tex(s[v])}" for v in xs)


def several_critical_reference(r: Reading) -> str:
    sols = gradient_zeros(r)
    if not sols:
        return "(" + ", ".join(v.name for v in r.xs) + ") \\in \\varnothing"
    if len(sols) == 1:
        return solution_text(sols[0], r.xs)
    return OR.join(f"({solution_text(s, r.xs)})" for s in sols)


def several_extrema_reference(r: Reading) -> str:
    name = r.routed.function.name if r.routed.function else "f"
    hessian = sympy.hessian(r.f, r.xs)
    maxima: list[str] = []
    minima: list[str] = []
    saddles: list[str] = []
    for s in gradient_zeros(r):
        h = hessian.xreplace(s)
        coords = [s[v] for v in r.xs]
        if h.is_positive_definite:
            minima.append(f"{call(name, coords)} = {tex(tidy(r.f.xreplace(s)))}")
        elif h.is_negative_definite:
            maxima.append(f"{call(name, coords)} = {tex(tidy(r.f.xreplace(s)))}")
        elif h.det() != 0:
            saddles.append(point_text(coords))
        else:
            raise NoReferenceError(f"the Hessian test says nothing at {s}")
    return parts(label("local_max", maxima), label("local_min", minima), label("saddle", saddles))


# -- optimization -------------------------------------------------------------------------------
def extreme_reference(r: Reading, rng: random.Random, task: str) -> str:
    kind = "maximum" if task == "maximize" else "minimum"
    sign = 1 if kind == "maximum" else -1
    fn = r.routed.function
    if fn is None:
        raise NoReferenceError("no function")
    if fn.constraints:
        return constrained_reference(r, kind, sign)
    if len(r.xs) > 1:
        return quadratic_reference(r, kind, sign)
    items = [f"{call(fn.name, [c])} = {tex(v)}" for c, v in one_variable_extreme(r, sign)]
    return label(kind, items)


def one_variable_extreme(r: Reading, sign: int) -> list[tuple[sympy.Expr, sympy.Expr]]:
    """The points and the value of the largest (``sign`` 1) or smallest
    value of ``f`` on its domain, by the closed-interval method; none when
    it is not attained."""
    x = r.xs[0]
    d = domain(r)
    fp = sympy.diff(r.f, x)
    if d == S.Reals and periodicity(r.f, x) is not None:
        with time_limit(SECONDS):
            zeros = sympy.solveset(fp, x, S.Reals)
        numbers, fams = families(zeros)
        if numbers:
            raise NoReferenceError("a periodic function with critical points that are not families")
        values = [(fam, tidy(r.f.subs(x, fam.subs(K, 0)))) for fam in fams]
        best = max(mp(sign * v) for _, v in values)
        return [(fam, v) for fam, v in values if abs(mp(sign * v) - best) < CLOSE]
    candidates = [(c, tidy(r.f.subs(x, c))) for c in cut_points(fp, r, d)]
    bounds: list[sympy.Expr] = []
    for i in pieces(d):
        for end, closed, direction in (
            (i.start, not i.left_open, "+"),
            (i.end, not i.right_open, "-"),
        ):
            if closed and not end.is_infinite:
                candidates.append((end, tidy(r.f.subs(x, end))))
                continue
            lim = _limit(r.f, x, end, direction)
            if lim is None:
                raise NoReferenceError(f"no limit at the end {end}")
            bounds.append(lim)
    if not candidates:
        return []
    best = max(mp(sign * v) for _, v in candidates)
    for b in bounds:
        if (sign * b) == sympy.oo or (not b.is_infinite and mp(sign * b) > best + CLOSE):
            return []
    points = [(c, v) for c, v in candidates if abs(mp(sign * v) - best) < CLOSE]
    return sorted({c: (c, v) for c, v in points}.values(), key=lambda t: _key(t[0]))


def quadratic_reference(r: Reading, kind: str, sign: int) -> str:
    """A quadratic function of several variables: the critical point is
    the global extremum when the Hessian is definite the right way."""
    name = r.routed.function.name if r.routed.function else "f"
    poly = sympy.Poly(r.f, *r.xs)
    if poly.total_degree() != 2:
        raise NoReferenceError("several variables without constraints: only quadratics")
    h = sympy.hessian(r.f, r.xs)
    definite = h.is_negative_definite if sign > 0 else h.is_positive_definite
    if not definite:
        return label(kind, [])
    (s,) = gradient_zeros(r)
    return label(kind, [f"{call(name, [s[v] for v in r.xs])} = {tex(tidy(r.f.xreplace(s)))}"])


def constrained_reference(r: Reading, kind: str, sign: int) -> str:
    fn = r.routed.function
    assert fn is not None
    gs = [to_sympy(c.lhs) - to_sympy(c.rhs) for c in fn.constraints]
    if len(gs) == 1 and sympy.Poly(gs[0], *r.xs).total_degree() == 1:
        return linear_constraint_reference(r, gs[0], kind, sign)
    if len(gs) == 1 and _bounded_quadric(gs[0], r.xs):
        return lagrange_reference(r, gs[0], kind, sign)
    raise NoReferenceError("a constraint that is neither linear nor a bounded quadric")


def _bounded_quadric(g: sympy.Expr, xs: Sequence[sympy.Symbol]) -> bool:
    poly = sympy.Poly(g, *xs)
    return poly.total_degree() == 2 and bool(sympy.hessian(g, xs).is_positive_definite)


def linear_constraint_reference(r: Reading, g: sympy.Expr, kind: str, sign: int) -> str:
    """One linear constraint: the last variable in it, solved for and put
    into ``f``, leaves a function of one variable on ℝ."""
    fn = r.routed.function
    assert fn is not None
    last = [v for v in r.xs if g.has(v)][-1]
    (solved,) = sympy.solve(g, last)
    rest = tuple(v for v in r.xs if v != last)
    if len(rest) != 1:
        raise NoReferenceError("a linear constraint in more than two variables")
    inner = Reading(r.routed, sympy.expand(r.f.subs(last, solved)), rest, S.Reals)
    items = []
    for c, v in one_variable_extreme(inner, sign):
        coords = {rest[0]: c, last: tidy(solved.subs(rest[0], c))}
        items.append(f"{call(fn.name, [coords[x] for x in r.xs])} = {tex(v)}")
    return label(kind, items)


def lagrange_reference(r: Reading, g: sympy.Expr, kind: str, sign: int) -> str:
    """A constraint on a bounded quadric: the extremes are among the
    solutions of ``∇f = λ∇g``, ``g = 0`` (the set is closed and bounded)."""
    fn = r.routed.function
    assert fn is not None
    lam = sympy.Symbol("lambda_", real=True)
    eqs = [sympy.diff(r.f, v) - lam * sympy.diff(g, v) for v in r.xs] + [g]
    with time_limit(SECONDS):
        sols = sympy.solve(eqs, [*r.xs, lam], dict=True)
    candidates = []
    for s in sols:
        if set(s) != {*r.xs, lam} or any(real_at(s[v], {}) is None for v in r.xs):
            continue
        point = {v: tidy(s[v]) for v in r.xs}
        on = real_at(g, point)
        if on is None or abs(on) > CLOSE:
            raise NoReferenceError(f"{point} is not on the constraint")
        candidates.append((point, tidy(r.f.xreplace(point))))
    if not candidates:
        raise NoReferenceError("no real Lagrange point")
    best = max(mp(sign * v) for _, v in candidates)
    items = sorted(
        {
            tuple(p[v] for v in r.xs): f"{call(fn.name, [p[v] for v in r.xs])} = {tex(v)}"
            for p, v in candidates
            if abs(mp(sign * v) - best) < CLOSE
        }.items(),
        key=lambda t: [_key(c) for c in t[0]],
    )
    return label(kind, [text for _, text in items])


# -- applications -------------------------------------------------------------------------------
def application_reference(r: Reading, task: str) -> Reference:
    region = r.routed.region
    if region is None:
        raise NoReferenceError("no region")
    v = cast("sympy.Symbol", to_sympy(region.variable))
    curves = [to_sympy(c) for c in region.curves]
    if task == "arc_length":
        (curve,) = curves
        a, b = sorted((to_sympy(e) for e in region.bounds or ()), key=_key)
        integrand = sympy.sqrt(1 + sympy.diff(curve, v) ** 2)
        return _integral_reference(integrand, v, (a, b), LETTERS[task])
    top, bottom = (curves[0], S.Zero) if len(curves) == 1 else (curves[0], curves[1])
    a, b = _ends(region, v, top, bottom)
    cuts = _crossings(top - bottom, v, a, b)
    if task == "area":
        integrand_parts = [(lo, hi, top - bottom) for lo, hi in pairwise(cuts)]
        exact = sum((abs(_integrate(e, v, lo, hi)) for lo, hi, e in integrand_parts), S.Zero)
        value = sum(
            (
                mpmath.quad(lambda t, e=e: abs(_mp_of(e, v, t)), [mp(lo), mp(hi)])
                for lo, hi, e in integrand_parts
            ),
            mpmath.mpf(0),
        )
        return _agreed(exact, value, "A")
    axis = region.axis
    c = S.Zero if axis is None else to_sympy(axis.rhs)
    # washers when the axis is a line u = c of the other coordinate u (the
    # x-axis when none is written); else shells
    other = "y" if region.variable.name == "x" else "x"
    along = _axis_is(axis, other) if axis is not None else other == "y"
    total = S.Zero
    numeric = mpmath.mpf(0)
    for lo, hi in pairwise(cuts):
        mid = (lo + hi) / 2
        f_hi, f_lo = (top, bottom) if mp((top - bottom).subs(v, mid)) >= 0 else (bottom, top)
        if along:
            if mp(((f_hi - c) * (f_lo - c)).subs(v, mid)) < 0:
                raise NoReferenceError("the axis crosses the region")
            piece = sympy.pi * ((f_hi - c) ** 2 - (f_lo - c) ** 2)
        else:
            if mp(lo - c) * mp(hi - c) < 0:
                raise NoReferenceError("the axis crosses the region")
            piece = 2 * sympy.pi * (v - c) * (f_hi - f_lo)
        total += abs(_integrate(piece, v, lo, hi))
        numeric += _double_integral((f_lo, f_hi), v, (lo, hi), c, along=along)
    return _agreed(total, numeric, "V")


def _axis_is(axis: Eq, letter: str) -> bool:
    return isinstance(axis.lhs, Sym) and axis.lhs.name == letter


def _ends(
    region: Any, v: sympy.Symbol, top: sympy.Expr, bottom: sympy.Expr
) -> tuple[sympy.Expr, sympy.Expr]:
    if region.bounds is not None:
        a, b = sorted((to_sympy(e) for e in region.bounds), key=_key)
        return a, b
    with time_limit(SECONDS):
        meets = sympy.solveset(top - bottom, v, S.Reals)
    if not isinstance(meets, sympy.FiniteSet):
        raise NoReferenceError(f"the curves meet at {meets}")
    points = sorted(meets.args, key=_key)
    if region.line is not None:
        line = to_sympy(region.line)
        if len(points) != 1:
            raise NoReferenceError("a line and curves that meet more than once")
        return tuple(sorted((points[0], line), key=_key))  # type: ignore[return-value]
    if len(points) < 2:
        raise NoReferenceError("the curves meet fewer than twice")
    return points[0], points[-1]


def _crossings(e: sympy.Expr, v: sympy.Symbol, a: sympy.Expr, b: sympy.Expr) -> list[sympy.Expr]:
    """``a``, the points inside ``(a, b)`` where ``e`` is 0, and ``b``."""
    with time_limit(SECONDS):
        inside = sympy.solveset(e, v, sympy.Interval.open(a, b))
        if isinstance(inside, sympy.ConditionSet):
            # no closed form for the crossings: none when e keeps one sign
            span = sympy.Interval(a, b)
            low, high = minimum(e, v, span), maximum(e, v, span)
            if not (mp(low) > APART or mp(high) < -APART):
                raise NoReferenceError(f"the curves may cross at {inside}")
            inside = S.EmptySet
    if not isinstance(inside, sympy.FiniteSet) and inside is not S.EmptySet:
        raise NoReferenceError(f"the curves cross at {inside}")
    return [a, *sorted(inside.args if inside is not S.EmptySet else (), key=_key), b]


def _integrate(e: sympy.Expr, v: sympy.Symbol, lo: sympy.Expr, hi: sympy.Expr) -> sympy.Expr:
    with time_limit(SECONDS):
        out = sympy.integrate(e, (v, lo, hi))
    if out.has(sympy.Integral):
        raise NoReferenceError("no closed form")
    return out


def _mp_of(e: sympy.Expr, v: sympy.Symbol, t: mpmath.mpf) -> mpmath.mpf:
    out = real_at(e, {v: sympy.Float(t, DPS)})
    if out is None:
        raise NoReferenceError(f"{e} is not real at {t}")
    return out


def _double_integral(
    strip: tuple[sympy.Expr, sympy.Expr],
    v: sympy.Symbol,
    span: tuple[sympy.Expr, sympy.Expr],
    c: sympy.Expr,
    *,
    along: bool,
) -> mpmath.mpf:
    """``2π∬ρ dA`` over the region between the curves ``strip`` (lower,
    upper) for ``v`` in ``span``, ρ the distance to the axis."""
    f_lo, f_hi = strip
    lo, hi = span
    cm = mp(c)

    def inner(t: mpmath.mpf) -> mpmath.mpf:
        a, b = _mp_of(f_lo, v, t), _mp_of(f_hi, v, t)
        if along:  # ρ = |u - c| along the strip
            return mpmath.quad(lambda u: abs(u - cm), [a, cm, b] if a < cm < b else [a, b])
        return abs(t - cm) * (b - a)

    return 2 * mpmath.pi * mpmath.quad(inner, [mp(lo), mp(hi)])


def _integral_reference(
    integrand: sympy.Expr, v: sympy.Symbol, span: tuple[sympy.Expr, sympy.Expr], letter: str
) -> Reference:
    a, b = span
    value = mpmath.quad(lambda t: _mp_of(integrand, v, t), [mp(a), mp(b)])
    # over a positive interval, with a positive variable: the square root
    # of a square (1 + f'^2 = (x^2/2 + 1/(2x^2))^2) is taken
    t = sympy.Symbol(v.name, positive=True) if mp(a) >= 0 else v
    body = sympy.simplify(sympy.factor(integrand.xreplace({v: t})))
    try:
        with time_limit(SECONDS):
            exact = sympy.integrate(body, (t, a, b))
    except OracleTimeoutError:
        exact = None
    if exact is None or exact.has(sympy.Integral) or not exact.is_finite:
        return Reference(None, mpmath.nstr(value, DIGITS), ["no closed form: the value only"])
    return _agreed(exact, value, letter)


def _agreed(exact: sympy.Expr, value: mpmath.mpf, letter: str) -> Reference:
    exact = tidy(exact)
    if abs(mp(exact) - value) > CLOSE:
        raise NoReferenceError(f"the exact {exact} and the quadrature {value} differ")
    return Reference(f"{letter} = {tex(exact)}", mpmath.nstr(value, DIGITS))


# -- identities ---------------------------------------------------------------------------------
def identity_reference(r: Reading, p: Problem) -> str:
    goal = r.routed.goal
    if not isinstance(goal, Claim) or len(goal.items) != 2 or r.routed.variable is None:
        raise NoReferenceError("not an identity")
    lhs, rhs = goal.items
    x = cast("sympy.Symbol", to_sympy(r.routed.variable))
    d = to_sympy(lhs) - to_sympy(rhs)
    rng = seeded(p)
    points = [sympy.Rational(rng.randint(-2999, 2999), 1000) for _ in range(12)]
    values = [v for t in points if (v := real_at(d, {x: t})) is not None]
    if len(values) < 6:
        raise NoReferenceError("the sides are defined at too few points")
    true = _simplifies_to_zero(d)
    if true and any(abs(v) > CLOSE for v in values):
        raise NoReferenceError("simplify says 0, a point does not")
    if not true and not any(abs(v) > APART for v in values):
        raise NoReferenceError("0 at every point, simplify does not say so")
    sign = PHRASES["identity" if true else "not_identity"].one
    return f"{to_latex(lhs)} {sign} {to_latex(rhs)}"


def _simplifies_to_zero(d: sympy.Expr) -> bool:
    with time_limit(SECONDS):
        for e in (d, sympy.expand_trig(d), d.rewrite(sympy.sin), d.rewrite(sympy.cos)):
            if sympy.simplify(e) == 0:
                return True
    return False


# -- the tool -----------------------------------------------------------------------------------
ANALYSIS: dict[str, Callable[[Reading, random.Random], str]] = {
    "domain": domain_reference,
    "range": range_reference,
    "intercepts": intercepts_reference,
    "parity": parity_reference,
    "period": period_reference,
    "asymptotes": asymptotes_reference,
    "critical_points": critical_reference,
    "monotonicity": monotonicity_reference,
    "extrema": extrema_reference,
    "concavity": concavity_reference,
    "inflection_points": inflection_reference,
}


def reference(p: Problem) -> Reference:
    r = read(p)
    if p.task in ANALYSIS:
        return Reference(ANALYSIS[p.task](r, seeded(p)))
    if p.task in ("maximize", "minimize"):
        return Reference(extreme_reference(r, seeded(p), p.task))
    if p.task in LETTERS:
        return application_reference(r, p.task)
    if p.task in ("prove", "auto"):
        return Reference(identity_reference(r, p))
    raise NoReferenceError(f"the task {p.task}")


def differences(p: Problem, ref: Reference) -> list[str]:
    out: list[str] = []
    stored_answer = p.stored.get("oracle_answer")
    if stored_answer != ref.answer:
        if stored_answer is None or ref.answer is None:
            out.append(f"answer {ref.answer} differs from the stored {stored_answer}")
        else:
            routed = route(parse_latex(p.latex).expr, p.task)
            doc = cast("AnswerDoc", {"latex": str(stored_answer), "alt_forms": []})
            issue = answer_issue(routed, p.task, doc, ref.answer, ref.value)
            if issue is not None:
                out.append(f"the stored answer is not the reference: {issue}")
    stored_value = p.stored.get("oracle_value")
    if (stored_value is None) != (ref.value is None) or (
        stored_value is not None
        and ref.value is not None
        and abs(Fraction(str(stored_value)) - Fraction(ref.value)) > Fraction(1, 10**30)
    ):
        out.append(f"value {ref.value} differs from the stored {stored_value}")
    return out


def work(p: Problem) -> tuple[str, Reference | None, str]:
    try:
        return p.id, reference(p), ""
    except (
        NoReferenceError,
        OracleError,
        OracleTimeoutError,
        NotImplementedError,
        ValueError,
    ) as err:
        return p.id, None, f"{type(err).__name__}: {err}"


def managed_lines(ref: Reference) -> list[str]:
    lines = []
    if ref.answer is not None:
        lines.append(f"oracle_answer = '{ref.answer}'")
    if ref.value is not None:
        lines.append(f"oracle_value = '{ref.value}'")
    return lines


def write_back(path: Path, refs: dict[str, Reference]) -> None:
    """Replace the managed keys of each problem (file order kept)."""
    blocks = re.split(r"(?m)^(?=\[\[problem\]\])", path.read_text("utf-8"))
    out: list[str] = []
    for block in blocks:
        m = re.search(r"(?m)^id = \"([^\"]+)\"", block)
        if not block.startswith("[[problem]]") or m is None or m.group(1) not in refs:
            out.append(block)
            continue
        lines = [
            line
            for line in block.rstrip("\n").split("\n")
            if not any(line.startswith(f"{k} =") for k in MANAGED)
        ]
        trailing = block[len(block.rstrip("\n")) :]
        out.append("\n".join([*lines, *managed_lines(refs[m.group(1)])]) + (trailing or "\n"))
    path.write_text("".join(out), "utf-8")


def ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output depends on
    string hashing."""
    if os.environ.get("PYTHONHASHSEED") != "0":
        env = {**os.environ, "PYTHONHASHSEED": "0"}
        os.execve(sys.executable, [sys.executable, *sys.argv], env)


def results(problems: Sequence[Problem], jobs: int) -> Iterator[tuple[str, Reference | None, str]]:
    if jobs <= 1:
        yield from map(work, problems)
        return
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        yield from pool.map(work, problems, chunksize=1)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--check", action="store_true", help="only compare with the stored ones")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)
    ensure_hash_seed()
    only = {s for s in args.only.split(",") if s}
    problems = [p for p in load(args.corpus) if not only or p.id in only]
    by_id = {p.id: p for p in problems}
    refs: dict[str, Reference] = {}
    bad = 0
    for pid, ref, why in results(problems, args.jobs):
        p = by_id[pid]
        if ref is None:
            bad += 1
            print(f"{pid}: no reference ({why})")
            continue
        refs[pid] = ref
        if args.check:
            issues = differences(p, ref)
            bad += bool(issues)
            for issue in issues:
                print(f"{pid}: {issue}")
        if not args.quiet:
            print(f"{pid}: {ref.answer}" + (f"  [{ref.value}]" if ref.value else ""))
    if args.check:
        print(f"checked {len(problems)} problems: {bad} with differences or no reference")
        return 1 if bad else 0
    write_back(args.corpus, refs)
    print(f"wrote references for {len(refs)} problems; {bad} without")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
