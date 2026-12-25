r"""Corpus checks of the answers of differential equations (ADR-0020, P5.14).

A problem of the family ``ode`` stores solutions that were followed by numbers,
without the engine (``tools/ode_corpus_check.py``), and the printed answer is
evaluated at the same places. What the reference says does not depend on the form of
the answer, which can be a formula, one with an open integral, one with rounded
numbers, a series, or its first terms:

* ``oracle_names``: the functions and their variable, ``["y", "x"]``; ``letters``:
  numbers for the letters of the problem;
* ``oracle_runs``: places on solutions, ``[x0, y0, x1, y1, …]``. For each of these
  solutions some constants have to put a part of the answer through all its places,
  which are more than there are constants. A part that has none of these solutions, such
  as ``y = 0``, is put into the equation. The one solution of a problem with starting values
  has no constant left in it;
* ``oracle_constant``: the solutions ``y = c``. They have to be in the answer as well;
* ``oracle_free``: how many constants all solutions of a system have together;
* ``oracle_ends``: the ends of the largest interval on which the solution with the given
  values exists. The answer has to hold up to these ends and not behind them;
* ``oracle_solutions = []``: the problem contradicts itself;
* ``oracle_near``: places ``[t1, y(a + t1), …]`` very close to the place ``about`` of a
  series, first at a distance of about 1/100, then ten times closer. A full series has
  to be right there, and the error of first terms up to ``O(x^6)`` has to get a million
  times smaller. One wrong coefficient, however small, spoils this;
* ``oracle_values``: places farther away for the decimal values next to a series;
* ``oracle_table``: the values that a numerical method gives.

``expect_form`` names the form that was found before: an answer of a weaker one is
refused."""

from __future__ import annotations

import random
import re
from collections.abc import Callable, Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import cache
from itertools import pairwise
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import And, Eq, Expr, Ge, Gt, Integral, Le, Lt, Ne, Sum, Sym
from incal.ir.subst import free_letters, substitute
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.present.schema import AnswerDoc, SolutionDoc
from incal.router import route
from incal.verify.evaluate import mp_value
from incal.verify.odes import jet, sides

FAMILIES: Final = frozenset({"ode"})
FORMS: Final = ("formula", "integral", "decimals", "series", "terms")
"""From the best form of an answer to the weakest."""

DIGITS: Final = 60
CLOSE: Final = mpmath.mpf(10) ** -7
"""The references of ``runs`` are right to about ten digits."""
LAST: Final = mpmath.mpf(10) ** -10
SIDE: Final = mpmath.mpf(10) ** -3
COARSE: Final = [mpmath.sinh(mpmath.mpf(k) / 8 + mpmath.mpf(1) / 1000) for k in range(-80, 81)]
"""Numbers from -11000 to 11000, close together around 0."""
FINE: Final = sorted(s * mpmath.exp(mpmath.mpf(k) / 16) for s in (-1, 1) for k in range(-320, 161))
"""Numbers up to 22000 with 6 percent between neighbours, on both sides of 0."""
SLOPES: Final = [[v for v in grid if abs(v) < 60] for grid in (COARSE, FINE)]
HALVES: Final = 90
FREE: Final = ("C", "K")
"""The names of constants that are any numbers; ``k`` and ``n`` are whole numbers."""
NODES: Final = range(-6, 7)
NODE: Final = mpmath.mpf(1) / 256
ENOUGH: Final = 3
EDGE: Final = mpmath.mpf(10) ** -24
ROUNDED: Final = 8
"""The number of places of the values in a table (ADR-0020 §2)."""
OTHERS: Final = ("-2.3", "-1.1", "-0.4", "0.4", "1.1", "2.3")
GUESSES: Final = 80
SEED: Final = 20261224

SERIES_DIGITS: Final = 60
TERMS: Final = 40
"""Of a full series: all places are closer than 0.06 to the place of the series."""
RIGHT: Final = mpmath.mpf(10) ** -34
MARGIN: Final = 4
"""The next term is not yet the whole error at places that are not closer. (With a wrong
coefficient the error is at least 10 times larger.)"""

ORDER: Final = re.compile(r" \+ O(?:\\left)?\((.*?)(?:\\right)?\)$")
TOKEN: Final = re.compile(
    r"\\[a-zA-Z]+|[a-zA-Z]_\{(?:[^{}]|\{[^{}]*\})*\}|[a-zA-Z]_\w|.", re.DOTALL
)
PLAIN: Final = "abcmnqrsuvwzABDHLMNPQRSTUVWXZ"
FUNCTIONS: Final = "eifghFG"
"""Letters that the parser does not read as names of numbers."""
CURVE: Final = re.compile(r"(?:\\left)?\((\w+ = .+ \\text\{ and \} .+?)(?:\\right)?\)")
VALUE: Final = re.compile(r"(.+?)(?:\\left)?\((.+?)(?:\\right)?\) \\approx (-?[\d.]+)")
DECIMAL: Final = re.compile(r"\d+\.\d+")
NOTHING: Final = r"\in \varnothing"

Reference = Mapping[str, Any]
Number = Any
Env = dict[Sym, Number]
Place = tuple[Number, ...]
"""The variable, then the functions."""


class _WrongError(ValueError):
    """What is wrong with an answer."""


@dataclass(frozen=True)
class _Equation:
    left: Expr
    right: Expr
    order: Expr | None = None
    """``x^6`` for first terms ``… + O(x^6)``."""


Part = tuple[_Equation, ...]
"""One formula or relation, a formula for each function of a system, or a curve: ``x`` and
``y`` with the slope as their parameter."""


def form_of(latex: str) -> str:
    """Which one of :data:`FORMS` an answer has."""
    signs = ((r"O(?:\\left)?\(", "terms"), (r"\\sum", "series"), (r"\\approx", "decimals"))
    for sign, form in (*signs, (r"\\int", "integral")):
        if re.search(sign, latex):
            return form
    return "formula"


def answer_issue(oracle: Reference, solution: SolutionDoc) -> str | None:
    """What is wrong with the answer of a problem of a corpus, or ``None``."""
    reference = {k.removeprefix("oracle_"): v for k, v in oracle.items()}
    answer = solution["answer"]
    wanted = oracle.get("expect_form")
    if answer is not None and wanted is not None:
        found = form_of(answer["latex"])
        if FORMS.index(found) > FORMS.index(wanted):
            return f"{answer['latex']}, where the form {wanted!r} was found before"
    return reference_issue(oracle["latex"], reference, solution)


def reference_issue(problem: str, reference: Reference, solution: SolutionDoc) -> str | None:
    """What a reference, whose keys are written without ``oracle_``, shows to be wrong."""
    answer = solution["answer"]
    if answer is None:
        return "no answer"
    try:
        _check(problem, reference, answer, [c["latex"] for c in solution["conditions"]])
    except _WrongError as error:
        return str(error)
    except ParseError as error:
        return f"cannot read the answer {answer['latex']}: {error}"
    return None


def _check(problem: str, reference: Reference, answer: AnswerDoc, where: Sequence[str]) -> None:
    latex = answer["latex"]
    if "table" in reference:
        _table(reference, latex)
        return
    if ("solutions" in reference) != latex.endswith(NOTHING):
        raise _WrongError(f"{latex}, and the reference is another one about solutions at all")
    if latex.endswith(NOTHING):
        return
    form = form_of(latex)
    if form in {"series", "terms"} or "runs" not in reference:
        if "near" not in reference:
            raise _WrongError(f"{latex}: no reference close to one place")
        with mpmath.workdps(SERIES_DIGITS):
            for one in (latex, *(a["latex"] for a in answer["alt_forms"])):
                _near(reference, Answer(reference, one, where))
        _values(reference, answer)
        return
    with mpmath.workdps(DIGITS):
        if form == "decimals":
            latex = _longer(answer)
        found = Answer(reference, latex, where)
        others = _runs(reference, found)
        _constant(reference, found)
        _ends(reference, found)
        for part in others:
            _solves(problem, reference, found, part)
    if "values" in reference:
        _values(reference, answer)


# -- the printed answer ----------------------------------------------------------------------------
class Answer:
    r"""The parts of a printed answer, with numbers for the letters of the problem:
    ``y = \pm\sqrt{x + C}`` has two of them, and so has ``y = Cx \text{ or } y = 0``."""

    def __init__(self, reference: Reference, latex: str, where: Sequence[str]) -> None:
        *names, x = reference["names"]
        letters = reference.get("letters", {})
        own = _own_names([*names, *letters], latex)
        self.latex = latex
        self.functions, self.x = [Sym(own.get(n, n)) for n in names], Sym(x)
        self.numbers = {
            Sym(s): _rational(v) for n, v in letters.items() for s in (n, own.get(n, n))
        }
        latex = _renamed(latex, own)
        self.where = [parse_latex(_renamed(c, own)).expr for c in where]
        self.integrals: dict[tuple[Expr, tuple[Number, ...]], Number | None] = {}
        self.parts = [
            self._part(part.replace(r"\pm", sign))
            for part in latex.split(r" \text{ or } ")
            for sign in (("+", "-") if r"\pm" in part else ("",))
        ]

    def _part(self, latex: str) -> Part:
        inside = CURVE.fullmatch(latex)
        both = inside.group(1) if inside else latex
        part = tuple(self._equation(one) for one in both.split(r" \text{ and } "))
        if self.is_curve(part):
            return part
        if len(part) != len(self.functions):
            raise _WrongError(f"{latex}: {len(part)} formulas for {len(self.functions)} functions")
        if len(part) > 1 and [e.left for e in part] != self.functions:
            raise _WrongError(f"{latex}: these are not the functions of the problem")
        return part

    def _equation(self, latex: str) -> _Equation:
        found = ORDER.search(latex)
        sides = ORDER.sub("", latex).replace(r"\approx", "=").split(" = ")
        if len(sides) != 2:
            raise _WrongError(f"{latex} is not one equation")
        called = {f"{to_latex(f)}({to_latex(self.x)})": f for f in self.functions}  # f(t) = …
        left = called.get(sides[0]) or parse_latex(sides[0]).expr
        right = parse_latex(sides[1].removeprefix("+")).expr
        order = parse_latex(found.group(1)).expr if found else None
        return _Equation(left, _cut_off(right), order)

    @property
    def is_explicit(self) -> bool:
        return all(e.left in self.functions for part in self.parts for e in part)

    def constants(self, part: Part) -> list[Sym]:
        own = {s for e in part for s in free_letters(e.left) | free_letters(e.right)}
        return sorted(own - {self.x, *self.functions, *self.numbers}, key=lambda s: s.name)

    def is_curve(self, part: Part) -> bool:
        """``x = X(p) \\text{ and } y = Y(p)``"""
        return len(self.functions) == 1 and [e.left for e in part] == [self.x, *self.functions]

    # -- numbers -------------------------------------------------------------
    def value(self, e: Expr, env: Env) -> Number | None:
        env = {**self.numbers, **env}
        # an open integral does not change with the constants
        known = {n for _, n in e.walk() if isinstance(n, Integral) and free_letters(n) <= {*env}}
        letters: dict[Expr, Expr] = {}
        for i, n in enumerate(sorted(known, key=to_latex)):
            v = self._integral(n, env)
            if v is None:
                return None
            letters[n] = own = Sym(f"integral#{i}")
            env[own] = v
        e = substitute(e, letters) if letters else e
        v = mp_value(e, env)
        if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > mpmath.mpf(10) ** -20:
            return None
        return mpmath.re(v)

    def _integral(self, e: Expr, env: Env) -> Number | None:
        own = sorted(free_letters(e), key=lambda s: s.name)
        key = e, tuple(env[s] for s in own)
        if key not in self.integrals:
            self.integrals[key] = mp_value(e, {s: env[s] for s in own})
        return self.integrals[key]

    def sides(self, part: Part, place: Place, own: Env) -> list[tuple[Number, Number]] | None:
        """Both sides of every equation at a place."""
        env = {**own, **dict(zip((self.x, *self.functions), place, strict=True))}
        out = []
        for e in part:
            a, b = self.value(e.left, env), self.value(e.right, env)
            if a is None or b is None:
                return None
            out.append((a, b))
        return out

    def gap(self, part: Part, place: Place, own: Env) -> Number | None:
        found = self.sides(part, place, own)
        return None if found is None else max(abs(a - b) / (1 + abs(a) + abs(b)) for a, b in found)

    def holds(self, env: Env) -> bool:
        """The conditions, as far as their letters are known."""
        known = {*env, *self.numbers}
        return all(self._holds(c, env) for c in self.where if free_letters(c) <= known)

    def _holds(self, c: Expr, env: Env) -> bool:
        if isinstance(c, And):
            return all(self._holds(i, env) for i in c.items)
        if not isinstance(c, Lt | Le | Gt | Ge | Ne | Eq):
            raise _WrongError(f"cannot check the condition {to_latex(c)}")
        a, b = self.value(c.lhs, env), self.value(c.rhs, env)
        if a is None or b is None:
            return False
        if isinstance(c, Gt | Ge):
            a, b = b, a
        if isinstance(c, Eq | Ne):
            return bool(a == b) is isinstance(c, Eq)
        return bool(a <= b + mpmath.mpf(10) ** -8)

    # -- solutions -----------------------------------------------------------
    def through(self, places: Sequence[Place]) -> Part | None:
        """A part that some constants put through all the places. The parts take turns: it
        can take long to see that there are no such constants."""
        curves = [part for part in self.parts if self.is_curve(part)]
        turns = [(part, self._fitted(part, places)) for part in self.parts if part not in curves]
        while turns:
            left = []
            for part, constants in turns:
                own = next(constants, None)
                if own is None:
                    continue
                left.append((part, constants))
                whole = all(_is_whole(v) for c, v in own.items() if not c.name.startswith(FREE))
                if whole and all(self._is_on(part, place, own) for place in places):
                    return part
            turns = left
        return next((part for part in curves if self._is_curve_through(part, places)), None)

    def _is_curve_through(self, part: Part, places: Sequence[Place]) -> bool:
        """One constant puts the curve through all the places."""
        p, constants = self.parameter(part)
        for grid in SLOPES:
            for own in self._curves(part, places[0], p, constants, grid):
                line = [self._point(part, own, p, v) for v in grid]
                if all(self._reaches(part, place, own, p, grid, line) for place in places[1:]):
                    return True
        return False

    def parameter(self, part: Part) -> tuple[Sym, list[Sym]]:
        """The letter that runs along a curve, and its constant, if it has one."""
        names = self.constants(part)
        constants = [s for s in names if s.name.startswith(FREE)]
        others = [s for s in names if s not in constants]
        if len(others) != 1 or len(constants) > 1:
            raise _WrongError(f"{self.latex}: a curve with the letters {names}")
        return others[0], constants

    def _point(self, part: Part, own: Env, p: Sym, v: Number) -> Place | None:
        env = {**own, p: v}
        found = [self.value(e.right, env) for e in part]
        return None if None in found or not self.holds(env) else tuple(found)

    def _curves(
        self, part: Part, place: Place, p: Sym, constants: list[Sym], grid: Sequence[Number]
    ) -> Iterator[Env]:
        """The curves through one place. The constant is only a factor in every curve that is
        printed, so that one equation gives it for a value of ``p``, and the other one is
        left."""
        if not constants:
            yield {}
            return
        (c,) = constants
        i = next(i for i, e in enumerate(part) if c in free_letters(e.right))

        def constant(v: Number) -> Number | None:
            zero, one, two = (self.value(part[i].right, {c: mpmath.mpf(k), p: v}) for k in range(3))
            if zero is None or one is None or two is None or one == zero:
                return None
            if abs(two - 2 * one + zero) > CLOSE * (abs(two) + abs(one) + abs(zero)):
                raise _WrongError(f"{self.latex}: the constant is not a factor of a term")
            return (place[i] - zero) / (one - zero)

        def rest(v: Number) -> Number | None:
            found = constant(v)
            other = None if found is None else self.value(part[1 - i].right, {c: found, p: v})
            return None if other is None else other - place[1 - i]

        for v in _zeros(rest, grid):
            found = constant(v)
            if found is not None:
                yield {c: found}

    def _reaches(  # noqa: PLR0917
        self,
        part: Part,
        place: Place,
        own: Env,
        p: Sym,
        grid: Sequence[Number],
        line: Sequence[Place | None],
    ) -> bool:
        def ahead(v: Number) -> Number | None:
            point = self._point(part, own, p, v)
            return None if point is None else point[0] - place[0]

        gaps = [None if point is None else point[0] - place[0] for point in line]
        for (a, b), (fa, fb) in zip(pairwise(grid), pairwise(gaps), strict=True):
            for v in _between(ahead, a, b, fa, fb):
                point = self._point(part, own, p, v)
                if point is not None and all(
                    abs(s - t) < CLOSE * (1 + abs(t)) for s, t in zip(point, place, strict=True)
                ):
                    return True
        return False

    def _is_on(self, part: Part, place: Place, own: Env) -> bool:
        """The place is on the curve, and the one next to it is not."""
        gap = self.gap(part, place, own)
        env = {**own, **dict(zip((self.x, *self.functions), place, strict=True))}
        if not self.holds(env):
            return False
        if gap is None or gap > CLOSE:
            return self._is_rounded(part, place, own)
        beside = self.gap(part, (place[0], *(v + SIDE for v in place[1:])), own)
        return beside is None or bool(beside > 10 * gap)

    def _is_rounded(self, part: Part, place: Place, own: Env) -> bool:
        """The curve goes past the place closer than the digits of the reference: ``\\ln|y - 2|``
        has no value for a solution near 2 that is rounded to 2."""
        if len(self.functions) > 1:
            return False
        x, y = place
        for unit in (LAST, -LAST):
            before = None
            for k in range(DIGITS - 2 * ROUNDED):
                at = (x, y + unit * max(1, abs(y)) / mpmath.mpf(10) ** k)
                found = self.sides(part, at, own)
                gap = None if found is None else mpmath.sign(found[0][0] - found[0][1])
                if gap is not None and before is not None and gap != before:
                    return True
                before = gap
        return False

    def crossing(self, part: Part, place: Place) -> Env | None:
        """The constant of a relation for which it goes through one place."""
        names = self.constants(part)
        if len(names) != 1:
            return None
        found = next(iter(self._crossings(part, place, names[0])), None)
        return None if found is None else {names[0]: found}

    def _fitted(self, part: Part, places: Sequence[Place]) -> Iterator[Env]:
        """Constants with which the part may go through the places."""
        names = self.constants(part)
        if not names:
            yield {}
            return
        if len(names) > len(places) * len(self.functions) - 2:
            raise _WrongError(f"{self.latex} has {len(names)} constants")

        def named(values: Sequence[Number]) -> Env:
            return dict(zip(names, values, strict=True))

        linear = self._least_squares(part, places, named, len(names))
        if linear is not None:
            yield named(linear)
        if len(names) == 1:  # the first places can be given ones, which say nothing about it
            for place in (places[-1], places[0]):
                for v in self._crossings(part, place, names[0]):
                    yield {names[0]: v}
            return
        yield from map(named, self._by_newton(part, places[-len(names) :], named, len(names)))

    def _least_squares(
        self,
        part: Part,
        places: Sequence[Place],
        named: Callable[[Sequence[Number]], Env],
        many: int,
    ) -> list[Number] | None:
        """The best constants for all the places, for a formula that is linear in them."""
        rows, right = [], []
        for place in places:
            units = [
                self.sides(part, place, named([mpmath.mpf(i == j) for i in range(many)]))
                for j in range(-1, many)  # all constants 0, then one after the other 1
            ]
            for k in range(len(part)):
                gaps = [u[k][0] - u[k][1] for u in units if u is not None]
                if len(gaps) <= many:
                    return None
                rows.append([g - gaps[0] for g in gaps[1:]])
                right.append(-gaps[0])
        try:
            return [*mpmath.lu_solve(mpmath.matrix(rows), mpmath.matrix(right))]
        except (TypeError, ValueError, ZeroDivisionError):  # mpmath finds no pivot
            return None

    def _crossings(self, part: Part, place: Place, c: Sym) -> Iterator[Number]:
        """The values of the one constant for which the part goes through a place."""

        def f(v: Number) -> Number | None:
            found = self.sides(part, place, {c: v})
            return None if found is None else found[0][0] - found[0][1]

        for grid in (COARSE, FINE):
            yield from _zeros(f, grid)

    def _by_newton(
        self,
        part: Part,
        places: Sequence[Place],
        named: Callable[[Sequence[Number]], Env],
        many: int,
    ) -> Iterator[Sequence[Number]]:
        def gaps(*values: Number) -> list[Number]:
            out = []
            for place in places:
                found = self.sides(part, place, named(values))
                if found is None:
                    raise ZeroDivisionError
                out += [a - b for a, b in found]
            return out[:many]

        rng = random.Random(SEED)
        for _ in range(GUESSES):
            wide = rng.choice((1, 4, 12, 40))
            guess = [mpmath.mpf(rng.uniform(-wide, wide)) for _ in range(many)]
            if rng.random() < 0.5:  # y = \ln(C_1e^{2x} + C_2e^{-2x}) with 0.01 and 40
                guess = [v / wide * mpmath.exp(rng.uniform(-4, 4)) for v in guess]
            try:
                yield [*mpmath.findroot(gaps, guess, tol=mpmath.mpf(10) ** -16, maxsteps=30)]
            except (TypeError, ValueError, ZeroDivisionError, OverflowError):
                yield guess  # it is the turn of the next part


def _own_names(names: Sequence[str], latex: str) -> dict[str, str]:
    """Plain letters for the names of the problem that mean something else on their own: ``i``
    is a current here, and ``E_0(R + 1)`` a product."""
    used = {n[0] for n in names} | {t for t in TOKEN.findall(latex) if len(t) == 1}
    free = iter([c for c in PLAIN if c not in used])
    strange = [n for n in names if n in FUNCTIONS or re.match("[a-zA-Z]_", n)]
    return {n: next(free) for n in strange}


def _renamed(latex: str, own: Mapping[str, str]) -> str:
    known = {to_latex(Sym(n)): new for n, new in own.items()}
    return "".join(known.get(t, t) for t in TOKEN.findall(latex))


def _is_whole(v: Number) -> bool:
    return bool(abs(v - mpmath.nint(v)) < CLOSE)


def _rational(text: str) -> Number:
    q = Fraction(text)
    return mpmath.mpf(q.numerator) / q.denominator


def _cut_off(e: Expr) -> Expr:
    """Every sum up to infinity with its first terms only."""
    sums = [n for _, n in e.walk() if isinstance(n, Sum)]
    return substitute(e, {n: replace(n, upper=num(TERMS)) for n in sums})


def _zeros(f: Callable[[Number], Number | None], grid: Sequence[Number]) -> Iterator[Number]:
    values = [f(v) for v in grid]
    for (a, b), (fa, fb) in zip(pairwise(grid), pairwise(values), strict=True):
        yield from _between(f, a, b, fa, fb)


def _between(
    f: Callable[[Number], Number | None], a: Number, b: Number, fa: Number, fb: Number
) -> Iterator[Number]:
    """The place between two neighbours where ``f`` is 0, when its sign changes."""
    if fa is None and fb is not None:
        a, fa = _edge(f, a, b)
    elif fb is None and fa is not None:
        b, fb = _edge(f, b, a)
    if fa is None or fb is None or fa * fb >= 0:
        return
    for _ in range(HALVES):
        m = (a + b) / 2
        fm = f(m)
        if fm is None:
            break
        a, b = (m, b) if fm * fa > 0 else (a, m)
    yield (a + b) / 2


def _edge(
    f: Callable[[Number], Number | None], out: Number, inside: Number
) -> tuple[Number, Number]:
    r"""The last place with a value: ``\sqrt{x + C}`` has one from ``C = -x`` on."""
    for _ in range(HALVES):
        m = (out + inside) / 2
        if f(m) is None:
            out = m
        else:
            inside = m
    return inside, f(inside)


# -- solutions that were followed ------------------------------------------------------------------
def _places(run: Sequence[str], step: int) -> list[Place]:
    numbers = [mpmath.mpf(v) for v in run]
    return [tuple(numbers[i : i + step]) for i in range(0, len(numbers), step)]


def _runs(reference: Reference, answer: Answer) -> list[Part]:
    """Each solution is in one of the parts; the parts that have none of them."""
    free = reference.get("free")
    if free is not None:
        for part in answer.parts:
            if len(answer.constants(part)) != free:
                raise _WrongError(f"{answer.latex} should have {free} constants")
    runs = [_places(run, len(answer.functions) + 1) for run in reference["runs"]]
    inside = [r for r in runs if all(answer.holds({answer.x: at}) for at, *_ in r)]
    if not inside:
        said = ", ".join(to_latex(c) for c in answer.where)
        raise _WrongError(f"{answer.latex} for {said}: no solution of the reference is there")
    used = []
    for run in inside:
        found = answer.through(run)
        if found is None:
            at = ", ".join(mpmath.nstr(v, 8) for v in run[0])
            raise _WrongError(f"{answer.latex} does not have the solution through ({at})")
        used.append(found)
    if _is_one_solution(runs) and any(answer.constants(part) for part in used):
        raise _WrongError(f"{answer.latex} has a constant that the given values fix")
    return [part for part in answer.parts if part not in used]


def _is_one_solution(runs: Sequence[Sequence[Place]]) -> bool:
    """From one place to one side, or to both."""
    start = runs[0][0]
    sides_ = [mpmath.sign(run[1][0] - start[0]) for run in runs]
    return all(run[0] == start for run in runs) and len(set(sides_)) == len(runs)


def _constant(reference: Reference, answer: Answer) -> None:
    for c in reference.get("constant", []):
        run = [(mpmath.mpf(x), _rational(c)) for x in ("0.37", "0.71", "1.93")]
        if answer.through(run) is None:
            raise _WrongError(f"{answer.latex} does not have the solution {c}")


def _solves(problem: str, reference: Reference, answer: Answer, part: Part) -> None:
    """A part that has none of the solutions of the reference, as ``y = 0``: it is put into the
    equation. The derivatives come from the values of the part, close to one place."""
    ode = route(parse_latex(problem).expr, "auto").ode
    assert ode is not None
    letters = [jet(ode.names[0], k) for k in range(ode.order + 1)]
    rng = random.Random(SEED)
    places = [p for run in reference["runs"] for p in _places(run, 2)]
    places += [(mpmath.mpf(x), y) for x in OTHERS for _, y in places[:4]]
    checked = 0
    for _ in range(2 * GUESSES):
        x, y = rng.choice(places)
        if answer.is_curve(part):
            found = _on_curve(answer, part, rng)
            x, derivatives = found or (x, None)
        else:
            derivatives = _derivatives(answer, part, x, y + rng.uniform(-1, 1), ode.order, rng)
        if derivatives is None or len(derivatives) != len(letters):
            continue
        env = {answer.x: x, **dict(zip(letters, derivatives, strict=True))}
        # y = \sqrt{2} is where \sqrt{2 - y^2} ends: a rounded value can be behind it
        near = [{**env, letters[0]: env[letters[0]] * (1 + e)} for e in (0, EDGE, -EDGE)]
        if not any(_fits(answer, sides(ode), at) for at in near):
            said = " = ".join(to_latex(e) for e in (part[0].left, part[0].right))
            raise _WrongError(f"{said} does not solve the equation at {mpmath.nstr(x, 8)}")
        checked += 1
        if checked == ENOUGH:
            return
    raise _WrongError(f"{answer.latex}: a part without a value close to the reference")


def _on_curve(
    answer: Answer, part: Part, rng: random.Random
) -> tuple[Number, list[Number] | None] | None:
    """``x``, and ``y`` with its slope there, for some value of the parameter."""
    p, constants = answer.parameter(part)
    own = {c: mpmath.mpf(rng.uniform(-3, 3)) for c in constants}
    v = mpmath.mpf(rng.uniform(-3, 3))
    lines = []
    for e in part:
        if not answer.holds({**own, p: v}):
            return None
        line = [answer.value(e.right, {**own, p: v + j * NODE}) for j in NODES]
        if None in line:
            return None
        lines.append(line)
    dx, dy = (_derivative(line, 1, NODE) for line in lines)
    middle = NODES.index(0)
    if abs(dx) < SIDE:
        return None
    return lines[0][middle], [lines[1][middle], dy / dx]


def _fits(answer: Answer, equations: Iterable[tuple[Expr, Expr]], at: Env) -> bool:
    for left, right in equations:
        a, b = answer.value(left, at), answer.value(right, at)
        if a is None or b is None or abs(a - b) > CLOSE * (1 + abs(a) + abs(b)):
            return False
    return True


def _derivatives(  # noqa: PLR0917
    answer: Answer, part: Part, x: Number, y: Number, order: int, rng: random.Random
) -> list[Number] | None:
    """``y, y', …`` at ``x`` of one solution in the part."""
    (equation,) = part
    f = answer.functions[0]
    if equation.left == f:
        own = {
            c: mpmath.mpf(rng.uniform(-3, 3) if c.name.startswith(FREE) else rng.randint(-2, 2))
            for c in answer.constants(part)
        }
        if not answer.holds({**own, answer.x: x}):
            return None
        found = []
        for size in (NODE, NODE / 4):  # no edge is so close that the two are different
            line = [answer.value(equation.right, {**own, answer.x: x + j * size}) for j in NODES]
            if None in line:
                return None
            found.append([_derivative(line, k, size) for k in range(order + 1)])
        gaps = [abs(a - b) / (1 + abs(b)) for a, b in zip(*found, strict=True)]
        return found[1] if max(gaps) < CLOSE / 100 else None
    own = answer.crossing(part, (x, y)) or {}
    if order != 1 or not own or not answer.holds({**own, answer.x: x, f: y}):
        return None

    def along(dx: Number, dy: Number) -> Number | None:
        """The slope of the difference of both sides in one direction."""
        line = []
        for j in NODES:
            found = answer.sides(part, (x + j * dx, y + j * dy), own)
            if found is None:
                return None
            line.append(found[0][0] - found[0][1])
        return _derivative(line, 1, NODE)

    down, up = along(NODE, 0), along(0, NODE)
    return None if down is None or up is None or abs(up) < CLOSE else [y, -down / up]


def _derivative(line: Sequence[Number], order: int, size: Number) -> Number:
    """The derivative in the middle of a line of values: the one of the polynomial through them."""
    with mpmath.workdps(2 * DIGITS):
        return mpmath.fdot(_weights()[order], line) * mpmath.factorial(order) / size**order


@cache
def _weights() -> tuple[tuple[Number, ...], ...]:
    """What each value counts for each coefficient of that polynomial."""
    many = range(len(NODES))
    inverse = mpmath.inverse(mpmath.matrix([[mpmath.mpf(j) ** k for k in many] for j in NODES]))
    return tuple(tuple(inverse[k, j] for j in many) for k in many)


def _ends(reference: Reference, answer: Answer) -> None:
    ends = reference.get("ends")
    if ends is None:
        return
    if not answer.is_explicit:  # a relation says nothing about an interval
        if answer.where:
            raise _WrongError(f"{answer.latex}: conditions for a relation")
        return
    start = mpmath.mpf(reference["runs"][0][0])
    for end, side in zip(map(mpmath.mpf, ends), (-1, 1), strict=True):
        far = start + 5 * side if mpmath.isinf(end) else end - side * SIDE
        if not answer.holds({answer.x: far}):
            raise _WrongError(f"{answer.latex} also holds up to {mpmath.nstr(end, 8)}")
        if mpmath.isfinite(end) and answer.holds({answer.x: end + side * SIDE}):
            raise _WrongError(f"{answer.latex} holds up to {mpmath.nstr(end, 8)} only")


def _longer(answer: AnswerDoc) -> str:
    """The form with more digits; the shorter one has the same numbers, rounded."""
    if len(answer["alt_forms"]) != 1:
        raise _WrongError(f"{answer['latex']}: no form with more digits")
    (long,) = answer["alt_forms"]
    short, more = (DECIMAL.findall(one["latex"]) for one in (answer, long))
    if len(short) != len(more) or not all(map(_is_rounded, short, more)):
        raise _WrongError(f"{answer['latex']} and {long['latex']} have different numbers")
    return long["latex"]


def _is_rounded(short: str, long: str) -> bool:
    last = Fraction(1, 10 ** len(short.partition(".")[2]))
    return abs(Fraction(short) - Fraction(long)) <= last * Fraction(51, 100)


# -- series ----------------------------------------------------------------------------------------
def _near(reference: Reference, answer: Answer) -> None:
    a = _rational(reference.get("about", "0"))
    runs = [_places(run, len(answer.functions) + 1) for run in reference["near"]]
    half = len(runs) // 2
    if len(answer.parts) != 1 or not answer.is_explicit:
        raise _WrongError(f"{answer.latex} is not one formula")
    (part,) = answer.parts
    for far, close in zip(runs[:half], runs[half:], strict=True):
        if not all(answer.holds({answer.x: a + t}) for t, *_ in far):
            raise _WrongError(f"{answer.latex} does not hold close to {mpmath.nstr(a, 8)}")
        pairs = zip(_errors(answer, part, a, far), _errors(answer, part, a, close), strict=True)
        for (one, two), equation in zip(pairs, part, strict=True):
            if equation.order is None:
                if max(one, two) >= RIGHT:
                    raise _WrongError(f"{answer.latex} is wrong by {mpmath.nstr(max(one, two), 3)}")
                continue
            # with y = 1 at the first place the constants grow: C(x - a)^r is about 1
            top = mpmath.mpf(reference.get("exponents", ["0"])[0])
            powers = [answer.value(equation.order, {answer.x: a + r[0][0]}) for r in (far, close)]
            if None in powers:
                raise _WrongError(f"{answer.latex}: the O has no value there")
            wanted = abs(mpmath.fdiv(*reversed(powers))) * mpmath.mpf(10) ** top
            if two > MARGIN * wanted * one:
                raise _WrongError(f"{answer.latex} has a wrong term")


def _errors(answer: Answer, part: Part, a: Number, run: Sequence[Place]) -> list[Number]:
    """The largest error of every formula, with the best constants for the first places."""
    names = answer.constants(part)
    if len(run) <= len(names):
        raise _WrongError(f"{answer.latex} has {len(names)} constants")

    def values(at: Number, constants: Sequence[Number]) -> list[Number]:
        env = {answer.x: at, **dict(zip(names, constants, strict=True))}
        found = [answer.value(e.right, env) for e in part]
        if any(v is None for v in found):
            raise _WrongError(f"{answer.latex} has no value at {mpmath.nstr(at, 8)}")
        return found

    c = _by_first_places(values, a, run[: len(names)]) if names else []
    rows = [(values(a + t, c), wanted) for t, *wanted in run[len(names) :]]
    return [max(abs(v[i] - w[i]) for v, w in rows) for i in range(len(part))]


def _by_first_places(
    values: Callable[[Number, Sequence[Number]], list[Number]], a: Number, places: Sequence[Place]
) -> list[Number]:
    """Newton's method; ``C = y(a)`` and ``C_2 = y'(a)`` are nearly known."""

    def gaps(c: Sequence[Number]) -> list[Number]:
        return [values(a + t, c)[0] - v for t, v, *_ in places]

    c = [places[0][1]]
    if len(places) > 1:
        (t0, v0, *_), (t1, v1, *_) = places[:2]
        c = [v0, (v1 - v0) / (t1 - t0), *(mpmath.mpf(1) for _ in places[2:])]
    tiny = mpmath.mpf(10) ** (-SERIES_DIGITS // 2)
    for _ in range(12):
        base = gaps(c)
        columns = [
            [(v - w) / tiny for v, w in zip(gaps(moved), base, strict=True)]
            for moved in ([v + tiny * (i == j) for i, v in enumerate(c)] for j in range(len(c)))
        ]
        try:
            by = mpmath.lu_solve(mpmath.matrix(columns).T, mpmath.matrix(base))
        except (TypeError, ValueError, ZeroDivisionError) as error:
            raise _WrongError("the constants of the answer are not independent") from error
        c = [v - by[i] for i, v in enumerate(c)]
        if max(map(abs, by)) < mpmath.mpf(10) ** (-SERIES_DIGITS + 8) * (1 + max(map(abs, c))):
            break
    return c


# -- decimal values --------------------------------------------------------------------------------
def _values(reference: Reference, answer: AnswerDoc) -> None:
    *names, _ = reference["names"]
    wanted = {
        (name, Fraction(at)): value
        for at, *found in _texts(reference.get("values", []), len(names) + 1)
        for name, value in zip(names, found, strict=True)
    }
    for said in answer.get("values") or []:
        name, at, value = _said(said["latex"], names)
        if (name, at) not in wanted:
            raise _WrongError(f"{said['latex']}: no reference for this place")
        if not _is_right(value, wanted[name, at]):
            raise _WrongError(f"{said['latex']}, and the reference is {wanted[name, at]}")


def _texts(run: Sequence[str], step: int) -> Iterator[Sequence[str]]:
    for i in range(0, len(run), step):
        yield run[i : i + step]


def _said(latex: str, names: Sequence[str]) -> tuple[str, Fraction, str]:
    """The function, the place and the value of ``y(0.5) \\approx 1.234``."""
    found = VALUE.fullmatch(latex)
    if found is None:
        raise _WrongError(f"cannot read the value {latex}")
    name = next((n for n in names if to_latex(Sym(n)) == found.group(1)), None)
    at = mp_value(parse_latex(found.group(2)).expr, {})
    if name is None or at is None:
        raise _WrongError(f"cannot read the value {latex}")
    return name, Fraction(mpmath.nstr(mpmath.re(at), 12)), found.group(3)


def _is_right(value: str, wanted: str) -> bool:
    """A decimal is right to half a unit of its last digit."""
    last = Fraction(1, 10 ** len(value.partition(".")[2]))
    return abs(Fraction(value) - Fraction(wanted)) <= last / 2 * Fraction(1001, 1000)


def _table(reference: Reference, latex: str) -> None:
    """The last value that a numerical method gives. The answer goes on with rounded values
    (ADR-0020 §2), so that its last digit can be off by one for every step."""
    name, at, value = _said(latex, reference["names"][:-1])
    steps, place, wanted = reference["table"]
    if name != reference["names"][0] or abs(at - Fraction(place)) > Fraction(1, 10**9):
        raise _WrongError(f"{latex} is not the value at {place}")
    if abs(Fraction(value) - Fraction(wanted)) > (int(steps) + 1) * Fraction(1, 10**ROUNDED):
        raise _WrongError(f"{latex}, and the reference is {wanted}")
