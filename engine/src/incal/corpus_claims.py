r"""Corpus checks of the answers of ADR-0018 (P4.9g).

A problem of the families ``analysis``, ``optimization``, ``application``
and ``identity`` stores its reference in the answer language of ADR-0018
§3 (``oracle_answer``), computed by an oracle (``tools/analysis_corpus_check.py``)::

    oracle_answer = '\text{concave up on } \left(0, \infty\right);\ ...'
    oracle_answer = 'x \in \left(-\infty, 1\right) \cup \left(1, \infty\right)'
    oracle_answer = 'A = \frac{1}{6}'
    oracle_value = '0.16666666666666666666666666666666666666667'  # applications

The answer and the reference are read the same way: split on ``;\ `` into
parts, each part a claim, known by its phrase (:data:`incal.ir.claims.PHRASES`),
or a statement; the items of a claim are split on ``,\ ``. Then they are
compared by mathematics, never as text:

* the same claim kinds, each once;
* intervals (monotonicity, concavity) as lists: each interval of the
  answer equal to one of the reference, ends shown equal by the verifier
  and the same open or closed ends (intervals are never joined, ADR-0018
  §3);
* points ``(a, b)``, values ``f(a) = v``, asymptotes ``x = a``,
  ``y = m x + b`` and a period, coordinate by coordinate; a family
  ``a + p k`` (``k`` an integer) by its solutions
  (:func:`incal.verify.relations.same_solutions`);
* a domain or range ``x \in S`` as the set of its solutions, ``x \neq a
  + p k`` by the points it leaves out; critical points as an equation's or
  a system's solutions;
* a value ``A = v`` equal to the reference, ``A \approx d`` within half a
  unit of its last digit of ``oracle_value``;
* an identity: the same relation between the problem's sides, and a
  counterexample whose point and values are recomputed here (both sides
  defined there, at 50 digits, with the values shown, and different).

Sets are read here, since the parser reads no interval (an interval is
not an input): ``\left(a, b\right)``, ``\left[a, b\right]``, ``\cup``,
``\left\{…\right\}``, ``\varnothing``, ``\mathbb{R}``; their ends and every
other piece of math go through :func:`incal.parse.parse_latex`.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.claims import PARTS_LATEX, PHRASES
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Approx,
    Claim,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    In,
    Le,
    Lt,
    Ne,
    Or,
    Sym,
    Tuple,
)
from incal.ir.normal import canonical_key
from incal.ir.subst import substitute
from incal.parse import ParseError, parse_latex
from incal.present.latex import CONNECTIVES
from incal.present.schema import AnswerDoc
from incal.router.problem import Problem
from incal.verify import equivalent
from incal.verify.evaluate import mp_value
from incal.verify.numeric import decimal_value, half_unit
from incal.verify.relations import same_solutions
from incal.verify.systems import same_system_solutions

FAMILIES: Final = frozenset({"analysis", "optimization", "application", "identity"})
"""The corpus families whose answers this module checks."""

ITEMS_LATEX: Final = ",\\ "
"""Between the items of a claim."""
OR_LATEX: Final = CONNECTIVES["Or"]
AND_LATEX: Final = CONNECTIVES["And"]
INTEGER: Final = Sym("k", Domain.INTEGER)
"""The integer of a family ``a + p k``."""
DIGITS: Final = 50
"""The precision of the values recomputed here."""
CLOSE: Final = mpmath.mpf(10) ** -30
"""How close two values recomputed at 50 digits must be to be the same."""
APART: Final = mpmath.mpf(10) ** -20
"""How far apart the two values of a counterexample must be."""

INTERVAL_KINDS: Final = frozenset(
    {"increasing", "decreasing", "constant", "concave_up", "concave_down"}
)
POINT_KINDS: Final = frozenset(
    {
        "period",
        "x_intercepts",
        "y_intercept",
        "vertical_asymptotes",
        "horizontal_asymptotes",
        "slant_asymptotes",
        "local_max",
        "local_min",
        "saddle",
        "inflection_points",
        "maximum",
        "minimum",
    }
)
SUBJECT_KINDS: Final = frozenset(k for k, p in PHRASES.items() if p.layout == "subject")
RELATION_KINDS: Final = ("not_identity", "identity")
"""``\\not\\equiv`` first: ``\\equiv`` is a part of it."""
STATEMENT: Final = "statement"
"""The kind of a part that is not a claim."""

type Issue = str | None


@dataclass(frozen=True)
class Part:
    """A part of an answer: a claim kind and its items as LaTeX, or a
    statement (kind :data:`STATEMENT`, its text the one item)."""

    kind: str
    items: tuple[str, ...]


def read_parts(latex: str) -> list[Part]:
    """The parts of an answer or a reference, in order."""
    return [_part(text.strip()) for text in latex.split(PARTS_LATEX)]


def _labels() -> list[tuple[str, str]]:
    """Every label prefix ``\\text{…} `` and its kind, the longest first."""
    out = []
    for kind, p in PHRASES.items():
        if p.layout != "label" or kind == "about":
            continue
        for label in {p.one, p.many} - {""}:
            out.append((f"\\text{{{label}}} ", kind))
    return sorted(out, key=lambda t: (-len(t[0]), t[0]))


_LABELS: Final = _labels()


def _part(text: str) -> Part:
    for kind in RELATION_KINDS:
        sign = f" {PHRASES[kind].one} "
        if sign in text:
            lhs, rhs = text.split(sign, 1)
            return Part(kind, (lhs.strip(), rhs.strip()))
    for kind in sorted(SUBJECT_KINDS):
        suffix = f" \\text{{{PHRASES[kind].one}}}"
        if text.endswith(suffix):
            return Part(kind, (text[: -len(suffix)].strip(),))
    for kind, p in sorted(PHRASES.items()):
        if p.layout == "label" and p.none and text == f"\\text{{{p.none}}}":
            return Part(kind, ())
    for prefix, kind in _LABELS:
        if text.startswith(prefix):
            return Part(kind, tuple(split_top(text[len(prefix) :], ITEMS_LATEX)))
    return Part(STATEMENT, (text,))


def split_top(text: str, sep: str) -> list[str]:
    """``text`` split on ``sep`` outside brackets ``(…)``, ``[…]``, ``{…}``."""
    out: list[str] = []
    depth, start, i = 0, 0, 0
    while i < len(text):
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            out.append(text[start:i].strip())
            i += len(sep)
            start = i
            continue
        i += 1
    out.append(text[start:].strip())
    return [t for t in out if t]


# -- reading items ------------------------------------------------------------------------------
def _parse(text: str) -> Expr:
    """``text`` as IR, its letter ``k`` an integer."""
    e = parse_latex(text).expr
    return substitute(e, {Sym("k"): INTEGER})


def point(text: str) -> tuple[Expr, ...]:
    """The coordinates an item stands for: ``(a, b)``; ``f(a, b) = v`` as
    ``(a, b, v)``; ``x = a`` and ``y = m x + b`` as their right side; any
    other expression (a period) as itself."""
    e = _parse(text)
    if isinstance(e, Tuple):
        return e.items
    if isinstance(e, Eq) and isinstance(e.lhs, Apply):
        return (*e.lhs.args, e.rhs)
    if isinstance(e, Eq) and isinstance(e.lhs, Sym):
        return (e.rhs,)
    return (e,)


@dataclass(frozen=True)
class Span:
    """An interval as written: its ends and whether each is open."""

    lo: Expr
    hi: Expr
    left_open: bool
    right_open: bool


_OPEN: Final = {"\\left(": True, "\\left[": False}
_CLOSE: Final = {"\\right)": True, "\\right]": False}


def interval(text: str) -> Span:
    """``\\left(a, b\\right]`` and the like; ``ValueError`` otherwise (also
    for a closed bracket at ``±\\infty``)."""
    left = next((k for k in _OPEN if text.startswith(k)), None)
    right = next((k for k in _CLOSE if text.endswith(k)), None)
    if left is None or right is None:
        raise ValueError(f"not an interval: {text}")
    ends = split_top(text[len(left) : len(text) - len(right)], ",")
    if len(ends) != 2:
        raise ValueError(f"not an interval: {text}")
    span = Span(_parse(ends[0]), _parse(ends[1]), _OPEN[left], _CLOSE[right])
    if (_infinite(span.lo) and not span.left_open) or (_infinite(span.hi) and not span.right_open):
        raise ValueError(f"a closed end at infinity: {text}")
    return span


type Piece = Span | Expr
"""A piece of a set: an interval, or one number of a finite set."""


def read_set(text: str) -> list[Piece]:
    """A set as written: intervals, finite sets, ``\\varnothing``,
    ``\\mathbb{R}`` and their unions."""
    if text == "\\varnothing":
        return []
    if text == "\\mathbb{R}":
        return [Span(Const(ConstKind.NEG_INF), Const(ConstKind.INF), True, True)]
    out: list[Piece] = []
    for piece in (t.strip() for t in text.split("\\cup")):
        if piece.startswith("\\left\\{") and piece.endswith("\\right\\}"):
            out += [_parse(i) for i in split_top(piece[len("\\left\\{") : -len("\\right\\}")], ",")]
        else:
            out.append(interval(piece))
    return out


def set_statement(text: str, v: Sym) -> Expr:
    """The statement ``v \\in S`` for a set ``S`` as written."""
    return statement_of(read_set(text), v)


def statement_of(pieces: Sequence[Piece], v: Sym) -> Expr:
    """``v`` in one of the pieces."""
    if not pieces:
        return In(v, EMPTY_SET)
    cases = [_span_statement(p, v) if isinstance(p, Span) else Eq(v, p) for p in pieces]
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def _span_statement(s: Span, v: Sym) -> Expr:
    lo: Expr | None = None if _infinite(s.lo) else (Lt if s.left_open else Le)(s.lo, v)
    hi: Expr | None = None if _infinite(s.hi) else (Lt if s.right_open else Le)(v, s.hi)
    if lo is not None and hi is not None:
        return And((lo, hi))
    return lo or hi or In(v, REALS)


def without(pieces: Sequence[Piece], points: Sequence[Expr]) -> list[Piece]:
    """The pieces without the numbers ``points``: an interval with one
    inside is cut in two at it, open there; a closed end becomes open."""
    out = list(pieces)
    for a in points:
        at = _number(a)
        cut: list[Piece] = []
        for p in out:
            if not isinstance(p, Span):
                if not equal(p, a):
                    cut.append(p)
                continue
            lo, hi = _number(p.lo), _number(p.hi)
            if lo < at < hi:
                cut += [Span(p.lo, a, p.left_open, True), Span(a, p.hi, True, p.right_open)]
            elif at == lo and not p.left_open:
                cut.append(Span(p.lo, p.hi, True, p.right_open))
            elif at == hi and not p.right_open:
                cut.append(Span(p.lo, p.hi, p.left_open, True))
            else:
                cut.append(p)
        out = cut
    return out


def _number(e: Expr) -> mpmath.mpf:
    """A real number of a set, to 50 digits (``±∞`` included)."""
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return mpmath.inf
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -mpmath.inf
    with mpmath.workdps(DIGITS):
        v = _real(e, {})
    if v is None:
        raise ValueError(f"not a real number: {e}")
    return v


def _infinite(e: Expr) -> bool:
    return any(
        isinstance(n, Const) and n.kind in (ConstKind.INF, ConstKind.NEG_INF) for _, n in e.walk()
    )


# -- comparing ----------------------------------------------------------------------------------
def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def _ok(v: Verification) -> bool:
    return v.status in (VStatus.PASSED, VStatus.NUMERIC)


def equal(a: Expr, b: Expr) -> bool:
    """``a`` and ``b`` are shown equal (an infinite end only to itself)."""
    if canonical_key(a) == canonical_key(b):
        return True
    if _infinite(a) or _infinite(b):
        return False
    return _ok(equivalent(a, b))


def _family(e: Expr) -> bool:
    return INTEGER in e.free_symbols()


def _match(found: Sequence[object], wanted: Sequence[object], same: Callable[..., bool]) -> bool:
    """Every item of ``found`` pairs with its own item of ``wanted``."""
    if len(found) != len(wanted):
        return False
    left = list(wanted)
    for f in found:
        m = next((w for w in left if same(f, w)), None)
        if m is None:
            return False
        left.remove(m)
    return True


def _same_points(found: Sequence[tuple[Expr, ...]], wanted: Sequence[tuple[Expr, ...]]) -> bool:
    """The same points; a family ``a + p k`` in the first coordinate is
    compared by its solutions, with the points of the same other
    coordinates."""
    plain_f = [p for p in found if not any(_family(c) for c in p)]
    plain_w = [p for p in wanted if not any(_family(c) for c in p)]
    if not _match(plain_f, plain_w, _same_tuple):
        return False
    fam_f = [p for p in found if any(_family(c) for c in p)]
    fam_w = [p for p in wanted if any(_family(c) for c in p)]
    if any(_family(c) for p in (*fam_f, *fam_w) for c in p[1:]):
        return False  # a family only in the first coordinate
    groups_f, groups_w = _groups(fam_f), _groups(fam_w)
    x = Sym("x")

    def same(
        g: tuple[tuple[Expr, ...], list[Expr]], h: tuple[tuple[Expr, ...], list[Expr]]
    ) -> bool:
        return _same_tuple(g[0], h[0]) and _ok(
            same_solutions(_values(g[1], x), _values(h[1], x), x, _compare)
        )

    return _match(groups_f, groups_w, same)


def _same_tuple(p: tuple[Expr, ...], q: tuple[Expr, ...]) -> bool:
    return len(p) == len(q) and all(equal(a, b) for a, b in zip(p, q, strict=True))


def _groups(points: Sequence[tuple[Expr, ...]]) -> list[tuple[tuple[Expr, ...], list[Expr]]]:
    """Families grouped by their other coordinates: those and the first
    coordinates."""
    groups: list[tuple[tuple[Expr, ...], list[Expr]]] = []
    for p in points:
        for rest, firsts in groups:
            if _same_tuple(rest, p[1:]):
                firsts.append(p[0])
                break
        else:
            groups.append((p[1:], [p[0]]))
    return groups


def _values(items: Sequence[Expr], x: Sym) -> Expr:
    cases = [Eq(x, e) for e in items]
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def _same_spans(found: Sequence[Span], wanted: Sequence[Span]) -> bool:
    def same(a: Span, b: Span) -> bool:
        return (
            a.left_open == b.left_open
            and a.right_open == b.right_open
            and equal(a.lo, b.lo)
            and equal(a.hi, b.hi)
        )

    return _match(found, wanted, same)


# -- the checks ---------------------------------------------------------------------------------
def answer_issue(
    problem: Problem,
    task: str,
    answer: AnswerDoc | None,
    reference: str | None,
    value: str | None,
) -> Issue:
    """Why the answer is not the reference (``None`` when it is)."""
    if answer is None:
        return f"no answer; the reference is {reference or value}"
    latex = answer["latex"]
    try:
        if problem.kind == "identity":
            return _identity_issue(problem, latex, reference)
        if problem.kind == "application":
            return _value_issue(latex, reference, value)
        if reference is None:
            return "no reference"
        return _claims_issue(problem, task, latex, reference)
    except (ParseError, ValueError) as err:
        return f"cannot read the answer {latex} or the reference {reference}: {err}"


def _claims_issue(problem: Problem, task: str, latex: str, reference: str) -> Issue:
    found, wanted = read_parts(latex), read_parts(reference)
    kinds_f, kinds_w = [p.kind for p in found], [p.kind for p in wanted]
    if sorted(kinds_f) != sorted(kinds_w) or len(set(kinds_f)) != len(kinds_f):
        return f"the answer {latex} has the parts {kinds_f}; the reference {reference} {kinds_w}"
    by_kind = {p.kind: p for p in wanted}
    for part in found:
        issue = _part_issue(problem, task, part, by_kind[part.kind])
        if issue is not None:
            return f"{issue}: the answer {latex}, the reference {reference}"
    return None


def _part_issue(problem: Problem, task: str, found: Part, wanted: Part) -> Issue:
    kind = found.kind
    if kind in SUBJECT_KINDS:
        return None
    if kind in INTERVAL_KINDS:
        spans_f = [interval(t) for t in found.items]
        spans_w = [interval(t) for t in wanted.items]
        return None if _same_spans(spans_f, spans_w) else f"other intervals ({kind})"
    if kind in POINT_KINDS:
        points_f = [point(t) for t in found.items]
        points_w = [point(t) for t in wanted.items]
        return None if _same_points(points_f, points_w) else f"other items ({kind})"
    if kind == STATEMENT:
        return _statement_issue(problem, task, found.items[0], wanted.items[0])
    return f"a part that is not checked ({kind})"


def _variables(problem: Problem) -> tuple[Sym, ...]:
    if problem.function is not None:
        return problem.function.variables
    return (problem.variable,) if problem.variable is not None else ()


def _statement_issue(problem: Problem, task: str, found: str, wanted: str) -> Issue:
    variables = _variables(problem)
    if not variables:
        return "the problem has no variable"
    x = variables[0]
    if task == "range":
        v = Sym("w") if Sym("y") in variables else Sym("y")
        a, b = _range_set(found, problem), _range_set(wanted, problem)
        check = same_solutions(set_statement(a, v), set_statement(b, v), v, _compare)
        return None if _ok(check) else f"another range ({check.method})"
    if task == "domain":
        return _domain_issue(found, wanted, x)
    if task == "critical_points" and len(variables) > 1:
        from incal.corpus import answer_solutions  # noqa: PLC0415 - incal.corpus imports this module

        sa, sb = answer_solutions(found, variables), answer_solutions(wanted, variables)
        if isinstance(sa, str) or isinstance(sb, str):
            return sa if isinstance(sa, str) else str(sb)
        check = same_system_solutions(sa, sb, variables, _compare)
        return None if _ok(check) else f"other critical points ({check.method})"
    if task == "critical_points":
        sa, sb = _equation_statement(found, x), _equation_statement(wanted, x)
        check = same_solutions(sa, sb, x, _compare)
        return None if _ok(check) else f"other critical points ({check.method})"
    return f"a statement that is not checked for the task {task}"


def _range_set(text: str, problem: Problem) -> str:
    """The set ``S`` of ``f(x) \\in S``."""
    head, sep, rest = text.partition(" \\in ")
    if not sep or problem.function is None or _parse(head) != problem.function.call:
        raise ValueError(
            f"not a range {problem.function and problem.function.name}(…) \\in S: {text}"
        )
    return rest.strip()


def _domain_issue(found: str, wanted: str, x: Sym) -> Issue:
    sets = [_domain_parts(found, x), _domain_parts(wanted, x)]
    if all(s is None for s, _ in sets):
        a, b = (_values(out, x) for _, out in sets)
        check = same_solutions(a, b, x, _compare)
        return None if _ok(check) else f"other points left out of the domain ({check.method})"
    statements = []
    for s, out in sets:
        if any(_family(e) for e in out):
            raise ValueError("a domain with an interval and a family left out")
        whole = s if s is not None else read_set("\\mathbb{R}")
        statements.append(statement_of(without(whole, out), x))
    check = same_solutions(statements[0], statements[1], x, _compare)
    return None if _ok(check) else f"another domain ({check.method})"


def _domain_parts(text: str, x: Sym) -> tuple[list[Piece] | None, list[Expr]]:
    """A domain ``x \\in S``, ``x \\neq a \\text{ and } …`` or both: the set
    ``S`` (``None`` when not written) and the points left out."""
    prefix = f"{x.name} \\in "
    found: list[Piece] | None = None
    out: list[Expr] = []
    for piece in split_top(text, AND_LATEX):
        if piece.startswith(prefix) and found is None:
            found = read_set(piece[len(prefix) :].strip())
            continue
        e = _parse(piece)
        if not (isinstance(e, Ne) and e.lhs == x):
            raise ValueError(f"not a domain: {text}")
        out.append(e.rhs)
    return found, out


def _equation_statement(text: str, x: Sym) -> Expr:
    """``x = a \\text{ or } x = a + p k`` (or ``x \\in \\varnothing``) as a
    statement, its letter ``k`` an integer."""
    if text == f"{x.name} \\in \\varnothing":
        return In(x, EMPTY_SET)
    cases: list[Expr] = []
    for piece in text.split(OR_LATEX):
        e = _parse(piece.strip())
        if not (isinstance(e, Eq) and e.lhs == x) or x in e.rhs.free_symbols():
            raise ValueError(f"not values of {x.name}: {text}")
        cases.append(e)
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def _value_issue(latex: str, reference: str | None, value: str | None) -> Issue:
    """``A = v`` against the reference, or ``A \\approx d`` against the
    reference value."""
    e = _parse(latex)
    if not isinstance(e, (Eq, Approx)) or not isinstance(e.lhs, Sym):
        return f"the answer {latex} is not a value"
    if reference is not None:
        ref = _parse(reference)
        if not isinstance(ref, Eq) or ref.lhs != e.lhs:
            return f"the answer {latex} is not a value of the reference {reference}"
        if isinstance(e, Eq):
            return (
                None
                if _ok(equivalent(e.rhs, ref.rhs))
                else f"the answer {latex} is not {reference}"
            )
    if value is None:
        return f"the answer {latex} is approximate and there is no reference value"
    exact = Fraction(value)
    if isinstance(e, Approx):
        found = decimal_value(e.rhs)
        if found is None:
            return f"cannot read the decimal of {latex}"
        if abs(found[0] - exact) > half_unit(found[1]):
            return f"the answer {latex} is not {value} to the places shown"
        return None
    with mpmath.workdps(DIGITS):
        v = mp_value(e.rhs, {})
        if v is None or mpmath.im(v) != 0:
            return f"the value of {latex} is not a real number"
        if abs(mpmath.re(v) - mpmath.mpf(value)) > CLOSE:
            return f"the answer {latex} is not {value}"
    return None


def _identity_issue(problem: Problem, latex: str, reference: str | None) -> Issue:
    """The same relation between the problem's two sides; a counterexample
    recomputed."""
    if reference is None:
        return "no reference"
    goal, x = problem.goal, problem.variable
    if x is None or not isinstance(goal, Claim) or len(goal.items) != 2:
        return "the problem is not an identity"
    lhs, rhs = goal.items
    found, wanted = read_parts(latex), read_parts(reference)
    if found[0].kind != wanted[0].kind or found[0].kind not in RELATION_KINDS:
        return f"the answer {latex} is not the reference {reference}"
    for text, part in ((latex, found[0]), (reference, wanted[0])):
        a, b = (_parse(t) for t in part.items)
        if not (equal(a, lhs) and equal(b, rhs)):
            return f"{text} is about other sides than the problem"
    if found[0].kind == "identity":
        return None if len(found) == 1 else f"the answer {latex} has other parts"
    if len(found) != 2 or found[1].kind != "counterexample" or len(found[1].items) != 2:
        return f"the answer {latex} has no counterexample"
    return _counterexample_issue(found[1].items, lhs, rhs, x)


def _counterexample_issue(items: tuple[str, ...], lhs: Expr, rhs: Expr, x: Sym) -> Issue:
    at, values = (_parse(t) for t in items)
    if not (isinstance(at, Eq) and at.lhs == x and isinstance(values, Ne)):
        return f"not a counterexample: {', '.join(items)}"
    with mpmath.workdps(DIGITS):
        x0 = _real(at.rhs, {})
        if x0 is None:
            return f"the point {items[0]} is not real"
        shown = [_real(values.lhs, {}), _real(values.rhs, {})]
        sides = [_real(lhs, {x: x0}), _real(rhs, {x: x0})]
        if None in shown or None in sides:
            return f"a side is not defined, or a value not real, at {items[0]}"
        a, b = (v for v in shown if v is not None)
        left, right = (v for v in sides if v is not None)
        if abs(left - a) > CLOSE or abs(right - b) > CLOSE:
            return f"the values {items[1]} are not the sides at {items[0]}"
        if abs(a - b) <= APART:
            return f"the values {items[1]} are not different"
    return None


def _real(e: Expr, env: dict[Sym, mpmath.mpf]) -> mpmath.mpf | None:
    """The value of ``e`` at the current precision, if it is real."""
    v = mp_value(e, env)
    if v is None or abs(mpmath.im(v)) > CLOSE:
        return None
    return mpmath.re(v)
