"""Corpus files and golden solutions (docs/12 §4).

A corpus is a TOML file::

    title = "Phase 0 derivatives"
    family = "derivative"          # default family of its problems

    [[problem]]
    id = "d001"
    latex = '\\frac{d}{dx}\\left(3x^2+5x-7\\right)'
    task = "auto"                   # optional
    expect_status = "full_steps"    # optional gate, checked by the runner
    oracle_answer = '3'             # optional reference answer (see below)

``oracle_answer`` is the corpus's reference answer, given by an answer engine
and confirmed as the corpus file describes. For limit corpora the runner can
check every answer against it (:func:`answer_issues`): the verifier must show
the two values equal, and ``\\text{DNE}`` needs the answer "does not exist".
Equation corpora store the reference set of real solutions instead::

    oracle_values = ['-\\sqrt{2}', '\\sqrt{2}']   # [] when there is none
    oracle_all_real = true                       # every real number
    oracle_families = [['\\frac{\\pi}{6}', '2\\pi']] # x = a + p k, k an integer

and the answer must hold the same values, each shown equal to one of them.
With families, the verifier must show that the answer and the reference
have the same solutions (:func:`incal.verify.relations.same_solutions`,
which compares families by their residues modulo a common period); the
answer's other letters are its integers. Inequality corpora store their
set in inequality form, the pieces joined by "or"::

    oracle_set = ['x < -2', '1 \\le x < 3']      # [] when there is none
    oracle_all_real = true                       # every real number

and the verifier must show that the answer (its inequality form, ``ℝ`` or
``∅``) has the same solutions. System corpora store each solution as its
equations, an unknown that is not given being free::

    oracle_solutions = [['x = 3', 'y = 4'], ['x = 4', 'y = 3']]
    oracle_solutions = [['x = 2 - y']]               # y is free
    oracle_solutions = []                            # no solution

and the verifier must show that the answer has the same solutions
(:func:`incal.verify.systems.same_system_solutions`). Numerical corpora
(numerical roots, named methods) store the real roots, to 40 digits, and
for a method with ``n`` iterations its last value::

    oracle_roots = ['0.73908513321516064165531208767387340401']
    oracle_window = true      # the roots in [-20, 20] (not a polynomial)
    oracle_iterate = '2.09455148'

and each value ``x \\approx d`` of the answer must lie within half a unit
of its last digit of one reference root (an exact ``x = c`` within
``10^{-30}``): for ``solve`` every root once, for a method one of them;
the ``n``-th value must be ``oracle_iterate`` (a comparison of numbers,
not the verifier: the references are independent of it). Corpora of
function analysis, optimization, applications of integrals and identities
(ADR-0018) store ``oracle_answer`` in the answer language of ADR-0018 §3,
and applications also ``oracle_value`` (40 digits); they are compared
claim by claim (:mod:`incal.corpus_claims`). Corpora of sums, series,
expansions and recurrences (ADR-0019) store numbers that follow from the
problem, and the answer is evaluated at the same places
(:mod:`incal.corpus_series`). Corpora of differential equations (ADR-0020)
do the same with solutions that were followed by numbers
(:mod:`incal.corpus_odes`), and corpora of transforms and Fourier series
(ADR-0021, ADR-0022) with integrals and sums (:mod:`incal.corpus_transforms`).

Golden files are approved Solution documents, one JSON file per problem
(``<golden dir>/<id>.json``), compared without volatile keys.
"""

from __future__ import annotations

import json
import math
import time
import tomllib
from collections.abc import Iterable, Mapping, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Final, cast

import mpmath

from incal import corpus_claims, corpus_odes, corpus_series, corpus_transforms
from incal.core.steps import Verification, VStatus
from incal.ir.build import mul, unknowns_of
from incal.ir.nodes import EMPTY_SET, REALS, Add, And, Approx, Domain, Eq, Expr, In, Or, Sym
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.parse import ParseError, parse_latex
from incal.pipeline import solve
from incal.present.latex import CONNECTIVES, to_latex
from incal.present.schema import AnswerDoc, SolutionDoc, StepDoc
from incal.report import CorpusEntry
from incal.router import RouteError, route
from incal.verify import equivalent
from incal.verify.evaluate import mp_value
from incal.verify.limits import NO_LIMIT
from incal.verify.numeric import decimal_value, half_unit
from incal.verify.relations import same_solutions
from incal.verify.systems import same_system_solutions

WITH_NUMBERS: Final = corpus_series.FAMILIES | corpus_odes.FAMILIES | corpus_transforms.FAMILIES
"""The families whose references are numbers in the row of a problem."""

NO_LIMIT_REFERENCE: Final = r"\text{DNE}"
"""How a limit corpus writes "the limit does not exist"."""


class CorpusError(ValueError):
    """A malformed corpus file."""


@dataclass(frozen=True)
class CorpusProblem:
    """One problem of a corpus."""

    id: str
    latex: str
    family: str
    task: str = "auto"
    expect_status: str | None = None
    reference: str | None = None
    """The reference answer in LaTeX (the corpus key ``oracle_answer``)."""
    values: tuple[str, ...] | None = None
    """The reference solutions of an equation in LaTeX (``oracle_values``)."""
    all_real: bool = False
    """Every real number solves the equation (``oracle_all_real``)."""
    families: tuple[tuple[str, str], ...] = ()
    """The reference families ``x = a + p k`` (``k`` an integer) as LaTeX
    pairs ``(a, p)`` (``oracle_families``), beside the values."""
    pieces: tuple[str, ...] | None = None
    """The reference set of an inequality in inequality form: its pieces in
    LaTeX, joined by "or" (``oracle_set``)."""
    solutions: tuple[tuple[str, ...], ...] | None = None
    """The reference solutions of a system (``oracle_solutions``): each one
    its equations ``u = value`` in LaTeX; an unknown not given is free."""
    roots: tuple[str, ...] | None = None
    """The real roots of a numerical problem as decimals (``oracle_roots``)."""
    window: bool = False
    """The roots are those in ``[-20, 20]`` (``oracle_window``)."""
    iterate: str | None = None
    """A method's last value after ``n`` iterations (``oracle_iterate``)."""
    decimal: str | None = None
    """The value of an area, volume or arc length to 40 digits
    (``oracle_value``)."""
    numbers: Mapping[str, object] = field(default_factory=dict, hash=False)
    """The row of a problem of :data:`WITH_NUMBERS`, when it has references."""


@dataclass(frozen=True)
class Corpus:
    """A loaded corpus file."""

    title: str
    problems: tuple[CorpusProblem, ...]


def load_corpus(path: Path) -> Corpus:
    """Read and check a corpus file."""
    data = tomllib.loads(path.read_text("utf-8"))
    title = str(data.get("title", path.stem))
    family = str(data.get("family", "general"))
    problems: list[CorpusProblem] = []
    seen: set[str] = set()
    for i, raw in enumerate(data.get("problem", []), start=1):
        if not isinstance(raw, dict) or "id" not in raw or "latex" not in raw:
            raise CorpusError(f"{path}: problem #{i} needs an id and a latex field")
        pid = str(raw["id"])
        if pid in seen:
            raise CorpusError(f"{path}: duplicate problem id {pid!r}")
        seen.add(pid)
        values = raw.get("oracle_values")
        if values is not None and not isinstance(values, list):
            raise CorpusError(f"{path}: problem {pid}: oracle_values must be a list")
        pieces = raw.get("oracle_set")
        if pieces is not None and not isinstance(pieces, list):
            raise CorpusError(f"{path}: problem {pid}: oracle_set must be a list")
        solutions = raw.get("oracle_solutions")
        if solutions is not None and not (
            isinstance(solutions, list) and all(isinstance(s, list) for s in solutions)
        ):
            raise CorpusError(f"{path}: problem {pid}: oracle_solutions must be a list of lists")
        roots = raw.get("oracle_roots")
        if roots is not None and not isinstance(roots, list):
            raise CorpusError(f"{path}: problem {pid}: oracle_roots must be a list")
        families = raw.get("oracle_families", [])
        if not isinstance(families, list) or not all(
            isinstance(f, list) and len(f) == 2 for f in families
        ):
            raise CorpusError(f"{path}: problem {pid}: oracle_families must be a list of pairs")
        problems.append(
            CorpusProblem(
                id=pid,
                latex=str(raw["latex"]),
                family=str(raw.get("family", family)),
                task=str(raw.get("task", "auto")),
                expect_status=str(raw["expect_status"]) if "expect_status" in raw else None,
                reference=str(raw["oracle_answer"]) if "oracle_answer" in raw else None,
                values=None if values is None else tuple(str(v) for v in values),
                all_real=raw.get("oracle_all_real") is True,
                families=tuple((str(a), str(q)) for a, q in families),
                pieces=None if pieces is None else tuple(str(v) for v in pieces),
                solutions=None
                if solutions is None
                else tuple(tuple(str(e) for e in s) for s in solutions),
                roots=None if roots is None else tuple(str(r) for r in roots),
                window=raw.get("oracle_window") is True,
                iterate=str(raw["oracle_iterate"]) if "oracle_iterate" in raw else None,
                decimal=str(raw["oracle_value"]) if "oracle_value" in raw else None,
                numbers=_numbers(raw, str(raw.get("family", family))),
            )
        )
    return Corpus(title, tuple(problems))


def _numbers(raw: Mapping[str, object], family: str) -> Mapping[str, object]:
    known = any(k.startswith("oracle_") for k in raw)
    return raw if known and family in WITH_NUMBERS else {}


def run_corpus(
    problems: Iterable[CorpusProblem],
    *,
    timings: bool = False,
    jobs: int = 1,
    complete: bool = False,
) -> list[CorpusEntry]:
    """Solve every problem; the entries are in file order. With ``jobs > 1``
    the problems are shared among that many worker processes (each problem
    is solved on its own, so the solutions are the same; the timings include
    whatever the processes cost each other). With ``complete`` the oracle
    portfolio waits for every engine (answers then do not depend on timing)."""
    items = [(p, timings, complete) for p in problems]
    if jobs <= 1:
        return [_solve_one(item) for item in items]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(_solve_one, items, chunksize=4))


def _solve_one(item: tuple[CorpusProblem, bool, bool]) -> CorpusEntry:
    p, timings, complete = item
    t0 = time.perf_counter()
    doc = solve(p.latex, p.task, timings=timings, complete=complete)
    elapsed = round((time.perf_counter() - t0) * 1000, 1) if timings else None
    return CorpusEntry(id=p.id, family=p.family, solution=doc, elapsed_ms=elapsed)


def fingerprint(entries: Sequence[CorpusEntry]) -> list[dict[str, object]]:
    """What the native solver decided, for determinism checks: the status,
    and for full step-by-step solutions the answer and the rule of every
    step. Other statuses are written as ``other``: an answer from an oracle
    can depend on how long the oracle was given."""
    out: list[dict[str, object]] = []
    for e in entries:
        doc = e["solution"]
        if doc["status"] != "full_steps":
            out.append({"id": e["id"], "status": "other"})
            continue
        answer = doc["answer"]
        out.append(
            {
                "id": e["id"],
                "status": doc["status"],
                "answer": None if answer is None else answer["latex"],
                "rules": _rules(doc["steps"]),
            }
        )
    return out


def _rules(steps: Sequence[StepDoc]) -> list[str]:
    out: list[str] = []
    for s in steps:
        out.append(s["rule_id"])
        out.extend(_rules(s["children"]))
    return out


def percentile(entries: Sequence[CorpusEntry], q: float) -> float:
    """The ``q``-th percentile (nearest rank) of the recorded times, in ms."""
    times = sorted(e["elapsed_ms"] or 0.0 for e in entries)
    if not times:
        return 0.0
    rank = max(1, math.ceil(q / 100 * len(times)))
    return times[rank - 1]


def has_failed_step(steps: Sequence[StepDoc]) -> bool:
    """True if any step in the tree failed verification."""
    return any(
        s["verification"]["status"] == "failed" or has_failed_step(s["children"]) for s in steps
    )


def has_unknown_step(steps: Sequence[StepDoc]) -> bool:
    """True if any step in the tree could not be checked."""
    return any(
        s["verification"]["status"] == "unknown" or has_unknown_step(s["children"]) for s in steps
    )


def unknown_step_issues(
    problems: Sequence[CorpusProblem], entries: Sequence[CorpusEntry]
) -> list[str]:
    """Problems with a step that could not be checked (``unknown``)."""
    return [
        f"{p.id}: a step could not be checked"
        for p, e in zip(problems, entries, strict=True)
        if has_unknown_step(e["solution"]["steps"])
    ]


def problems_with_issues(
    problems: Sequence[CorpusProblem], entries: Sequence[CorpusEntry]
) -> list[str]:
    """Human-readable issues: failed verifications and unmet status gates."""
    issues: list[str] = []
    for p, e in zip(problems, entries, strict=True):
        doc = e["solution"]
        if has_failed_step(doc["steps"]) or doc["verification"]["status"] == "failed":
            issues.append(f"{p.id}: a verification failed")
        if p.expect_status is not None and doc["status"] != p.expect_status:
            issues.append(f"{p.id}: status {doc['status']}, expected {p.expect_status}")
    return issues


def answer_issues(
    problems: Sequence[CorpusProblem], entries: Sequence[CorpusEntry]
) -> tuple[int, list[str]]:
    """Answers of limit, equation, inequality and system problems that the
    verifier cannot show equal to the problem's reference, numerical
    answers that do not match their reference roots, and ADR-0018 answers
    that are not their reference claim by claim, and answers of sums, series,
    expansions, recurrences, differential equations and transforms with other
    numbers than their references; returns how many problems were compared and the issues.
    Problems of other families, or without a reference, are skipped."""
    checked = 0
    issues: list[str] = []
    for p, e in zip(problems, entries, strict=True):
        answer = e["solution"]["answer"]
        if p.family == "limit" and p.reference is not None:
            issue = _limit_answer_issue(answer, p.reference)
        elif p.family == "equation" and (p.values is not None or p.all_real):
            issue = _equation_answer_issue(p, answer)
        elif p.family == "inequality" and (p.pieces is not None or p.all_real):
            issue = _inequality_answer_issue(p, answer)
        elif p.family == "system" and p.solutions is not None:
            issue = _system_answer_issue(p, answer)
        elif p.family == "numeric" and (p.roots is not None or p.iterate is not None):
            issue = _numeric_answer_issue(p, answer)
        elif p.family in corpus_claims.FAMILIES and (
            p.reference is not None or p.decimal is not None
        ):
            issue = _claim_answer_issue(p, answer)
        elif p.numbers and not (answer is None and p.expect_status == "unsolved"):
            if p.family in corpus_odes.FAMILIES:
                issue = corpus_odes.answer_issue(p.numbers, e["solution"])
            elif p.family in corpus_transforms.FAMILIES:
                issue = corpus_transforms.answer_issue(p.numbers, e["solution"])
            else:
                issue = corpus_series.answer_issue(p.numbers, p.family, p.task, e["solution"])
        else:
            continue
        checked += 1
        if issue is not None:
            issues.append(f"{p.id}: {issue}")
    return checked, issues


def _claim_answer_issue(p: CorpusProblem, answer: AnswerDoc | None) -> str | None:
    try:
        problem = route(parse_latex(p.latex).expr, p.task)
    except (ParseError, RouteError) as err:
        return f"cannot read the problem: {err}"
    return corpus_claims.answer_issue(problem, p.task, answer, p.reference, p.decimal)


def _limit_answer_issue(answer: AnswerDoc | None, reference: str) -> str | None:
    if answer is None:
        return f"no answer; the reference is {reference}"
    says_no_limit = answer["latex"] == to_latex(NO_LIMIT)
    if says_no_limit or reference == NO_LIMIT_REFERENCE:
        if says_no_limit == (reference == NO_LIMIT_REFERENCE):
            return None
        return f"the answer is {answer['latex']}; the reference is {reference}"
    try:
        found = equivalent(parse_latex(answer["latex"]).expr, parse_latex(reference).expr)
    except ParseError as err:
        return f"cannot read the answer {answer['latex']} or the reference {reference}: {err}"
    if found.status in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return (
        f"the answer {answer['latex']} is not shown equal to the reference {reference} "
        f"({found.status.value}: {found.method})"
    )


OR_LATEX: Final = CONNECTIVES["Or"]
"""What separates the solutions in an equation's answer (``x = 1 \\text{ or } x = 2``)."""


def _equation_answer_issue(p: CorpusProblem, answer: AnswerDoc | None) -> str | None:
    reference = r"\mathbb{R}" if p.all_real else "{" + ", ".join(p.values or ()) + "}"
    if p.families:
        pieces = (*(p.values or ()), *(f"{a} + ({q})k" for a, q in p.families))
        reference = "{" + ", ".join(pieces) + "}"
    if answer is None:
        return f"no answer; the reference is {reference}"
    try:
        x = route(parse_latex(p.latex).expr, "solve").variable
        refs = [parse_latex(v).expr for v in p.values or ()]
        families = [(parse_latex(a).expr, parse_latex(q).expr) for a, q in p.families]
    except (ParseError, RouteError) as err:
        return f"cannot read the problem or its reference: {err}"
    if x is None:
        return "the problem has no unknown"
    if families:
        return _family_answer_issue(answer["latex"], x, refs, families, reference)
    found = _answer_values(answer["latex"], x)
    if isinstance(found, str):
        return found
    if found is None or p.all_real:
        if (found is None) == p.all_real:
            return None
        return f"the answer is {answer['latex']}; the reference is {reference}"
    if len(found) != len(refs):
        return (
            f"the answer {answer['latex']} has {len(found)} solution(s); "
            f"the reference {reference} has {len(refs)}"
        )
    unmatched = list(refs)
    for v in found:
        match = next(
            (r for r in unmatched if equivalent(v, r).status in (VStatus.PASSED, VStatus.NUMERIC)),
            None,
        )
        if match is None:
            return f"the solution {to_latex(v)} is not shown to be in the reference {reference}"
        unmatched.remove(match)
    return None


FAMILY_INDEX: Final = Sym("k", Domain.INTEGER)
"""The integer of the reference families."""


def _family_answer_issue(
    latex: str, x: Sym, values: list[Expr], families: list[tuple[Expr, Expr]], reference: str
) -> str | None:
    """Does the answer have the solutions of the reference values and
    families? The answer's letters other than ``x`` are integers."""
    found = _answer_statement(latex, x)
    if isinstance(found, str):
        return found
    cases = (
        *(Eq(x, v) for v in values),
        *(Eq(x, Add((a, mul(q, FAMILY_INDEX)))) for a, q in families),
    )
    expected = cases[0] if len(cases) == 1 else Or(cases)
    check = same_solutions(found, expected, x, _compare)
    if check.status in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return (
        f"the answer {latex} is not shown to have the solutions of the reference "
        f"{reference} ({check.status.value}: {check.method})"
    )


def _inequality_answer_issue(p: CorpusProblem, answer: AnswerDoc | None) -> str | None:
    """Does the answer have the solutions of the reference set?"""
    written = OR_LATEX.join(p.pieces or ()) or r"\varnothing"
    reference = r"\mathbb{R}" if p.all_real else written
    if answer is None:
        return f"no answer; the reference is {reference}"
    try:
        x = route(parse_latex(p.latex).expr, "solve").variable
        pieces = [parse_latex(v).expr for v in p.pieces or ()]
    except (ParseError, RouteError) as err:
        return f"cannot read the problem or its reference: {err}"
    if x is None:
        return "the problem has no unknown"
    expected: Expr = In(x, REALS) if p.all_real else In(x, EMPTY_SET)
    if pieces:
        expected = pieces[0] if len(pieces) == 1 else Or(tuple(pieces))
    found = _answer_set(answer, x)
    if isinstance(found, str):
        return found
    check = same_solutions(found, expected, x, _compare)
    if check.status in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return (
        f"the answer {answer['latex']} is not shown to have the solutions of the reference "
        f"{reference} ({check.status.value}: {check.method})"
    )


def _answer_set(answer: AnswerDoc, x: Sym) -> Expr | str:
    """An inequality's answer as a statement: ``ℝ``, ``∅``, or its
    inequality form (the alternate form), read piece by piece."""
    for whole in (In(x, REALS), In(x, EMPTY_SET)):
        if answer["latex"] == to_latex(whole):
            return whole
    if not answer["alt_forms"]:
        return f"the answer {answer['latex']} has no inequality form"
    latex = answer["alt_forms"][0]["latex"]
    pieces: list[Expr] = []
    for piece in latex.split(OR_LATEX):
        try:
            pieces.append(parse_latex(piece).expr)
        except ParseError as err:
            return f"cannot read the answer {latex}: {err}"
    return pieces[0] if len(pieces) == 1 else Or(tuple(pieces))


AND_LATEX: Final = CONNECTIVES["And"]
"""What separates the equations of a solution of a system."""


def _system_answer_issue(p: CorpusProblem, answer: AnswerDoc | None) -> str | None:
    """Does the answer have the solutions of the reference?"""
    solutions = p.solutions or ()
    written = OR_LATEX.join("(" + AND_LATEX.join(s) + ")" for s in solutions)
    reference = written or r"\varnothing"
    if answer is None:
        return f"no answer; the reference is {reference}"
    try:
        unknowns = route(parse_latex(p.latex).expr, "solve").unknowns
        expected = reference_solutions(solutions, unknowns)
    except (ParseError, RouteError, ValueError) as err:
        return f"cannot read the problem or its reference: {err}"
    found = answer_solutions(answer["latex"], unknowns)
    if isinstance(found, str):
        return found
    check = same_system_solutions(found, expected, unknowns, _compare)
    if check.status in (VStatus.PASSED, VStatus.NUMERIC):
        return None
    return (
        f"the answer {answer['latex']} is not shown to have the solutions of the reference "
        f"{reference} ({check.status.value}: {check.method})"
    )


EXACT_TOLERANCE: Final = Fraction(1, 10**30)
"""How close an exact value ``x = c`` must be to a reference root."""


def _numeric_answer_issue(p: CorpusProblem, answer: AnswerDoc | None) -> str | None:
    """Are the answer's values the reference roots (or the method's last
    value), to the places shown?"""
    if answer is None:
        return "no answer"
    latex = answer["latex"]
    if p.iterate is not None:
        found = _decimal_values(latex)
        if isinstance(found, str):
            return found
        if len(found) != 1 or found[0][0] != Fraction(p.iterate):
            return f"the answer {latex} is not the value {p.iterate}"
        return None
    refs = [Fraction(r) for r in p.roots or ()]
    found = _decimal_values(latex)
    if isinstance(found, str):
        return found
    unmatched = list(refs)
    for value, h in found:
        near = [r for r in refs if abs(r - value) <= h]
        if len(near) != 1:
            return f"{len(near)} reference roots within {h} of {value} in {latex}"
        if near[0] not in unmatched:
            return f"two values of {latex} are the same root"
        unmatched.remove(near[0])
    if p.task in ("solve", "auto") and unmatched:
        missed = ", ".join(str(float(r)) for r in unmatched)
        return f"the answer {latex} misses the root(s) {missed}"
    if p.task not in ("solve", "auto") and len(found) != 1:
        return f"a method answers one root, not {latex}"
    return None


def _decimal_values(latex: str) -> list[tuple[Fraction, Fraction]] | str:
    """The values of an answer and how close each stands for a root:
    ``x \\approx d`` within half a unit of the last digit, ``x = c`` within
    :data:`EXACT_TOLERANCE`."""
    if latex == to_latex(In(Sym("x"), EMPTY_SET)):
        return []
    out: list[tuple[Fraction, Fraction]] = []
    for piece in latex.split(OR_LATEX):
        try:
            e = parse_latex(piece).expr
        except ParseError as err:
            return f"cannot read the answer {latex}: {err}"
        if not isinstance(e, (Eq, Approx)) or e.rhs.free_symbols():
            return f"the answer {latex} is not a list of values"
        if isinstance(e, Approx):
            found = decimal_value(e.rhs)
            if found is None:
                return f"cannot read the decimal in {latex}"
            out.append((found[0], half_unit(found[1])))
            continue
        q = rational_value(e.rhs)
        if q is None:
            with mpmath.workdps(50):
                v = mp_value(e.rhs, {})
                if v is None or mpmath.im(v) != 0:
                    return f"the value {to_latex(e.rhs)} is not a real number"
                q = Fraction(mpmath.nstr(mpmath.re(v), 45))
        out.append((q, EXACT_TOLERANCE))
    return out


def reference_solutions(solutions: Sequence[Sequence[str]], unknowns: tuple[Sym, ...]) -> Expr:
    """The stored solutions of a system as a statement: each one its
    equations and ``u \\in \\mathbb{R}`` for each unknown not given; none
    is ``(x, y) \\in \\varnothing``. ``ValueError`` when an item is not an
    equation ``u = value`` for an unknown ``u``."""
    if not unknowns:
        raise ValueError("the problem has no unknowns")
    if not solutions:
        return In(unknowns_of(unknowns), EMPTY_SET)
    cases: list[Expr] = []
    for solution in solutions:
        items = [parse_latex(e).expr for e in solution]
        given = [i.lhs for i in items if isinstance(i, Eq) and i.lhs in unknowns]
        if len(given) != len(items) or len(set(given)) != len(given):
            raise ValueError(f"not equations u = value for distinct unknowns: {solution}")
        items += [In(u, REALS) for u in unknowns if u not in given]
        cases.append(items[0] if len(items) == 1 else And(tuple(items)))
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def answer_solutions(latex: str, unknowns: tuple[Sym, ...]) -> Expr | str:
    """A system's answer as a statement, read piece by piece: the
    solutions joined by "or", each in brackets when it has several
    equations joined by "and"; ``u \\in \\mathbb{R}`` for a free unknown;
    ``(x, y) \\in \\varnothing`` for none. A string says why it does not read."""
    if not unknowns:
        return "the problem has no unknowns"
    none = In(unknowns_of(unknowns), EMPTY_SET)
    if latex == to_latex(none):
        return none
    free = {to_latex(In(u, REALS)): u for u in unknowns}
    cases: list[Expr] = []
    for piece in latex.split(OR_LATEX):
        items: list[Expr] = []
        for item in _unbracketed(piece.strip()).split(AND_LATEX):
            text = item.strip()
            if text in free:
                items.append(In(free[text], REALS))
                continue
            try:
                items.append(parse_latex(text).expr)
            except ParseError as err:
                return f"cannot read the answer {latex}: {err}"
        cases.append(items[0] if len(items) == 1 else And(tuple(items)))
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def _unbracketed(text: str) -> str:
    """Without the brackets ``(…)`` or ``\\left(…\\right)`` around the whole text."""
    for left, right in (("\\left(", "\\right)"), ("(", ")")):
        if text.startswith(left) and text.endswith(right):
            inner = text[len(left) : len(text) - len(right)]
            depth = 0
            for ch in inner:
                depth += {"(": 1, ")": -1}.get(ch, 0)
                if depth < 0:
                    break
            else:
                if depth == 0:
                    return inner
    return text


def _compare(a: Expr, b: Expr, where: tuple[Expr, ...]) -> Verification:
    return equivalent(a, b, None, where)


def _answer_statement(latex: str, x: Sym) -> Expr | str:
    """An equation's answer as a statement whose letters other than ``x``
    are integers, or why it cannot be read."""
    if latex == to_latex(In(x, EMPTY_SET)):
        return In(x, EMPTY_SET)
    cases: list[Expr] = []
    for piece in latex.split(OR_LATEX):
        try:
            e = parse_latex(piece).expr
        except ParseError as err:
            return f"cannot read the answer {latex}: {err}"
        if not (isinstance(e, Eq) and e.lhs == x) or x in e.rhs.free_symbols():
            return f"the answer {latex} is not a list of values and families of {x.name}"
        integers: dict[Expr, Expr] = {s: Sym(s.name, Domain.INTEGER) for s in e.rhs.free_symbols()}
        cases.append(Eq(x, substitute(e.rhs, integers)))
    return cases[0] if len(cases) == 1 else Or(tuple(cases))


def _answer_values(latex: str, x: Sym) -> list[Expr] | str | None:
    """The values of an equation's answer; ``None`` for every real number;
    a string saying why the answer is not a set of values."""
    if latex == to_latex(In(x, REALS)):
        return None
    if latex == to_latex(In(x, EMPTY_SET)):
        return []
    values: list[Expr] = []
    for piece in latex.split(OR_LATEX):
        try:
            e = parse_latex(piece).expr
        except ParseError as err:
            return f"cannot read the answer {latex}: {err}"
        if not (isinstance(e, Eq) and e.lhs == x) or e.rhs.free_symbols():
            return f"the answer {latex} is not a list of values of {x.name}"
        values.append(e.rhs)
    return values


def dump_solution(doc: SolutionDoc) -> str:
    """The golden-file form: stable JSON without timings."""
    clean = {k: v for k, v in doc.items() if k not in ("timings_ms", "work_units")}
    return json.dumps(clean, indent=2, ensure_ascii=False) + "\n"


def load_golden(directory: Path) -> dict[str, SolutionDoc]:
    """Approved solutions by problem id."""
    if not directory.is_dir():
        return {}
    return {
        f.stem: cast(SolutionDoc, json.loads(f.read_text("utf-8")))
        for f in sorted(directory.glob("*.json"))
    }


def write_golden(directory: Path, entries: Iterable[CorpusEntry]) -> int:
    """Write (or overwrite) golden files; returns how many changed."""
    directory.mkdir(parents=True, exist_ok=True)
    changed = 0
    for e in entries:
        path = directory / f"{e['id']}.json"
        text = dump_solution(e["solution"])
        if not path.exists() or path.read_text("utf-8") != text:
            path.write_text(text, "utf-8")
            changed += 1
    return changed
