r"""Corpus checks of the answers of ADR-0019 (P5.8): sums, series, expansions
and recurrences.

A problem of the families ``sum``, ``series``, ``expansion`` and
``recurrence`` stores numbers that an oracle has worked out from the problem
(``tools/series_corpus_check.py``), and the answer is evaluated at the same
places. Nothing is compared as text except the words for whether a series of
numbers converges:

* ``oracle_points``: letters with the value of the problem there
  (``{ n = '3', x = '3/5', value = '49/25' }``). An answer that is a
  recurrence for ``S_n`` or a formula for even and odd ``n`` is checked as an
  equation between these values;
* ``oracle_value``: the value of a series of numbers. A decimal has to be
  within half a unit of its last digit;
* ``oracle_answer``: whether a series of numbers converges;
* ``oracle_converges``, ``oracle_diverges``, ``oracle_ends``: numbers at which
  a series with a letter does and does not converge, and those between which
  this changes. An end of the answer has to be one of them;
* ``oracle_near``: the value of a function very close to the point (or very far
  out). The difference between it and an expansion has to be of the size of the
  ``O``, neither larger nor smaller, and small compared with every term. A
  series is added up at more numbers, in and around the set for which it is
  said to hold;
* ``oracle_elements``: the first elements of each sequence, once for each
  choice of first values that the problem leaves open. Constants ``C_1``, … are
  fitted to the first elements and have to give the others.

With ``expect_value`` the answer also has to be a value, a function, or a series
with its general term, where a verdict, a recurrence or the first terms would be
right too.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import replace
from fractions import Fraction
from itertools import pairwise
from typing import Any, Final

import mpmath

from incal.ir.build import num
from incal.ir.nodes import (
    Add,
    And,
    BigOperator,
    Eq,
    Expr,
    Ge,
    Gt,
    In,
    Int,
    Le,
    Lt,
    Ne,
    Or,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.sequences import elements
from incal.ir.subst import free_letters, substitute
from incal.parse import ParseError, parse_latex
from incal.present.schema import AnswerDoc, SolutionDoc
from incal.verify.evaluate import mp_value
from incal.verify.numeric import decimal_value, half_unit

FAMILIES: Final = frozenset({"sum", "series", "expansion", "recurrence"})
DIGITS: Final = 50
"""The working precision for values."""
EXACT: Final = 30
"""How many digits of a value have to agree with a reference of 40 digits."""
SHORT: Final = 14
"""The same for the references of infinite series, which have 18 or 20."""
SAME_END: Final = mpmath.mpf(10) ** -20

LESS: Final = {
    "sum": r"\\approx|S_\{",
    "series": r"^\\text\{",
    "expansion": r"T_\{|O\\left\(",
    "recurrence": r"a_\{n \+ \d+\}",
}
"""Answers that say less than a value, a function, or a series with its general
term: a gate with ``expect_value`` refuses them."""

Env = Mapping[str, Fraction]
Oracle = Mapping[str, Any]


class _WrongError(ValueError):
    """What is wrong with an answer."""


def answer_issue(oracle: Oracle, family: str, task: str, solution: SolutionDoc) -> str | None:
    """What is wrong with the answer, or ``None``."""
    answer = solution["answer"]
    if answer is None:
        return "no answer"
    if oracle.get("expect_value") and re.search(LESS[family], answer["latex"]):
        return f"{answer['latex']}, where a formula was found before"
    where = [c["latex"] for c in solution["conditions"]]
    try:
        with mpmath.workdps(DIGITS):
            if family == "expansion":
                _expansion(oracle, answer["latex"])
            elif family == "recurrence":
                _recurrence(oracle, task, answer, where)
            elif "oracle_ends" in oracle:
                _letter_series(oracle, answer, where)
            elif "oracle_points" in oracle:
                _finite(oracle, answer, where)
            else:
                _numbers(oracle, answer)
    except _WrongError as error:
        return str(error)
    except ParseError as error:
        return f"cannot read the answer {answer['latex']}: {error}"
    return None


# -- values ----------------------------------------------------------------------------------------
def _read(latex: str) -> Expr:
    return parse_latex(latex).expr


def _fraction(text: str) -> Fraction | None:
    return Fraction(text) if re.fullmatch(r"-?\d+(/\d+)?", text) else None


def _stored(text: str) -> Any:
    """A stored value: a fraction or a decimal."""
    q = _fraction(text)
    return mpmath.mpf(text) if q is None else mpmath.mpf(q.numerator) / q.denominator


def _place(latex: str) -> Any:
    """A stored number, which may be ``\\frac{1}{e}``."""
    q = _fraction(latex)
    found = mp_value(_read(latex), {}) if q is None else _stored(latex)
    if found is None:
        raise _WrongError(f"the reference has no value at {latex}")
    return mpmath.re(found)


def _with(e: Expr, env: Env) -> Expr:
    """Exact numbers for letters; a sum up to ``n`` needs a whole number."""
    new: dict[Expr, Expr] = {s: num(env[s.name]) for s in free_letters(e) if s.name in env}
    return _bounded(substitute(e, new))


def _bounded(e: Expr) -> Expr:
    """``\\log_2 8`` as a bound is 3."""
    kids = tuple(_bounded(c) for c in e.children())
    e = e if kids == e.children() else e.rebuild(kids)
    if not isinstance(e, BigOperator) or isinstance(e.upper, Int) or free_letters(e.upper):
        return e
    v = _real(mp_value(e.upper, {}))
    if v is None or abs(v - mpmath.nint(v)) > SAME_END:
        return e
    return replace(e, upper=num(int(mpmath.nint(v))))


def _value(e: Expr, env: Env) -> Any:
    """The real value of ``e``, or ``None``."""
    return _real(mp_value(_with(e, env), {}))


def _real(v: Any) -> Any:
    if v is None or not mpmath.isfinite(v):
        return None
    if abs(mpmath.im(v)) > mpmath.mpf(10) ** (10 - mpmath.mp.dps) * (1 + abs(v)):
        return None
    return mpmath.re(v)


def _agree(a: Any, b: Any, digits: int) -> bool:
    return a is not None and bool(abs(a - b) <= mpmath.mpf(10) ** -digits * (1 + abs(b)))


def _show(v: Any) -> str:
    return "no value" if v is None else str(mpmath.nstr(v, 12))


def _decimal(latex: str, reference: Any) -> None:
    """``… \\approx 1.6449`` against the value."""
    said = _read(latex.rpartition(r"\approx")[2])
    found = decimal_value(said)
    if found is not None:
        value, unit = found[0], half_unit(found[1])
        centre = mpmath.mpf(value.numerator) / value.denominator
        room = mpmath.mpf(unit.numerator) / unit.denominator * mpmath.mpf("1.001")
    else:  # 1.5 \cdot 10^{30}
        centre = _value(said, {})
        digits = len(re.sub(r"\D|\\cdot.*", "", latex.rpartition(r"\approx")[2].split(r"\cdot")[0]))
        room = abs(reference) * mpmath.mpf(10) ** (1 - digits)
    if centre is None or abs(centre - reference) > room:
        raise _WrongError(f"the decimal in {latex}: the reference is {_show(reference)}")


# -- statements about letters ----------------------------------------------------------------------
def _statement(latex: str) -> Expr:
    """``-2 < x < -1 \\text{ or } x \\ge 1``; the input reads no words."""
    either = [
        p.strip().removeprefix(r"\left(").removesuffix(r"\right)")
        if r"\text{ or }" in latex
        else p.strip()
        for p in latex.split(r"\text{ or }")
    ]
    read = [_read(p) for p in either]
    return read[0] if len(read) == 1 else Or(tuple(read))


def _items(s: Expr) -> tuple[Expr, ...]:
    return s.items if isinstance(s, (And, Or, Tuple)) else (s,)


def _holds(s: Expr, env: Env, at: Mapping[Sym, Any] | None = None) -> bool:
    """A statement at numbers."""
    if isinstance(s, (And, Or, Tuple)):
        return (any if isinstance(s, Or) else all)(_holds(c, env, at) for c in s.items)
    if isinstance(s, In):
        raise _WrongError(f"a condition that is not checked: {s}")
    if not isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne)):
        raise _WrongError(f"no condition: {s}")
    a, b = (_real(mp_value(_with(e, env), dict(at or {}))) for e in (s.lhs, s.rhs))
    if a is None or b is None:
        return False
    way = 0 if abs(a - b) < SAME_END else mpmath.sign(a - b)
    told = {Lt: way < 0, Le: way <= 0, Gt: way > 0, Ge: way >= 0, Eq: way == 0, Ne: way != 0}
    return bool(told[type(s)])


def _ends(s: Expr | None, x: Sym, env: Env) -> list[Any]:
    """The numbers with which the letter itself is compared."""
    if s is None:
        return []
    if isinstance(s, (And, Or, Tuple)):
        return [e for c in s.items for e in _ends(c, x, env)]
    assert isinstance(s, (Lt, Le, Gt, Ge, Eq, Ne))
    found = []
    for a, b in ((s.lhs, s.rhs), (s.rhs, s.lhs)):
        if isinstance(a, Sym) and a.name == x.name and b.free_of(a):
            found.append(_value(b, env))
    return [v for v in found if v is not None]


# -- finite sums and products ----------------------------------------------------------------------
LEAST: Final = 4
"""The points at which a formula has to be right, at least."""


def _finite(oracle: Oracle, answer: AnswerDoc, where: Sequence[str]) -> None:
    points = [
        ({k: Fraction(v) for k, v in p.items() if k != "value"}, _stored(p["value"]))
        for p in oracle["oracle_points"]
    ]
    about = [_statement(c) for c in where]
    for latex in (answer["latex"], *(f["latex"] for f in answer["alt_forms"])):
        said = _read(latex)
        if any(isinstance(i, Eq) and elements(i) for i in _items(said)):
            _relations(latex, _items(said), points)
            continue
        kept = [(env, v) for env, v in points if all(_holds(c, env) for c in about)]
        if len(kept) < min(LEAST, len(points)):
            raise _WrongError(f"the conditions {', '.join(where)} leave out too much")
        for env, v in kept:
            found = _value(said, env)
            if not _agree(found, v, EXACT):
                raise _WrongError(f"{latex} is {_show(found)} at {_at(env)}, not {_show(v)}")


def _at(env: Env) -> str:
    return ", ".join(f"{k} = {v}" for k, v in env.items())


def _relations(latex: str, items: Sequence[Expr], points: Sequence[tuple[Env, Any]]) -> None:
    """A recurrence for the sum ``S_n`` with first values, or a formula for
    even and one for odd ``n``."""
    tables: dict[tuple[tuple[str, Fraction], ...], dict[int, Any]] = {}
    for env, v in points:
        others = tuple((k, q) for k, q in env.items() if k != "n")
        tables.setdefault(others, {})[int(env["n"])] = v
    checked = 0
    for others, table in tables.items():
        for item in items:
            if not isinstance(item, Eq):
                raise _WrongError(f"no equation in {latex}")
            checked += _equation(item, {"S": table, "T": table, "U": table}, dict(others), latex)
    if checked < LEAST:
        raise _WrongError(f"only {checked} values of {latex} can be checked")


def _equation(eq: Eq, tables: Mapping[str, Mapping[int, Any]], env: Env, latex: str) -> int:
    """How often the equation could be checked, with known elements."""
    running = sorted({s.name for e in elements(eq) for s in free_letters(e.args[0])} - set(env))
    if len(running) > 1:
        raise _WrongError(f"more than one running letter in {latex}")
    checked = 0
    for k in range(-2, 40) if running else (0,):
        here = {**env, **{r: Fraction(k) for r in running}}
        new: dict[Expr, Expr] = {}
        for e in elements(eq):
            i = _value(e.args[0], here)
            value = None if i is None else tables.get(e.fn, {}).get(round(i))
            if value is None or i != round(i):
                break
            new[e] = Sym(f"_v{len(new)}")
        else:
            known = {s: tables[e.fn][round(_value(e.args[0], here))] for e, s in _pairs(new)}
            left, right = (
                mp_value(_with(substitute(s, new), here), known) for s in (eq.lhs, eq.rhs)
            )
            if _real(left) is None or not _agree(_real(right), _real(left), EXACT - 5):
                raise _WrongError(f"{latex}: {_show(_real(left))} and {_show(_real(right))} at {k}")
            checked += 1
    return checked


def _pairs(new: Mapping[Expr, Expr]) -> list[tuple[Any, Any]]:
    return list(new.items())


# -- series of numbers -----------------------------------------------------------------------------
def _numbers(oracle: Oracle, answer: AnswerDoc) -> None:
    latex, verdict = answer["latex"], oracle.get("oracle_answer")
    value = _stored(oracle["oracle_value"]) if "oracle_value" in oracle else None
    digits = EXACT if len(oracle.get("oracle_value", "")) > 30 else SHORT
    if latex.startswith(r"\text{"):
        known = verdict or (r"\text{converges}" if value is not None else None)
        if latex != known:
            raise _WrongError(f"{latex}, but the reference is {known}")
    elif value is None:
        raise _WrongError(f"the value {latex}, but the reference is {verdict}")
    for form in (latex, *(f["latex"] for f in answer["alt_forms"])):
        if form.startswith(r"\text{"):
            continue
        if value is None:
            raise _WrongError(f"the value {form}, but the reference is {verdict}")
        shown = form.partition(r"\approx")[0]
        if r"\approx" in form:
            _decimal(form, value)
            if r"\sum" in shown or r"\prod" in shown:
                continue
        found = _value(_read(shown), {})
        if not _agree(found, value, digits):
            raise _WrongError(f"{shown} is {_show(found)}, not {_show(value)}")


# -- series with a letter --------------------------------------------------------------------------
CLAIM: Final = re.compile(
    r"\\text\{(converges for all|converges only for|converges for|radius of convergence:) \}(.*)"
)


def _letters(oracle: Oracle) -> dict[str, Fraction]:
    return {k: Fraction(v) for k, v in oracle.get("letters", {}).items()}


def _letter_series(oracle: Oracle, answer: AnswerDoc, where: Sequence[str]) -> None:
    latex, env = answer["latex"], _letters(oracle)
    if latex == r"\text{diverges}":
        if oracle["oracle_converges"]:
            raise _WrongError(f"it converges for {oracle['oracle_converges'][0]}")
    elif latex.startswith(r"\text{"):
        _region(oracle, latex, env)
    else:
        _function(oracle, answer, where, env)


def _region(oracle: Oracle, latex: str, env: Env) -> None:
    """``\\text{converges for } -1 \\le x < 1;\\ \\text{radius of convergence: } 1``."""
    found = {}
    for part in latex.split(r";\ "):
        read = CLAIM.fullmatch(part)
        if read is None:
            raise _WrongError(f"cannot read {part}")
        found[read[1]] = read[2].strip()
    looked = [_place(e) for e in oracle["oracle_ends"]]
    if "converges for all" in found:
        if oracle["oracle_diverges"]:
            raise _WrongError(f"it diverges for {oracle['oracle_diverges'][0]}")
        return
    claim = _statement(next(v for k, v in found.items() if k.startswith("converges")))
    _same_region(oracle, claim, env)
    radius = found.get("radius of convergence:")
    if radius is not None:
        size = _value(_read(radius), env)
        if not _agree(size, (max(looked) - min(looked)) / 2, 20):
            raise _WrongError(f"the radius {radius}")


def _same_region(oracle: Oracle, claim: Expr, env: Env) -> None:
    x = _running(claim, env)
    looked = [_place(e) for e in oracle["oracle_ends"]]
    for e in _ends(claim, x, env):
        if not any(abs(e - v) < SAME_END for v in looked):
            raise _WrongError(f"the end {_show(e)}: the reference has {oracle['oracle_ends']}")
    for truth in ("converges", "diverges"):
        for place in oracle[f"oracle_{truth}"]:
            if _holds(claim, env, {x: _place(place)}) is (truth == "diverges"):
                raise _WrongError(f"it {truth} for {x.name} = {place}")


def _running(claim: Expr, env: Env) -> Sym:
    found = sorted((s for s in free_letters(claim) if s.name not in env), key=lambda s: s.name)
    if len(found) != 1:
        raise _WrongError("more than one letter in the condition")
    return found[0]


def _function(oracle: Oracle, answer: AnswerDoc, where: Sequence[str], env: Env) -> None:
    """The sum as a function, with its conditions."""
    about = [_statement(c) for c in where]
    values = {}
    x = "x"
    for p in oracle.get("oracle_points", []):
        (x,) = (k for k in p if k != "value")
        values[p[x]] = _stored(p["value"])
    said = [
        _read(f["latex"]) for f in (answer, *answer["alt_forms"]) if r"\approx" not in f["latex"]
    ]
    looked = 0
    for truth in ("converges", "diverges"):
        for place in oracle[f"oracle_{truth}"]:
            at = {s: _place(place) for s in _letters_of([*about, *said], x)}
            held = all(_holds(c, env, at) for c in about)
            if truth == "diverges":
                if held:
                    raise _WrongError(f"it diverges for {x} = {place}")
                continue
            if not held:
                if not answer.get("note"):
                    raise _WrongError(f"nothing is said about {x} = {place}")
                continue
            for e in said if place in values else ():
                found = _real(mp_value(_with(e, env), at))
                if not _agree(found, values[place], SHORT):
                    raise _WrongError(
                        f"{_show(found)} at {x} = {place}, not {_show(values[place])}"
                    )
                looked += 1
    if looked < LEAST:
        raise _WrongError(f"only {looked} values of {answer['latex']} can be checked")


def _letters_of(es: Sequence[Expr], name: str) -> list[Sym]:
    return sorted({s for e in es for s in free_letters(e) if s.name == name}, key=str)


# -- expansions ------------------------------------------------------------------------------------
FEW: Final = mpmath.mpf(1) / 1000
"""How small the difference is compared with every term, at least."""
TERMS: Final = 60
"""Terms of a series that are added up close to the point."""
MANY: Final = (50, 100, 200, 400)
"""Terms that are added up at other numbers."""
FARTHER: Final = 50
"""The working precision for these."""


def _expansion(oracle: Oracle, latex: str) -> None:
    statement, _, valid = latex.partition(r";\ ")
    name, *shown = statement.split(" = ")
    near = oracle["oracle_near"]
    asked = re.search(r"[, ]n\s*=\s*(\d+)", oracle["latex"])
    degree = None if asked is None else int(asked[1])
    polynomial = re.fullmatch(r"T_\{(\d+)\}\([a-zA-Z]\)", name)
    if polynomial is not None:
        if int(polynomial[1]) != (5 if degree is None else degree):
            raise _WrongError(f"the degree of {name}")
        degree = int(polynomial[1])
    with mpmath.workdps(max(len(v) for v in near.values()) + 60):
        point, places = _places(oracle, near)
        problem = _function_of(oracle["latex"])
        x = next(iter(free_letters(problem)), Sym("x"))
        region = _set(valid)
        values = {k: v for k, v in places.items() if region is None or _in(region, x, v)}
        if len(values) < 2:
            raise _WrongError(f"{valid} is not close to the point")
        for side in shown:
            _side(side, x, values, near, point, degree=degree, polynomial=polynomial is not None)
    if r"\sum" in shown[0]:
        close = mpmath.mpf(near[list(values)[-1]])
        _whole(problem, _read(shown[0]), region, x, (point, close))


def _function_of(latex: str) -> Expr:
    """The function of the problem, without the point and the degree."""
    return _read(re.split(r",\s*\\?\s*(?=[a-zA-Z]\s*(?:=|\\to))", latex)[0])


def _places(oracle: Oracle, near: Mapping[str, str]) -> tuple[Any, dict[str, Any]]:
    """The point (``None`` at infinity) and the stored numbers close to it."""
    said = re.search(r",\s*\\?\s*[a-zA-Z]\s*=\s*([^,]*?)(\^\{?[+-]\}?)?\s*(,|$)", oracle["latex"])
    if not any(k.startswith(("+1e", "-1e")) for k in near):
        return None, {k: mpmath.mpf(k) for k in near}
    point = mpmath.mpf(0)
    if said is not None and not re.match(r",\s*\\?\s*n\s*=", said[0]):
        point = _place(said[1].strip().removeprefix("{").strip())
    return point, {k: point + mpmath.mpf(k) for k in near}


def _set(latex: str) -> Expr | None:
    """``\\text{for } -1 < x \\le 1,\\ x \\neq 0``; ``None`` for all numbers, or
    when nothing is said."""
    if not latex or latex.startswith(r"\text{for all }"):
        return None
    said = latex.removeprefix(r"\text{for }").strip()
    if said == latex:
        raise _WrongError(f"cannot read {latex}")
    parts = tuple(_statement(p) for p in said.split(r",\ "))
    return parts[0] if len(parts) == 1 else And(parts)


def _in(s: Expr, x: Sym, v: Any) -> bool:
    return _holds(s, {}, {y: v for y in _letters_of([s], x.name)})


def _written_out(e: Expr, many: int) -> Expr:
    """The first terms in place of every infinite series."""
    if isinstance(e, Sum) and e.is_infinite and isinstance(e.lower, Int):
        first = e.lower.value
        return Add(tuple(substitute(e.expr, {e.var: Int(k)}) for k in range(first, first + many)))
    kids = tuple(_written_out(c, many) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def _order(side: str) -> tuple[str, str | None]:
    """``x + 0`` and ``x^3`` for ``x + O(x^3)``."""
    start = side.find(r"O\left(")
    start = side.find("O(") if start < 0 else start
    if start < 0:
        return side, None
    inside = side.index("(", start) + 1
    depth, end = 1, inside
    while depth:
        depth += {"(": 1, ")": -1}.get(side[end], 0)
        end += 1
    return f"{side[:start]}0{side[end:]}", side[inside : end - 1].removesuffix(r"\right")


def _terms(e: Expr) -> tuple[Expr, ...]:
    return e.terms if isinstance(e, Add) else (e,)


def _side(
    side: str,
    x: Sym,
    values: Mapping[str, Any],
    near: Mapping[str, str],
    point: Any,
    *,
    degree: int | None,
    polynomial: bool,
) -> None:
    """One side of the answer, at the numbers close to the point."""
    begun = side.removesuffix(r" + \cdots")
    shown, order = _order(begun)
    e = _written_out(_read(shown), TERMS)
    for group in _sides(values, point):
        gaps, sizes, steps = [], [], []
        for k, v in group:
            at = {s: v for s in _letters_of([e], x.name)}
            found = _real(mp_value(e, at))
            if found is None:
                raise _WrongError(f"{side} has no value close to the point")
            reference = mpmath.mpf(near[k])
            gaps.append(abs(reference - found))
            steps.append(abs(v - point) if point is not None else 1 / abs(v))
            noise = abs(reference) * mpmath.mpf(10) ** (20 - len(near[k]))
            sized = [abs(t) for t in (_real(mp_value(t, at)) for t in _terms(e)) if t]
            if order is not None:
                o = _read(order)
                size = mp_value(o, {s: v for s in _letters_of([o], x.name)})
                if size is None:
                    raise _WrongError(f"O({order}) has no size close to the point")
                sizes.append(abs(size))
            if polynomial:
                assert degree is not None
                if gaps[-1] > FEW * steps[-1] ** degree + noise:
                    raise _WrongError(f"{side} is not the polynomial of degree {degree}")
            elif begun != side or order is not None:
                last = len(gaps) == len(group)
                if last and sized and gaps[-1] > FEW * min(sized) + noise:
                    raise _WrongError(f"a term of {side} is wrong")
            elif gaps[-1] > noise + abs(reference) * mpmath.mpf(10) ** -60:
                raise _WrongError(f"{side} is not the function close to the point")
        if order is not None:
            far, close = (g / s for g, s in zip(gaps, sizes, strict=True))
            if close > 3 * far or far > 3 * close:
                raise _WrongError(f"the size in O of {side}: {_show(far)}, {_show(close)}")
            if degree is not None and mpmath.log(sizes[1], steps[1]) < degree + 0.1:
                raise _WrongError(f"{side} ends before the degree {degree}")
    if polynomial and degree is not None:
        big = mpmath.mpf(10) ** 30
        size = _real(mp_value(e, {s: big for s in _letters_of([e], x.name)}))
        if size and mpmath.log10(abs(size)) > 30 * degree + 15:
            raise _WrongError(f"the degree of {side} is larger than {degree}")


def _sides(values: Mapping[str, Any], point: Any) -> list[list[tuple[str, Any]]]:
    """Two numbers on each side, the closer one last."""
    out = []
    for sign in (1, -1):
        found = [
            (k, v) for k, v in values.items() if mpmath.sign(v - (point or mpmath.mpf(0))) == sign
        ]
        found.sort(key=lambda p: abs(p[1] - point) if point is not None else -abs(p[1]))
        if len(found) == 2:
            out.append(found[::-1])
    return out


def _whole(f: Expr, series: Expr, region: Expr | None, x: Sym, near: tuple[Any, Any]) -> None:
    """The series is the function for the numbers of the set, and for no
    others. ``near`` is the point and a value of the function close to it."""
    point, close = near
    ends = sorted({*_ends(region, x, {})}, key=float)
    marks = sorted({*ends, *([] if point is None else [point])}, key=float)
    size = max((abs(p - q) for p in marks for q in marks), default=mpmath.mpf(0)) or mpmath.mpf(1)
    places = [*ends]
    for m in marks:
        places += [m + s * size * d for s in (1, -1) for d in _STEPS]
    if not marks:
        places = [mpmath.mpf(k) / 7 for k in (-40, -9, -2, 3, 11, 37)]
    with mpmath.workdps(FARTHER):
        for v in places:
            value = _real_throughout(f, {s: v for s in _letters_of([f], x.name)})
            if value is None:
                adds = False
            elif point is not None and abs(v - point) < SAME_END:  # 0^0 counts as 1
                adds = abs(value - close) < FEW * (1 + abs(value))
            else:
                adds = _tends_to(_partial(series, x, v), value)
            if (region is None or _in(region, x, v)) is not adds:
                told = "holds" if adds else "does not hold"
                raise _WrongError(f"the series {told} for {x.name} = {_show(v)}")


_STEPS: Final = tuple(mpmath.mpf(k) / 100 for k in (4, 37, 130))


def _real_throughout(f: Expr, at: Mapping[Sym, Any]) -> Any:
    """The value of a function when all its parts are real: ``\\cos\\sqrt{x}``
    has none for ``x < 0``."""
    kids = [_real_throughout(c, at) for c in f.children()]
    return None if any(k is None for k in kids) else _real(mp_value(f, at))


def _partial(e: Expr, x: Sym, v: Any) -> list[Any]:
    """The values of ``e`` with more and more terms of each series."""
    new: dict[Expr, Expr] = {}
    sums: list[list[Any]] = []
    for _, s in e.walk():
        if not isinstance(s, Sum) or not s.is_infinite or s in new:
            continue
        assert isinstance(s.lower, Int)
        at = {y: v for y in _letters_of([s.expr], x.name)}
        total, kept = mpmath.mpf(0), []
        for k in range(MANY[-1]):
            term = mp_value(s.expr, {**at, s.var: mpmath.mpf(s.lower.value + k)})
            if term is None:
                return [None]
            total += term
            if k + 1 in MANY:
                kept.append(total)
        new[s] = Sym(f"_s{len(sums)}")
        sums.append(kept)
    rest = substitute(e, new)
    at = {y: v for y in _letters_of([rest], x.name)}
    return [
        _real(mp_value(rest, {**at, **{Sym(f"_s{i}"): s[j] for i, s in enumerate(sums)}}))
        for j in range(len(MANY))
    ]


def _tends_to(sums: Sequence[Any], value: Any) -> bool:
    """Whether the sums of more and more terms come closer to the value."""
    if any(s is None for s in sums):
        return False
    gaps = [abs(s - value) for s in sums]
    if gaps[-1] < mpmath.mpf(10) ** (30 - FARTHER) * (1 + abs(value)):
        return True
    return all(b < a * mpmath.mpf("0.95") for a, b in pairwise(gaps))


# -- recurrences -----------------------------------------------------------------------------------
Run = Mapping[str, Mapping[int, Any]]


def _recurrence(oracle: Oracle, task: str, answer: AnswerDoc, where: Sequence[str]) -> None:
    runs = [
        {name: {int(i): _stored(v) for i, v in one.items()} for name, one in run.items()}
        for run in oracle["oracle_elements"]
    ]
    env = _letters(oracle)
    formulas: dict[str, tuple[str, Expr]] = {}
    relations: list[Expr] = []
    whole = _read(answer["latex"]) if task != "generating_function" else None
    parts = answer["latex"].split(r",\ ")
    if whole is not None and any(elements(i.rhs) for i in _items(whole) if isinstance(i, Eq)):
        relations = list(_items(whole))  # a_{n+3} = a_n, a_0 = 2, …
    else:
        for part in parts:
            left, _, right = part.partition(" = ")
            name = re.match(r"[A-Za-z]|\\[a-z]+", left)
            if name is None or not right:
                raise _WrongError(f"cannot read {part}")
            formulas[name[0]] = left, _read(right)
    if task == "generating_function":
        _generating(oracle, formulas, where, env, answer.get("note"))
        formulas = {k: v for k, v in formulas.items() if k != "G"}
        if not formulas:
            return
    about = [c for c in map(_statement, where) if _letters_of([c], "n")]
    for run in runs:
        if relations:
            checked = sum(
                _equation(r, run, env, answer["latex"]) for r in relations if isinstance(r, Eq)
            )
            if checked < LEAST:
                raise _WrongError(f"only {checked} values can be checked")
            continue
        missing = [name for name in run if name not in formulas]
        if missing:
            raise _WrongError(f"no formula for {missing[0]}")
        _formulas(formulas, run, env, about)


def _formulas(
    formulas: Mapping[str, tuple[str, Expr]], run: Run, env: Env, about: Sequence[Expr]
) -> None:
    """The formulas give the elements, with constants that the first elements
    determine."""
    firsts = {f"{name}_{i}": v for name, row in run.items() for i, v in row.items()}
    constants = sorted(
        {
            s.name
            for _, e in formulas.values()
            for s in free_letters(e)
            if s.name not in env and s.name not in firsts and s.name != "n"
        }
    )
    if any(not re.fullmatch(r"[A-Z](_\d+)?", c) for c in constants):
        raise _WrongError(f"letters without a meaning: {', '.join(constants)}")

    def at(name: str, n: int, chosen: Mapping[str, Any]) -> Any:
        e = _with(formulas[name][1], {**env, "n": Fraction(n)})
        given = {**firsts, **chosen}
        return _real(mp_value(e, {s: given[s.name] for s in free_letters(e) if s.name in given}))

    places = [
        (name, i, v)
        for i in sorted({i for row in run.values() for i in row})
        for name, row in run.items()
        if (v := row.get(i)) is not None
        and all(_holds(c, {**env, "n": Fraction(i)}) for c in about)
    ]
    if len(places) < LEAST + len(constants):
        raise _WrongError("the conditions leave out too much")
    chosen = _fitted(at, places[: len(constants)], constants)
    for name, i, v in places:
        found = at(name, i, chosen)
        if not _agree(found, v, EXACT - 5):
            raise _WrongError(f"{formulas[name][0]} is {_show(found)} at {i}, not {_show(v)}")


def _fitted(
    at: Callable[[str, int, Mapping[str, Any]], Any],
    places: Sequence[tuple[str, int, Any]],
    names: Sequence[str],
) -> dict[str, Any]:
    """The constants for which the formulas have the first values."""
    if not names:
        return {}

    def gaps(*values: Any) -> list[Any]:
        given = dict(zip(names, values, strict=True))
        found = [at(name, i, given) for name, i, _ in places]
        if any(f is None for f in found):
            raise _WrongError("the formula has no value")
        return [f - v for f, (_, _, v) in zip(found, places, strict=True)]

    zero = [mpmath.mpf(0)] * len(names)
    starts = [[mpmath.mpf(k + i) for i in range(len(names))] for k in (1, 3)]
    try:
        base = gaps(*zero)
        rows = []
        for j in range(len(names)):
            unit = [mpmath.mpf(int(i == j)) for i in range(len(names))]
            rows.append([a - b for a, b in zip(gaps(*unit), base, strict=True)])
        found = mpmath.lu_solve(mpmath.matrix(rows).T, mpmath.matrix([-b for b in base]))
        if max(abs(g) for g in gaps(*found)) < mpmath.mpf(10) ** -30:
            return dict(zip(names, found, strict=True))
    except (_WrongError, ZeroDivisionError):
        pass
    for start in starts:  # the constant is not a factor: C^{2^n}
        try:
            root = mpmath.findroot(gaps, start, tol=mpmath.mpf(10) ** -60, maxsteps=80)
        except (ValueError, ZeroDivisionError, _WrongError):
            continue
        return dict(zip(names, root if len(names) > 1 else [root[0]], strict=True))
    raise _WrongError("no constants give the first elements")


def _generating(
    oracle: Oracle,
    formulas: Mapping[str, tuple[str, Expr]],
    where: Sequence[str],
    env: Env,
    note: str | None,
) -> None:
    """``G(x)`` is the sum of the elements times powers of ``x``."""
    if "G" not in formulas:
        raise _WrongError("no generating function")
    about = [c for c in map(_statement, where) if _letters_of([c], "x")]
    e = formulas["G"][1]
    looked = 0
    for p in oracle["oracle_points"]:
        here = {**env, **{k: Fraction(v) for k, v in p.items() if k != "value"}}
        if not all(_holds(c, here) for c in about):
            if not note:
                raise _WrongError(f"nothing is said about x = {p['x']}")
            continue
        looked += 1
        found = _value(e, here)
        if not _agree(found, _stored(p["value"]), EXACT):
            raise _WrongError(f"G is {_show(found)} at x = {p['x']}, not {p['value'][:14]}")
    if not looked:
        raise _WrongError("the conditions leave out every number")


__all__ = ["FAMILIES", "answer_issue"]
