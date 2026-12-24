r"""Certificates for sums whose terms depend on the upper bound (ADR-0019 §6, P5.7).

``\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}`` has no induction from ``n`` to ``n + 1``
over the same terms. A recurrence for the sum takes its place:

1. Zeilberger's algorithm (:mod:`incal.algebra.zeilberger`) proposes polynomials
   ``c_j(n)`` and a term ``G`` with ``\sum_j c_j F(n+j, k) = G(n, k+1) - G(n, k)``.
   Here this is **checked** as an identity: all of its terms are brought to the
   same factorials, and what is left is one polynomial, which has to be 0. How it was found
   does not matter.
2. Added up over ``k`` this gives ``\sum_j c_j S_{n+j} = h(n)`` for every ``n`` from some
   start on; the values of ``G`` at the ends are exact limits. The result is also compared
   with the sums added up for the first ``n``.
3. A closed form is the sum when it satisfies the same recurrence and has the same
   first values, as many as the recurrence needs. The values before the start, and after
   a root of the leading coefficient ``c_J(n)``, are compared one by one.

**Other letters.** In ``\sum_k \binom{n}{k}\binom{m}{k} = \binom{n+m}{n}`` both sides are, for
a given ``n``, rational functions of ``m``. So what is shown for all but finitely many
``m`` holds for every ``m`` for which both sides have a value.
"""

from __future__ import annotations

import random
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Final

from incal.algebra import mpoly
from incal.algebra.closed_form import closed_form
from incal.algebra.factorials import difference
from incal.algebra.hypergeometric import (
    NotProperError,
    NoValueError,
    Term,
    added,
    as_linear,
    expression,
    placed,
    rational,
    read_term,
    read_terms,
)
from incal.algebra.mpoly import MPoly
from incal.algebra.zeilberger import (
    MAX_ORDER,
    MAX_WORK,
    Bounds,
    Certificate,
    K,
    N,
    NoEndError,
    Relation,
    Start,
    TooLongError,
    ends,
    find,
    is_rational_in_letters,
    with_index,
)
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg
from incal.ir.nodes import (
    Add,
    Apply,
    Domain,
    Eq,
    Expr,
    Ge,
    Gt,
    Int,
    Mul,
    Neg,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.sequences import element, elements
from incal.ir.subst import free_letters
from incal.verify.evaluate import exact_value

TRIED: Final = 6
"""The recurrence is also compared with the sums added up for so many ``n``."""
MAX_DIRECT: Final = 24
"""Values of ``n`` that a proof may compare one by one."""
MAX_LETTERS: Final = 5
MAX_ROOT: Final = 5_000
"""Whole roots of a leading coefficient are looked for up to here."""
NAME: Final = "S"


@dataclass(frozen=True)
class Question:
    """A sum as a sequence ``S_n``, with what the conditions say."""

    sum: Sum
    n: Sym
    letters: tuple[Sym, ...]
    """``k``, ``n`` and the others."""
    term: Term
    bounds: Bounds
    first: int
    """The least ``n`` that the sum is meant for."""


def moving_letters(s: Sum) -> tuple[Sym, ...]:
    """The whole letters of the upper bound that the lower one does not have."""
    return tuple(
        x
        for x in s.upper.free_symbols()
        if x.domain is Domain.INTEGER and s.lower.free_of(x) and x != s.var
    )


def question(
    s: Sum, n: Sym, conditions: tuple[Expr, ...] = (), letters: tuple[Sym, ...] = ()
) -> Question | None:
    """``s`` as a sequence in ``n``, when its terms are made of factorials and
    have a value for every index. ``letters`` may have more than those of ``s``."""
    others = letters[N + 1 :] or tuple(
        sorted(free_letters(s) - {n, s.var}, key=lambda x: (x.name, x.domain.value))
    )
    letters = (s.var, n, *others)
    if s.is_infinite or len(letters) > MAX_LETTERS:
        return None
    size = len(letters)
    try:
        term = _one_term(s.expr, letters)
        low, high = (_bound(e, letters) for e in (s.lower, s.upper))
        least = (
            0,
            0,
            *(
                least_value_of(x, conditions) if x.domain is Domain.INTEGER else None
                for x in others
            ),
        )
        bounds = Bounds(low, high, least)
        generic = is_rational_in_letters(term)
        start = Start(least, generic=generic)
        gap = tuple(x - y for x, y in zip(high, low, strict=True))
        start.at_least(gap, 0)
        first = max(start.n, least_value_of(n, conditions, 0))
        start.n = first
        for u in _tops(s.expr, letters):
            for end in (low, high):
                start.at_least(with_index(u, end), 0)
        for v, _ in term.below:
            _never_zero(v, bounds, start)
    except (NotProperError, NoEndError):
        return None
    if start.n > first or low[N] or high[N] <= 0:
        return None
    assert len(high) == size + 1
    return Question(s, n, letters, term, bounds, first)


def _one_term(e: Expr, letters: tuple[Sym, ...]) -> Term:
    r"""``\binom{n+k+1}{k} - \binom{n+k}{k-1}`` is one term as well."""
    try:
        return read_term(e, letters)
    except NotProperError:
        found = added(read_terms(e, letters))
        if len(found) != 1:
            raise
        return found[0]


def _bound(e: Expr, letters: tuple[Sym, ...]) -> tuple[int, ...]:
    """A bound as a linear form."""
    t = read_term(e, letters) if rational_value(e) != 0 else None
    if t is None:
        return (0,) * (len(letters) + 1)
    u = as_linear(t.top, len(letters))
    if u is None or t.below or t.factorials or t.powers or u[K]:
        raise NotProperError
    return u


def least_value_of(x: Sym, conditions: tuple[Expr, ...], usual: int = 1) -> int:
    """The least value of a whole letter: what a condition says, else the
    usual one."""
    found = [
        int(v) + isinstance(c, Gt)
        for c in conditions
        if isinstance(c, (Ge, Gt)) and c.lhs == x and (v := rational_value(c.rhs)) is not None
    ]
    return max(0, *found) if found else usual


def _tops(e: Expr, letters: tuple[Sym, ...]) -> Iterable[tuple[int, ...]]:
    """What stands before ``!`` and above in a binomial, and how many factors a
    product has: there 0 is the least value for which the factorials are the
    ones meant."""
    for _, x in e.walk():
        if isinstance(x, Apply) and x.fn in ("factorial", "binomial"):
            yield _bound_with_index(x.args[0], letters)
        elif isinstance(x, Product):
            low, high = (_bound_with_index(b, letters) for b in (x.lower, x.upper))
            many = tuple(b - a for a, b in zip(low, high, strict=True))
            yield (*many[:-1], many[-1] + 1)


def values_from(e: Expr, letters: tuple[Sym, ...], start: Start) -> None:
    """The factorials of ``e``, which has no index, have a value from
    ``start`` on."""
    for u in _tops(e, letters):
        start.at_least(u, 0)


def _bound_with_index(e: Expr, letters: tuple[Sym, ...]) -> tuple[int, ...]:
    if rational_value(e) == 0:
        return (0,) * (len(letters) + 1)
    t = read_term(e, letters)
    u = as_linear(t.top, len(letters))
    if u is None or t.below or t.factorials or t.powers:
        raise NotProperError
    return u


def _never_zero(v: tuple[int, ...], b: Bounds, start: Start) -> None:
    """The factor ``v`` of a denominator is not 0 for an index of the sum."""
    others = v[N + 1 : -1]
    if any(others) and start.generic:
        return  # there the sum has no value, so nothing is claimed
    if not any(others) and v[-1] % gcd(v[K], v[N]):
        return  # 2k + 1
    kept = start.n
    for sign in (1, -1):
        try:
            for end in (b.low, b.high):
                start.at_least(with_index(tuple(sign * x for x in v), end), 1)
        except NoEndError:
            start.n = kept
        else:
            return
    raise NoEndError


# -- the recurrence ------------------------------------------------------------------------------
def holds(c: Certificate) -> bool:
    """The identity of the certificate, worked out in full."""
    left = [c.term.moved(N, j).times(p) for j, p in enumerate(c.coefficients)]
    return is_difference(left, c.right)


def is_difference(left: Iterable[Term], g: Term) -> bool:
    """``left = G(n, k+1) - G(n, k)`` for all values of the letters."""
    minus = mpoly.constant(-1, g.size)
    return not added([*left, g.moved(K, 1).times(minus), g])


@lru_cache(maxsize=128)
def _relation(s: Sum, n: Sym, conditions: tuple[Expr, ...], order: int) -> Relation | None:
    q = question(s, n, conditions)
    if q is None:
        return None
    work = [MAX_WORK]
    for j in range(order + 1):
        try:
            c = find(q.term, j, work)
        except TooLongError:
            return None
        if c is None or not holds(c):
            continue
        try:
            found = ends(c, q.bounds)
        except NoEndError:
            continue
        if _agrees(q, found):
            return _from_the_first(q, found)
    return None


def _from_the_first(q: Question, r: Relation) -> Relation:
    """The recurrence often holds before the start that the proof needs; there
    it is worked out."""
    start = r.start
    while start > q.first and _holds_at(q, r, start - 1):
        start -= 1
    return replace(r, start=start)


def _holds_at(q: Question, r: Relation, n: int) -> bool:
    minus = mpoly.constant(-1, len(q.letters))
    try:
        parts = [placed(t, {N: n}).times(minus) for t in r.rest]
        for j, c in enumerate(r.certificate.coefficients):
            here = mpoly.composed(c, N, mpoly.constant(n, len(q.letters)))
            parts += [t.times(here) for t in sum_at(q, n + j)]
    except NoValueError:
        return False
    return not added(parts)


def relation_of(q: Question, order: int = MAX_ORDER) -> Relation | None:
    """A recurrence for the sum, of the least order that is found."""
    return _relation(q.sum, q.n, tuple(_stated(q)), order)


def _stated(q: Question) -> Iterable[Expr]:
    """The conditions as :func:`question` reads them."""
    for i, x in enumerate(q.letters):
        if i != K and x.domain is Domain.INTEGER:
            yield Ge(x, Int(q.first if i == N else q.bounds.least[i] or 0))


def _agrees(q: Question, r: Relation) -> bool:
    """The recurrence and the reading of the term, tried on the sums added up."""
    others = draws(q.letters[N + 1 :])
    first = max(r.start, q.first)
    sums = [_added_up(q, i, others) for i in range(first, first + TRIED + r.certificate.order)]
    for i in range(TRIED):
        at = {**others, q.n: Fraction(first + i), q.letters[K]: Fraction(0)}
        xs = [at[x] for x in q.letters]
        rest = [t.value(at) for t in r.rest]
        right = sum((v for v in rest if v is not None), Fraction(0))
        left = Fraction(0)
        for j, c in enumerate(r.certificate.coefficients):
            value = sums[i + j]
            if value is None:
                return False
            left += mpoly.value(c, xs) * value
        if None in rest or left != right:
            return False
    return True


def draws(others: Sequence[Sym]) -> dict[Sym, Fraction]:
    """Numbers for letters."""
    rng = random.Random(N + 1 + len(others))
    return {
        x: Fraction(rng.randint(3, 9), 1)
        if x.domain is Domain.INTEGER
        else Fraction(rng.randint(20, 40), 7)
        for x in others
    }


def _agrees_at_first(q: Question, f: Expr) -> bool:
    """A wrong closed form is seen before a recurrence is looked for."""
    others = draws(q.letters[N + 1 :])
    for i in range(TRIED):
        value = _added_up(q, q.first + i, others)
        own = exact_value(f, {**others, q.n: Fraction(q.first + i)})
        if value is None or (own is not None and own != value):
            return False
    return True


def _added_up(q: Question, n: int, others: Mapping[Sym, Fraction]) -> Fraction | None:
    return exact_value(q.sum, {**others, q.n: Fraction(n)})


def equation(q: Question, r: Relation, name: str = NAME, rest: Expr | None = None) -> Eq:
    """``c_J S_{n+J} = -c_{J-1} S_{n+J-1} - … + h(n)``, with ``h`` written as
    ``rest`` when this is given."""
    cs = r.certificate.coefficients
    top = len(cs) - 1
    left = times(q.letters, cs[top], _element(q, name, top))
    right = [
        times(q.letters, mpoly.scaled(cs[j], -1), _element(q, name, j))
        for j in range(top - 1, -1, -1)
        if cs[j]
    ]
    if r.rest:
        right += [closed_form(expression(t)) for t in r.rest] if rest is None else _parts(rest)
    return Eq(left, add(*right) if right else Int(0))


def _parts(rest: Expr) -> tuple[Expr, ...]:
    """The terms of ``\\frac{1}{(2n)!} - \\frac{1}{n!}``; a polynomial stays in
    one piece."""
    plain = (Sym, Int, Add, Mul, Neg, Pow)
    is_polynomial = all(isinstance(x, plain) for _, x in rest.walk())
    return rest.terms if isinstance(rest, Add) and not is_polynomial else (rest,)


def has_values(q: Question, r: Relation, eq: Eq, conditions: tuple[Expr, ...] = ()) -> bool:
    r"""The recurrence as it is written holds from the first ``n`` on. In
    ``\\frac{1}{n}\\binom{2n}{n-1}`` the ``n`` cancels, but there is no value for
    ``n = 0``. Where all factorials are the ones meant and no denominator is
    0, the value is the one that the certificate is about; the few ``n``
    before are tried."""
    from incal.verify.denominators import (  # noqa: PLC0415 - imports this module
        defined,
        defined_for_whole_letters,
    )

    first = determined_from(q, r)
    if first is None or not defined_for_whole_letters(
        eq, q.n, first, least_values(q.sum, q.n, conditions)
    ):
        return False
    start = Start(q.bounds.least, generic=True, n=first)
    try:
        values_from(eq, q.letters, start)
    except (NoEndError, NotProperError):
        return False
    if start.n > first + MAX_DIRECT or defined(eq, q.n, first).status is not VStatus.PASSED:
        return False
    return all(_written_holds(q, eq, i) for i in range(first, max(start.n, first + 1) + 1))


def gives_all_values(q: Question, r: Relation, conditions: tuple[Expr, ...] = ()) -> bool:
    r"""The coefficient of the last element is not 0 for any value of the other
    letters: ``(n - m) S_{n+1} = \dots`` does not say what ``S_{m+1}`` is."""
    from incal.verify.denominators import (  # noqa: PLC0415 - imports this module
        never_zero_for_all,
    )

    last, first = r.certificate.coefficients[-1], determined_from(q, r)
    if not any(any(m[N + 1 :]) for m in last):
        return True
    least = least_values(q.sum, q.n, conditions)
    used = {x for i, x in enumerate(q.letters) if any(m[i] for m in last)}
    if first is None or not used <= {q.n, *least}:
        return False
    return never_zero_for_all(rational(q.letters, last, ()), {q.n: first, **least})


def _written_holds(q: Question, eq: Eq, n: int) -> bool:
    at = {**draws(q.letters[N + 1 :]), q.n: Fraction(n)}
    try:
        new: dict[Expr, Expr] = {x: value_at(q, n + _ahead(x, q.n)) for x in elements(eq)}
    except NoValueError:
        return False
    left, right = (exact_value(_with_values(e, new), at) for e in eq.children())
    return left is not None and left == right


def _ahead(x: Apply, n: Sym) -> int:
    """2 for ``S_{n+2}``."""
    d = difference(x.args[0], n)
    if d is None:
        raise NoValueError
    return d


def _with_values(e: Expr, new: Mapping[Expr, Expr]) -> Expr:
    if e in new:
        return new[e]
    kids = e.children()
    changed = tuple(_with_values(c, new) for c in kids)
    return e if changed == kids else e.rebuild(changed)


def _element(q: Question, name: str, j: int) -> Expr:
    return element(name, add(q.n, Int(j)) if j else q.n)


def times(letters: tuple[Sym, ...], c: MPoly, x: Expr) -> Expr:
    """``c \\cdot x`` for a polynomial ``c`` in the letters, in factors."""
    if rational_value(x) == 1:
        return closed_form(rational(letters, c, ()))
    v = mpoly.as_number(c)
    if v is not None and abs(v) == 1:
        return x if v > 0 else neg(x)
    front = closed_form(rational(letters, c, ()))
    return neg(times_(front.arg, x)) if isinstance(front, Neg) else times_(front, x)


def times_(a: Expr, x: Expr) -> Expr:
    return x if a == Int(1) else mul(*(a.factors if isinstance(a, Mul) else (a,)), x)


# -- the closed form -----------------------------------------------------------------------------
def by_recurrence(a: Expr, b: Expr, conditions: tuple[Expr, ...] = ()) -> Verification | None:
    """The proof of ``a = b`` when one side is a sum and the other one has
    no sum whose terms change with ``n``, or ``None``."""
    for s, f in ((a, b), (b, a)):
        if not isinstance(s, Sum):
            continue
        left = [x for _, x in f.walk() if isinstance(x, Sum)]
        for n in moving_letters(s):
            if all(x.expr.free_of(n) for x in left) and closed_form_holds(s, n, f, conditions):
                return Verification(VStatus.PASSED, "a recurrence for the sum")
    return None


def least_values(s: Sum, n: Sym, conditions: tuple[Expr, ...] = ()) -> dict[Sym, int]:
    r"""The least value of each other whole letter of the sum: what a condition
    says, else 0, or 1 when the terms may have no value for 0
    (``\frac{1}{k+m}``)."""
    from incal.verify.denominators import (  # noqa: PLC0415 - imports this module
        denominators,
        never_negative_for_all,
        never_zero_for_all,
    )

    low = rational_value(s.lower)
    others = sorted(free_letters(s) - {n, s.var}, key=lambda x: x.name)
    least = {
        s.var: max(int(low), 0) if low is not None else 0,
        n: least_value_of(n, conditions, 0),
        **{x: least_value_of(x, conditions, 0) for x in others if x.domain is Domain.INTEGER},
    }
    below = [d.e for d in denominators(s.expr, s.var, 0)]
    tops = [
        x.args[0]
        for _, x in s.expr.walk()
        if isinstance(x, Apply) and x.fn in ("factorial", "binomial")
    ]
    fails = [e for e in below if not never_zero_for_all(e, least)]
    fails += [e for e in tops if not never_negative_for_all(e, least)]
    from_one = {x for e in fails for x in e.free_symbols()}
    return {x: max(v, int(x in from_one)) for x, v in least.items() if x not in (s.var, n)}


def closed_form_holds(s: Sum, n: Sym, f: Expr, conditions: tuple[Expr, ...] = ()) -> bool:
    """``s = f`` for every whole ``n`` that the conditions allow."""
    q = question(s, n, conditions)
    from incal.verify.denominators import (  # noqa: PLC0415 - imports this module
        defined,
        defined_for_whole_letters,
    )

    if q is None or not free_letters(f) <= set(q.letters[N:]) or not _agrees_at_first(q, f):
        return False
    if defined(f, n, q.first).status is VStatus.FAILED:
        return False
    if not defined_for_whole_letters(f, n, q.first, least_values(s, n, conditions)):
        return False
    r = relation_of(q)
    if r is None:
        return False
    try:
        terms = read_terms(f, q.letters)
    except NotProperError:
        return _by_formula(q, r, f, conditions)
    return _by_terms(q, r, f, terms) and defined(f, n, q.first).status is VStatus.PASSED


def _by_terms(q: Question, r: Relation, f: Expr, terms: tuple[Term, ...]) -> bool:
    """The closed form is a sum of terms with factorials as well."""
    cs = r.certificate.coefficients
    minus = mpoly.constant(-1, len(q.letters))
    left = [t.moved(N, j).times(c) for t in terms for j, c in enumerate(cs)]
    if added([*left, *(t.times(minus) for t in r.rest)]):
        return False
    whole = (q.term, *terms)
    if len(q.letters) > N + 1 and not all(is_rational_in_letters(t) for t in whole):
        return False
    start = Start(q.bounds.least, generic=True, n=q.first)
    try:
        values_from(f, q.letters, start)
        if start.n > q.first and len(q.letters) > N + 1:
            return False  # the closed form may have no value there
        for t in terms:
            for v, _ in t.below:
                start.not_zero(v)
    except (NoEndError, NotProperError):
        return False
    places = _singled_out(q, r, start.n)
    return places is not None and all(_same_at(q, f, terms, i) for i in places)


def _singled_out(q: Question, r: Relation, known_from: int) -> list[int] | None:
    """The ``n`` that the recurrence does not reach from the ones before."""
    top = r.certificate.coefficients[-1]
    order = r.certificate.order
    first = max(r.start, q.first, known_from)
    out = set(range(q.first, first + order))
    roots = _whole_roots(top)
    if roots is None:
        return None
    out |= {i + order for i in roots if i >= first}
    return sorted(out) if len(out) <= MAX_DIRECT else None


def determined_from(q: Question, r: Relation) -> int | None:
    """From this ``n`` on the recurrence gives each value by the ones before:
    ``n S_{n+1} = 2(n+1) S_n`` says nothing about ``S_1``."""
    roots = _whole_roots(r.certificate.coefficients[-1])
    if roots is None:
        return None
    return max(r.start, q.first, *(i + 1 for i in roots))


def _whole_roots(c: MPoly) -> set[int] | None:
    """The whole ``n \\ge 0`` for which ``c`` is 0 for all values of the other
    letters; ``None`` when these may be too large to look at."""
    parts: dict[tuple[int, ...], dict[int, Fraction]] = {}
    for m, v in c.items():
        parts.setdefault((*m[:N], *m[N + 1 :]), {})[m[N]] = v
    p = min(parts.values(), key=lambda p: (max(p), len(p)))
    lead = abs(p[max(p)])
    most = 1 + max(abs(v) / lead for v in p.values()) if len(p) > 1 else 0
    if most > MAX_ROOT:
        return None
    return {
        x
        for x in range(int(most) + 1)
        if not any(sum(v * x**i for i, v in p.items()) for p in parts.values())
    }


def _same_at(q: Question, f: Expr, terms: tuple[Term, ...], n: int) -> bool:
    """The sum added up at ``n`` is the value of the closed form."""
    if len(q.letters) == N + 1:
        value = _added_up(q, n, {})
        return value is not None and value == exact_value(f, {q.n: Fraction(n)})
    minus = mpoly.constant(-1, len(q.letters))
    try:
        return not added([*sum_at(q, n), *(placed(t, {N: n}).times(minus) for t in terms)])
    except NoValueError:
        return False


def sum_at(q: Question, n: int) -> tuple[Term, ...]:
    """The sum added up at ``n``, with its other letters."""
    low, high = (
        with_index((*b[:N], 0, *b[N + 1 : -1], b[-1] + b[N] * n), (0,) * len(b))
        for b in (q.bounds.low, q.bounds.high)
    )
    if any(low[:-1]) or any(high[:-1]):
        raise NoValueError
    return added(placed(q.term, {K: k, N: n}) for k in range(low[-1], high[-1] + 1))


def value_at(q: Question, n: int) -> Expr:
    """``S_n`` for a whole ``n`` as an expression."""
    found = [expression(t) for t in sum_at(q, n)]
    return add(*found) if len(found) > 1 else found[0] if found else Int(0)


def _by_formula(q: Question, r: Relation, f: Expr, conditions: tuple[Expr, ...]) -> bool:
    """The closed form is of another kind (``\\sqrt{5}``): the certificate for the
    closed forms of recurrences."""
    from incal.verify.recurrences import (  # noqa: PLC0415 - imports this module
        Initial,
        Recurrence,
        element_value,
        same_value,
        verify_formulas,
    )

    if len(q.letters) > N + 1:
        return False
    order, start = r.certificate.order, max(r.start, q.first)
    if not order:
        return False
    rec = Recurrence((NAME,), q.n, (equation(q, r),), (), start)
    at = [(i, value_at(q, i)) for i in range(q.first, start + order)]
    rec = replace(rec, initial=tuple(Initial(NAME, i, v) for i, v in at if i >= start))
    if verify_formulas(rec, {NAME: f}, (), conditions).status is not VStatus.PASSED:
        return False
    return all(
        same_value(element_value(rec, f, i), v, q.n).status is VStatus.PASSED
        for i, v in at
        if i < start
    )


__all__ = [
    "Question",
    "by_recurrence",
    "closed_form_holds",
    "determined_from",
    "draws",
    "equation",
    "has_values",
    "holds",
    "is_difference",
    "least_value_of",
    "moving_letters",
    "question",
    "relation_of",
    "sum_at",
    "times",
    "value_at",
    "values_from",
]
