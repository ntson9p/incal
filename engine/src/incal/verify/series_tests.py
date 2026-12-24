r"""The convergence tests, as theorems with checked hypotheses (ADR-0019 §6).

A conclusion is a step from a series to a claim (``\sum \frac{1}{n^2}``,
"converges absolutely") under the rule id of its test. The step names what
the theorem needs in its bindings: the series ``b_n`` it compares with, the
limit ``L``, the first index ``N``. :func:`check_conclusion` checks each
hypothesis on the terms themselves, never on the steps before it, and then
compares the claim with the verdict that :mod:`incal.verify.convergence`
finds on its own. A theorem needs its hypotheses only from some ``n`` on,
so they are checked by the growth of the terms; the steps that state them
from a certain ``N`` on are checked for every such ``n``
(:func:`check_statement`).
"""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import replace
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from typing import Final

from incal.algebra.factorials import cancel_factorials
from incal.algebra.simplify import CANCEL
from incal.algebra.terms import normalize
from incal.core.steps import Derivation, Step, Verification, VStatus
from incal.ir.build import add, mul, neg
from incal.ir.nodes import (
    And,
    Apply,
    Claim,
    Expr,
    Frac,
    Ge,
    Gt,
    Int,
    Le,
    Lt,
    Pow,
    Product,
    Sum,
    Sym,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.verify.check import equivalent, verify_step
from incal.verify.constants import ONE, ZERO, UndecidedError, UnsupportedError, of
from incal.verify.convergence import (
    Value,
    Verdict,
    constant_value,
    sequence_limit,
    verdict,
    without_sizes,
)
from incal.verify.growth import LOGARITHMS, answered, classes, limit, period
from incal.verify.polynomial import read_polynomial
from incal.verify.series_values import logarithms, product_verdict
from incal.verify.sum_terms import undefined_term
from incal.verify.tendency import at_most, falls_from, sign_at, sign_from
from incal.verify.waves import bounds

_OK: Final = (VStatus.PASSED, VStatus.NUMERIC)
Named = Mapping[str, Expr]

CLAIMS: Final[dict[str, tuple[Verdict, ...]]] = {
    "converges": (Verdict.ABSOLUTE, Verdict.CONDITIONAL),
    "converges_absolutely": (Verdict.ABSOLUTE,),
    "converges_conditionally": (Verdict.CONDITIONAL,),
    "diverges": (Verdict.DIVERGENT,),
}
"""The verdicts that a claim about a series agrees with."""

VALUES: Final = 120
"""How many values of ``n`` are tried when an inequality has no proof."""


class _WrongError(Exception):
    """A hypothesis does not hold, or cannot be shown."""


def _need(holds: bool, what: str) -> None:
    if not holds:
        raise _WrongError(what)


# -- values ---------------------------------------------------------------------------------------
def _same(a: Value, b: Value) -> bool:
    if a is None or b is None:
        return a is b
    return a[0] == b[0] and (a[1] - b[1]).sign() == 0


def _compared(c: Value, q: int) -> int:
    """The sign of ``c - q``."""
    assert c is not None
    return c[0] or (c[1] - of(q)).sign()


# -- signs from some n on --------------------------------------------------------------------------
def _eventual_sign(e: Expr, n: Sym) -> int:
    """The sign of ``e`` from some ``n`` on, 0 also when it is not negative."""
    found: set[int] = set()
    for part in classes(e, n):
        signs = answered(n, lambda x, p=part: tuple(s.sign() for s in bounds(x, p)))  # type: ignore[misc]
        if signs[0] >= 0:
            found.add(1 if signs[0] > 0 else 0)
        elif signs[1] <= 0:
            found.add(-1)
        else:
            raise UndecidedError("the terms may change their sign")
    _need(not {1, -1} <= found, "the terms change their sign")
    return found.pop() if len(found) == 1 else 0


def _alternates(a: Expr, n: Sym) -> bool:
    """``a_n`` and ``a_{n+1}`` have different signs from some ``n`` on."""
    parts = classes(a, n)
    signs = [answered(n, lambda x, p=p: x.of(p).sign()) for p in parts]  # type: ignore[misc]
    return len(signs) % 2 == 0 and all(
        s and s == -t for s, t in zip(signs, signs[1:] + signs[:1], strict=True)
    )


def _size(a: Expr, n: Sym) -> Expr:
    """``|a_n|``."""
    del n
    return Apply("abs", (a,))


def _next(a: Expr, n: Sym) -> Expr:
    return substitute(a, {n: add(n, Int(1))})


# -- the theorems ----------------------------------------------------------------------------------
Theorem = Callable[[Expr, Sym, Named], Verdict | None]
"""The conclusion for ``\\sum a_n``: a verdict, or ``None`` for "converges"."""


def _zero_terms(a: Expr, n: Sym, named: Named) -> Verdict:
    first = rational_value(named["first"])
    _need(first is not None and first.denominator == 1, "a first index")
    assert first is not None
    _need(sign_from(a, n, int(first), weak=True) == 0, "every term is 0")
    return Verdict.ABSOLUTE


def _geometric(a: Expr, n: Sym, named: Named) -> Verdict:
    r = named["r"]
    _need(r.free_of(n), "the ratio is a number")
    same = equivalent(Frac(_next(a, n), a), r)
    _need(same.status in _OK, "the ratio of neighbours is r")
    away = sign_at(add(Int(1), neg(Apply("abs", (r,)))), n, 1)
    _need(away is not None, "|r| compared with 1")
    return Verdict.ABSOLUTE if away == 1 else Verdict.DIVERGENT


def _p_series(a: Expr, n: Sym, named: Named) -> Verdict:
    p, c = named["p"], named.get("c", Int(1))
    _need(p.free_of(n) and c.free_of(n), "p is a number")
    _need(equivalent(a, Frac(c, Pow(n, p))).status in _OK, "the terms are c/n^p")
    above = sign_at(add(p, Int(-1)), n, 1)
    _need(above is not None and sign_at(c, n, 1) in (1, -1), "p compared with 1")
    return Verdict.ABSOLUTE if above == 1 else Verdict.DIVERGENT


def _term_test(a: Expr, n: Sym, named: Named) -> Verdict:
    limit = sequence_limit(a, n)
    _need(limit is None or _compared(limit, 0) != 0, "the limit is not 0")
    if "L" in named:
        _need(_same(limit, constant_value(named["L"])), "the limit is L")
    return Verdict.DIVERGENT


def _by_limit(quotient: Expr, n: Sym, named: Named) -> Verdict:
    limit = sequence_limit(quotient, n)
    _need(limit is not None, "the limit exists")
    _need(_same(limit, constant_value(named["L"])), "the limit is L")
    against = _compared(limit, 1)
    _need(against != 0, "L is not 1")
    return Verdict.ABSOLUTE if against < 0 else Verdict.DIVERGENT


def _ratio_test(a: Expr, n: Sym, named: Named) -> Verdict:
    quotient = cancel_factorials(Frac(_next(a, n), a))
    return _by_limit(_size(quotient, n), n, named)


def _root_test(a: Expr, n: Sym, named: Named) -> Verdict:
    return _by_limit(Pow(_size(a, n), Frac(Int(1), n)), n, named)


@lru_cache(maxsize=256)
def _at_most(a: Expr, b: Expr, n: Sym) -> bool:
    """``a_n \\le b_n`` from some ``n`` on: by their growth, or by a proof."""
    try:
        return _eventual_sign(add(b, neg(a)), n) >= 0
    except UndecidedError:
        starts = (1, 3, 10, 40)
        proven = any(at_most(a, b, n, start) for start in starts)
        return proven or any(_by_squares(a, b, n, start) for start in starts)


def _falls(b: Expr, n: Sym) -> bool:
    """``b_{n+1} \\le b_n`` from some ``n`` on. An expression with an expansion
    (:mod:`incal.verify.growth`) is monotone from some ``n`` on, so a positive
    one that tends to 0 falls."""
    b_n = answered(n, lambda x: x.of(b))
    return b_n.sign() > 0 and limit(b_n) == (0, ZERO)


def _comparison(a: Expr, n: Sym, named: Named) -> Verdict:
    b = named["b_n"]
    _need(_eventual_sign(a, n) >= 0, "the terms are not negative")
    known = verdict(b, n)
    if known is Verdict.ABSOLUTE:
        _need(_at_most(a, b, n), "a_n is at most b_n")
        return known
    _need(known is Verdict.DIVERGENT, "the other series is decided")
    _need(_eventual_sign(b, n) >= 0, "b_n is not negative")
    _need(_at_most(b, a, n), "a_n is at least b_n")
    return known


def _limit_comparison(a: Expr, n: Sym, named: Named) -> Verdict:
    b = named["b_n"]
    _need(_eventual_sign(a, n) > 0 and _eventual_sign(b, n) > 0, "the terms are positive")
    limit = sequence_limit(Frac(a, b), n)
    _need(limit is not None and limit[0] == 0 and _compared(limit, 0) > 0, "0 < L")
    _need(_same(limit, constant_value(named["L"])), "the limit is L")
    known = verdict(b, n)
    _need(known is not Verdict.CONDITIONAL, "the other series is decided")
    return known


def _integral_test(a: Expr, n: Sym, named: Named) -> Verdict:
    _need(_falls(a, n), "the terms are positive, decrease and tend to 0")
    value = constant_value(named["I"])
    assert value is not None
    return Verdict.DIVERGENT if value[0] else Verdict.ABSOLUTE


def _alternating(a: Expr, n: Sym, named: Named) -> None:
    b = named["b_n"]
    _need(_alternates(a, n), "the signs alternate")
    _need(_same_size(a, b, n), "b_n is the size of a_n")
    _need(_falls(b, n), "b_n decreases and tends to 0")


def _same_size(a: Expr, b: Expr, n: Sym) -> bool:
    """``|a_n| = b_n`` from some ``n`` on."""
    same = equivalent(Pow(a, Int(2)), Pow(b, Int(2)))
    return same.status in _OK and _eventual_sign(b, n) >= 0


def _absolute(a: Expr, n: Sym, _named: Named) -> Verdict:
    _need(verdict(_size(a, n), n) is Verdict.ABSOLUTE, "the series of the sizes converges")
    return Verdict.ABSOLUTE


def _conditional(a: Expr, n: Sym, _named: Named) -> Verdict:
    found = verdict(a, n)
    _need(found is not Verdict.DIVERGENT, "the series converges")
    _need(found is Verdict.CONDITIONAL, "the series of the sizes diverges")
    return found


def _split(a: Expr, n: Sym, named: Named) -> Verdict | None:
    parts = [named[k] for k in sorted(named) if k.startswith("part")]
    _need(len(parts) > 1, "the parts are named")
    _need(equivalent(a, add(*parts)).status in _OK, "the term is the sum of the parts")
    found = [verdict(p, n) for p in parts]
    divergent = found.count(Verdict.DIVERGENT)
    _need(divergent <= 1, "at most one part diverges")
    if divergent:
        return Verdict.DIVERGENT
    conditional = found.count(Verdict.CONDITIONAL)
    if conditional == 1:
        # Were the sum absolutely convergent, so would be this part: it is the
        # sum minus the absolutely convergent ones.
        return Verdict.CONDITIONAL
    return None if conditional else Verdict.ABSOLUTE


def _telescoping(a: Expr, n: Sym, named: Named) -> Verdict | None:
    partial, last = named["S_N"], named["N"]
    assert isinstance(last, Sym)
    lower = named["first"]
    whole = equivalent(Sum(a, n, lower, last), partial)
    _need(whole.status in _OK, "the partial sums")
    limit = sequence_limit(partial, last)
    if limit is None or limit[0]:
        return Verdict.DIVERGENT
    try:
        one_sign = _eventual_sign(a, n) in (1, -1)
    except _WrongError:
        one_sign = False
    return Verdict.ABSOLUTE if one_sign else None


def _scaled(a: Expr, n: Sym, named: Named) -> Verdict:
    c, b = named["c"], named["b_n"]
    _need(c.free_of(n) and sign_at(c, n, 1) in (1, -1), "the factor is a number that is not 0")
    _need(equivalent(a, mul(c, b)).status in _OK, "the term is c times b_n")
    return verdict(b, n)


def _tail(a: Expr, n: Sym, named: Named) -> Verdict:
    """The first terms do not matter."""
    start = rational_value(named["N"])
    _need(start is not None and start.denominator == 1, "N is a whole number")
    return verdict(a, n)


def _wave_cap(w: Expr, n: Sym) -> Expr | None:
    """``\\frac{1}{|\\sin(\\theta/2)|}`` for a sine or a cosine of ``\\theta n +
    \\psi``; ``None`` when ``\\sin(\\theta/2) = 0`` or for something else.
    The largest sum of signs in a row for ``(-1)^{\\frac{n(n+1)}{2}}``."""
    if isinstance(w, Pow):
        found = sign_pattern(w, n)
        return None if found is None else Int(found[1])
    if not isinstance(w, Apply) or w.fn not in {"sin", "cos"}:
        return None
    u = w.args[0]
    turn = normalize(add(_next(u, n), neg(u)), CANCEL)
    if not turn.free_of(n):
        return None
    height = Apply("abs", (Apply("sin", (Frac(turn, Int(2)),)),))
    return Frac(Int(1), height) if sign_at(height, n, 1) == 1 else None


def sign_pattern(w: Expr, n: Sym) -> tuple[tuple[int, ...], int] | None:
    """The signs of ``(-1)^{p(n)}`` for ``n = 0, 1, \\dots`` up to where they
    repeat, and the largest size of a sum of some in a row; ``None`` when
    the signs do not add up to 0, or for something else."""
    if not isinstance(w, Pow) or rational_value(w.base) != -1:
        return None
    p = read_polynomial(w.exp, n)
    if p is None:
        return None
    turns = [sum((c * j**k for k, c in enumerate(p)), Fraction(0)) for j in range(period(w, n))]
    if any(t.denominator != 1 for t in turns):
        return None
    signs = tuple(-1 if t % 2 else 1 for t in turns)
    if sum(signs):
        return None
    totals = [0, *accumulate(signs)]
    return signs, max(totals) - min(totals)


def _dirichlet(a: Expr, n: Sym, named: Named) -> None:
    w, b = named["w_n"], named["b_n"]
    _need(equivalent(a, mul(w, b)).status in _OK, "the term is w_n times b_n")
    _need(_wave_cap(w, n) is not None, "the partial sums of w_n are bounded")
    _need(_falls(b, n), "b_n decreases and tends to 0")


def power_of_growth(a: Expr, n: Sym) -> Fraction | None:
    """``k`` when the size of ``a_n`` is about ``C n^k`` for large ``n``."""
    found: set[Fraction | None] = set()
    for part in classes(a, n):
        _, m = answered(n, lambda x, e=part: x.of(e).leading)  # type: ignore[misc]
        exponents = [c.rational for u, c in m.log if u == LOGARITHMS[0]]
        found.add(exponents[0] if len(m.log) == 1 and exponents else None if m.log else Fraction(0))
    return found.pop() if len(found) == 1 else None


def _growth(a: Expr, n: Sym, named: Named) -> Verdict:
    """``|a_n| \\sim C n^k``: absolutely convergent for ``k < -1``, and
    divergent for ``k \\ge 0``; between, the signs decide."""
    k = power_of_growth(a, n)
    _need(k is not None and k == rational_value(named["power"]), "the growth of the terms")
    assert k is not None
    if k < -1:
        return Verdict.ABSOLUTE
    return Verdict.DIVERGENT if k >= 0 else verdict(a, n)


THEOREMS: Final[dict[str, Theorem]] = {
    "conv.zero": _zero_terms,
    "conv.geometric": _geometric,
    "conv.p_series": _p_series,
    "conv.term_test": _term_test,
    "conv.ratio_test": _ratio_test,
    "conv.root_test": _root_test,
    "conv.comparison": _comparison,
    "conv.limit_comparison": _limit_comparison,
    "conv.integral_test": _integral_test,
    "conv.alternating": _alternating,
    "conv.tail": _tail,
    "conv.dirichlet": _dirichlet,
    "conv.absolute": _absolute,
    "conv.conditional": _conditional,
    "conv.split": _split,
    "conv.telescoping": _telescoping,
    "conv.multiple": _scaled,
    "conv.growth": _growth,
}


def check_conclusion(step: Step) -> Verification:
    """A step from a series to a claim about it."""
    series, claim = step.before, step.after
    if isinstance(series, Product) and isinstance(claim, Claim) and claim.kind in CLAIMS:
        return _check_product(step, series, claim)
    if not (isinstance(series, Sum) and isinstance(claim, Claim)) or claim.kind not in CLAIMS:
        return Verification(VStatus.UNKNOWN, "not a claim about a series")
    a, n = series.expr, series.var
    named: dict[str, Expr] = {**dict(step.bindings), "first": series.lower}
    allowed = CLAIMS[claim.kind]
    theorem = THEOREMS.get(step.rule_id)
    if theorem is None:
        return Verification(VStatus.UNKNOWN, f"no theorem for {step.rule_id}")
    try:
        found = theorem(a, n, named)
    except _WrongError as wrong:
        return Verification(VStatus.FAILED, f"hypothesis: {wrong}")
    except (UndecidedError, UnsupportedError, KeyError) as unknown:
        return Verification(VStatus.UNKNOWN, f"hypothesis: {unknown}")
    if claim.kind != "converges" if found is None else found not in allowed:
        return Verification(VStatus.FAILED, "the theorem has another conclusion")
    second = check_claim(series, claim)
    if second.status is VStatus.FAILED:
        return second
    return Verification(VStatus.PASSED, "the hypotheses of the test; the growth of the terms")


def _check_product(step: Step, op: Product, claim: Claim) -> Verification:
    """``\\prod a_n`` converges when ``\\sum \\ln a_n`` does, and diverges
    when that series does, when the factors do not tend to 1 or when the
    partial products have no finite limit. (Leaving out the first factors
    changes none of this.)"""
    named = dict(step.bindings)
    try:
        if step.rule_id == "conv.product":
            own, series = logarithms(op), named["series"]
            assert isinstance(series, Sum)
            starts = rational_value(series.lower), rational_value(op.lower)
            later = None not in starts and starts[0] >= starts[1]  # type: ignore[operator]
            _need(later and series.is_infinite, "the series of logarithms")
            _need(undefined_term(series) is None, "every factor that is left is positive")
            term = substitute(series.expr, {series.var: op.var})
            sizes = equivalent(own.expr, term, None, (Gt(op.expr, Int(0)),))
            _need(sizes.status in _OK, "the terms are the logarithms of the factors")
        elif step.rule_id == "conv.factors":
            own_limit, shown = sequence_limit(op.expr, op.var), constant_value(named["L"])
            _need(claim.kind == "diverges", "the factors do not tend to 1")
            _need(own_limit is not None and shown is not None, "the factors have a limit")
            assert own_limit is not None
            assert shown is not None
            same = own_limit[0] == shown[0] and (own_limit[1] - shown[1]).sign() == 0
            _need(same, "the limit of the factors")
            _need(shown[0] != 0 or (shown[1] - ONE).sign() != 0, "the factors do not tend to 1")
        elif step.rule_id == "conv.partial_products":
            partial, last = named["P_N"], named["N"]
            assert isinstance(last, Sym)
            _need(claim.kind == "diverges", "the partial products have no finite limit")
            whole = equivalent(replace(op, upper=last), partial)
            _need(whole.status in _OK, "the partial products")
            limit = sequence_limit(partial, last)
            _need(limit is None or limit[0] != 0, "the partial products have no finite limit")
        else:
            return Verification(VStatus.UNKNOWN, f"no theorem for {step.rule_id}")
    except _WrongError as wrong:
        return Verification(VStatus.FAILED, f"hypothesis: {wrong}")
    except (UndecidedError, UnsupportedError, KeyError) as unknown:
        return Verification(VStatus.UNKNOWN, f"hypothesis: {unknown}")
    second = check_claim(op, claim)
    if second.status is not VStatus.PASSED:
        return second
    return Verification(VStatus.PASSED, "the hypotheses of the test; the growth of the factors")


def check_claim(series: Sum | Product, claim: Claim) -> Verification:
    """A claim against the verifier's own verdict. A series with a term that
    has no value neither converges nor diverges."""
    missing = undefined_term(series)
    if missing is not None:
        place = f"{series.var.name} = {rational_value(missing)}"
        return Verification(VStatus.FAILED, f"the term for {place} has no value")
    try:
        if isinstance(series, Product):
            own = product_verdict(series)
        else:
            own = verdict(series.expr, series.var)
    except (UndecidedError, UnsupportedError) as unknown:
        return Verification(VStatus.UNKNOWN, str(unknown))
    if own not in CLAIMS[claim.kind]:
        what = "product" if isinstance(series, Product) else "series"
        return Verification(VStatus.FAILED, f"the {what} {own.value.replace('_', ' ')}")
    return Verification(VStatus.PASSED, "the growth of the terms")


# -- statements ----------------------------------------------------------------------------------
def check_statement(step: Step) -> Verification:
    """An inequality, or a chain of them, for every whole ``n \\ge N``."""
    first = rational_value(dict(step.bindings).get("N", Int(1)))
    letters = [s for s in step.after.free_symbols()]
    if first is None or first.denominator != 1 or len(letters) != 1:
        return Verification(VStatus.UNKNOWN, "not a statement about a sequence")
    items = step.after.items if isinstance(step.after, And) else (step.after,)
    found = [_check_inequality(s, letters[0], int(first)) for s in items]
    return min(found, key=lambda v: _RANK.index(v.status))


_RANK: Final = (VStatus.FAILED, VStatus.UNKNOWN, VStatus.NUMERIC, VStatus.PASSED)


def _check_inequality(s: Expr, n: Sym, first: int) -> Verification:
    if isinstance(s, (Ge, Gt)):
        a, b = s.rhs, s.lhs
    elif isinstance(s, (Le, Lt)):
        a, b = s.lhs, s.rhs
    else:
        return Verification(VStatus.UNKNOWN, "not an inequality")
    rest = add(b, neg(a))
    strict = isinstance(s, (Gt, Lt))
    signs = [sign_at(rest, n, first + i) for i in range(4)]
    if any(v == -1 or (strict and v == 0) for v in signs):
        return Verification(VStatus.FAILED, "the inequality is false")
    if strict:
        proven = sign_from(rest, n, first) == 1
    else:
        falls = a == _next(b, n) and falls_from(b, n, first)
        proven = falls or at_most(a, b, n, first)
    if proven or (not strict and _by_squares(a, b, n, first)):
        return Verification(VStatus.PASSED, "a proof for every n from the first on")
    signs = [sign_at(rest, n, first + i) for i in range(VALUES)]
    if any(v is None or v == -1 or (strict and v == 0) for v in signs):
        status = VStatus.FAILED if -1 in signs else VStatus.UNKNOWN
        return Verification(status, "the inequality is not confirmed")
    try:
        later = _eventual_sign(rest, n) >= 0
    except (_WrongError, UndecidedError, UnsupportedError):
        later = False
    if not later:
        return Verification(VStatus.UNKNOWN, "the inequality is not confirmed")
    return Verification(VStatus.NUMERIC, f"{VALUES} values of n, and the growth of both sides")


def _by_squares(a: Expr, b: Expr, n: Sym, first: int) -> bool:
    """``a \\le b`` for ``a, b \\ge 0`` by ``a^2 \\le b^2``: ``\\frac{\\sin^2 n}{n}
    \\le \\left|\\frac{\\sin n}{n}\\right|``, where ``\\frac{a^2}{b^2} =
    \\sin^2 n``."""
    bare = without_sizes(b)
    if bare == b or not all(at_most(Int(0), e, n, first) for e in (a, b)):
        return False
    quotient = normalize(Frac(Pow(a, Int(2)), Pow(bare, Int(2))), CANCEL)
    return at_most(quotient, Int(1), n, first)


def check_sums(step: Step) -> Verification:
    """``\\left|\\sum_{k=m}^{N}\\sin(\\theta k + \\psi)\\right| \\le
    \\frac{1}{|\\sin(\\theta/2)|}``, because the sum is
    ``\\frac{\\cos(\\theta(m - 1/2) + \\psi) - \\cos(\\theta(N + 1/2) +
    \\psi)}{2\\sin(\\theta/2)}``; the same for cosines."""
    s = step.after
    inside = s.lhs.args[0] if isinstance(s, Le) and isinstance(s.lhs, Apply) else None
    if not isinstance(s, Le) or not isinstance(inside, Sum):
        return Verification(VStatus.UNKNOWN, "not a bound for sums")
    try:
        least = _wave_cap(inside.expr, inside.var)
        _need(least is not None and s.rhs.free_of(inside.var), "a wave with equal steps")
        assert least is not None
        over = sign_at(add(s.rhs, neg(least)), inside.var, 1)
        _need(over in (0, 1), "the bound is large enough")
    except (_WrongError, UndecidedError, UnsupportedError) as error:
        return Verification(VStatus.UNKNOWN, str(error))
    if isinstance(inside.expr, Pow):
        return Verification(VStatus.PASSED, "the signs repeat and add up to 0")
    return Verification(VStatus.PASSED, "the formula for the sum of a wave")


def check_size(step: Step) -> Verification:
    """``|a_n| = b_n`` from the index ``N`` on: the squares are equal, and
    ``b_n`` is not negative."""
    first = rational_value(dict(step.bindings).get("N", Int(1)))
    letters = step.after.free_symbols()
    if first is None or first.denominator != 1 or len(letters) != 1:
        return verify_step(step).verification or Verification(VStatus.UNKNOWN, "no check")
    a = step.before.args[0] if isinstance(step.before, Apply) else step.before
    same = equivalent(Pow(a, Int(2)), Pow(step.after, Int(2)))
    if same.status not in _OK:
        return same
    is_size = isinstance(step.after, Apply) and step.after.fn == "abs"
    if not is_size and not at_most(Int(0), step.after, letters[0], int(first)):
        return Verification(VStatus.UNKNOWN, "the size may be negative")
    return same


_OWN_CHECKS: Final[dict[str, Callable[[Step], Verification]]] = {
    "conv.bound": check_statement,
    "conv.falls": check_statement,
    "conv.sums": check_sums,
    "conv.size": check_size,
    "product.tends_to_zero": lambda step: equivalent(step.before, step.after),
}
"""The steps that are neither a conclusion nor an equality, and one whose
children are about convergence."""


def verify_series(d: Derivation) -> Derivation:
    """Every step of a solution about convergence verified."""
    return replace(d, steps=tuple(verified_step(s) for s in d.steps))


def holds(step: Step) -> bool:
    """Whether a statement or a conclusion is confirmed. (Other steps: yes;
    :func:`verify_series` checks them.)"""
    own = _OWN_CHECKS.get(step.rule_id)
    if own is None and isinstance(step.after, Claim):
        own = check_conclusion
    return own is None or own(step).status in _OK


def verified_step(step: Step) -> Step:
    """A step of a solution about convergence, and its children, verified."""
    own = _OWN_CHECKS.get(step.rule_id)
    if own is not None:
        children = tuple(verified_step(c) for c in step.children)
        return replace(step, children=children, verification=own(step))
    if isinstance(step.after, Claim):
        children = tuple(verified_step(c) for c in step.children)
        return replace(step, children=children, verification=check_conclusion(step))
    return verify_step(step)


__all__ = [
    "CLAIMS",
    "THEOREMS",
    "check_claim",
    "check_conclusion",
    "check_size",
    "check_statement",
    "check_sums",
    "holds",
    "power_of_growth",
    "sign_pattern",
    "verified_step",
    "verify_series",
]
