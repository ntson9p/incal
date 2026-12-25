r"""Statements with parameters (ADR-0017 §8): an equation in ``x`` whose
coefficients hold other letters, answered under conditions on them
(``x = -\frac{b}{a}`` for ``a \ne 0``).

The certificates, for an equation that is a polynomial in ``x``:

* **the same equation** (``lhs − rhs`` identical), or a **multiple**
  ``g = c·f`` by a ``c`` free of ``x``: a nonzero number, or
  ``c = G/F`` for coefficients ``F`` of ``f`` and ``G`` of ``g`` of one
  degree, both shown nonzero where the conditions hold, with
  ``g·F ≡ f·G`` as an identity;
* **values that solve it**: the leading coefficient shown nonzero, every
  value real where the conditions hold (its denominators nonzero, its
  radicands of even roots not negative), and

  - degree 1: the value makes ``lhs − rhs`` zero;
  - ``a x^n + c`` with ``n`` odd: one value that solves it (an odd power
    takes each real value once);
  - ``a x^n + c`` with ``n`` even: two values ``v`` and ``−v`` that solve
    it (``x^n = s`` has the real roots ``±s^{1/n}``);
  - otherwise ``n`` values with ``lhs − rhs ≡ a (x − v_1) … (x − v_n)``.

What the conditions give is read by small provers (:class:`Facts`): a
number with a clear sign, a condition stated as such (``a \ne 0``,
``A \ge 0``), or a multiple of one by a number, and products, quotients,
powers and roots of those. The identities are checked by ``compare``
(exact or 50-digit evaluation at points where the conditions hold, and
SymPy's symbolic check when available).
"""

from __future__ import annotations

import random
from collections.abc import Callable
from fractions import Fraction

from incal.algebra.terms import Options, Term, expand, read_sum, write_sum
from incal.algebra.terms import is_positive as plainly_positive
from incal.core.steps import Verification, VStatus
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    EMPTY_SET,
    And,
    Apply,
    Const,
    ConstKind,
    Domain,
    Eq,
    Expr,
    Frac,
    Ge,
    Gt,
    In,
    Int,
    Interval,
    Le,
    Lt,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key, rational_value
from incal.ir.subst import substitute
from incal.verify.evaluate import exact_value
from incal.verify.positive import sign_where
from incal.verify.signs import number_sign

Compare = Callable[[Expr, Expr, tuple[Expr, ...]], Verification]
OK = (VStatus.PASSED, VStatus.NUMERIC)
SAMPLES = 3
"""Random points at which a ratio is evaluated to guess a constant."""
MAX_DEGREE = 12
HIGHEST_POWER = 4
"""``u^2``, ``u^3`` and ``u^4`` are recognized when they are multiplied out, for ``u \\ne 0``."""
EXPANDED = Options(factor=False, expand=True, combine=True)
"""Products of sums multiplied out and like terms combined."""


def parameters_of(e: Expr, x: Sym) -> tuple[Sym, ...]:
    """The real letters of ``e`` other than ``x`` (an integer ``k`` of a
    family is not a parameter)."""
    return tuple(s for s in e.free_symbols() if s != x and s.domain is Domain.REAL)


def parametric_certificate(
    a: Expr, b: Expr, x: Sym, compare: Compare, conditions: tuple[Expr, ...]
) -> Verification | None:
    """Do ``a`` and ``b`` have the same solutions in ``x`` where the
    ``conditions`` hold? ``None`` when neither has parameters, or no
    certificate here applies."""
    if not (parameters_of(a, x) or parameters_of(b, x)):
        return None
    facts = Facts(conditions, compare, x)
    return _certify(_as_relation(a, x), _as_relation(b, x), x, facts)


def _as_relation(s: Expr, x: Sym) -> Expr:
    """``x \\in (v, \\infty)`` as ``x > v`` (and the like); other
    statements as they are."""
    if not (isinstance(s, In) and s.element == x and isinstance(s.set, Interval)):
        return s
    i = s.set
    lo_inf = isinstance(i.lo, Const) and i.lo.kind is ConstKind.NEG_INF
    hi_inf = isinstance(i.hi, Const) and i.hi.kind is ConstKind.INF
    if lo_inf == hi_inf:
        return s
    if hi_inf:
        return Gt(x, i.lo) if i.left_open else Ge(x, i.lo)
    return Lt(x, i.hi) if i.right_open else Le(x, i.hi)


def _certify(a: Expr, b: Expr, x: Sym, facts: Facts) -> Verification | None:
    if isinstance(a, Or) and isinstance(b, Or):
        return _cases(a, b, x, facts)
    for eq, listed in ((a, b), (b, a)):
        if isinstance(eq, Eq) and not _solved(eq, x):
            values = _values(listed, x)
            if values is not None:
                return _roots(eq, values, x, facts)
            if isinstance(listed, Or):
                return _zero_product(eq, listed, x, facts)
    if isinstance(a, Eq) and isinstance(b, Eq):
        return _equations(a, b, x, facts)
    if isinstance(a, (Lt, Le, Gt, Ge)) and isinstance(b, (Lt, Le, Gt, Ge)):
        return _inequalities(a, b, x, facts)
    return None


# -- shapes ------------------------------------------------------------------------------------
def _solved(e: Expr, x: Sym) -> bool:
    return isinstance(e, Eq) and e.lhs == x and e.rhs.free_of(x)


def _values(s: Expr, x: Sym) -> tuple[Expr, ...] | None:
    """``x = v``, ``x = v \\text{ or } …`` or ``x \\in \\varnothing``."""
    if s == In(x, EMPTY_SET):
        return ()
    items = s.items if isinstance(s, Or) else (s,)
    if not all(_solved(i, x) for i in items):
        return None
    return tuple(i.rhs for i in items if isinstance(i, Eq))


def _difference(e: Eq) -> Expr:
    return e.lhs if e.rhs == Int(0) else sub(e.lhs, e.rhs)


def coefficients(e: Expr, x: Sym) -> list[Expr] | None:
    """The coefficients of ``e`` as a polynomial in ``x`` (constant first),
    each free of ``x``, as :func:`incal.algebra.terms.expand` collects
    them; ``None`` when ``e`` is not one. The callers check every
    conclusion as an identity, so this only proposes."""
    for _, n in e.walk():
        if isinstance(n, Frac) and not n.den.free_of(x):
            return None
        if isinstance(n, (Apply, Root)) and not n.free_of(x):
            return None
        if isinstance(n, Pow) and not n.exp.free_of(x):
            return None
    by_degree: dict[int, list[Term]] = {}
    for t in read_sum(expand(e), EXPANDED):
        degree = 0
        rest: list[tuple[Expr, Fraction | Expr]] = []
        for base, exp in t.factors:
            if base == x:
                if not isinstance(exp, Fraction) or exp.denominator != 1 or exp < 0:
                    return None
                degree += int(exp)
            elif not base.free_of(x) or (isinstance(exp, Expr) and not exp.free_of(x)):
                return None
            else:
                rest.append((base, exp))
        if degree > MAX_DEGREE:
            return None
        by_degree.setdefault(degree, []).append(Term(t.coef, tuple(rest)))
    if not by_degree:
        return []
    out: list[Expr] = []
    for d in range(max(by_degree) + 1):
        terms = by_degree.get(d)
        out.append(expand(write_sum(terms, EXPANDED), EXPANDED) if terms else Int(0))
    while out and rational_value(out[-1]) == 0:
        out.pop()
    return out


# -- the certificates ----------------------------------------------------------------------------
def _equations(a: Eq, b: Eq, x: Sym, facts: Facts) -> Verification | None:
    f, g = _difference(a), _difference(b)
    if not (facts.defined(f) and facts.defined(g)):
        return None
    cf, cg = coefficients(f, x), coefficients(g, x)
    if cf is None or cg is None or not cf or not cg:
        return None
    same = facts.check(f, g)
    if same.status in OK:
        return Verification(same.status, f"the same equation, with parameters: {same.method}")
    k = _ratio(g, f)
    if k is not None and k != 0:
        scaled = facts.check(g, mul(num(k), f))
        if scaled.status in OK:
            how = f"a multiple by {k}, with parameters: {scaled.method}"
            return Verification(scaled.status, how)
    # g = (g_k / f_k) f for the first degree k whose coefficients are both
    # shown not 0: an identity g f_k = f g_k, and the multiplier not 0.
    for fk, gk in reversed(list(zip(cf, cg, strict=False))):
        if facts.nonzero(fk) and facts.nonzero(gk):
            check = facts.check(mul(g, fk), mul(f, gk))
            if check.status not in OK:
                return None
            return Verification(
                check.status,
                f"a multiple by a number that is not 0 where the conditions hold: {check.method}",
            )
    return None


def _cases(a: Or, b: Or, x: Sym, facts: Facts) -> Verification | None:
    """Two ``or`` statements whose items pair off in order, each pair equal
    or with the same solutions: the unions are the same."""
    if len(a.items) != len(b.items):
        return None
    checks: list[Verification] = []
    for p, q in zip(a.items, b.items, strict=True):
        if p == q:
            continue
        found = _certify(p, q, x, facts)
        if found is None or found.status not in OK:
            return None
        checks.append(found)
    status = VStatus.NUMERIC if any(c.status is VStatus.NUMERIC for c in checks) else VStatus.PASSED
    return Verification(status, "each case has the same solutions, with parameters")


def _zero_product(eq: Eq, cases: Or, x: Sym, facts: Facts) -> Verification | None:
    """``f = 0`` and ``g_1 = 0 \\text{ or } … \\text{ or } g_m = 0`` with
    ``f ≡ g_1 ⋯ g_m`` (polynomials in ``x``): a product is 0 exactly when
    one of its factors is."""
    if not all(isinstance(i, Eq) for i in cases.items):
        return None
    f = _difference(eq)
    parts = [_difference(i) for i in cases.items if isinstance(i, Eq)]
    if not facts.defined(f) or not all(facts.defined(g) for g in parts):
        return None
    if coefficients(f, x) is None or any(coefficients(g, x) is None for g in parts):
        return None
    product = facts.check(f, mul(*parts))
    if product.status not in OK:
        return None
    return Verification(
        product.status, f"a product is 0 when one of its factors is: {product.method}"
    )


def _positive_part(r: Lt | Le | Gt | Ge) -> tuple[Expr, bool]:
    """``r`` as ``d > 0`` (``True``) or ``d \\ge 0`` (``False``)."""
    if isinstance(r, (Gt, Ge)):
        return _gap(r.lhs, r.rhs), isinstance(r, Gt)
    return _gap(r.rhs, r.lhs), isinstance(r, Lt)


def _inequalities(
    a: Lt | Le | Gt | Ge, b: Lt | Le | Gt | Ge, x: Sym, facts: Facts
) -> Verification | None:
    """``f > 0`` and ``g > 0`` (or both ``\\ge``) with ``g ≡ c·f`` for a
    ``c > 0`` free of ``x``: a positive number, or ``G/F`` for the leading
    coefficients when their signs are known and agree."""
    (f, strict_f), (g, strict_g) = _positive_part(a), _positive_part(b)
    if strict_f != strict_g or not (facts.defined(f) and facts.defined(g)):
        return None
    cf, cg = coefficients(f, x), coefficients(g, x)
    if cf is None or cg is None or len(cf) < 2 or len(cg) < 2:
        return None
    k = _ratio(g, f)
    if k is not None and k > 0:
        scaled = facts.check(g, mul(num(k), f))
        if scaled.status in OK:
            how = f"a multiple by {k}, with parameters: {scaled.method}"
            return Verification(scaled.status, how)
    sf, sg = facts.sign(cf[-1]), facts.sign(cg[-1])
    if sf is None or sg is None or sf != sg:
        return None
    check = facts.check(mul(g, cf[-1]), mul(f, cg[-1]))
    if check.status not in OK:
        return None
    return Verification(
        check.status,
        f"a multiple by a positive number where the conditions hold: {check.method}",
    )


def _roots(eq: Eq, values: tuple[Expr, ...], x: Sym, facts: Facts) -> Verification | None:
    f = _difference(eq)
    c = coefficients(f, x)
    if c is None or not facts.defined(f):
        return None
    if len(c) <= 1:
        if not values and c and facts.nonzero(c[0]):
            return Verification(VStatus.PASSED, "no unknown left, and the rest is not 0")
        return None
    n = len(c) - 1
    lead = c[-1]
    if not facts.nonzero(lead) or not values:
        return None
    if not all(facts.defined(v) for v in values):
        return None
    pure = all(rational_value(k) == 0 for k in c[1:-1])
    checks: list[Verification] = []

    def solves(v: Expr) -> bool:
        found = facts.check(substitute(f, {x: v}), Int(0))
        checks.append(found)
        return found.status in OK

    if n == 1 and len(values) == 1:
        if not solves(values[0]):
            return None
        how = "linear in the unknown with a coefficient that is not 0; the value solves it"
    elif pure and n % 2 == 1 and len(values) == 1:
        if not solves(values[0]):
            return None
        how = "an odd power takes each real value once; the value solves it"
    elif pure and n % 2 == 0 and len(values) == 2:
        v, w = values
        opposite = facts.check(add(v, w), Int(0))
        checks.append(opposite)
        if opposite.status not in OK or not solves(v):
            return None
        how = "an even power: x^n = s has the real roots ±s^(1/n); the values solve it"
    elif len(values) == n:
        factored = mul(lead, *(sub(x, v) for v in values))
        found = facts.check(f, factored)
        checks.append(found)
        if found.status not in OK:
            return None
        how = "lhs − rhs is the leading coefficient times (x − value) for each value"
    else:
        return None
    status = VStatus.NUMERIC if any(k.status is VStatus.NUMERIC for k in checks) else VStatus.PASSED
    return Verification(status, f"with parameters: {how}")


# -- what the conditions give ----------------------------------------------------------------------
class Facts:
    """Signs that the ``conditions`` (on the parameters) give."""

    def __init__(
        self,
        conditions: tuple[Expr, ...] = (),
        compare: Compare | None = None,
        x: Sym | None = None,
    ) -> None:
        self.x = x
        self.compare = compare
        self.where = conditions
        self.nonzero_known: list[Expr] = []
        self.positive_known: list[Expr] = []
        self.nonnegative_known: list[Expr] = []
        flat: list[Expr] = []
        for c in conditions:
            flat.extend(c.items if isinstance(c, And) else (c,))
        for c in flat:
            if (x is not None and not c.free_of(x)) or not isinstance(c, (Ne, Gt, Lt, Ge, Le)):
                continue
            d = _gap(c.rhs, c.lhs) if isinstance(c, (Lt, Le)) else _gap(c.lhs, c.rhs)
            self._parts_have_values(c)
            if isinstance(c, Ne):
                self.nonzero_known.append(d)
                if isinstance(d, Root):  # \sqrt a is not 0, so neither is a
                    even = isinstance(d.index, Int) and d.index.value % 2 == 0
                    (self.positive_known if even else self.nonzero_known).append(d.radicand)
            elif isinstance(c, (Gt, Lt)):
                self.positive_known.append(d)
            else:
                self.nonnegative_known.append(d)
        apart = {canonical_key(d) for d in self.nonzero_known}
        self.positive_known += [d for d in self.nonnegative_known if canonical_key(d) in apart]

    def _parts_have_values(self, c: Expr) -> None:
        """A condition that holds has a value: ``\\frac{g}{L} > 0`` says ``L \\ne 0`` too."""
        for _, n in c.walk():
            if isinstance(n, Frac) and rational_value(n.den) is None:
                self.nonzero_known.append(n.den)
            elif isinstance(n, Root) and isinstance(n.index, Int) and n.index.value % 2 == 0:
                self.nonnegative_known.append(n.radicand)

    def check(self, a: Expr, b: Expr) -> Verification:
        """``a ≡ b`` where the conditions hold (``unknown`` without a
        ``compare``)."""
        if self.compare is None:
            return Verification(VStatus.UNKNOWN, "no comparison")
        return self.compare(a, b, self.where)

    # signs ---------------------------------------------------------------------------------
    def sign(self, e: Expr) -> int | None:
        """``1`` when the conditions give ``e > 0``, ``-1`` for ``e < 0``,
        else ``None``. Read from the structure of ``e``: each case looks at
        smaller parts only."""
        n = self._number(e)
        if n is not None:
            return n or None
        if isinstance(e, Neg):
            inner = self.sign(e.arg)
            return None if inner is None else -inner
        if plainly_positive(e):
            return 1
        if isinstance(e, (Mul, Frac)):
            parts = e.factors if isinstance(e, Mul) else (e.num, e.den)
            signs = [self.sign(f) for f in parts]
            if any(s is None for s in signs):
                return None
            return -1 if [s for s in signs if s is not None].count(-1) % 2 else 1
        if isinstance(e, Pow):
            return self._power_sign(e)
        if isinstance(e, Root):
            inner = self.sign(e.radicand)
            if isinstance(e.index, Int) and e.index.value % 2 == 1:
                return inner
            return 1 if inner == 1 else None
        if isinstance(e, Apply) and e.fn == "abs":
            return 1 if self.nonzero(e.args[0]) else None
        if isinstance(e, Apply) and e.fn == "exp":
            return 1
        known = self._known(e, self.positive_known)
        if known is not None:
            return known
        return self._sum_sign(e) or sign_where(e, self.where) or None

    def _power_sign(self, e: Pow) -> int | None:
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1:
            if k.numerator % 2 == 0:
                return 1 if self.nonzero(e.base) else None
            return self.sign(e.base)
        return 1 if self.sign(e.base) == 1 else None

    def _sum_sign(self, e: Expr) -> int | None:
        terms = read_sum(e)
        if len(terms) < 2:
            return None
        parts = [_term_expr(t) for t in terms]
        if all(self.nonnegative(p) for p in parts) and any(self.sign(p) == 1 for p in parts):
            return 1
        if all(self.nonpositive(p) for p in parts) and any(self.sign(p) == -1 for p in parts):
            return -1
        return None

    def positive(self, e: Expr) -> bool:
        return self.sign(e) == 1

    def nonzero(self, e: Expr) -> bool:
        n = self._number(e)
        if n is not None:
            return n != 0
        if e in self.nonzero_known:
            return True
        if isinstance(e, Neg):
            return self.nonzero(e.arg)
        if isinstance(e, Mul):
            return all(self.nonzero(f) for f in e.factors)
        if isinstance(e, Frac):
            return self.nonzero(e.num) and self.nonzero(e.den)
        if isinstance(e, Pow):
            return self.nonzero(e.base)
        if isinstance(e, Root):
            odd = isinstance(e.index, Int) and e.index.value % 2 == 1
            return self.nonzero(e.radicand) if odd else self.positive(e.radicand)
        if self._known(e, self.nonzero_known) is not None:
            return True
        if self.sign(e) is not None or self._nonzero_over_common(e):
            return True
        powers: list[Expr] = [
            Pow(d, Int(k)) for d in self.nonzero_known for k in range(2, HIGHEST_POWER + 1)
        ]
        if self._known(e, powers) is not None:
            return True  # a^2 + 2a + 1 for a \ne -1
        split = common_factor(e)
        if split is None:
            return False
        m, rest = split
        if not (self.nonzero(m) and self.nonzero(rest)):
            return False
        return self.compare is None or self.check(e, mul(m, rest)).status in OK

    def _nonzero_over_common(self, e: Expr) -> bool:
        """A sum of terms over monomials (``\\frac{1}{a} + \\frac{1}{b}``)
        as ``\\frac{P}{M}`` with ``M`` their product (``ab``): not 0 when
        ``P`` and ``M`` are not (``a + b``, ``ab``)."""
        terms = read_sum(e, EXPANDED)
        if len(terms) < 2:
            return False
        below: dict[Expr, Fraction] = {}
        for t in terms:
            for base, exp in t.factors:
                if isinstance(exp, Fraction) and exp < 0:
                    below[base] = max(below.get(base, Fraction(0)), -exp)
        if not below:
            return False
        m = write_sum([Term(Fraction(1), tuple(below.items()))], EXPANDED)
        top = expand(mul(m, e), EXPANDED)
        if any(isinstance(n, Frac) for _, n in top.walk()):
            return False
        if not (all(self.nonzero(b) for b in below) and self.nonzero(top)):
            return False
        return self.compare is None or self.check(mul(m, e), top).status in OK

    def nonnegative(self, e: Expr) -> bool:
        return self._weak(e, 1)

    def nonpositive(self, e: Expr) -> bool:
        return self._weak(e, -1)

    def _weak(self, e: Expr, side: int) -> bool:
        """``e \\ge 0`` (``side = 1``) or ``e \\le 0`` (``side = -1``): from
        its parts, else as a multiple of a condition."""
        n = self._number(e)
        if n is not None:
            return n * side >= 0
        if self.sign(e) == side or self._weak_parts(e, side):
            return True
        known = self._known(e, (*self.nonnegative_known, *self.positive_known))
        if known == side:
            return True
        terms = read_sum(e)
        if len(terms) > 1:
            return all(self._weak(_term_expr(t), side) for t in terms)
        return False

    def _weak_parts(self, e: Expr, side: int) -> bool:
        if isinstance(e, Neg):
            return self._weak(e.arg, -side)
        if isinstance(e, (Mul, Frac)):
            parts = e.factors if isinstance(e, Mul) else (e.num, e.den)
            if isinstance(e, Frac) and not self.nonzero(e.den):
                return False
            fixed = [f for f in parts if self.sign(f) is not None]
            loose = [f for f in parts if self.sign(f) is None]
            flips = [self.sign(f) for f in fixed].count(-1) % 2
            want = side if not flips else -side
            return len(loose) == 1 and self._weak(loose[0], want)
        if isinstance(e, Pow):
            k = rational_value(e.exp)
            if k is not None and k.denominator == 1:
                return side == 1 if k.numerator % 2 == 0 else self._weak(e.base, side)
            return side == 1 and self._weak(e.base, 1)
        if isinstance(e, Root):
            even = not (isinstance(e.index, Int) and e.index.value % 2 == 1)
            return side == 1 if even else self._weak(e.radicand, side)
        return isinstance(e, Apply) and e.fn == "abs" and side == 1

    def _number(self, e: Expr) -> int | None:
        if not e.free_symbols():
            found = number_sign(e)
            return None if found is None else found[0]
        return None

    def _known(self, e: Expr, known: list[Expr] | tuple[Expr, ...]) -> int | None:
        """``1`` when ``e`` is a positive number times a known expression,
        ``-1`` for a negative number, else ``None``."""
        key = canonical_key(e)
        for c in known:
            if canonical_key(c) == key:
                return 1
        if self.compare is None:
            return None
        for c in known:
            k = _ratio(e, c)
            if k is None or k == 0:
                continue
            if self.check(e, mul(num(k), c)).status in OK:
                return 1 if k > 0 else -1
        return None

    # where an expression is defined ---------------------------------------------------------
    def defined(self, e: Expr) -> bool:
        """``e`` is real wherever the conditions hold, as far as the parts
        free of the unknown go (a denominator, a radicand, a base, the
        argument of a function): denominators not 0, radicands of even
        roots not negative, logarithms of positive numbers. Parts with the
        unknown are the statement's own domain, checked elsewhere."""
        x = self.x if self.x is not None else Sym("\u2205")

        def given(part: Expr) -> bool:
            return part.free_of(x) and bool(parameters_of(part, x))

        for _, n in e.walk():
            if isinstance(n, Frac) and given(n.den) and not self.nonzero(n.den):
                return False
            if isinstance(n, Root) and given(n.radicand):
                even = not (isinstance(n.index, Int) and n.index.value % 2 == 1)
                if even and not self.nonnegative(n.radicand):
                    return False
            if isinstance(n, Pow) and given(n.base) and not self._power_defined(n):
                return False
            if isinstance(n, Apply) and given(n):
                if n.fn in ("ln", "log") and not self.positive(n.args[-1]):
                    return False
                if n.fn not in _EVERYWHERE and n.fn not in ("ln", "log"):
                    return False
        return True

    def _power_defined(self, n: Pow) -> bool:
        k = rational_value(n.exp)
        if k is None:
            return self.positive(n.base)
        if k < 0 and not self.nonzero(n.base):
            return False
        return k.denominator % 2 == 1 or self.nonnegative(n.base)


_EVERYWHERE = frozenset({"sin", "cos", "exp", "abs", "arctan", "sinh", "cosh", "tanh"})
"""Functions defined at every real number."""


def _gap(lhs: Expr, rhs: Expr) -> Expr:
    """``lhs − rhs``, written simply when a side is 0."""
    if rhs == Int(0):
        return lhs
    if lhs == Int(0):
        return neg(rhs)
    return sub(lhs, rhs)


def _term_expr(t: Term) -> Expr:
    return write_sum([t])


def _ratio(e: Expr, c: Expr) -> Fraction | None:
    """``e / c`` when it is the same number at a few random points (exact
    arithmetic), else ``None``; the caller confirms it as an identity."""
    letters = sorted({*e.free_symbols(), *c.free_symbols()}, key=lambda s: s.name)
    if not letters:
        return None
    rng = random.Random(len(letters))  # deterministic
    found: Fraction | None = None
    for _ in range(SAMPLES):
        env = {s: Fraction(rng.randint(-97, 97), rng.randint(1, 13)) for s in letters}
        ev, cv = exact_value(e, env), exact_value(c, env)
        if ev is None or cv is None or cv == 0:
            return None
        r = ev / cv
        if found is not None and r != found:
            return None
        found = r
    return found


def common_factor(e: Expr) -> tuple[Expr, Expr] | None:
    """``(m, r)`` with ``e = m r`` for the monomial ``m`` that every term of
    the sum ``e`` has (``bc - ab = b(c - a)``), or ``None``."""
    terms = read_sum(e, EXPANDED)
    if len(terms) < 2:
        return None
    shared: dict[Expr, Fraction] = {}
    for base, exp in terms[0].factors:
        if isinstance(exp, Fraction) and exp > 0:
            shared[base] = exp
    for t in terms[1:]:
        powers = {b: k for b, k in t.factors if isinstance(k, Fraction)}
        shared = {b: min(k, powers[b]) for b, k in shared.items() if powers.get(b, 0) > 0}
    if not shared:
        return None
    m = write_sum([Term(Fraction(1), tuple(shared.items()))], EXPANDED)
    rest = expand(Frac(e, m), EXPANDED)
    return m, rest


__all__ = ["Facts", "coefficients", "common_factor", "parameters_of", "parametric_certificate"]
