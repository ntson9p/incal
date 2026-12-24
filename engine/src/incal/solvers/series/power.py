r"""Where does a series with a letter converge? (ADR-0019 §8, P5.4)

:func:`solve_region` writes the solution as a calculus textbook does
(Stewart, *Calculus*, 11.8). The term is read as ``a_n = h(x)\, c_n\,
g(x)^n`` (:func:`incal.verify.power_series.read_powers`), and then:

1. a geometric series converges exactly where its ratio is below 1 in size;
   for the others the ratio test, or the root test when ``c_n`` is an ``n``-th
   power, gives ``L\,|g(x)| < 1``;
2. this inequality is solved: ``|x - a| < R`` with the radius of convergence
   ``R``;
3. at the two ends the test says nothing, so each gives a series of numbers,
   which :func:`.convergence.solve_convergence` decides;
4. the parts make the interval of convergence.

Where ``g`` is not a power of a linear function (``\ln x``, ``\frac{1}{x}``),
the ends are the values ``\pm\rho`` of ``g``, and the inequality is solved last.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import replace
from typing import Final

from incal.algebra import poly
from incal.algebra.terms import Options, normalize
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import add, mul, neg, num, sub
from incal.ir.nodes import (
    REALS,
    And,
    Apply,
    Claim,
    Eq,
    Expr,
    Frac,
    Gt,
    In,
    Int,
    Le,
    Limit,
    Lt,
    Meta,
    Mul,
    Ne,
    Neg,
    Or,
    Pow,
    Root,
    Sum,
    Sym,
    Tuple,
)
from incal.ir.normal import rational_value
from incal.ir.subst import substitute
from incal.solvers.inequality import solve_inequality
from incal.solvers.inequality.forms import inequality_form, statement_set
from incal.solvers.inequality.sets import to_answer
from incal.solvers.integral.common import rewrite_step
from incal.solvers.series.convergence import (
    Integrate,
    Limits,
    solve_convergence,
    steps_to_limit,
)
from incal.solvers.series.terms import (
    INF,
    neighbour_quotient,
    next_term,
    nth_root,
    size_of,
    tidy_term,
    with_signs,
    without_binomials,
)
from incal.solvers.sums import solve_sums
from incal.verify.constants import ZERO, Num, UndecidedError, UnsupportedError, number_expr
from incal.verify.convergence import Verdict, sequence_limit, verdict
from incal.verify.growth import on_class, period
from incal.verify.polynomial import read_polynomial
from incal.verify.power_series import (
    Powers,
    Reach,
    as_power,
    bound_for_all,
    conditions_on_letters,
    linear_in,
    reach_of,
    read_form,
    region,
)
from incal.verify.signs import number_sign

_UNDECIDED: Final = (UndecidedError, UnsupportedError)
_ONE: Final = Int(1)
_ZERO: Final = Int(0)
_BOUNDED: Final = {"sin": _ONE, "cos": _ONE, "tanh": _ONE}
"""Functions whose values lie between -1 and 1."""
MAX_CLASSES: Final = 4
"""The most limits, for ``n = 4m, 4m + 1, \\dots``, that are written out."""
_EXPANDED: Final = Options(expand=True, combine=True)


def solve_region(goal: Sum, x: Sym, ctx: Context, integrate: Integrate) -> Derivation | None:
    """The steps to where ``goal`` converges, or ``None``."""
    solver = _Solver(goal, x, ctx, integrate)
    try:
        answer = solver.solve()
    except _UNDECIDED:
        return None
    if answer is None:
        return None
    steps = tuple(solver.steps)
    letters = conditions_on_letters(goal, x)
    if letters:
        steps = (
            replace(steps[0], conditions_added=(*letters, *steps[0].conditions_added)),
            *steps[1:],
        )
    return Derivation(goal, answer, steps, sum(s.cost for s in steps))


def answer_for(statement: Expr, x: Sym, radius: Expr | None) -> Expr:
    """The claim for a statement about ``x``, with the radius of
    convergence when there is one."""
    if statement == In(x, REALS):
        return Claim("converges_everywhere", (x,))
    if isinstance(statement, Or) and _all_but_one(statement) is not None:
        statement = Ne(x, _all_but_one(statement))  # type: ignore[arg-type]
    if isinstance(statement, Eq):
        return Claim("converges_only", (statement,))
    where = Claim("converges_for", (statement,))
    if radius is None:
        return where
    return Tuple((where, Claim("radius", (radius,))), Meta(hints=("parts",)))


def _all_but_one(s: Or) -> Expr | None:
    """``v`` for "``x < v`` or ``x > v``"."""
    if len(s.items) != 2:
        return None
    first, second = s.items
    if isinstance(first, Lt) and isinstance(second, Gt) and first == Lt(second.lhs, second.rhs):
        return first.rhs
    return None


class _Solver:
    def __init__(self, goal: Sum, x: Sym, ctx: Context, integrate: Integrate) -> None:
        self.goal = goal
        self.series = goal
        self.x = x
        self.n = goal.var
        self.ctx = ctx
        self.integrate = integrate
        self.exponent: Expr = self.n
        self.steps: list[Step] = []
        self.limits: Limits = {}

    # -- steps ----------------------------------------------------------------------------
    def go(
        self,
        rule: str,
        before: Expr,
        after: Expr,
        params: Mapping[str, Param] | None = None,
        *,
        message: str | None = None,
        children: tuple[Step, ...] = (),
        level: Level = Level.MAJOR,
        conditions: tuple[Expr, ...] = (),
    ) -> None:
        known: dict[str, Param] = {"n": self.n, "x": self.x, **(params or {})}
        name = message or rule.replace(".", "-").replace("_", "-")
        step = rewrite_step(rule, name, before, after, known, level=level, conditions=conditions)
        self.steps.append(replace(step, children=children))

    # -- the solution ---------------------------------------------------------------------------
    def solve(self) -> Expr | None:
        self._prepare()
        p = read_form(self.series)
        if p is None:
            return self._bounded()
        found = reach_of(p, self.n)
        u, k = as_power(p.base)
        slope = linear_in(u, self.x)
        if p.exponent is not None:
            grown = self._gaps(p, p.exponent)
            if grown is None:
                return None
            limit: Expr = grown
        elif p.c.free_of(self.n):
            limit = _size(p.main, self.x)
            self._geometric(p, limit)
        else:
            tested = self._test(p)
            if tested is None:
                return None
            limit = tested
        if found.rho is None or rational_value(found.rho) == 0:
            return self._whole(p, found, limit)
        if slope is None or any(s != self.x for s in p.base.free_symbols()):
            return self._through_function(p, found, limit)
        return self._interval(p, found, limit, (u, k, slope))

    def _prepare(self) -> None:
        """Sums inside the term worked out, and ``\\cos(n\\pi)`` as ``(-1)^n``."""
        a = self.series.expr
        if any(isinstance(e, Sum) for _, e in a.walk()):
            inner = solve_sums(a, self.ctx)
            if inner is not None and inner.result != a:
                self._rewrite("conv.inner", inner.result, inner.steps)
        self._rewrite("conv.signs", with_signs(self.series.expr, self.n))
        written = without_binomials(self.series.expr, self.n)
        self._rewrite("sum.binomial_polynomial", written, name="function-binomial-polynomial")

    def _rewrite(
        self, rule: str, after: Expr, children: tuple[Step, ...] = (), *, name: str | None = None
    ) -> None:
        if after != self.series.expr:
            self.go(rule, self.series.expr, after, message=name, children=children)
            self.series = replace(self.series, expr=after)

    def _geometric(self, p: Powers, limit: Expr) -> None:
        """``c\\,w^n``: no test is needed."""
        a = self.series.expr
        front = tidy_term(mul(p.front, p.c))
        written = Pow(p.main, self.n) if front == _ONE else mul(front, Pow(p.main, self.n))
        moving = [e for _, e in a.walk() if isinstance(e, Pow) and not e.exp.free_of(self.n)]
        if len(moving) > 1 or (p.ratio != _ONE and moving):
            self.go("conv.as_geometric", a, written)
        self.limit_text: dict[str, Param] = {"ratio": p.main, "limit": limit}
        self.test = "geometric"

    def _test(self, p: Powers) -> Expr | None:
        """The ratio test or the root test up to the limit ``L``."""
        n = self.n
        a = self.series.expr
        size = size_of(p.c, n)
        w = _size(p.main, self.x)
        root = nth_root(size, n) if _is_nth_power(p.c, n) else None
        if root is not None and p.front == _ONE:
            self.test = "root"
            part: Expr = root
            before: Expr = Root(Apply("abs", (a,)), n)
        else:
            self.test = "ratio"
            part, before = neighbour_quotient(size, n), Apply("abs", (Frac(next_term(a, n), a),))
        self.go(f"pow.{self.test}", before, _beside(part, w), {"a": a})
        if part.free_of(n):
            limit = tidy_term(mul(part, w))
        else:
            known = steps_to_limit(part, n, self.ctx, self.integrate)
            if known is None:
                self.steps.pop()
                return self._largest(p, w)
            value, steps = known
            limit = INF if value == INF else tidy_term(mul(value, w))
            if value == _ZERO:
                limit = _ZERO
            params = {"part": Limit(part, n, INF), "value": value, "size": w}
            message = "pow-limit-infinite" if value == INF else "pow-limit"
            goal = Limit(_beside(part, w), n, INF)
            self.go("pow.limit", goal, limit, params, message=message, children=tuple(steps))
        self.limit_text = {"limit": limit}
        return limit

    def _largest(self, p: Powers, w: Expr) -> Expr | None:
        """``(3 + 2(-1)^n)^n x^n``: the root has one limit for the even ``n`` and
        another one for the odd ones; the largest limit decides."""
        n = self.n
        size = period(p.c, n)
        if p.front != _ONE or not 1 < size <= MAX_CLASSES:
            return None
        rest = size_of(p.c, n)
        root = nth_root(rest, n) or Root(rest, n)
        self.test = "root"
        a = self.series.expr
        self.go("pow.root", Root(Apply("abs", (a,)), n), _beside(root, w), {"a": a})
        found: list[Num] = []
        for j in range(size):
            part = on_class(root, n, size, j)
            limit = sequence_limit(part, n)
            value = None if limit is None or limit[0] else number_expr(limit[1])
            if limit is None or value is None:
                return None
            found.append(limit[1])
            plain = _with_known_signs(part, n)
            known = None if plain.free_of(n) else steps_to_limit(plain, n, self.ctx, self.integrate)
            place = on_class(n, n, size, j)
            goal = Limit(_beside(part, w), n, INF)
            after = _ZERO if value == _ZERO else tidy_term(mul(value, w))
            kids = () if known is None else tuple(known[1])
            shown: dict[str, Param] = {"place": place, "value": after}
            self.go("pow.limit", goal, after, shown, message="pow-limit-class", children=kids)
        best = found[0]
        for v in found[1:]:
            if (v - best).sign() > 0:
                best = v
        if any((v - best).sign() for v in found):
            self.test = "largest"
        most = number_expr(best)
        assert most is not None
        limit_there = tidy_term(mul(most, w))
        self.limit_text = {"limit": limit_there}
        return limit_there

    def _gaps(self, p: Powers, e: Expr) -> Expr | None:
        """``\\sum c_n w^{e(n)}`` with exponents such as ``n^2``: the quotient of
        neighbouring terms has a power of ``|w|`` whose exponent grows."""
        n = self.n
        a = self.series.expr
        w = _size(p.main, self.x)
        part = neighbour_quotient(size_of(p.c, n), n)
        more = _difference(e, n)
        shown: dict[str, Param] = {"exponent": more, "part": part, "size": w}
        message = "pow-limit-exponent"
        before = Apply("abs", (Frac(next_term(a, n), a),))
        self.test = "gaps"
        self.go("pow.ratio", before, _beside(part, Pow(w, more)), {"a": a})
        if not part.free_of(n):
            known = steps_to_limit(part, n, self.ctx, self.integrate)
            if known is None:
                return None
            value, steps = known
            if value in (_ZERO, INF):
                if sequence_limit(Frac(Apply("ln", (part,)), more), n) != (0, ZERO):
                    return None
                message = "pow-limit-exponent-first"
            else:
                goal, kids = Limit(part, n, INF), tuple(steps)
                params: dict[str, Param] = {"value": value}
                self.go("pow.limit", goal, value, params, message="pow-limit-factor", children=kids)
        grows = steps_to_limit(more, n, self.ctx, self.integrate)
        kids = () if grows is None else tuple(grows[1])
        self.go("pow.limit", Limit(more, n, INF), INF, shown, message=message, children=kids)
        self.exponent = e
        self.limit_text = {"limit": w}
        return w

    def _bounded(self) -> Expr | None:
        """``\\frac{\\cos nx}{n^2}``: at most ``\\frac{1}{n^2}`` in size, whatever
        ``x`` is."""
        above = bound_for_all(self.series, self.x)
        if above is None or verdict(above, self.n) is not Verdict.ABSOLUTE:
            return None
        larger = replace(self.series, expr=above)
        d = solve_convergence(larger, self.ctx, self.integrate, self.limits)
        if d is None:
            return None
        a = self.series.expr
        waves = any(isinstance(e, Apply) and e.fn in ("sin", "cos") for _, e in a.walk())
        said = Le(Apply("abs", (a,)), above)
        message = "pow-bound-waves" if waves else "pow-bound"
        self.go("pow.bound", self.series, said, {"b": above}, message=message)
        self.steps += d.steps
        answer = answer_for(In(self.x, REALS), self.x, None)
        self.go("pow.all", self.goal, answer, {"b": above}, message="pow-all-compared")
        return answer

    # -- every number, or one -----------------------------------------------------------------
    def _whole(self, p: Powers, found: Reach, limit: Expr) -> Expr:
        statement = _solved(region(self.series, self.x), self.x, self.ctx)
        if statement is None:
            raise UndecidedError("the numbers x")
        answer = answer_for(statement, self.x, None)
        params: dict[str, Param] = {**self.limit_text, "limit": limit}
        if found.rho is None:
            where = "" if statement == In(self.x, REALS) else "-defined"
            name = f"pow-all-{self.test}{where}"
            self.go("pow.all", self.goal, answer, params, message=name)
        else:
            self.go("pow.center", self.goal, answer, {**params, "base": p.base, "where": statement})
        return answer

    # -- powers of a linear function --------------------------------------------------------------
    def _interval(
        self, p: Powers, found: Reach, limit: Expr, line: tuple[Expr, int, Expr]
    ) -> Expr | None:
        """``|\\alpha x + \\beta| < t``, then the two ends."""
        u, k, slope = line
        x = self.x
        assert found.rho is not None
        share = tidy_term(Frac(found.rho, _size(p.ratio, x)))
        reach_u = share if k == 1 else tidy_term(Root(share, Int(k)))
        chain = And((Lt(neg(reach_u), u), Lt(u, reach_u)))
        inside, steps = self._solve(chain)
        if inside is None:
            return None
        radius = tidy_term(Frac(reach_u, _size(slope, x)))
        params: dict[str, Param] = {
            **self.limit_text,
            "size": _bars(u, x),
            "most": reach_u,
            "R": radius,
        }
        start = Lt(limit, _ONE)
        first = rewrite_step("pow.bars", "pow-bars", start, chain, {**params, "x": x})
        kids = () if inside == chain else (first, *steps)
        message = f"pow-inside-{self.test}"
        self.go("pow.inside", start, inside, params, message=message, children=kids)
        assert isinstance(inside, And)
        low, high = inside.items[0], inside.items[1]
        assert isinstance(low, Lt)
        assert isinstance(high, Lt)
        ends: list[tuple[Expr, bool]] = []
        for v in (low.lhs, high.rhs):
            decided = self._end(p, v)
            if decided is None:
                return None
            ends.append((v, decided))
        whole = And(
            (
                (Le if ends[0][1] else Lt)(ends[0][0], x),
                (Le if ends[1][1] else Lt)(x, ends[1][0]),
            )
        )
        statement = self._with_singles(p, whole)
        answer = answer_for(statement, x, radius)
        kind = "pow-interval-geometric" if self.test == "geometric" else "pow-interval"
        self.go("pow.interval", self.goal, answer, {"where": statement}, message=kind)
        return answer

    def _end(self, p: Powers, v: Expr) -> bool | None:
        """The series at an end ``x = v``."""
        at: dict[Expr, Expr] = {self.x: v}
        if self.test == "geometric":
            return False  # the ratio is 1 or -1 there
        here = replace(self.series, expr=substitute(self.series.expr, at))
        w = tidy_term(substitute(p.main, at))
        term = _numbers(tidy_term(substitute(p.front, at)), w, p.c, self.n, self.exponent)
        message = "pow-end-gaps" if self.test == "gaps" else "pow-end"
        return self._decide(here, term, {"end": Eq(self.x, v)}, message)

    def _decide(self, here: Sum, term: Expr, params: dict[str, Param], message: str) -> bool | None:
        """Whether a series of numbers converges, with its steps."""
        plain = replace(here, expr=term)
        d = solve_convergence(plain, self.ctx, self.integrate, self.limits, brief=True)
        if d is None or not isinstance(d.result, Claim):
            return None
        kids: tuple[Step, ...] = d.steps
        if term != here.expr:
            tidied = rewrite_step(
                "conv.tidy", "conv-tidy", here.expr, term, {"n": self.n}, level=Level.MINOR
            )
            kids = (tidied, *kids)
        good = d.result.kind != "diverges"
        verb = "converges" if good else "diverges"
        shown: dict[str, Param] = {**params, "series": plain}
        self.go("pow.end", here, d.result, shown, message=f"{message}-{verb}", children=kids)
        return good

    def _with_singles(self, p: Powers, inside: Expr) -> Expr:
        """Zeros of the factor in front, where every term is 0, and numbers
        at which a term has no value."""
        own = region(self.series, self.x)
        singles = [s for s in _parts(own) if isinstance(s, (Eq, Ne)) and s.lhs == self.x]
        out = inside
        for s in singles:
            if isinstance(s, Eq) and _holds_for(out, self.x, s.rhs):
                continue
            wider = Or((out, s)) if isinstance(s, Eq) else And((out, s))
            before, after = statement_set(out, self.x), statement_set(wider, self.x)
            if after is None or before is None:
                raise UndecidedError("a set of numbers x")
            if before == after:
                continue
            answer = to_answer(after, self.x)
            out = inequality_form(answer, self.x) or answer
            point = Eq(self.x, s.rhs)
            params: dict[str, Param] = {"at": point, "h": p.front}
            if isinstance(s, Eq):
                term = substitute(self.series.expr, {self.x: s.rhs})
                here, zero = replace(self.series, expr=term), Claim("converges_absolutely", ())
                self.go("pow.single", here, zero, params, message="pow-single-zero")
            else:
                self.go("pow.single", self.goal, self.goal, params, message="pow-single-undefined")
        return out

    # -- powers of another function ----------------------------------------------------------------
    def _through_function(self, p: Powers, found: Reach, limit: Expr) -> Expr | None:
        """``-\\rho \\le g(x) < \\rho``: the ends first, then the numbers ``x``."""
        x, n = self.x, self.n
        g = p.base
        assert found.rho is not None
        most = tidy_term(Frac(found.rho, _size(p.ratio, x)))
        name = g.fn if isinstance(g, Apply) else ""
        if name in _BOUNDED and (number_sign(add(most, neg(_BOUNDED[name]))) or (0,))[0] > 0:
            answer = answer_for(In(x, REALS), x, None)
            params = {**self.limit_text, "g": g}
            self.go("pow.all", self.goal, answer, params, message=f"pow-all-bounded-{self.test}")
            return answer
        only_above = _is_never_negative(g, x)
        chain: Expr = Lt(g, most) if only_above else And((Lt(neg(most), g), Lt(g, most)))
        params = {**self.limit_text, "g": g, "most": most, "size": _bars(g, x)}
        place = "below" if only_above else "between"
        self.go("pow.inside", Lt(limit, _ONE), chain, params, message=f"pow-{place}-{self.test}")
        closed: list[bool] = []
        for v in (most,) if only_above else (neg(most), most):
            if self.test == "geometric":
                closed.append(False)
                continue
            if not self._is_reached(g, v):
                closed.append(False)
                continue
            w = tidy_term(mul(p.ratio, v))
            term = _numbers(_ONE, w, p.c, n, self.exponent)
            shown = mul(Pow(w, self.exponent), p.c) if w != _ONE else p.c
            here = replace(self.series, expr=shown)
            message = "pow-end-value-gaps" if self.test == "gaps" else "pow-end-value"
            good = self._decide(here, term, {"end": Eq(g, v)}, message)
            if good is None:
                return None
            closed.append(good)
        whole: Expr = (Le if closed[-1] else Lt)(g, most)
        if not only_above:
            whole = And(((Le if closed[0] else Lt)(neg(most), g), whole))
        inside, steps = self._solve(whole)
        if inside is None:
            inside = whole
        elif inside != whole:
            self.go("pow.solve", whole, inside, {"where": inside}, children=steps)
        statement = self._with_singles(p, inside)
        radius, extra = self._radius_with_letters(p, most)
        answer = answer_for(statement, x, radius)
        self.go("pow.region", self.goal, answer, {"where": statement}, conditions=extra)
        return answer

    def _radius_with_letters(self, p: Powers, most: Expr) -> tuple[Expr | None, tuple[Expr, ...]]:
        """``\\frac{1}{|a|}`` for ``-1 < ax < 1``, when ``a \\ne 0``."""
        u, k = as_power(p.base)
        slope = linear_in(u, self.x)
        if slope is None:
            return None, ()
        top = most if k == 1 else tidy_term(Root(most, Int(k)))
        radius = tidy_term(Frac(top, _size(slope, self.x)))
        numerator = slope.num if isinstance(slope, Frac) else slope
        free = numerator.free_symbols()
        return radius, (Ne(numerator, _ZERO),) if free else ()

    def _is_reached(self, g: Expr, v: Expr) -> bool:
        """``g(x) = v`` for some ``x``, as far as that can be told."""
        if isinstance(g, Pow) and (rational_value(g.exp) or 0) % 2 == 0:
            return number_sign(v) != (-1, True) and (number_sign(v) or (0,))[0] >= 0
        if isinstance(g, Apply) and g.fn in _BOUNDED:
            return True
        if _is_positive(g, self.x):
            return (number_sign(v) or (1,))[0] > 0
        q = read_polynomial(add(g, neg(v)), self.x)
        return q is None or poly.count_real_roots(q) > 0

    # -- inequalities ------------------------------------------------------------------------------
    def _solve(self, statement: Expr) -> tuple[Expr | None, tuple[Step, ...]]:
        """The statement solved for ``x``, written with inequality signs."""
        d = solve_inequality(statement, self.x, replace(self.ctx, variable=self.x))
        if d is None:
            return None, ()
        written = inequality_form(d.result, self.x)
        if written is None:
            return (d.result if d.result == In(self.x, REALS) else None), d.steps
        steps = d.steps
        if steps and steps[-1].before == written:
            steps = steps[:-1]
        elif written != d.result:
            last = rewrite_step(
                "pow.written", "pow-written", d.result, written, {}, level=Level.MINOR
            )
            steps = (*steps, last)
        return written, steps


# -- pieces -----------------------------------------------------------------------------------
def _solved(own: Expr, x: Sym, ctx: Context) -> Expr | None:
    """A statement such as ``2x - 1 = 0`` as ``x = \\frac{1}{2}``."""
    if isinstance(own, (Eq, And, Or)) and statement_set(own, x) is None:
        d = solve_inequality(own, x, replace(ctx, variable=x))
        if d is None:
            return None
        own = d.result
    if own == In(x, REALS):
        return own
    if isinstance(own, Ne):
        return own
    found = statement_set(own, x)
    if found is None:
        return own
    answer = to_answer(found, x)
    return answer if answer == In(x, REALS) else inequality_form(answer, x)


def _parts(e: Expr) -> list[Expr]:
    if isinstance(e, (And, Or)):
        return [s for i in e.items for s in _parts(i)]
    return [e]


def _numbers(front: Expr, w: Expr, c: Expr, n: Sym, exponent: Expr) -> Expr:
    """``front \\cdot w^{e(n)} c_n``, as a fraction when ``c_n`` is one."""
    term = tidy_term(mul(front, _nth(w, exponent), c))
    below = any(
        isinstance(e, Pow) and isinstance(e.exp, Neg) and not e.exp.free_of(n)
        for _, e in term.walk()
    )
    if not (below and isinstance(c, Frac)):
        return term
    return Frac(tidy_term(mul(front, c.num, _nth(w, exponent))), c.den)


def _holds_for(statement: Expr, x: Sym, v: Expr) -> bool:
    """``-1 < sx < 1`` holds for ``x = 0``, whatever ``s`` is."""
    found = []
    for e in _parts(statement):
        at = substitute(e, {x: v})
        if not isinstance(at, (Lt, Le)):
            return False
        gap = number_sign(tidy_term(sub(at.rhs, at.lhs)))
        found.append(gap is not None and (gap[0] > 0 or (isinstance(at, Le) and gap == (0, False))))
    return isinstance(statement, And) and all(found)


def _with_known_signs(e: Expr, n: Sym) -> Expr:
    """``3 + 2(-1)^{2n}`` as 5."""

    def written(a: Expr) -> Expr:
        if isinstance(a, Pow) and rational_value(a.base) == -1:
            p = read_polynomial(a.exp, n)
            if p and all(c.denominator == 1 for c in p) and all(c % 2 == 0 for c in p[1:]):
                return Int(-1 if p[0] % 2 else 1)
        kids = a.children()
        new = tuple(written(c) for c in kids)
        return a if new == kids else a.rebuild(new)

    return tidy_term(written(e))


def _nth(w: Expr, k: Expr) -> Expr:
    return _ONE if w == _ONE else Pow(w, k)


def _difference(e: Expr, n: Sym) -> Expr:
    """``e(n+1) - e(n)``: ``2n + 1`` for ``n^2``, and ``n \\cdot n!`` for
    ``n!``."""
    after = next_term(e, n)
    if read_polynomial(e, n) is not None:
        return normalize(add(after, neg(e)), _EXPANDED)
    return tidy_term(mul(tidy_term(Frac(add(after, neg(e)), e)), e))


def _is_nth_power(c: Expr, n: Sym) -> bool:
    """``n`` stands in the base and in the exponent of a power, and there is
    no factorial."""
    if any(isinstance(e, Apply) and e.fn in ("factorial", "binomial") for _, e in c.walk()):
        return False
    powers = [e for _, e in c.walk() if isinstance(e, Pow) and not e.exp.free_of(n)]
    return any(not e.base.free_of(n) for e in powers)


def _beside(part: Expr, w: Expr) -> Expr:
    """``\\frac{n}{n+1}\\,|x|``."""
    return w if part == _ONE else mul(part, w)


def _is_positive(e: Expr, x: Sym) -> bool:
    """``e^{-x}``, ``1 + x^2``: positive for every ``x``."""
    v = rational_value(e)
    if v is not None:
        return v > 0
    if e.free_of(x):
        return not e.free_symbols() and (number_sign(e) or (0,))[0] > 0
    if isinstance(e, (Mul, Frac)):
        return all(_is_positive(c, x) for c in e.children())
    if isinstance(e, Pow):
        return _is_positive(e.base, x)
    if isinstance(e, Apply):
        return e.fn in ("exp", "cosh")
    q = read_polynomial(e, x)
    return q is not None and bool(q) and poly.count_real_roots(q) == 0 and q[-1] > 0


def _is_never_negative(e: Expr, x: Sym) -> bool:
    """``\\sqrt{x}``, ``|x|``, ``x^2 e^{-x}``."""
    if isinstance(e, (Mul, Frac)):
        return all(_is_never_negative(c, x) for c in e.children())
    if isinstance(e, Root):
        return (rational_value(e.index) or 1) % 2 == 0
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        even = k is not None and (k.numerator % 2 == 0 or k.denominator % 2 == 0)
        return even or _is_never_negative(e.base, x)
    if isinstance(e, Apply) and e.fn == "abs":
        return True
    return _is_positive(e, x)


def _size(e: Expr, x: Sym) -> Expr:
    """``|e|`` with the bars only where they are needed."""
    if isinstance(e, Neg):
        return _size(e.arg, x)
    if isinstance(e, Mul):
        return mul(*(_size(f, x) for f in e.factors))
    if isinstance(e, Frac):
        return Frac(_size(e.num, x), _size(e.den, x))
    v = rational_value(e)
    if v is not None:
        return num(abs(v))
    if isinstance(e, Pow):
        k = rational_value(e.exp)
        if k is not None and k.denominator == 1 and k % 2 == 0:
            return e
        if k is not None and k.denominator == 1:
            return Pow(_size(e.base, x), e.exp)
    even = isinstance(e, Root) and (rational_value(e.index) or 1) % 2 == 0
    if even or _is_positive(e, x):
        return e
    return _bars(e, x)


def _bars(e: Expr, x: Sym) -> Expr:
    """``|e|``, written with ``x`` in front: ``|x - 3|`` for ``3 - x``."""
    del x
    if isinstance(e, Neg):
        e = e.arg
    return Apply("abs", (e,))


__all__ = ["answer_for", "solve_region"]
