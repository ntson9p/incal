"""The compiled Rubi subset: rule dispatch, right-side evaluation with Rubi's
utility functions, and a recursive integrator that records every rule
application as an incal step.

Pipeline for one integral (incal IR in, incal IR + steps out):

1. :func:`from_ir` — the integrand into kernel form (:mod:`kernel`);
2. :meth:`Integrator.integrate` — the rules in Rubi's load order; the first
   rule whose pattern matches and whose condition holds is applied (as in
   Mathematica); its right side is evaluated with the bindings, leaving the
   inner ``Int[…]`` and ``Subst[Int[…], x, v]`` inert; each inner integral is
   solved the same way;
3. :func:`to_ir` — every rule application becomes an incal ``Step``
   (``∫u dx = rhs`` with the inner integrals as ``Integral``/``At`` nodes),
   checked by :func:`incal.verify.verify_step`.

Guards that Rubi decides by *syntactic* positivity (``PosQ[a]`` is true for
a symbol ``a``) are recorded as assumptions (``a > 0``) and attached to the
step as ``conditions_added``.
"""

from __future__ import annotations

import itertools
import time
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction

import kernel as K
from kernel import (
    MONE,
    ONE,
    ZERO,
    F,
    div,
    free_of,
    is_int,
    is_num,
    neg,
    plus,
    power,
    reval,
    sub,
    times,
)
from matcher import Bindings, Matcher
from mma import Ex, Str
from ruleset import Rule, show

TRUE, FALSE = "True", "False"


class RuleFail(Exception):
    """A condition on the right side is false: try the next match/rule."""


class Missing(Exception):
    """A utility function this spike does not implement."""

    def __init__(self, name: str) -> None:
        super().__init__(name)
        self.name = name


class NoAnswer(Exception):
    """Rubi gives up (``Unintegrable``), a time or depth limit, or an
    answer with no IR form."""


def _bool(v: bool) -> str:
    return TRUE if v else FALSE


# -- Rubi function names known to be utilities (for "missing" accounting) ---------------
_INERT_MATH = {
    "Log", "ArcTan", "ArcTanh", "ArcSin", "ArcSinh", "ArcCos", "ArcCosh", "ArcCot", "ArcCoth",
    "Sin", "Cos", "Tan", "Cot", "Sec", "Csc", "Sinh", "Cosh", "Tanh", "Coth", "Sech", "Csch",
    "Hypergeometric2F1", "AppellF1", "EllipticF", "EllipticE", "EllipticPi", "Gamma", "Erf",
    "Erfi", "PolyLog", "ExpIntegralEi", "Abs", "Sign", "Int", "Factorial", "Derivative",
}


@dataclass
class Assumption:
    expr: object  # kernel form
    sign: str  # ">" or "<"


@dataclass
class Solved:
    """One rule application and the solutions of the integrals it leaves."""

    rule: Rule
    integrand: object
    x: str
    rhs: object  # with inert Int / Subst
    children: list[tuple[str, object, Solved]]  # ("int"|"subst", subst point or None, solution)
    result: object
    assumptions: list[Assumption]


@dataclass
class Stats:
    rule_uses: Counter[str] = field(default_factory=Counter)
    missing: Counter[str] = field(default_factory=Counter)
    attempts: int = 0


class Integrator:
    MAX_DEPTH = 60
    MAX_APPLICATIONS = 400

    def __init__(self, rules: list[Rule], helpers: dict[str, list[tuple[object, object]]], seconds: float = 20.0) -> None:
        self.rules = rules
        self.helpers = helpers  # DownValues of helper functions defined in the rule files
        self.matcher = Matcher(self._check)
        self.stats = Stats()
        self.assumptions: list[Assumption] = []
        self.applications = 0
        self.deadline = time.monotonic() + seconds
        self.seconds = seconds
        self._fresh = itertools.count(1)
        self._cache: dict[tuple[object, str], Solved] = {}
        self._env: dict[str, object] = {}
        self.x = "x"

    # -- top level ----------------------------------------------------------------------
    def integrate(self, u: object, x: str, depth: int = 0) -> Solved:
        if depth > self.MAX_DEPTH:
            raise NoAnswer("depth limit")
        if time.monotonic() > self.deadline:
            raise NoAnswer("time limit")
        key = (u, x)
        if key in self._cache:
            return self._cache[key]
        self.applications += 1
        if self.applications > self.MAX_APPLICATIONS:
            raise NoAnswer("too many rule applications")
        for rule in self.rules:
            mark = len(self.assumptions)
            for b0 in self.matcher.match(rule.var, x, {}):
                for b in self.matcher.match(rule.lhs, u, b0):
                    self.stats.attempts += 1
                    old_x = self.x
                    self.x = x
                    try:
                        rhs = self.ev(rule.rhs, b)
                    except RuleFail:
                        del self.assumptions[mark:]
                        continue
                    except Missing as m:
                        self.stats.missing[m.name] += 1
                        del self.assumptions[mark:]
                        continue
                    except (K.Indeterminate, ZeroDivisionError):
                        del self.assumptions[mark:]
                        continue
                    finally:
                        self.x = old_x
                    if rhs == Ex("Int", (u, x)):
                        del self.assumptions[mark:]
                        continue  # a rule that changes nothing
                    self.stats.rule_uses[rule.id] += 1
                    solved = self._finish(rule, u, x, rhs, self.assumptions[mark:], depth)
                    self._cache[key] = solved
                    return solved
        raise NoAnswer(f"no rule for {show(u)}")

    def _finish(self, rule: Rule, u: object, x: str, rhs: object, assumptions: list[Assumption], depth: int) -> Solved:
        children: list[tuple[str, object, Solved]] = []
        results: dict[object, object] = {}
        for node in _inert_integrals(rhs):
            if node in results:
                continue
            if node.h == "Int":
                g, y = node.args
                s = self.integrate(g, y, depth + 1)  # type: ignore[arg-type]
                children.append(("int", None, s))
                results[node] = s.result
            else:  # Subst[Int[g, y], y, v]
                inner, y, v = node.args
                assert isinstance(inner, Ex) and inner.h == "Int"
                g, y2 = inner.args
                s = self.integrate(g, y2, depth + 1)  # type: ignore[arg-type]
                children.append(("subst", v, s))
                results[node] = self.subst(s.result, y, v)
        result = reval(K.replace_all(rhs, results)) if results else rhs
        return Solved(rule, u, x, rhs, children, result, list(assumptions))

    def subst(self, u: object, y: object, v: object) -> object:
        return reval(K.replace_all(u, {y: v}))

    # -- conditions in patterns -------------------------------------------------------
    def _check(self, cond: object, b: Bindings) -> bool:
        try:
            return self.ev(cond, b) == TRUE
        except RuleFail:
            return False

    # -- evaluation of right sides ------------------------------------------------------
    def ev(self, e: object, env: dict[str, object]) -> object:
        if isinstance(e, Fraction) or isinstance(e, Str):
            return e
        if isinstance(e, str):
            if e in env:
                return env[e]
            return e
        assert isinstance(e, Ex)
        h = e.h
        if not isinstance(h, str):
            hv = self.ev(h, env)
            return Ex(hv, tuple(self.ev(a, env) for a in e.args))
        special = _SPECIAL.get(h)
        if special is not None:
            return special(self, e.args, env)
        args = tuple(self.ev(a, env) for a in e.args)
        return self.call(h, args)

    def call(self, h: str, args: tuple[object, ...]) -> object:
        if h in ("Plus", "Times", "Power"):
            return K.apply(h, args)
        fn = UTIL.get(h)
        if fn is not None:
            return fn(self, *args)
        if h in self.helpers:
            return self._helper(h, args)
        kb = K.BUILTINS.get(h)
        if kb is not None:
            out = kb(*args)
            return Ex(h, args) if out is NotImplemented else out
        if h in _INERT_MATH or h == "List":
            return Ex(h, args)
        raise Missing(h)

    def _helper(self, h: str, args: tuple[object, ...]) -> object:
        e = Ex(h, args)
        for lhs, rhs in self.helpers[h]:
            for b in self.matcher.match(lhs, e, {}):
                try:
                    return self.ev(rhs, b)
                except RuleFail:
                    continue
        return Ex(h, args)

    def fresh(self, base: str) -> str:
        return f"{base}${next(self._fresh)}"


def _inert_integrals(e: object) -> Iterator[Ex]:
    """Inner ``Int`` and ``Subst[Int…]`` nodes, left to right, outermost first."""
    if isinstance(e, Ex):
        if e.h == "Int":
            yield e
            return
        if e.h == "Subst" and isinstance(e.args[0], Ex) and _has_int(e.args[0]):
            yield e
            return
        for a in e.args:
            yield from _inert_integrals(a)


def _has_int(e: object) -> bool:
    if isinstance(e, Ex):
        return e.h == "Int" or any(_has_int(a) for a in e.args)
    return False


# -- special forms (arguments held) ------------------------------------------------------
def _with(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    decls, body = args
    assert isinstance(decls, Ex) and decls.h == "List"
    new = dict(env)
    for d in decls.args:
        assert isinstance(d, Ex) and d.h == "Set"
        name, value = d.args
        new[name] = it.ev(value, env)  # type: ignore[index]
    return it.ev(body, new)


def _module(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    decls, body = args
    assert isinstance(decls, Ex) and decls.h == "List"
    new = dict(env)
    for d in decls.args:
        if isinstance(d, Ex) and d.h == "Set":
            name, value = d.args
            new[name] = it.ev(value, env)  # type: ignore[index]
        else:
            new[d] = it.fresh(str(d))  # type: ignore[index]
    return it.ev(body, new)


def _compound(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    out: object = "Null"
    for a in args:
        if isinstance(a, Ex) and a.h == "Set":
            name, value = a.args
            env[name] = it.ev(value, env)  # type: ignore[index]
            out = env[name]  # type: ignore[index]
        else:
            out = it.ev(a, env)
    return out


def _if(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    c = it.ev(args[0], env)
    if c == TRUE:
        return it.ev(args[1], env)
    if c == FALSE:
        return it.ev(args[2], env) if len(args) > 2 else "Null"
    if len(args) > 3:
        return it.ev(args[3], env)
    raise Missing("If[undecided]")


def _and(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    for a in args:
        if it.ev(a, env) != TRUE:
            return FALSE
    return TRUE


def _or(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    for a in args:
        if it.ev(a, env) == TRUE:
            return TRUE
    return FALSE


def _not(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    v = it.ev(args[0], env)
    if v == TRUE:
        return FALSE
    if v == FALSE:
        return TRUE
    return FALSE  # undecided: a condition that is not True fails


def _condition(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    body, test = args
    if it.ev(test, env) != TRUE:
        raise RuleFail
    return it.ev(body, env)


def _matchq(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    u = it.ev(args[0], env)
    pat = _close_pattern(args[1], env)
    for _ in it.matcher.match(pat, u, {}):
        return TRUE
    return FALSE


def _close_pattern(p: object, env: dict[str, object]) -> object:
    """Replace the free (non-pattern) symbols of a pattern by their values
    (and evaluate it, as Mathematica does)."""
    names = _pattern_names(p)
    return reval(_close(p, {k: v for k, v in env.items() if k not in names}))


def _pattern_names(p: object, out: set[str] | None = None) -> set[str]:
    out = set() if out is None else out
    if isinstance(p, Ex):
        if p.h == "Pattern":
            out.add(p.args[0])  # type: ignore[arg-type]
        for a in p.args:
            _pattern_names(a, out)
    return out


def _close(p: object, env: dict[str, object]) -> object:
    if isinstance(p, str):
        return env.get(p, p)
    if isinstance(p, Ex):
        if p.h == "Pattern":
            return Ex("Pattern", (p.args[0], _close(p.args[1], env)))
        return Ex(_close(p.h, env), tuple(_close(a, env) for a in p.args))
    return p


def _rule_hold(it: Integrator, args: tuple[object, ...], env: dict[str, object]) -> object:
    return Ex("Rule", tuple(it.ev(a, env) for a in args))


_SPECIAL = {
    "With": _with,
    "Module": _module,
    "Block": _module,
    "CompoundExpression": _compound,
    "If": _if,
    "And": _and,
    "Or": _or,
    "Not": _not,
    "Condition": _condition,
    "MatchQ": _matchq,
}


# -- polynomials in x with kernel coefficients ------------------------------------------------
def expand(e: object) -> object:
    """Distribute products over sums and multiply out positive integer
    powers of sums (Mathematica's Expand)."""
    if isinstance(e, Ex):
        if e.h == "Plus":
            return plus(*(expand(a) for a in e.args))
        if e.h == "Times":
            parts = [expand(a) for a in e.args]
            out: list[object] = [ONE]
            for p in parts:
                terms = p.args if isinstance(p, Ex) and p.h == "Plus" else (p,)
                if len(out) * len(terms) > 400:
                    raise Missing("Expand[too large]")
                out = [times(a, t) for a in out for t in terms]
            return plus(*out)
        if e.h == "Power":
            b, n = e.args
            if is_int(n) and n > 1 and isinstance(b, Ex) and b.h == "Plus":  # type: ignore[operator]
                if int(n) * len(b.args) > 60:  # type: ignore[arg-type]
                    raise Missing("Expand[too large]")
                eb = expand(b)
                acc: object = ONE
                for _ in range(int(n)):  # type: ignore[arg-type]
                    acc = _mul_sums(acc, eb)
                return acc
            if is_int(n) and n < -1 and isinstance(b, Ex) and b.h == "Plus":  # type: ignore[operator]
                return e
            return power(expand(b), n)
    return e


def _mul_sums(p: object, q: object) -> object:
    ps = p.args if isinstance(p, Ex) and p.h == "Plus" else (p,)
    qs = q.args if isinstance(q, Ex) and q.h == "Plus" else (q,)
    if len(ps) * len(qs) > 400:
        raise Missing("Expand[too large]")
    return plus(*(expand(times(a, b)) for a in ps for b in qs))


def poly_coeffs(u: object, x: str) -> list[object] | None:
    """Coefficients (ascending) of ``u`` as a polynomial in ``x``."""
    if free_of(u, x):
        return [u]
    try:
        eu = expand(u)
    except Missing:
        return None
    terms = eu.args if isinstance(eu, Ex) and eu.h == "Plus" else (eu,)
    coeffs: dict[int, list[object]] = {}
    for t in terms:
        factors = t.args if isinstance(t, Ex) and t.h == "Times" else (t,)
        k = 0
        rest: list[object] = []
        for f in factors:
            if f == x:
                k += 1
            elif isinstance(f, Ex) and f.h == "Power" and f.args[0] == x and is_int(f.args[1]) and f.args[1] > 0:  # type: ignore[operator]
                k += int(f.args[1])  # type: ignore[arg-type]
            elif free_of(f, x):
                rest.append(f)
            else:
                return None
        coeffs.setdefault(k, []).append(times(*rest))
    n = max(coeffs)
    out = [plus(*coeffs.get(i, [ZERO])) for i in range(n + 1)]
    while len(out) > 1 and K.possible_zero(out[-1]):
        out.pop()
    return out


def from_coeffs(cs: list[object], x: str) -> object:
    return plus(*(times(c, power(x, F(i))) for i, c in enumerate(cs)))


# -- ExpandIntegrand: polynomials times a linear power, and partial fractions ------------------
def _linear(u: object, x: str) -> tuple[object, object] | None:
    cs = poly_coeffs(u, x)
    if cs is None or len(cs) != 2:
        return None
    return cs[0], cs[1]


def _series_inverse_power(A: object, B: object, k: int, order: int) -> list[object]:
    """Taylor coefficients of ``(A + B t)^(-k)`` up to ``t^(order-1)``."""
    out = []
    for s in range(order):
        binom = Fraction(1)
        for i in range(s):
            binom *= Fraction(-k - i, i + 1)
        out.append(times(binom, power(A, F(-k - s)), power(B, F(s)) if s else ONE))
    return out


def _series_mul(a: list[object], b: list[object], order: int) -> list[object]:
    out = []
    for s in range(order):
        out.append(plus(*(times(a[i], b[s - i]) for i in range(s + 1) if i < len(a) and s - i < len(b))))
    return out


def _poly_shift(cs: list[object], r: object, order: int) -> list[object]:
    """Coefficients in ``t`` of ``P(r + t)`` (up to ``t^(order-1)``)."""
    out = []
    n = len(cs)
    for s in range(min(order, n)):
        terms = []
        for i in range(s, n):
            binom = Fraction(1)
            for j in range(s):
                binom *= Fraction(i - j, j + 1)
            terms.append(times(binom, cs[i], power(r, F(i - s)) if i != s else ONE))
        out.append(plus(*terms))
    while len(out) < order:
        out.append(ZERO)
    return out


def _poly_divmod(n: list[object], d: list[object]) -> tuple[list[object], list[object]]:
    n = list(n)
    q = [ZERO] * max(1, len(n) - len(d) + 1)
    lead = d[-1]
    while len(n) >= len(d) and any(not K.possible_zero(c) for c in n):
        k = len(n) - len(d)
        c = div(n[-1], lead)
        q[k] = plus(q[k], c)
        for i, dc in enumerate(d):
            n[i + k] = sub(n[i + k], times(c, dc))
        n.pop()
    return q, n


def expand_integrand(u: object, x: str) -> object:
    """Rubi's ExpandIntegrand for the products of the linear sections:
    ``P(x) L^n`` (expanded in powers of ``L``), rational functions with
    linear factors (partial fractions), ``x^m P(x)``, polynomials."""
    factors = u.args if isinstance(u, Ex) and u.h == "Times" else (u,)
    const: list[object] = []
    poly: list[object] = []
    dens: list[tuple[object, object, int]] = []  # (a, b, k): (a + b x)^-k
    frac_pow: tuple[object, object, object] | None = None  # (a, b, n)
    for f in factors:
        if free_of(f, x):
            const.append(f)
            continue
        base, n = (f.args[0], f.args[1]) if isinstance(f, Ex) and f.h == "Power" else (f, ONE)
        if is_int(n) and n > 0:  # type: ignore[operator]
            poly.append(f)
            continue
        lin = _linear(base, x)
        if lin is None:
            raise Missing("ExpandIntegrand[general]")
        if is_int(n):
            dens.append((lin[0], lin[1], -int(n)))  # type: ignore[arg-type]
        else:
            if frac_pow is not None:
                raise Missing("ExpandIntegrand[two fractional powers]")
            frac_pow = (lin[0], lin[1], n)
    c = times(*const)
    pc = poly_coeffs(times(*poly), x) if poly else [ONE]
    if pc is None:
        raise Missing("ExpandIntegrand[non-polynomial]")
    terms: list[object] = []
    if dens:
        # merge equal linear factors
        merged: list[tuple[object, object, int]] = []
        for a, b, k in dens:
            for i, (a2, b2, k2) in enumerate(merged):
                if K.possible_zero(sub(times(a, b2), times(a2, b))):
                    ratio = div(b, b2)
                    c = times(c, power(ratio, F(-k)))
                    merged[i] = (a2, b2, k2 + k)
                    break
            else:
                merged.append((a, b, k))
        # denominator polynomial
        dpoly: list[object] = [ONE]
        for a, b, k in merged:
            for _ in range(k):
                dpoly = [plus(*(times(dpoly[i], [a, b][j - i]) for i in range(len(dpoly)) if 0 <= j - i <= 1)) for j in range(len(dpoly) + 1)]
        q: list[object] = []
        if len(pc) >= len(dpoly):
            q, _ = _poly_divmod(pc, dpoly)
        for i, (a, b, k) in enumerate(merged):
            r = neg(div(a, b))
            g = _poly_shift(pc, r, k)
            for j, (a2, b2, k2) in enumerate(merged):
                if j == i:
                    continue
                A = plus(a2, times(b2, r))
                g = _series_mul(g, _series_inverse_power(A, b2, k2, k), k)
            for s in range(k):
                coef = times(g[s], power(b, F(-s)))
                terms.append((coef, (a, b), k - s))
        out = [times(c, q_i, power(x, F(i))) for i, q_i in enumerate(q)]
        for coef, (a, b), j in terms:  # type: ignore[misc]
            out.append(times(c, coef, power(plus(a, times(b, x)), F(-j))))
        if frac_pow is not None:
            a, b, n = frac_pow
            L = plus(a, times(b, x))
            out = [_times_power(t, L, n, x) for t in out]
        return plus(*out)
    if frac_pow is not None:
        a, b, n = frac_pow
        # P(x) in powers of L = a + b x:  x = (L - a)/b  (also for a = 0:
        # (b x)^n x^i = b^-i (b x)^(n+i), never b^n x^n)
        Ls = "L$"
        xs = plus(times(Ls, power(b, MONE)), neg(div(a, b)))
        pl = poly_coeffs(K.replace_all(from_coeffs(pc, x), {x: xs}), Ls)
        if pl is None:
            raise Missing("ExpandIntegrand[shift]")
        L = plus(a, times(b, x))
        return plus(*(times(c, ci, power(L, plus(n, F(i)))) for i, ci in enumerate(pl)))
    return plus(*(times(c, ci, power(x, F(i))) for i, ci in enumerate(pc)))


def _times_power(t: object, L: object, n: object, x: str) -> object:
    return times(t, power(L, n))


# -- utilities ----------------------------------------------------------------------------
UTIL: dict[str, object] = {}


def util(*names: str):  # type: ignore[no-untyped-def]
    def deco(fn):  # type: ignore[no-untyped-def]
        for n in names:
            UTIL[n] = fn
        return fn

    return deco


def _items(u: object) -> tuple[object, ...]:
    return u.args if isinstance(u, Ex) and u.h == "List" else (u,)


@util("FreeQ")
def _freeq(it: Integrator, u: object, x: object) -> str:
    return _bool(all(free_of(a, x) for a in _items(u)))


@util("EqQ")
def _eqq(it: Integrator, u: object, v: object) -> str:
    return _bool(K.possible_zero(sub(u, v)))


@util("NeQ")
def _neq(it: Integrator, u: object, v: object) -> str:
    return _bool(not K.possible_zero(sub(u, v)))


@util("IntegerQ")
def _integerq(it: Integrator, *u: object) -> str:
    return _bool(all(is_int(a) for a in u))


@util("IntegersQ")
def _integersq(it: Integrator, *u: object) -> str:
    return _bool(all(is_int(a) for a in u))


@util("RationalQ")
def _rationalq(it: Integrator, *u: object) -> str:
    return _bool(all(is_num(a) for a in u))


@util("FractionQ")
def _fractionq(it: Integrator, *u: object) -> str:
    return _bool(all(is_num(a) and not is_int(a) for a in u))


def _cmp(op: str):  # type: ignore[no-untyped-def]
    def fn(it: Integrator, *args: object) -> str:
        vals = [K.real_value(a) for a in args]
        if any(v is None for v in vals):
            return FALSE
        ok = all(
            {"Gt": a > b, "Lt": a < b, "Ge": a >= b, "Le": a <= b}[op]  # type: ignore[operator]
            for a, b in zip(vals, vals[1:])
        )
        return _bool(ok)

    return fn


for _op in ("Gt", "Lt", "Ge", "Le"):
    UTIL[f"{_op}Q"] = _cmp(_op)


def _icmp(op: str):  # type: ignore[no-untyped-def]
    def fn(it: Integrator, u: object, n: object) -> str:
        if not is_int(u) or not is_num(n):
            return FALSE
        return _bool({"Gt": u > n, "Lt": u < n, "Ge": u >= n, "Le": u <= n}[op])  # type: ignore[operator]

    return fn


for _op in ("Gt", "Lt", "Ge", "Le"):
    UTIL[f"I{_op}Q"] = _icmp(_op)


def _pos_aux(u: object) -> bool | None:
    """Rubi's PosAux; ``None`` where the answer rests on syntactic
    positivity of a symbol (an assumption)."""
    v = K.real_value(u)
    if v is not None:
        return v > 0
    if K.is_numeric(u):
        try:
            import mpmath

            z = K.nvalue(u)
            re = mpmath.re(z)
            return bool(re > 0) if abs(re) > 1e-30 else bool(mpmath.im(z) > 0)
        except (ValueError, ZeroDivisionError):
            return None
    if isinstance(u, Ex) and u.h == "Power":
        b, n = u.args
        if is_int(n):
            return True if int(n) % 2 == 0 else _pos_aux(b)  # type: ignore[arg-type]
        return True
    if isinstance(u, Ex) and u.h == "Times":
        first = _pos_aux(u.args[0])
        rest = _pos_aux(times(*u.args[1:]))
        if first is None or rest is None:
            f2 = True if first is None else first
            r2 = True if rest is None else rest
            return f2 == r2
        return first == rest
    if isinstance(u, Ex) and u.h == "Plus":
        return _pos_aux(u.args[0])
    return None


def _posq_value(u: object) -> bool:
    v = _pos_aux(u)
    return True if v is None else v


@util("PosQ")
def _posq(it: Integrator, u: object) -> str:
    v = _posq_value(u)
    if not K.is_numeric(u):
        it.assumptions.append(Assumption(u, ">" if v else "<"))
    return _bool(v)


@util("NegQ")
def _negq(it: Integrator, u: object) -> str:
    v = (not _posq_value(u)) and not K.possible_zero(u)
    if not K.is_numeric(u):
        it.assumptions.append(Assumption(u, "<" if v else ">"))
    return _bool(v)


@util("SumQ")
def _sumq(it: Integrator, u: object) -> str:
    return _bool(isinstance(u, Ex) and u.h == "Plus")


@util("ProductQ")
def _productq(it: Integrator, u: object) -> str:
    return _bool(isinstance(u, Ex) and u.h == "Times")


@util("PowerQ")
def _powerq(it: Integrator, u: object) -> str:
    return _bool(isinstance(u, Ex) and u.h == "Power")


@util("AtomQ")
def _atomq(it: Integrator, u: object) -> str:
    return _bool(not isinstance(u, Ex))


@util("FalseQ")
def _falseq(it: Integrator, u: object) -> str:
    return _bool(u == FALSE)


@util("TrueQ")
def _trueq(it: Integrator, u: object) -> str:
    return _bool(u == TRUE)


@util("PolyQ", "PolynomialQ")
def _polyq(it: Integrator, u: object, x: object, n: object = None) -> str:
    if isinstance(x, Ex):
        raise Missing("PolyQ[u, x^n]")
    cs = poly_coeffs(u, x)  # type: ignore[arg-type]
    if cs is None:
        return FALSE
    if n is None:
        return TRUE
    return _bool(len(cs) - 1 == n)


@util("LinearQ")
def _linearq(it: Integrator, u: object, x: object) -> str:
    for a in _items(u):
        cs = poly_coeffs(a, x)  # type: ignore[arg-type]
        if cs is None or len(cs) != 2:
            return FALSE
    return TRUE


@util("LinearMatchQ")
def _linearmatchq(it: Integrator, u: object, x: object) -> str:
    for a in _items(u):
        ok = False
        terms = a.args if isinstance(a, Ex) and a.h == "Plus" else (a,)
        if len(terms) <= 2 and _linearq(it, a, x) == TRUE:
            ok = all(free_of(t, x) or t == x or (isinstance(t, Ex) and t.h == "Times" and x in t.args and free_of(times(*(f for f in t.args if f != x)), x)) for t in terms)
        if not ok:
            return FALSE
    return TRUE


@util("LinearPairQ")
def _linearpairq(it: Integrator, u: object, v: object, x: object) -> str:
    cu, cv = poly_coeffs(u, x), poly_coeffs(v, x)  # type: ignore[arg-type]
    if cu is None or cv is None or len(cu) != 2 or len(cv) != 2 or u == x:
        return FALSE
    return _bool(K.possible_zero(sub(times(cu[0], cv[1]), times(cu[1], cv[0]))))


@util("Coefficient", "Coeff")
def _coeff(it: Integrator, u: object, x: object, n: object = ONE) -> object:
    cs = poly_coeffs(u, x)  # type: ignore[arg-type]
    if cs is None or not is_int(n):
        raise Missing("Coefficient[non-polynomial]")
    k = int(n)  # type: ignore[arg-type]
    return cs[k] if k < len(cs) else ZERO


@util("Expon")
def _expon(it: Integrator, u: object, x: object) -> object:
    cs = poly_coeffs(u, x)  # type: ignore[arg-type]
    if cs is None:
        raise Missing("Expon[non-polynomial]")
    return F(len(cs) - 1)


def _num_den(u: object) -> tuple[object, object]:
    if is_num(u):
        return F(u.numerator), F(u.denominator)  # type: ignore[union-attr]
    factors = u.args if isinstance(u, Ex) and u.h == "Times" else (u,)
    num: list[object] = []
    den: list[object] = []
    for f in factors:
        if is_num(f):
            num.append(F(f.numerator))  # type: ignore[union-attr]
            den.append(F(f.denominator))  # type: ignore[union-attr]
        elif isinstance(f, Ex) and f.h == "Power" and is_num(f.args[1]) and f.args[1] < 0:  # type: ignore[operator]
            den.append(power(f.args[0], neg(f.args[1])))
        else:
            num.append(f)
    return times(*num), times(*den)


@util("Numerator", "Numer")
def _numerator(it: Integrator, u: object) -> object:
    return _num_den(u)[0]


@util("Denominator", "Denom")
def _denominator(it: Integrator, u: object) -> object:
    return _num_den(u)[1]


def _frac_int(u: object, n: Fraction, frac: bool) -> object:
    if isinstance(u, Ex) and u.h == "Times" and is_num(u.args[0]):
        return _frac_int(times(*u.args[1:]), n * u.args[0], frac)  # type: ignore[operator]
    if is_num(u):
        v = n * u  # type: ignore[operator]
        ip = F(int(v))  # truncation toward zero: IntegerPart
        return v - ip if frac else ip
    if isinstance(u, Ex) and u.h == "Plus":
        return plus(*(_frac_int(a, n, frac) for a in u.args))
    return times(n, u) if frac else ZERO


@util("FracPart")
def _fracpart(it: Integrator, u: object, n: object = ONE) -> object:
    return _frac_int(u, n, True)  # type: ignore[arg-type]


@util("IntPart")
def _intpart(it: Integrator, u: object, n: object = ONE) -> object:
    return _frac_int(u, n, False)  # type: ignore[arg-type]


@util("FractionalPart")
def _fractionalpart(it: Integrator, u: object) -> object:
    if not is_num(u):
        raise Missing("FractionalPart[symbolic]")
    return u - F(int(u))  # type: ignore[operator]


@util("IntegerPart")
def _integerpart(it: Integrator, u: object) -> object:
    if not is_num(u):
        raise Missing("IntegerPart[symbolic]")
    return F(int(u))  # type: ignore[arg-type]


@util("GCD")
def _gcd(it: Integrator, *u: object) -> object:
    import math

    if all(is_int(a) for a in u):
        return F(math.gcd(*(int(a) for a in u)))  # type: ignore[arg-type]
    raise Missing("GCD[non-integer]")


@util("Simp", "Simplify", "Together", "Cancel", "SimplifyIntegrand", "NormalizeIntegrand")
def _simp(it: Integrator, u: object, x: object = None) -> object:
    """Light simplification: the kernel's automatic evaluation, then the
    expanded form when it is smaller (Rubi's Simp does much more)."""
    if K.is_numeric(u) or _has_int(u):
        return u
    try:
        e = expand(u)
    except Missing:
        return u
    return e if K.leaf_count(e) < K.leaf_count(u) else u


@util("Dist", "Star")
def _dist(it: Integrator, u: object, v: object, x: object = None) -> object:
    if isinstance(v, Ex) and v.h == "Plus":
        return plus(*(times(u, t) for t in v.args))
    return times(u, v)


@util("Rt")
def _rt(it: Integrator, u: object, n: object) -> object:
    assert is_int(n)
    k = int(n)  # type: ignore[arg-type]
    return _rt_aux(u, k)


def _rt_aux(u: object, n: int) -> object:
    if is_num(u):
        if u < 0 and n % 2 == 1:  # type: ignore[operator]
            return neg(power(neg(u), F(1, n)))
        return power(u, F(1, n))
    if isinstance(u, Ex) and u.h == "Power":
        return power(u.args[0], div(u.args[1], F(n)))
    if isinstance(u, Ex) and u.h == "Times":
        c = u.args[0]
        rest = list(u.args[1:]) if is_num(c) else list(u.args)
        c = c if is_num(c) else ONE
        if c < 0:  # type: ignore[operator]
            if n % 2 == 1:
                return neg(_rt_aux(times(neg(c), *rest), n))
            # fold -1 into the first factor (RtAux: SplitProduct[AtomBaseQ, …])
            rest[0] = neg(rest[0])
            c = neg(c)
        return times(power(c, F(1, n)), *(_rt_aux(f, n) for f in rest))
    if n % 2 == 1 and not _posq_value(u):
        return neg(power(neg(u), F(1, n)))
    return power(u, F(1, n))


@util("RemoveContent")
def _removecontent(it: Integrator, u: object, x: object) -> object:
    factors = u.args if isinstance(u, Ex) and u.h == "Times" else (u,)
    v = times(*(f for f in factors if not free_of(f, x)))
    if isinstance(v, Ex) and v.h == "Plus" and not _posq_value(v.args[0]):
        return neg(v)
    return v


@util("ExpandIntegrand")
def _expandintegrand(it: Integrator, *args: object) -> object:
    if len(args) == 2:
        return expand_integrand(args[0], args[1])  # type: ignore[arg-type]
    if len(args) == 3:
        return expand_integrand(times(args[0], args[1]), args[2])  # type: ignore[arg-type]
    raise Missing("ExpandIntegrand[arity]")


@util("ExpandToSum")
def _expandtosum(it: Integrator, *args: object) -> object:
    if len(args) == 2:
        u, x = args
        cs = poly_coeffs(u, x)  # type: ignore[arg-type]
        if cs is None:
            raise Missing("ExpandToSum[non-polynomial]")
        return from_coeffs(cs, x)  # type: ignore[arg-type]
    raise Missing("ExpandToSum[3 args]")


@util("Subst")
def _subst(it: Integrator, u: object, y: object, v: object = None) -> object:
    if v is None:  # Subst[u, Rule[x, v]]
        assert isinstance(y, Ex) and y.h == "Rule"
        y, v = y.args
    if _has_int(u):
        return Ex("Subst", (u, y, v))
    return it.subst(u, y, v)


@util("ReplaceAll")
def _replaceall(it: Integrator, u: object, rules: object) -> object:
    mapping = {}
    for r in _items(rules):
        assert isinstance(r, Ex) and r.h == "Rule"
        mapping[r.args[0]] = r.args[1]
    return reval(K.replace_all(u, mapping))


@util("SimplerQ")
def _simplerq(it: Integrator, u: object, v: object) -> str:
    if is_int(u):
        if is_int(v):
            if u == v:
                return FALSE
            if u == -v:  # type: ignore[operator]
                return _bool(v < 0)  # type: ignore[operator]
            return _bool(abs(u) < abs(v))  # type: ignore[arg-type]
        return TRUE
    if is_int(v):
        return FALSE
    if is_num(u):
        return _bool(not is_num(v) or u.denominator < v.denominator)  # type: ignore[union-attr]
    if is_num(v):
        return FALSE
    if not isinstance(u, Ex):
        return _bool(isinstance(v, Ex) or K.sort_key(u) < K.sort_key(v))
    if not isinstance(v, Ex):
        return FALSE
    if u.h == v.h and len(u.args) == len(v.args):
        lu, lv = K.leaf_count(u), K.leaf_count(v)
        if lu == lv:
            for a, b in zip(u.args, v.args):
                if a != b:
                    return _simplerq(it, a, b)
            return FALSE
        return _bool(lu < lv)
    if u.h == v.h:
        return _bool(len(u.args) < len(v.args))
    return _bool(K.leaf_count(u) < K.leaf_count(v))


@util("SumSimplerQ")
def _sumsimplerq(it: Integrator, u: object, v: object) -> str:
    if is_num(u) and is_num(v):
        if v == 0:
            return FALSE
        return _bool(u < -1 if v > 0 else u >= -v)  # type: ignore[operator]
    return _bool(_sum_simpler_aux(expand(u), expand(v)))


def _sum_simpler_aux(u: object, v: object) -> bool:
    if isinstance(v, Ex) and v.h == "Plus":
        first, rest = v.args[0], plus(*v.args[1:])
        return (is_num(first) or _sum_simpler_aux(u, first)) and (is_num(rest) or _sum_simpler_aux(u, rest))
    if isinstance(u, Ex) and u.h == "Plus":
        return _sum_simpler_aux(u.args[0], v) or _sum_simpler_aux(plus(*u.args[1:]), v)
    if v == 0:
        return False
    cu, ru = K.coef_rest(u)
    cv, rv = K.coef_rest(v)
    if ru != rv:
        return False
    q = cu / cv
    return q < F(-1, 2) or (q == F(-1, 2) and cu < 0)


@util("Unintegrable", "CannotIntegrate")
def _unintegrable(it: Integrator, *a: object) -> object:
    raise NoAnswer("Unintegrable")


@util("Equal")
def _equal(it: Integrator, a: object, b: object) -> object:
    if is_num(a) and is_num(b):
        return _bool(a == b)
    if a == b:
        return TRUE
    return Ex("Equal", (a, b))


@util("Unequal")
def _unequal(it: Integrator, a: object, b: object) -> object:
    if is_num(a) and is_num(b):
        return _bool(a != b)
    return Ex("Unequal", (a, b))


def _ncmp(op: str):  # type: ignore[no-untyped-def]
    def fn(it: Integrator, *args: object) -> object:
        vals = [K.real_value(a) for a in args]
        if any(v is None for v in vals):
            return Ex(op, args)
        f = {"Less": lambda a, b: a < b, "Greater": lambda a, b: a > b, "LessEqual": lambda a, b: a <= b, "GreaterEqual": lambda a, b: a >= b}[op]
        return _bool(all(f(a, b) for a, b in zip(vals, vals[1:])))

    return fn


for _op in ("Less", "Greater", "LessEqual", "GreaterEqual"):
    UTIL[_op] = _ncmp(_op)


@util("SameQ")
def _sameq(it: Integrator, a: object, b: object) -> str:
    return _bool(a == b)


@util("UnsameQ")
def _unsameq(it: Integrator, a: object, b: object) -> str:
    return _bool(a != b)


@util("OddQ")
def _oddq(it: Integrator, u: object) -> str:
    return _bool(is_int(u) and int(u) % 2 == 1)  # type: ignore[arg-type]


@util("EvenQ")
def _evenq(it: Integrator, u: object) -> str:
    return _bool(is_int(u) and int(u) % 2 == 0)  # type: ignore[arg-type]


@util("Identity")
def _identity(it: Integrator, u: object) -> object:
    return u


@util("Part")
def _part(it: Integrator, u: object, i: object) -> object:
    if isinstance(u, Ex) and is_int(i):
        k = int(i)  # type: ignore[arg-type]
        return u.args[k - 1] if k > 0 else u.args[k]
    raise Missing("Part")


@util("Length")
def _length(it: Integrator, u: object) -> object:
    return F(len(u.args)) if isinstance(u, Ex) else ZERO


@util("LeafCount")
def _leafcount(it: Integrator, u: object) -> object:
    return F(K.leaf_count(u))


@util("Re")
def _re(it: Integrator, u: object) -> object:
    if is_num(u):
        return u
    raise Missing("Re")


@util("Sqrt")
def _sqrtu(it: Integrator, u: object) -> object:
    return power(u, F(1, 2))


@util("Exp")
def _expu(it: Integrator, u: object) -> object:
    return power("E", u)


@util("Sum")
def _sum(it: Integrator, body: object, spec: object) -> object:
    raise Missing("Sum")


@util("IntSum")
def _intsum(it: Integrator, u: object, x: object) -> object:
    """Rubi's IntSum: free terms times x plus the integral of each term
    (each term is integrated by the rules, so each gets its own step)."""
    terms = u.args if isinstance(u, Ex) and u.h == "Plus" else (u,)
    free = [t for t in terms if free_of(t, x)]
    rest = [t for t in terms if not free_of(t, x)]
    return plus(times(plus(*free), x), *(Ex("Int", (t, x)) for t in rest))


@util("FreeTerms")
def _freeterms(it: Integrator, u: object, x: object) -> object:
    terms = u.args if isinstance(u, Ex) and u.h == "Plus" else (u,)
    return plus(*(t for t in terms if free_of(t, x)))


@util("NonfreeTerms")
def _nonfreeterms(it: Integrator, u: object, x: object) -> object:
    terms = u.args if isinstance(u, Ex) and u.h == "Plus" else (u,)
    return plus(*(t for t in terms if not free_of(t, x)))


@util("FreeFactors")
def _freefactors(it: Integrator, u: object, x: object) -> object:
    fs = u.args if isinstance(u, Ex) and u.h == "Times" else (u,)
    return times(*(f for f in fs if free_of(f, x)))


@util("NonfreeFactors")
def _nonfreefactors(it: Integrator, u: object, x: object) -> object:
    fs = u.args if isinstance(u, Ex) and u.h == "Times" else (u,)
    return times(*(f for f in fs if not free_of(f, x)))
