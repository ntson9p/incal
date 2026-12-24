r"""Shared by the tests of finite sums and products: the values of a problem
and of its answer, worked out by SymPy term by term."""

from __future__ import annotations

import itertools
from collections.abc import Callable
from fractions import Fraction

import sympy

from incal.ir.build import num
from incal.ir.nodes import Apply, Eq, Expr, Tuple
from incal.ir.sequences import elements
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.present.schema import SolutionDoc

VALUES = {
    "x": sympy.Rational(3, 5),
    "a": sympy.Rational(7, 3),
    "b": sympy.Rational(-2, 7),
    "r": sympy.Rational(-5, 4),
    "c": sympy.Integer(3),
}
"""The letters that are not a bound."""
WHOLE = ("n", "m")


def added(e: sympy.Expr, env: dict[str, sympy.Expr]) -> sympy.Expr:
    """``e`` at ``env``, every sum and product term by term."""
    if isinstance(e, sympy.Sum | sympy.Product):
        *inner, (index, lower, upper) = e.limits  # the last one is the outermost
        term = e.func(e.function, *inner) if inner else e.function
        low, high = added(lower, env), added(upper, env)
        terms = [
            added(term, {**env, index.name: sympy.Integer(i)})
            for i in range(int(low), int(high) + 1)
        ]
        return sympy.Add(*terms) if isinstance(e, sympy.Sum) else sympy.Mul(*terms)
    if isinstance(e, sympy.Symbol):
        return sympy.sympify(env.get(e.name, e))
    if not e.args:
        return e
    return e.func(*(added(a, env) for a in e.args))


def expression(latex: str) -> sympy.Expr:
    return to_sympy(parse_latex(latex).expr)


def same(u: sympy.Expr, v: sympy.Expr) -> bool:
    if u.is_Rational and v.is_Rational:
        return bool(u == v)
    return bool(abs(sympy.N(u - v, 40)) < sympy.Float("1e-25") * (1 + abs(sympy.N(u, 40))))


def check(source: str, doc: SolutionDoc, first: int = 1) -> None:
    """The answer of ``doc`` has the value of ``source``, also in its other
    forms, for bounds from ``first`` on."""
    answer = doc["answer"]
    assert answer is not None
    problem = expression(source)
    letters = [w for w in WHOLE if any(s.name == w for s in problem.free_symbols)]
    for latex in (answer["latex"], *(f["latex"] for f in answer["alt_forms"])):
        if r"\approx" in latex:  # the answer as a decimal
            assert not letters
            written, decimal = map(expression, latex.split(r"\approx"))
            assert written == expression(answer["latex"])
            error = abs(sympy.N(decimal, 40) - sympy.N(written, 40))
            assert error <= abs(sympy.N(written, 40)) * sympy.Float("1e-14")
            continue
        value = expression(latex)
        for point in itertools.product(range(first, first + 5), repeat=len(letters)):
            env = {**VALUES, **dict(zip(letters, map(sympy.Integer, point), strict=True))}
            if "m" in env and "n" in env and env["n"] < env["m"]:
                continue
            assert same(added(problem, env), added(value, env)), (latex, env)


def with_elements(e: Expr, value: Callable[[Expr], sympy.Expr], name: str = "S") -> Expr:
    """``e`` with a number for every ``S_i``."""
    if isinstance(e, Apply) and e.fn == name:
        v = value(e.args[0])
        assert v.is_Rational, v
        return num(Fraction(int(v.p), int(v.q)))
    kids = tuple(with_elements(c, value, name) for c in e.children())
    return e if kids == e.children() else e.rebuild(kids)


def check_relations(source: str, doc: SolutionDoc, first: int = 0, many: int = 6) -> None:
    """The answer is a recurrence for ``S_n``, which is the sum, with first
    values, or one formula for even and one for odd ``n``: each equation holds
    for the sums added up."""
    answer = doc["answer"]
    assert answer is not None
    problem, said = expression(source), parse_latex(answer["latex"]).expr
    equations = said.items if isinstance(said, Tuple) else (said,)
    others = {**VALUES, "m": sympy.Integer(4)}
    known: dict[int, sympy.Expr] = {}
    for eq in equations:
        assert isinstance(eq, Eq) and elements(eq), eq
        running = {s.name for x in elements(eq) for s in x.free_symbols()}
        for i in range(first, first + many) if running else (0,):
            env = {**others, **dict.fromkeys(running, sympy.Integer(i))}

            def value(index: Expr, env: dict[str, sympy.Expr] = env) -> sympy.Expr:
                at = int(added(to_sympy(index), env))
                if at not in known:
                    known[at] = added(problem, {**others, "n": sympy.Integer(at)})
                return known[at]

            left, right = (added(to_sympy(with_elements(x, value)), env) for x in (eq.lhs, eq.rhs))
            assert left == right, (answer["latex"], env)
