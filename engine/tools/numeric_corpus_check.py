r"""Oracle references for the numerical corpus (work packages P4.8a, P4.8c).

A development tool, not engine code. For every problem of the numerical
corpus (``tests/corpora/numeric_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex` and routes it with
   the problem's task (:func:`incal.router.route`): an equation in one
   unknown ``x``, solved by ``solve`` or by a named method, and ``f`` the
   difference of its sides (:func:`incal.oracle.to_sympy`);
2. finds the real roots of ``f`` in the window ``[-20, 20]``, with two
   oracles:

   * a polynomial with rational coefficients: SymPy's ``real_roots``
     (exact, every real root), each evaluated to 40 digits;
   * otherwise: mpmath, at 50 digits, scans the window in steps of
     ``1/1000`` for sign changes (and exact zeros), and refines each with
     the bisection solver; a sign change where ``|f|`` grows as the step
     shrinks is a pole, not a root. Each root is then confirmed by SymPy's
     ``nsolve`` started at it, which must land within ``10^{-30}``, with
     ``|f| < 10^{-30}`` there. A root of even multiplicity has no sign
     change and is not found: the corpus has none;

3. for a method with ``n`` iterations, computes the ``n``-th value with
   SymPy: the method's formula (``f'`` by ``sympy.diff`` for Newton's
   method) evaluated at 50 digits from the previous value, rounded to 8
   decimal places unless it is a decimal of at most 8 places, as ADR-0017
   §9 specifies; for bisection the midpoints, halving by the sign of ``f``;
4. writes ``oracle_roots`` (40 significant digits), ``oracle_window`` (for
   an equation that is not a polynomial: the roots listed are those in the
   window) and ``oracle_iterate`` back into the TOML file.

``--check`` recomputes the references and compares them with the stored
ones (roots within ``10^{-30}``, iterates exactly), exiting with status 1
on any difference. ``incal corpus run --check-answers`` compares incal's
answers with them (:mod:`incal.corpus`): each value ``x \approx d`` within
half a unit of its last digit of one reference root, every root found once
(for ``solve``), the method's root one of them, the ``n``-th value equal.

Usage (from ``engine/``)::

    python tools/numeric_corpus_check.py [CORPUS] [--check] [--only ID[,ID...]] [--quiet]
"""

from __future__ import annotations

import argparse
import re
import sys
import tomllib
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

import mpmath
import sympy

from incal.ir.nodes import Eq, Sym
from incal.oracle import to_sympy
from incal.parse import parse_latex
from incal.router import route

DEFAULT_CORPUS = Path(__file__).resolve().parent.parent / "tests/corpora/numeric_v1.toml"
WINDOW = 20
STEP = Fraction(1, 1000)
DPS = 50
DIGITS = 40
PLACES = 8
CLOSE = mpmath.mpf(10) ** -30
TOLERANCE = Fraction(1, 10**30)
MANAGED = ("oracle_roots", "oracle_window", "oracle_iterate")


@dataclass(frozen=True)
class Problem:
    id: str
    latex: str
    task: str
    stored: dict[str, object]


@dataclass(frozen=True)
class Reference:
    roots: tuple[str, ...]
    window: bool
    iterate: str | None


def load(path: Path) -> list[Problem]:
    data = tomllib.loads(path.read_text("utf-8"))
    return [
        Problem(str(p["id"]), str(p["latex"]), str(p.get("task", "solve")), dict(p))
        for p in data.get("problem", [])
    ]


def equation(p: Problem) -> tuple[sympy.Expr, sympy.Symbol, Eq, Sym]:
    problem = route(parse_latex(p.latex).expr, p.task)
    goal, x = problem.goal, problem.variable
    assert isinstance(goal, Eq) and x is not None
    f = to_sympy(goal.lhs) - to_sympy(goal.rhs)
    return f, to_sympy(x), goal, x


# -- roots ------------------------------------------------------------------------------------
def roots(f: sympy.Expr, x: sympy.Symbol) -> tuple[list[mpmath.mpf], bool]:
    """The real roots of ``f`` (in the window, unless a polynomial) and
    whether the window limits them."""
    if f.is_polynomial(x) and all(c.is_Rational for c in sympy.Poly(f, x).all_coeffs()):
        with mpmath.workdps(DPS):
            found = [mpmath.mpf(str(sympy.N(r, DPS))) for r in sympy.real_roots(sympy.Poly(f, x))]
        return sorted(dict.fromkeys(found)), False
    g = sympy.lambdify(x, f, modules="mpmath")
    out: list[mpmath.mpf] = []
    with mpmath.workdps(DPS):
        values = [(q, _value(g, q)) for q in _grid()]
        for (a, fa), (b, fb) in pairwise(values):
            if fa is None or fb is None:
                continue
            if fa == 0:
                out.append(mpmath.mpf(a.numerator) / a.denominator)
                continue
            if (fa > 0) == (fb > 0) or fb == 0:
                continue
            r = _refine(g, a, b)
            if r is not None:
                out.append(r)
        confirmed = [_confirmed(f, x, r) for r in out]
    return [r for r in confirmed if r is not None], True


def _grid() -> list[Fraction]:
    n = int(2 * WINDOW / STEP)
    return [Fraction(-WINDOW) + k * STEP for k in range(n + 1)]


def _value(g: Callable[[mpmath.mpf], object], q: Fraction) -> mpmath.mpf | None:
    try:
        v = g(mpmath.mpf(q.numerator) / q.denominator)
    except (ValueError, ZeroDivisionError, TypeError):
        return None
    if isinstance(v, mpmath.mpc):
        if abs(v.imag) > CLOSE:
            return None
        v = v.real
    v = mpmath.mpf(v)
    return v if mpmath.isfinite(v) else None


def _refine(g: Callable[[mpmath.mpf], object], a: Fraction, b: Fraction) -> mpmath.mpf | None:
    """The root in ``(a, b)`` by bisection; ``None`` for a pole (``|f|``
    does not shrink)."""
    lo, hi = mpmath.mpf(a.numerator) / a.denominator, mpmath.mpf(b.numerator) / b.denominator
    try:
        r = mpmath.findroot(g, (lo, hi), solver="anderson")
    except (ValueError, ZeroDivisionError):
        return None
    if not lo <= r <= hi:
        return None
    v = _value(g, Fraction(str(r)))
    if v is None or abs(v) > CLOSE:
        return None
    return mpmath.mpf(r)


def _confirmed(f: sympy.Expr, x: sympy.Symbol, r: mpmath.mpf) -> mpmath.mpf | None:
    """SymPy's ``nsolve`` started at ``r`` lands on ``r``, ``|f|`` tiny there."""
    assert mpmath.mp.dps >= DPS
    s = sympy.nsolve(f, x, sympy.Float(mpmath.nstr(r, DPS), DPS), prec=DPS)
    s = mpmath.mpf(str(s))
    if abs(s - r) > CLOSE:
        return None
    if abs(sympy.N(f.subs(x, sympy.Float(mpmath.nstr(s, DPS), DPS)), DPS)) > CLOSE:
        return None
    return s


def text(r: mpmath.mpf) -> str:
    with mpmath.workdps(DPS):
        return str(mpmath.nstr(r, DIGITS, strip_zeros=False))


# -- iterates -----------------------------------------------------------------------------------
def shown(v: sympy.Expr) -> Fraction:
    """The value as the method shows it: exact if a decimal of at most 8
    places, else rounded to 8 places (halves away from 0)."""
    if v.is_Rational:
        q = Fraction(int(v.p), int(v.q))
        if (q * 10**PLACES).denominator == 1:
            return q
    q = Fraction(str(sympy.N(v, DPS)))
    scale = 10**PLACES
    n = (abs(q) * scale + Fraction(1, 2)).__floor__()
    return Fraction(n if q >= 0 else -n, scale)


def rational(q: Fraction) -> sympy.Rational:
    return sympy.Rational(q.numerator, q.denominator)


def iterate(p: Problem, f: sympy.Expr, x: sympy.Symbol, goal: Eq, xs: Sym) -> str | None:
    problem = route(parse_latex(p.latex).expr, p.task)
    inputs = problem.iteration
    if inputs is None or inputs.count is None:
        return None  # "solve", or a method run until its values agree
    if p.task == "bisection":
        assert inputs.bracket is not None
        a, b = inputs.bracket
        sign_a = sympy.sign(sympy.N(f.subs(x, rational(a)), DPS))
        m = a
        for _ in range(inputs.count):
            m = shown((rational(a) + rational(b)) / 2)
            fm = sympy.N(f.subs(x, rational(m)), DPS)
            if fm == 0:
                break  # the midpoint is a root
            if sympy.sign(fm) == sign_a:
                a = m
            else:
                b = m
        return _decimal(m)
    values = list(inputs.starts)
    fp = sympy.diff(f, x)
    g = to_sympy(goal.rhs if goal.lhs == xs else goal.lhs)
    for _ in range(inputs.count):
        v = rational(values[-1])
        if p.task == "newton":
            new = v - f.subs(x, v) / fp.subs(x, v)
        elif p.task == "secant":
            u = rational(values[-2])
            new = v - f.subs(x, v) * (v - u) / (f.subs(x, v) - f.subs(x, u))
        else:
            new = g.subs(x, v)
        values.append(shown(new))
    return _decimal(values[-1])


def _decimal(q: Fraction) -> str:
    places = 0
    while (q * 10**places).denominator != 1:
        places += 1
    n = abs(q) * 10**places
    digits = str(n.numerator).rjust(places + 1, "0")
    body = f"{digits[:-places]}.{digits[-places:]}" if places else digits
    return ("-" if q < 0 else "") + body


# -- the file -----------------------------------------------------------------------------------
def reference(p: Problem) -> Reference:
    f, x, goal, xs = equation(p)
    found, window = roots(f, x)
    return Reference(tuple(text(r) for r in found), window, iterate(p, f, x, goal, xs))


def differences(p: Problem, ref: Reference) -> list[str]:
    out: list[str] = []
    written = p.stored.get("oracle_roots", [])
    stored = [Fraction(str(r)) for r in written] if isinstance(written, list) else []
    fresh = [Fraction(r) for r in ref.roots]
    if len(stored) != len(fresh) or any(
        abs(a - b) > TOLERANCE for a, b in zip(stored, fresh, strict=True)
    ):
        out.append(f"roots {ref.roots} differ from the stored ones")
    if bool(p.stored.get("oracle_window", False)) != ref.window:
        out.append("oracle_window differs")
    if p.stored.get("oracle_iterate") != ref.iterate:
        out.append(f"iterate {ref.iterate} differs from {p.stored.get('oracle_iterate')}")
    return out


def managed_lines(ref: Reference) -> list[str]:
    lines = ["oracle_roots = [" + ", ".join(f"'{r}'" for r in ref.roots) + "]"]
    if ref.window:
        lines.append("oracle_window = true")
    if ref.iterate is not None:
        lines.append(f"oracle_iterate = '{ref.iterate}'")
    return lines


def write_back(path: Path, refs: dict[str, Reference]) -> None:
    """Replace the managed keys of each problem (file order kept)."""
    blocks = re.split(r"(?m)^(?=\[\[problem\]\])", path.read_text("utf-8"))
    out: list[str] = []
    for block in blocks:
        m = re.search(r"(?m)^id = \"([^\"]+)\"", block)
        if not block.startswith("[[problem]]") or m is None or m.group(1) not in refs:
            out.append(block)
            continue
        lines = [
            line
            for line in block.rstrip("\n").split("\n")
            if not any(line.startswith(f"{k} =") for k in MANAGED)
        ]
        trailing = block[len(block.rstrip("\n")) :]
        out.append("\n".join([*lines, *managed_lines(refs[m.group(1)])]) + (trailing or "\n"))
    path.write_text("".join(out), "utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n\n")[0])
    parser.add_argument("corpus", nargs="?", type=Path, default=DEFAULT_CORPUS)
    parser.add_argument("--check", action="store_true", help="only compare with the stored ones")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args(argv)
    only = {s for s in args.only.split(",") if s}
    problems = [p for p in load(args.corpus) if not only or p.id in only]
    refs: dict[str, Reference] = {}
    bad = 0
    for p in problems:
        ref = reference(p)
        refs[p.id] = ref
        if args.check:
            issues = differences(p, ref)
            bad += bool(issues)
            for issue in issues:
                print(f"{p.id}: {issue}")
        if not args.quiet:
            print(
                f"{p.id}: {len(ref.roots)} root(s){' in the window' if ref.window else ''}"
                + (f", iterate {ref.iterate}" if ref.iterate else "")
            )
    if args.check:
        print(f"checked {len(problems)} problems: {bad} with differences")
        return 1 if bad else 0
    write_back(args.corpus, refs)
    print(f"wrote references for {len(refs)} problems")
    return 0


if __name__ == "__main__":
    sys.exit(main())
