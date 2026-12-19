r"""Oracle answers for the integral corpus (work package P2.3, docs/12 §4).

A development tool, not engine code. For every problem of an integral
corpus (``tests/corpora/integrals_v1.toml``) it

1. parses the LaTeX with :func:`incal.parse.parse_latex`; the result must be
   an ``Integral``;
2. asks the oracles in turn: SymPy in process (:mod:`incal.oracle`), then
   Giac, Maxima and FriCAS as subprocesses. The first verified answer wins;
   when it has more than ``SIZE_LIMIT`` IR nodes the remaining oracles are
   asked too and the smallest verified answer wins. An engine's answer is
   tried first as SymPy reads it back (folded constants, ordered terms),
   then as received;
3. accepts an answer only when incal's verifier passes it, in the form that
   is stored (printed with :func:`incal.present.latex.to_latex` and parsed
   back):

   * indefinite: :func:`incal.verify.antiderivative` must be ``passed`` or
     ``numeric``. It rejects antiderivatives that are not real where the
     integrand is (SymPy's ``\ln x`` for ``\frac{1}{x}``). Such an answer is
     tried again with ``\ln|u|`` for ``\ln u`` (form ``ln-abs``, keeping
     ``\ln u`` wherever the bars are not needed) and with real odd roots for
     powers such as ``x^{4/3}`` (form ``real-root``; tried first when the
     integrand has real odd roots, because the verifier samples only
     ``[-4, 4]`` and ``(x+4)^{1/3}`` would pass there);
   * definite: :func:`incal.verify.equivalent` of the integral and the value
     (high-precision quadrature) must be ``numeric``. Where a problem lists
     ``split_at`` points (an interior singularity, removable or integrable),
     the integral is checked as the sum of the pieces. A value quadrature
     cannot certify (status ``unknown``, never ``failed``) is accepted when
     two oracles agree on it (``oracle = "sympy+maxima"``);
   * ``divergent = true``: an oracle must say so (``\infty``, ``-\infty`` or a
     "divergent" refusal) and partial integrals towards the singular ends
     must grow with that sign;

4. writes ``oracle``, ``oracle_answer`` (LaTeX) and, for a repaired form,
   ``oracle_form`` back into the TOML file, next to the problem's other keys.

Problems that already store a verified answer keep it (``--recompute``
asks the oracles again; which oracle answers can then depend on the time
limits, so a recomputed file can differ where an oracle is slow).
``--check`` only verifies what is stored and exits with status 1 on any
problem without a verified answer; it asks the oracles only to re-confirm
two-oracle values.

Engine output is read by a small grammar of our own into incal IR (never
``eval``/``sympify``/``parse_expr``), and nothing is accepted before the
verifier passes it. Runs are deterministic: the tool re-executes itself with
``PYTHONHASHSEED=0`` (SymPy's output order depends on string hashing), works
in file order and writes the file in file order.

Usage (from ``engine/``)::

    python tools/integral_corpus_check.py [CORPUS] [--check] [--jobs N]
        [--only ID[,ID...]] [--recompute] [--markdown] [--quiet]
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import signal
import subprocess
import sys
import time
import tomllib
from collections import Counter
from collections.abc import Callable, Iterator, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import pairwise
from pathlib import Path
from typing import Any

import mpmath

from incal.core.steps import Verification, VStatus
from incal.ir.build import PI, E
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Dec,
    Expr,
    Frac,
    Int,
    Integral,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.oracle import (
    OracleError,
    OracleTimeoutError,
    from_sympy,
    integrate,
    integrate_definite,
    symbolic_equal,
    time_limit,
    to_sympy,
)
from incal.parse import ParseError, parse_latex
from incal.present.latex import to_latex
from incal.verify import antiderivative, equivalent
from incal.verify.evaluate import mp_value

DEFAULT_CORPUS = Path(__file__).resolve().parents[1] / "tests" / "corpora" / "integrals_v1.toml"

SYMPY_SECONDS = 30.0
"""Time limit of one SymPy integration."""
ENGINE_SECONDS = 30.0
"""Time limit of one engine subprocess."""
SYMBOLIC_SECONDS = 10.0
"""Time limit of the optional symbolic check inside the verifier."""
PROBLEM_SECONDS = 600.0
"""Time limit of everything done for one problem."""
SIZE_LIMIT = 40
"""A first verified answer larger than this (IR nodes) makes the tool ask
the other oracles too and keep the smallest verified answer."""

ORACLES = ("sympy", "giac", "maxima", "fricas")
"""The order in which the oracles are asked."""
ENGINE_PATHS = {"giac": "/usr/bin/giac", "maxima": "/usr/bin/maxima", "fricas": "/usr/bin/fricas"}
OK = (VStatus.PASSED, VStatus.NUMERIC)

DIVERGENT_LATEX = {1: r"\infty", -1: r"-\infty", 0: r"\text{divergent}"}
"""``oracle_answer`` of a divergent problem: the oracle's claim."""


# -- problems and outcomes ---------------------------------------------------------
@dataclass(frozen=True)
class Problem:
    """One corpus problem with the keys this tool reads and writes."""

    id: str
    latex: str
    category: str
    difficulty: str
    divergent: bool = False
    split_at: tuple[str, ...] = ()
    oracle: str | None = None
    oracle_answer: str | None = None
    oracle_form: str | None = None


@dataclass
class Outcome:
    """What the tool found for one problem."""

    id: str
    ok: bool
    oracle: str = ""
    answer: str = ""
    form: str = ""
    status: str = ""
    kept: bool = False
    notes: list[str] = field(default_factory=list)
    seconds: float = 0.0


class UnreadableError(ValueError):
    """Engine output outside the reader grammar."""


class UnsupportedError(ValueError):
    """A problem that cannot be written in an engine's syntax."""


def load_problems(path: Path) -> list[Problem]:
    """The problems of a corpus file, in file order."""
    data = tomllib.loads(path.read_text("utf-8"))
    out: list[Problem] = []
    for raw in data.get("problem", []):
        out.append(
            Problem(
                id=str(raw["id"]),
                latex=str(raw["latex"]),
                category=str(raw.get("category", "")),
                difficulty=str(raw.get("difficulty", "")),
                divergent=bool(raw.get("divergent", False)),
                split_at=tuple(str(s) for s in raw.get("split_at", ())),
                oracle=raw.get("oracle"),
                oracle_answer=raw.get("oracle_answer"),
                oracle_form=raw.get("oracle_form"),
            )
        )
    return out


def read_integral(latex: str) -> Integral:
    """The problem's ``Integral`` node (anything else is an error)."""
    expr = parse_latex(latex).expr
    if not isinstance(expr, Integral):
        raise ValueError(f"parses to {type(expr).__name__}, not an Integral")
    return expr


def read_answer(latex: str) -> Expr:
    """A stored or printed answer, parsed back into IR."""
    return parse_latex(latex).expr


# -- IR helpers ----------------------------------------------------------------------
def transform(e: Expr, fn: Callable[[Expr], Expr | None]) -> Expr:
    """Rebuild ``e`` bottom-up; ``fn`` returns a replacement or ``None``."""
    kids = e.children()
    if kids:
        new = tuple(transform(k, fn) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    out = fn(e)
    return e if out is None else out


def _rational(e: Expr) -> Fraction | None:
    if isinstance(e, Int):
        return Fraction(e.value)
    if isinstance(e, Rat):
        return Fraction(e.p, e.q)
    if isinstance(e, Frac) and isinstance(e.num, Int) and isinstance(e.den, Int) and e.den.value:
        return Fraction(e.num.value, e.den.value)
    if isinstance(e, Neg):
        inner = _rational(e.arg)
        return None if inner is None else -inner
    return None


def principal_powers(e: Expr) -> Expr:
    """Odd roots ``\\sqrt[k]{u}`` as powers ``u^{1/k}`` (SymPy integrates
    those; it answers real odd roots with cases)."""

    def fn(n: Expr) -> Expr | None:
        if isinstance(n, Root) and isinstance(n.index, Int) and n.index.value % 2:
            return Pow(n.radicand, Frac(Int(1), Int(n.index.value)))
        return None

    return transform(e, fn)


def real_roots(e: Expr) -> Expr:
    """Powers ``u^{p/q}`` with ``q`` odd as real roots ``(\\sqrt[q]{u})^p``."""

    def fn(n: Expr) -> Expr | None:
        if not isinstance(n, Pow):
            return None
        r = _rational(n.exp)
        if r is None or r.denominator == 1 or r.denominator % 2 == 0:
            return None
        root: Expr = Root(n.base, Int(r.denominator))
        p = abs(r.numerator)
        value = root if p == 1 else Pow(root, Int(p))
        return Frac(Int(1), value) if r < 0 else value

    return transform(e, fn)


def _is_abs(e: Expr) -> bool:
    return isinstance(e, Apply) and e.fn == "abs"


def log_arguments(e: Expr) -> list[Expr]:
    """Arguments of ``\\ln`` without bars, in walk order, without repeats."""
    out: list[Expr] = []
    for _, n in e.walk():
        if (
            isinstance(n, Apply)
            and n.fn == "ln"
            and not _is_abs(n.args[0])
            and n.args[0] not in out
        ):
            out.append(n.args[0])
    return out


def with_bars(e: Expr, args: Sequence[Expr]) -> Expr:
    """``\\ln u`` → ``\\ln|u|`` for every ``u`` in ``args``."""

    def fn(n: Expr) -> Expr | None:
        if isinstance(n, Apply) and n.fn == "ln" and n.args[0] in args:
            return Apply("ln", (Apply("abs", (n.args[0],)),))
        return None

    return transform(e, fn)


def has_odd_root(e: Expr) -> bool:
    """True if ``e`` has a real odd root ``\\sqrt[k]{u}``."""
    return any(
        isinstance(n, Root) and isinstance(n.index, Int) and n.index.value % 2 == 1
        for _, n in e.walk()
    )


# -- verification ----------------------------------------------------------------------
def timed_symbolic(a: Expr, b: Expr) -> bool | None:
    """The oracle's symbolic zero test with a time limit (``None`` on timeout)."""
    try:
        with time_limit(SYMBOLIC_SECONDS):
            return symbolic_equal(a, b)
    except OracleError:
        return None


def check_antiderivative(f: Expr, x: Sym, answer: Expr, symbolic: bool = True) -> Verification:
    """The verifier's verdict on ``answer`` as an antiderivative of ``f``."""
    return antiderivative(f, answer, x, timed_symbolic if symbolic else None)


def stored_form(answer: Expr) -> tuple[str, Expr] | None:
    """The answer's LaTeX and its parse (what ``--check`` will read), or
    ``None`` if the printed form does not parse."""
    latex = to_latex(answer)
    try:
        return latex, read_answer(latex)
    except ParseError:
        return None


@dataclass(frozen=True)
class Accepted:
    """A verified answer in its stored form."""

    latex: str
    form: str
    status: str


def accept_antiderivative(f: Expr, x: Sym, candidate: Expr) -> tuple[Accepted | None, str]:
    """Try the candidate as given, with ``\\ln|u|``, with real roots and with
    both (real roots first when the integrand has real odd roots); the first
    form whose stored LaTeX verifies wins. Returns the accepted answer or
    ``None`` and the last verifier message."""
    forms: list[tuple[str, Expr]] = [("", candidate)]
    logs = log_arguments(candidate)
    rooted = real_roots(candidate)
    if logs:
        forms.append(("ln-abs", with_bars(candidate, logs)))
    if rooted != candidate:
        rooted_forms = [("real-root", rooted)]
        if log_arguments(rooted):
            rooted_forms.append(("ln-abs+real-root", with_bars(rooted, log_arguments(rooted))))
        # u^{1/3} is not real for u < 0 where the integrand's real root is
        forms = [*rooted_forms, *forms] if has_odd_root(f) else [*forms, *rooted_forms]
    last = "no form verified"
    for form, given in forms:
        answer = fewest_bars(f, x, given) if "ln-abs" in form else given
        printed = stored_form(answer)
        if printed is None:
            last = f"the printed answer does not parse: {to_latex(answer)}"
            continue
        latex, parsed = printed
        v = check_antiderivative(f, x, parsed)
        if v.status in OK:
            return Accepted(latex, form, f"{v.status.value}: {v.method}"), ""
        last = f"{form or 'as given'}: {v.status.value}: {v.method}"
    return None, last


def fewest_bars(f: Expr, x: Sym, answer: Expr) -> Expr:
    """Drop the bars of ``\\ln|u|`` again wherever the answer still verifies
    without them (``\\ln(x^2+1)`` needs none), in walk order."""
    if check_antiderivative(f, x, answer, symbolic=False).status not in OK:
        return answer
    for _, n in list(answer.walk()):
        if isinstance(n, Apply) and n.fn == "ln" and _is_abs(n.args[0]):
            inner = n.args[0]
            assert isinstance(inner, Apply)
            plain = _replace_node(answer, n, Apply("ln", inner.args))
            if check_antiderivative(f, x, plain, symbolic=False).status in OK:
                answer = plain
    return answer


def _replace_node(e: Expr, old: Expr, new: Expr) -> Expr:
    return transform(e, lambda n: new if n == old else None)


def definite_target(integral: Integral, split_at: Sequence[str]) -> Expr:
    """The integral, or the sum of its pieces between the ``split_at`` points."""
    if not split_at:
        return integral
    assert integral.lower is not None and integral.upper is not None
    cuts = [integral.lower, *(read_answer(s) for s in split_at), integral.upper]
    pieces = [Integral(integral.expr, integral.var, lo, hi) for lo, hi in pairwise(cuts)]
    return Add(tuple(pieces))


def finite_real(e: Expr) -> bool:
    """True if ``e`` (a constant) has a finite real value."""
    with mpmath.workdps(30):
        v = mp_value(e, {})
    return v is not None and mpmath.isfinite(v) and abs(mpmath.im(v)) < mpmath.mpf(10) ** -25


# -- divergence evidence ---------------------------------------------------------------------
def _bound_value(e: Expr) -> Any:
    if isinstance(e, Const) and e.kind is ConstKind.INF:
        return mpmath.inf
    if isinstance(e, Const) and e.kind is ConstKind.NEG_INF:
        return -mpmath.inf
    v = mp_value(e, {})
    if v is None or mpmath.im(v) != 0:
        raise ValueError(f"bound {to_latex(e)} has no real value")
    return mpmath.re(v)


def _partial(f: Expr, x: Sym, lo: Any, hi: Any) -> Any:
    def g(t: Any) -> Any:
        v = mp_value(f, {x: t})
        if v is None:
            raise ValueError("undefined")
        return mpmath.re(v)

    return mpmath.quad(g, [lo, hi])


def end_sign(f: Expr, x: Sym, lo: Any, hi: Any, at_upper: bool) -> int:
    """+1/-1 if the partial integrals of ``f`` over ``[lo, hi]`` towards one
    end grow without settling (with that sign); 0 if they settle."""
    end = hi if at_upper else lo
    if mpmath.isinf(lo) and mpmath.isinf(hi):
        anchor = mpmath.mpf(0)
    elif mpmath.isinf(lo):
        anchor = hi - 1
    elif mpmath.isinf(hi):
        anchor = lo + 1
    else:
        anchor = (lo + hi) / 2
    half = abs(anchor - (lo if not mpmath.isinf(lo) else hi)) or mpmath.mpf(1)
    values = []
    for k in range(1, 6):
        if mpmath.isinf(end):
            t = anchor + (10**k if end > 0 else -(10**k))
        else:
            step = half * mpmath.mpf(10) ** (-2 * k)
            t = end - step if at_upper else end + step
        a, b = (anchor, t) if at_upper else (t, anchor)
        values.append(_partial(f, x, a, b))
    steps = [b - a for a, b in pairwise(values)]
    one_sign = all(s > 0 for s in steps) or all(s < 0 for s in steps)
    if one_sign and abs(steps[-1]) >= abs(steps[0]) * mpmath.mpf("0.3"):
        return 1 if steps[0] > 0 else -1
    return 0


def divergence_sign(f: Expr, x: Sym, cuts: Sequence[Expr]) -> tuple[int | None, str]:
    """The sign of the divergence seen in partial integrals (0: both signs),
    or ``None`` if every partial integral settles."""
    points = [_bound_value(c) for c in cuts]
    signs: list[int] = []
    with mpmath.workdps(30):
        for lo, hi in pairwise(points):
            for at_upper in (False, True):
                s = end_sign(f, x, lo, hi, at_upper)
                if s:
                    signs.append(s)
    if not signs:
        return None, "the partial integrals settle"
    detail = f"partial integrals grow towards {len(signs)} end(s)"
    if all(s == signs[0] for s in signs):
        return signs[0], detail
    return 0, detail + " with both signs"


def check_divergent(f: Expr, x: Sym, cuts: Sequence[Expr], claim: int) -> tuple[bool, str]:
    """Confirm an oracle's divergence claim (+1, -1 or 0 for unsigned)."""
    try:
        sign, detail = divergence_sign(f, x, cuts)
    except (ValueError, ZeroDivisionError) as err:
        return False, f"no numeric evidence: {err}"
    if sign is None:
        return False, detail
    if claim not in (0, sign):
        return False, f"{detail}, but with sign {sign} against the claim {claim}"
    return True, detail


# -- engines: writing problems --------------------------------------------------------------
_ENGINE_FUNCS = {
    "arcsin": "asin",
    "arccos": "acos",
    "arctan": "atan",
    "arccot": "acot",
    "arcsec": "asec",
    "arccsc": "acsc",
    "arsinh": "asinh",
    "arcosh": "acosh",
    "artanh": "atanh",
}
_PLAIN_FUNCS = frozenset(
    {"sin", "cos", "tan", "cot", "sec", "csc", "sinh", "cosh", "tanh", "coth", "sech", "csch"}
    | {"exp", "abs", "erf"}
)
_CONSTANTS = {
    "giac": {ConstKind.PI: "pi", ConstKind.E: "exp(1)", ConstKind.I: "i"},
    "maxima": {ConstKind.PI: "%pi", ConstKind.E: "%e", ConstKind.I: "%i"},
    "fricas": {ConstKind.PI: "%pi", ConstKind.E: "%e", ConstKind.I: "%i"},
}
_INFINITY = {
    "giac": ("+infinity", "-infinity"),
    "maxima": ("inf", "minf"),
    "fricas": ("%plusInfinity", "%minusInfinity"),
}


def render(e: Expr, eng: str, names: dict[Sym, str]) -> str:
    """``e`` in the input syntax of engine ``eng`` (symbols renamed)."""

    def r(c: Expr) -> str:
        return render(c, eng, names)

    if isinstance(e, Int):
        return str(e.value)
    if isinstance(e, Rat):
        return f"({e.p}/{e.q})"
    if isinstance(e, Dec):
        q = Fraction(e.text)
        return f"({q.numerator}/{q.denominator})"
    if isinstance(e, Sym):
        return names[e]
    if isinstance(e, Const):
        if e.kind is ConstKind.INF:
            return _INFINITY[eng][0]
        if e.kind is ConstKind.NEG_INF:
            return _INFINITY[eng][1]
        if e.kind in _CONSTANTS[eng]:
            return _CONSTANTS[eng][e.kind]
        raise UnsupportedError(f"constant {e.kind.value}")
    if isinstance(e, Add):
        return "(" + "+".join(r(t) for t in e.terms) + ")"
    if isinstance(e, Neg):
        return f"(-{r(e.arg)})"
    if isinstance(e, Mul):
        return "(" + "*".join(r(t) for t in e.factors) + ")"
    if isinstance(e, Frac):
        return f"({r(e.num)}/{r(e.den)})"
    if isinstance(e, Pow):
        if e.base == E:
            return f"exp({r(e.exp)})"
        return f"({r(e.base)})^({r(e.exp)})"
    if isinstance(e, Root):
        if e.index == Int(2):
            return f"sqrt({r(e.radicand)})"
        if eng == "giac" and isinstance(e.index, Int) and e.index.value % 2:
            return f"surd({r(e.radicand)},{e.index.value})"
        return f"({r(e.radicand)})^(1/{r(e.index)})"
    if isinstance(e, Apply):
        if e.fn == "ln":
            return f"{'ln' if eng == 'giac' else 'log'}({r(e.args[0])})"
        if e.fn == "log":
            base, arg = e.args
            ln = "ln" if eng == "giac" else "log"
            return f"({ln}({r(arg)})/{ln}({r(base)}))"
        if e.fn in _ENGINE_FUNCS:
            return f"{_ENGINE_FUNCS[e.fn]}({r(e.args[0])})"
        if e.fn in _PLAIN_FUNCS:
            return f"{e.fn}({r(e.args[0])})"
    raise UnsupportedError(f"{type(e).__name__} {getattr(e, 'fn', '')}".strip())


def engine_names(*exprs: Expr) -> dict[Sym, str]:
    """Engine-safe names ``zv0, zv1, …`` for the symbols, by name."""
    syms = sorted({s for e in exprs for s in e.free_symbols()}, key=lambda s: s.name)
    return {s: f"zv{i}" for i, s in enumerate(syms)}


def engine_command(
    eng: str, f: Expr, x: Sym, lo: Expr | None, hi: Expr | None
) -> tuple[str, dict[Sym, str]]:
    """The engine's integrate command and the symbol names used."""
    extra = [e for e in (lo, hi) if e is not None]
    names = engine_names(f, x, *extra)
    body, v = render(f, eng, names), names[x]
    if lo is None or hi is None:
        return f"integrate({body},{v})", names
    a, b = render(lo, eng, names), render(hi, eng, names)
    if eng == "fricas":
        return f'integrate({body},{v}={a}..{b},"noPole")', names
    return f"integrate({body},{v},{a},{b})", names


def engine_script(eng: str, cmd: str, definite: bool) -> str:
    """A batch script that prints the result after ``@@``."""
    if eng == "giac":
        return f'r:={cmd};\nprint("@@"+string(r));\n'
    if eng == "maxima":
        return f'display2d:false$ linel:1000000$ r:{cmd}$ print("@@",string(r))$'
    out = (
        "unparse((r::OrderedCompletion(Expression(Integer)))::InputForm)"
        if definite
        else "unparse(r::InputForm)"
    )
    return (
        f')set output algebra off\n)set messages type off\nr := {cmd}\noutput("@@", {out})\n)quit\n'
    )


def run_engine(eng: str, script: str) -> tuple[str, str]:
    """Run a script; returns (status, output) with status ``ok``,
    ``timeout`` or ``unavailable``."""
    path = ENGINE_PATHS[eng]
    if not Path(path).exists():
        found = shutil.which(eng)
        if found is None:
            return "unavailable", ""
        path = found
    if eng == "maxima":
        argv, stdin = [path, "--very-quiet", f"--batch-string={script}"], ""
    elif eng == "giac":
        argv, stdin = [path], script
    else:
        argv, stdin = [path, "-nosman"], script
    proc = subprocess.Popen(
        argv,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        start_new_session=True,
    )
    try:
        out, _ = proc.communicate(stdin, timeout=ENGINE_SECONDS)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    finally:
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGKILL)  # the engine may have spawned children
            proc.communicate()
    return "ok", out


def extract(eng: str, out: str) -> str | None:
    """The text printed after ``@@`` (``None`` if nothing was printed)."""
    if eng == "fricas":
        m = re.search(r"@@\s*\n?(.*?)(?:\n\(\d+\) ->|\Z)", out, re.S)
        if not m:
            return None
        body = "".join(line.strip() for line in m.group(1).splitlines())
        return body.strip().strip('"') or None
    pattern = r"^@@(.*)$" if eng == "giac" else r"^@@ (.*)$"
    found = re.findall(pattern, out, re.M)
    return found[-1].strip() if found else None


# -- engines: reading answers ---------------------------------------------------------------
_TOKEN = re.compile(r"\s*(?:(\d+\.\d*|\d*\.\d+)|(\d+)|(%?[A-Za-z_]\w*)|(\*\*|[-+*/^(),]))")

_READ_FUNCS = {
    "sin": "sin",
    "cos": "cos",
    "tan": "tan",
    "cot": "cot",
    "sec": "sec",
    "csc": "csc",
    "asin": "arcsin",
    "acos": "arccos",
    "atan": "arctan",
    "acot": "arccot",
    "asec": "arcsec",
    "acsc": "arccsc",
    "sinh": "sinh",
    "cosh": "cosh",
    "tanh": "tanh",
    "coth": "coth",
    "sech": "sech",
    "csch": "csch",
    "asinh": "arsinh",
    "acosh": "arcosh",
    "atanh": "artanh",
    "ln": "ln",
    "log": "ln",
    "abs": "abs",
    "erf": "erf",
    "erfc": "erfc",
    "erfi": "erfi",
    "Ei": "Ei",
    "expintegral_ei": "Ei",
    "Si": "Si",
    "expintegral_si": "Si",
    "Ci": "Ci",
    "expintegral_ci": "Ci",
    "Shi": "Shi",
    "expintegral_shi": "Shi",
    "Chi": "Chi",
    "expintegral_chi": "Chi",
    "li": "li",
}
_READ_CONSTANTS = {
    "giac": {"pi": PI, "e": E},
    "maxima": {"%pi": PI, "%e": E},
    "fricas": {"%pi": PI, "%e": E},
}


class Reader:
    """Recursive-descent reader for the infix output of Giac, Maxima and
    FriCAS: numbers, the renamed symbols, a few constants, ``+ - * / ^ **``,
    brackets and the functions in ``_READ_FUNCS``. Anything else (decimals,
    unevaluated ``integrate``, ``undef``, lists, …) raises
    :class:`UnreadableError`."""

    def __init__(self, text: str, eng: str, symbols: dict[str, Sym]) -> None:
        self.eng = eng
        self.symbols = symbols
        self.tokens: list[str] = []
        pos = 0
        text = text.rstrip()
        while pos < len(text):
            m = _TOKEN.match(text, pos)
            if m is None or m.end() == pos:
                raise UnreadableError(f"unexpected {text[pos : pos + 10]!r}")
            if m.group(1):
                raise UnreadableError("a decimal number (the engine computed numerically)")
            self.tokens.append(next(g for g in m.groups() if g))
            pos = m.end()
        self.i = 0

    def peek(self) -> str | None:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self, expected: str | None = None) -> str:
        tok = self.peek()
        if tok is None or (expected is not None and tok != expected):
            raise UnreadableError(f"expected {expected or 'more input'}, found {tok!r}")
        self.i += 1
        return tok

    def read(self) -> Expr:
        e = self.expr()
        if self.peek() is not None:
            raise UnreadableError(f"unexpected {self.peek()!r}")
        return e

    def expr(self) -> Expr:
        terms = [self.term()]
        while self.peek() in ("+", "-"):
            op = self.take()
            t = self.term()
            terms.append(Neg(t) if op == "-" else t)
        return terms[0] if len(terms) == 1 else Add(tuple(terms))

    def term(self) -> Expr:
        node = self.unary()
        while self.peek() in ("*", "/"):
            op = self.take()
            rhs = self.unary()
            if op == "/":
                node = Frac(node, rhs)
            elif isinstance(node, Mul):
                node = Mul((*node.factors, rhs))
            else:
                node = Mul((node, rhs))
        return node

    def unary(self) -> Expr:
        if self.peek() == "-":
            self.take()
            return Neg(self.unary())
        if self.peek() == "+":
            self.take()
            return self.unary()
        return self.power()

    def power(self) -> Expr:
        base = self.atom()
        if self.peek() in ("^", "**"):
            self.take()
            return Pow(base, self.unary())
        return base

    def atom(self) -> Expr:
        tok = self.take()
        if tok == "(":
            e = self.expr()
            self.take(")")
            return e
        if tok.isdigit():
            return Int(int(tok))
        if not (tok[0].isalpha() or tok[0] in "%_"):
            raise UnreadableError(f"unexpected {tok!r}")
        if self.peek() == "(":
            self.take()
            args: list[Expr] = []
            if self.peek() != ")":
                args.append(self.expr())
                while self.peek() == ",":
                    self.take()
                    args.append(self.expr())
            self.take(")")
            return self.call(tok, args)
        if tok in self.symbols:
            return self.symbols[tok]
        constant = _READ_CONSTANTS[self.eng].get(tok)
        if constant is None:
            raise UnreadableError(f"unknown name {tok!r}")
        return constant

    def call(self, name: str, args: list[Expr]) -> Expr:
        if name == "pi" and not args and self.eng == "fricas":
            return PI
        if name == "exp" and len(args) == 1:
            return Pow(E, args[0])
        if name == "sqrt" and len(args) == 1:
            return Root(args[0], Int(2))
        if name in ("surd", "nthRoot") and len(args) == 2 and isinstance(args[1], Int):
            return Root(args[0], args[1])
        if name in ("sign", "signum") and len(args) == 1:
            return Frac(args[0], Apply("abs", (args[0],)))
        if name in _READ_FUNCS and len(args) == 1:
            return Apply(_READ_FUNCS[name], (args[0],))
        raise UnreadableError(f"unknown function {name}/{len(args)}")


@dataclass(frozen=True)
class EngineAnswer:
    """An engine's answer: a value, a divergence claim, or why there is none."""

    value: Expr | None = None
    divergent: int | None = None
    """+1/-1: diverges to ±∞; 0: "divergent" without a sign."""
    reason: str = ""


def ask_engine(eng: str, f: Expr, x: Sym, lo: Expr | None, hi: Expr | None) -> EngineAnswer:
    """Ask Giac, Maxima or FriCAS for an antiderivative or a value."""
    try:
        cmd, names = engine_command(eng, f, x, lo, hi)
    except UnsupportedError as err:
        return EngineAnswer(reason=f"unsupported: {err}")
    status, out = run_engine(eng, engine_script(eng, cmd, lo is not None))
    if status != "ok":
        return EngineAnswer(reason=status)
    raw = extract(eng, out)
    definite = lo is not None
    if definite and eng == "maxima" and ("is divergent" in out or "Principal Value" in out):
        return EngineAnswer(divergent=0, reason="divergent")
    if raw is None or raw == "r":
        return EngineAnswer(reason="no result")
    if definite:
        plus, minus = _INFINITY[eng]
        if raw in (plus, f"{plus}()"):
            return EngineAnswer(divergent=1)
        if raw in (minus, f"{minus}()"):
            return EngineAnswer(divergent=-1)
    try:
        value = Reader(raw, eng, {v: k for k, v in names.items()}).read()
    except UnreadableError as err:
        return EngineAnswer(reason=f"unreadable ({err}): {raw[:80]}")
    except RecursionError:
        return EngineAnswer(reason="unreadable (too deep)")
    return EngineAnswer(value=value)


def ask_sympy(f: Expr, x: Sym, lo: Expr | None, hi: Expr | None) -> EngineAnswer:
    """Ask SymPy (through :mod:`incal.oracle`)."""
    try:
        if lo is None or hi is None:
            try:
                return EngineAnswer(value=integrate(f, x, SYMPY_SECONDS))
            except OracleTimeoutError:
                raise
            except OracleError:
                if not has_odd_root(f):
                    raise
                # real odd roots give cases; integrate u^{1/k} and repair the roots
                return EngineAnswer(value=integrate(principal_powers(f), x, SYMPY_SECONDS))
        value = integrate_definite(f, x, lo, hi, SYMPY_SECONDS)
    except OracleTimeoutError:
        return EngineAnswer(reason="timeout")
    except (OracleError, TypeError, ValueError, NotImplementedError, RecursionError) as err:
        return EngineAnswer(reason=f"no answer: {str(err)[:80]}")
    if isinstance(value, Const) and value.kind is ConstKind.INF:
        return EngineAnswer(divergent=1)
    if isinstance(value, Const) and value.kind is ConstKind.NEG_INF:
        return EngineAnswer(divergent=-1)
    return EngineAnswer(value=value)


def ask(name: str, f: Expr, x: Sym, lo: Expr | None = None, hi: Expr | None = None) -> EngineAnswer:
    """Ask one oracle."""
    if name == "sympy":
        return ask_sympy(f, x, lo, hi)
    return ask_engine(name, f, x, lo, hi)


# -- solving and checking one problem -------------------------------------------------------
def readable_forms(name: str, value: Expr) -> list[Expr]:
    """An engine's answer read back through SymPy (``to_sympy`` then
    ``from_sympy``: folded constants, ordered terms), then as received."""
    if name == "sympy":
        return [value]
    try:
        with time_limit(SYMBOLIC_SECONDS):
            tidy = from_sympy(to_sympy(value))
    except (OracleError, TypeError, ValueError, ArithmeticError, RecursionError):
        return [value]
    return [tidy, value] if tidy != value else [value]


def answer_size(latex: str) -> int:
    """Node count of a stored answer (to prefer the smaller of two)."""
    return read_answer(latex).size()


def solve_indefinite(p: Problem, f: Expr, x: Sym) -> Outcome:
    """Find a verified antiderivative: the first oracle's, or the smallest
    when the first one is larger than ``SIZE_LIMIT`` nodes."""
    notes: list[str] = []
    best: Outcome | None = None
    for name in ORACLES:
        if best is not None and answer_size(best.answer) <= SIZE_LIMIT:
            break
        answer = ask(name, f, x)
        if answer.value is None:
            notes.append(f"{name}: {answer.reason}")
            continue
        why = ""
        for candidate in readable_forms(name, answer.value):
            accepted, why = accept_antiderivative(f, x, candidate)
            if accepted is None:
                continue
            found = Outcome(p.id, True, name, accepted.latex, accepted.form, accepted.status)
            if best is None or answer_size(found.answer) < answer_size(best.answer):
                best = found
            break
        else:
            notes.append(f"{name}: {why}")
    if best is None:
        return Outcome(p.id, False, notes=notes)
    best.notes = notes
    return best


def solve_definite(p: Problem, integral: Integral) -> Outcome:
    """Find a verified value (the smallest when the first one is larger than
    ``SIZE_LIMIT`` nodes), two agreeing values, or a confirmed divergence."""
    f, x = integral.expr, integral.var
    lo, hi = integral.lower, integral.upper
    assert lo is not None and hi is not None
    target = definite_target(integral, p.split_at)
    cuts = [lo, *(read_answer(s) for s in p.split_at), hi]
    notes: list[str] = []
    unknown: list[tuple[str, Expr, str]] = []
    best: Outcome | None = None
    for name in ORACLES:
        if best is not None and answer_size(best.answer) <= SIZE_LIMIT:
            break
        answer = ask(name, f, x, lo, hi)
        if answer.divergent is not None:
            if not p.divergent:
                notes.append(f"{name}: says divergent")
                continue
            ok, detail = check_divergent(f, x, cuts, answer.divergent)
            if ok:
                latex = DIVERGENT_LATEX[answer.divergent]
                return Outcome(p.id, True, name, latex, "", f"divergence: {detail}", notes=notes)
            notes.append(f"{name}: divergence not confirmed: {detail}")
            continue
        if answer.value is None:
            notes.append(f"{name}: {answer.reason}")
            continue
        if p.divergent:
            notes.append(f"{name}: gives a finite value")
            continue
        for candidate in readable_forms(name, answer.value):
            printed = stored_form(candidate)
            if printed is None:
                notes.append(f"{name}: the printed value does not parse")
                continue
            latex, value = printed
            if not finite_real(value):
                notes.append(f"{name}: {latex} is not a finite real number")
                continue
            v = equivalent(target, value)
            if v.status in OK:
                found = Outcome(p.id, True, name, latex, "", f"{v.status.value}: {v.method}")
                if best is None or answer_size(latex) < answer_size(best.answer):
                    best = found
                break
            notes.append(f"{name}: {latex}: {v.status.value}: {v.method}")
            if v.status is VStatus.UNKNOWN:
                unknown.append((name, value, latex))
                break
        if best is None:
            agreed = _two_agree(unknown)
            if agreed is not None:
                names, latex = agreed
                status = "two oracles agree; quadrature cannot certify the value"
                return Outcome(p.id, True, names, latex, "", status, notes=notes)
    if best is None:
        return Outcome(p.id, False, notes=notes)
    best.notes = notes
    return best


def _two_agree(values: list[tuple[str, Expr, str]]) -> tuple[str, str] | None:
    """The first pair of oracles whose values agree: (``"a+b"``, LaTeX)."""
    for i, (na, va, la) in enumerate(values):
        for nb, vb, _ in values[i + 1 :]:
            if equivalent(va, vb, timed_symbolic).status in OK:
                return f"{na}+{nb}", la
    return None


def solve_problem(p: Problem) -> Outcome:
    """Ask the oracles for one problem."""
    integral = read_integral(p.latex)
    if p.divergent and integral.lower is None:
        return Outcome(p.id, False, notes=["divergent = true on an indefinite integral"])
    if integral.lower is None:
        return solve_indefinite(p, integral.expr, integral.var)
    return solve_definite(p, integral)


def check_problem(p: Problem) -> Outcome:
    """Verify the stored answer of one problem (no oracle, except to
    re-confirm a two-oracle value)."""
    integral = read_integral(p.latex)
    if p.oracle is None or p.oracle_answer is None:
        return Outcome(p.id, False, notes=["no stored answer"])
    oracle, stored_answer = p.oracle, p.oracle_answer

    def keep(ok: bool, status: str = "", notes: list[str] | None = None) -> Outcome:
        form = p.oracle_form or ""
        return Outcome(p.id, ok, oracle, stored_answer, form, status, notes=notes or [])

    f, x = integral.expr, integral.var
    if integral.lower is None:
        v = check_antiderivative(f, x, read_answer(p.oracle_answer))
        ok = v.status in OK
        return keep(ok, status=f"{v.status.value}: {v.method}")
    lo, hi = integral.lower, integral.upper
    assert hi is not None
    if p.divergent:
        claims = {latex: sign for sign, latex in DIVERGENT_LATEX.items()}
        if p.oracle_answer not in claims:
            return keep(False, notes=["a divergent problem stores a value"])
        cuts = [lo, *(read_answer(s) for s in p.split_at), hi]
        ok, detail = check_divergent(f, x, cuts, claims[p.oracle_answer])
        return keep(ok, status=f"divergence: {detail}")
    value = read_answer(p.oracle_answer)
    target = definite_target(integral, p.split_at)
    if "+" not in p.oracle:
        v = equivalent(target, value)
        return keep(v.status in OK, status=f"{v.status.value}: {v.method}")
    if equivalent(target, value).status is VStatus.FAILED:
        return keep(False, status="quadrature disagrees")
    for name in p.oracle.split("+"):
        answer = ask(name, f, x, lo, hi)
        if answer.value is None or equivalent(answer.value, value).status not in OK:
            return keep(False, notes=[f"{name} no longer agrees"])
    return keep(True, status="two oracles agree")


def work(job: tuple[Problem, bool, bool]) -> Outcome:
    """One problem in a worker process: check, keep or solve."""
    p, check, recompute = job
    t0 = time.monotonic()
    try:
        with time_limit(PROBLEM_SECONDS):
            if check:
                out = check_problem(p)
            else:
                out = Outcome(p.id, False)
                if p.oracle_answer is not None and not recompute:
                    out = check_problem(p)
                    out.kept = out.ok
                if not out.ok:
                    out = solve_problem(p)
    except OracleTimeoutError:
        out = Outcome(p.id, False, notes=[f"no result within {PROBLEM_SECONDS:g} s"])
    except (ParseError, ValueError, TypeError, ArithmeticError, RecursionError) as err:
        out = Outcome(p.id, False, notes=[f"{type(err).__name__}: {err}"])
    out.seconds = time.monotonic() - t0
    return out


# -- writing the TOML file ---------------------------------------------------------------------
_MANAGED_KEYS = ("oracle", "oracle_answer", "oracle_form")


def toml_string(s: str) -> str:
    """A TOML literal string when possible (LaTeX keeps single backslashes)."""
    if "'" not in s and "\n" not in s:
        return f"'{s}'"
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def write_back(path: Path, outcomes: dict[str, Outcome]) -> int:
    """Replace the managed keys of every problem with an accepted answer;
    returns the number of problems whose stored text changed."""
    lines = path.read_text("utf-8").splitlines()
    blocks = _problem_blocks(lines)
    changed = 0
    for start, end in reversed(blocks):
        block = lines[start:end]
        pid = _block_id(block)
        out = outcomes.get(pid or "")
        if out is None or not out.ok:
            continue
        kept = [ln for ln in block if not _is_managed(ln)]
        last = max(i for i, ln in enumerate(kept) if ln.strip() and not ln.startswith("#"))
        new = [f'oracle = "{out.oracle}"', f"oracle_answer = {toml_string(out.answer)}"]
        if out.form:
            new.append(f'oracle_form = "{out.form}"')
        updated = kept[: last + 1] + new + kept[last + 1 :]
        if updated != block:
            changed += 1
        lines[start:end] = updated
    path.write_text("\n".join(lines) + "\n", "utf-8")
    return changed


def _problem_blocks(lines: list[str]) -> list[tuple[int, int]]:
    starts = [i for i, ln in enumerate(lines) if ln.strip() == "[[problem]]"]
    ends = [*starts[1:], len(lines)]
    return list(zip(starts, ends, strict=True))


def _block_id(block: list[str]) -> str | None:
    for ln in block:
        m = re.match(r'id\s*=\s*"([^"]+)"', ln)
        if m:
            return m.group(1)
    return None


def _is_managed(line: str) -> bool:
    return any(re.match(rf"{key}\s*=", line) for key in _MANAGED_KEYS)


# -- report ------------------------------------------------------------------------------------
def summary(
    problems: Sequence[Problem], outcomes: Sequence[Outcome], seconds: float, check: bool
) -> str:
    """A plain-text summary: counts, oracles, forms, failures."""
    by_id = {o.id: o for o in outcomes}
    cats: dict[str, Counter[str]] = {}
    for p in problems:
        c = cats.setdefault(p.category, Counter())
        c["total"] += 1
        c[p.difficulty] += 1
        c["ok" if by_id[p.id].ok else "fail"] += 1
    lines = ["category            total  easy medium hard   ok fail"]
    total: Counter[str] = Counter()
    for cat, c in cats.items():
        total.update(c)
        lines.append(_row(cat, c))
    lines.append(_row("TOTAL", total))
    oracles = Counter(o.oracle for o in outcomes if o.ok)
    forms = Counter(o.form for o in outcomes if o.ok and o.form)
    statuses = Counter(o.status.split(":")[0] for o in outcomes if o.ok)
    lines.append("oracles: " + ", ".join(f"{k} {v}" for k, v in sorted(oracles.items())))
    lines.append("forms: " + (", ".join(f"{k} {v}" for k, v in sorted(forms.items())) or "-"))
    lines.append("verification: " + ", ".join(f"{k} {v}" for k, v in sorted(statuses.items())))
    if check:
        lines.append(f"checked stored answers: {len(outcomes)}")
    else:
        kept = sum(o.kept for o in outcomes)
        lines.append(f"kept stored answers: {kept}; asked the oracles: {len(outcomes) - kept}")
    failures = [o for o in outcomes if not o.ok]
    lines.append(f"failures: {len(failures)}")
    lines.extend(f"  {o.id}: {'; '.join(o.notes) or o.status}" for o in failures)
    slow = sorted(outcomes, key=lambda o: -o.seconds)[:5]
    lines.append("slowest: " + ", ".join(f"{o.id} {o.seconds:.1f} s" for o in slow))
    lines.append(f"wall time: {seconds:.1f} s")
    return "\n".join(lines)


def _row(name: str, c: Counter[str]) -> str:
    return (
        f"{name:<19}{c['total']:>6}{c['easy']:>6}{c['medium']:>7}{c['hard']:>5}"
        f"{c['ok']:>5}{c['fail']:>5}"
    )


def markdown(problems: Sequence[Problem], outcomes: Sequence[Outcome]) -> str:
    """Markdown tables for the corpus notes: oracle and form per category."""
    by_id = {o.id: o for o in outcomes}
    rows: dict[str, Counter[str]] = {}
    for p in problems:
        o = by_id[p.id]
        c = rows.setdefault(p.category, Counter())
        c[o.oracle if o.ok else "none"] += 1
        if o.form:
            c[f"form:{o.form}"] += 1
    names = sorted({k for c in rows.values() for k in c if not k.startswith("form:")})
    out = ["| category | " + " | ".join(names) + " | ln-abs | real-root |"]
    out.append("|---|" + "---:|" * (len(names) + 2))
    for cat, c in rows.items():
        ln_abs = sum(v for k, v in c.items() if k.startswith("form:") and "ln-abs" in k)
        root = sum(v for k, v in c.items() if k.startswith("form:") and "real-root" in k)
        cells = " | ".join(str(c[n]) for n in names)
        out.append(f"| {cat} | {cells} | {ln_abs} | {root} |")
    return "\n".join(out)


# -- main -------------------------------------------------------------------------------------
def _ensure_hash_seed() -> None:
    """Re-execute with ``PYTHONHASHSEED=0``: SymPy's output (and so the
    stored answers) depends on string hashing."""
    if os.environ.get("PYTHONHASHSEED") != "0":
        env = {**os.environ, "PYTHONHASHSEED": "0"}
        os.execve(sys.executable, [sys.executable, *sys.argv], env)


def run(problems: Sequence[Problem], check: bool, recompute: bool, jobs: int) -> Iterator[Outcome]:
    """Outcomes in file order (problems run in parallel when ``jobs > 1``)."""
    tasks = [(p, check, recompute) for p in problems]
    if jobs <= 1:
        yield from map(work, tasks)
        return
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        yield from pool.map(work, tasks, chunksize=1)


def main(argv: Sequence[str] | None = None) -> int:
    """Command-line entry point."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("corpus", nargs="?", type=Path, default=DEFAULT_CORPUS)
    parser.add_argument("--check", action="store_true", help="only verify the stored answers")
    parser.add_argument("--recompute", action="store_true", help="ask the oracles again")
    parser.add_argument("--only", default="", help="comma-separated problem ids")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--markdown", action="store_true", help="print oracle tables too")
    parser.add_argument("--quiet", action="store_true", help="no per-problem lines")
    args = parser.parse_args(argv)
    _ensure_hash_seed()
    t0 = time.monotonic()
    problems = load_problems(args.corpus)
    if args.only:
        wanted = set(args.only.split(","))
        problems = [p for p in problems if p.id in wanted]
    outcomes: list[Outcome] = []
    for out in run(problems, args.check, args.recompute, args.jobs):
        outcomes.append(out)
        if not args.quiet:
            mark = "ok  " if out.ok else "FAIL"
            what = f"{out.oracle} {out.form} {out.answer}"
            if not out.ok:
                what = "; ".join(out.notes) or out.status
            print(f"{mark} {out.id:<12} {out.seconds:6.1f}s  {what}", flush=True)
    if not args.check:
        changed = write_back(args.corpus, {o.id: o for o in outcomes})
        print(f"wrote {args.corpus} ({changed} problem(s) changed)")
    print(summary(problems, outcomes, time.monotonic() - t0, args.check))
    if args.markdown:
        print(markdown(problems, outcomes))
    return 0 if all(o.ok for o in outcomes) else 1


if __name__ == "__main__":
    sys.exit(main())
