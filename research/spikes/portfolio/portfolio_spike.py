"""Spike: how much does a *portfolio* of open-source CAS engines add over SymPy?

Wolfram|Alpha answers come from Mathematica. To approach its answer quality
with open-source software, incal would run several engines and keep the
simplest *verified* answer. This spike measures that idea on a small,
hand-picked benchmark of harder-than-textbook problems:

  * antiderivatives (checked by differentiating the engine's answer),
  * definite integrals, infinite sums, finite symbolic sums, limits
    (checked against independent high-precision numeric references).

Engines: SymPy (in a worker process), Rubi via the `rubi-integrate` Python
port (antiderivatives only), Maxima, Giac and FriCAS (one subprocess per
problem). No engine's claim is trusted: every answer is re-verified here.

Usage (needs sympy>=1.15, rubi-integrate, mpmath, and maxima (+ maxima-share),
giac, fricas and gp on PATH):
    python portfolio_spike.py > portfolio_results.md

Throw-away research code. It reads engine output with SymPy's parse_expr,
which is acceptable here only because every input is our own fixed problem
list. The engine never does this: it reads engine output with its own
per-engine grammars (docs/13-wolfram-alpha-parity.md §3.2).
"""
from __future__ import annotations

import json
import os
import random
import re
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import mpmath
import sympy as sp

x, n, k = sp.symbols("x n k")
TIMEOUT = 30  # seconds per problem per engine
R = sp.Rational

# --------------------------------------------------------------------------
# Problems. ref = exact reference value (checked numerically by self_check()).
# --------------------------------------------------------------------------
PROBLEMS: list[dict] = []


def anti(pid, f):
    PROBLEMS.append(dict(id=pid, kind="antiderivative", f=f, var=x))


def defi(pid, f, a, b, ref):
    PROBLEMS.append(dict(id=pid, kind="definite", f=f, var=x, a=a, b=b, ref=ref))


def isum(pid, f, a, ref):
    PROBLEMS.append(dict(id=pid, kind="sum", f=f, var=n, a=a, b=sp.oo, ref=ref))


def fsum(pid, f, a, ref):
    PROBLEMS.append(dict(id=pid, kind="finite_sum", f=f, var=k, a=a, b=n, ref=ref))


def lim(pid, f, point, ref, var=x, side="+-"):
    PROBLEMS.append(dict(id=pid, kind="limit", f=f, var=var, point=point, side=side, ref=ref))


sqrt, sin, cos, tan, exp, log = sp.sqrt, sp.sin, sp.cos, sp.tan, sp.exp, sp.log
atan, asin, pi, oo, E = sp.atan, sp.asin, sp.pi, sp.oo, sp.E

for i, f in enumerate([
    1/(x**4 + 1), sqrt(tan(x)), x**2*exp(x)*sin(x), atan(x)/x**2,
    x/sqrt(x**4 + 1), exp(x)/(1 + exp(2*x)), sin(x)**6, 1/cos(x)**5,
    x**3*sqrt(1 - x**2), 1/(x*sqrt(x**2 - 1)), log(x)**3, x*asin(x),
    1/(x**2 + 1)**3, (x**2 + 1)/(x**4 + 1), sin(log(x)), atan(sqrt(x)),
    sqrt(1 - x**2)/x**4, 1/(x**4 - x**2 + 1), tan(x)**5, 1/sp.cosh(x),
    x*exp(x)/(1 + x)**2, 1/(x**5 - x), x**4*exp(-x**2), 1/(2 + sin(x)),
    sqrt(x**2 + 2*x + 5), 1/(1 + x**3), x**2*atan(x), sqrt(1 + sqrt(x)),
    log(x)/(1 + x)**2, exp(x)/x, sin(x)/x, log(x)/(1 - x),
], 1):
    anti(f"a{i:02d}", f)

defi("d01", sin(x)/x, 0, oo, pi/2)
defi("d02", log(x)/(1 + x), 0, 1, -pi**2/12)
defi("d03", exp(-x**2)*cos(x), 0, oo, sqrt(pi)/2*exp(-R(1, 4)))
defi("d04", log(sin(x)), 0, pi/2, -pi/2*log(2))
defi("d05", x**3/(exp(x) - 1), 0, oo, pi**4/15)
defi("d06", 1/(1 + x**4), 0, oo, pi/(2*sqrt(2)))
defi("d07", 1/(2 + cos(x)), 0, 2*pi, 2*pi/sqrt(3))
defi("d08", exp(-x**2), -oo, oo, sqrt(pi))
defi("d09", atan(x)/x, 0, 1, sp.Catalan)
defi("d10", log(x)/(1 + x**2), 0, oo, 0)
defi("d11", x*sin(x)/(1 + cos(x)**2), 0, pi, pi**2/4)
defi("d12", x**4*(1 - x)**4/(1 + x**2), 0, 1, R(22, 7) - pi)
defi("d13", exp(-x)*log(x), 0, oo, -sp.EulerGamma)
defi("d14", log(1 + x)/(1 + x**2), 0, 1, pi*log(2)/8)
defi("d15", sin(x)**2/x**2, 0, oo, pi/2)
defi("d16", 1/x**2, -1, 1, oo)
defi("d17", sqrt(x)*exp(-x), 0, oo, sqrt(pi)/2)
defi("d18", 1/sqrt(x*(1 - x)), 0, 1, pi)

isum("s01", 1/n**2, 1, pi**2/6)
isum("s02", 1/n**4, 1, pi**4/90)
isum("s03", (-1)**n/(2*n + 1), 0, pi/4)
isum("s04", 1/(n*(n + 1)), 1, 1)
isum("s05", n/2**n, 1, 2)
isum("s06", 1/(n**2 + 1), 1, (pi*sp.coth(pi) - 1)/2)
isum("s07", (-1)**(n + 1)/n, 1, log(2))
isum("s08", 1/sp.factorial(n), 0, E)
isum("s09", 1/(n*(n + 2)), 1, R(3, 4))
isum("s10", 1/(4*n**2 - 1), 1, R(1, 2))
isum("s11", n**2/3**n, 1, R(3, 2))
isum("s12", 1/sp.binomial(2*n, n), 0, R(4, 3) + 2*sqrt(3)*pi/27)
isum("s13", 1/n**3, 1, sp.zeta(3))

fsum("f01", k**3, 1, n**2*(n + 1)**2/4)
fsum("f02", k*2**k, 1, (n - 1)*2**(n + 1) + 2)
fsum("f03", sp.binomial(n, k)**2, 0, sp.binomial(2*n, n))
fsum("f04", 1/(k*(k + 1)), 1, n/(n + 1))
fsum("f05", 1/((2*k - 1)*(2*k + 1)), 1, n/(2*n + 1))

lim("l01", (sin(x) - x)/x**3, 0, -R(1, 6))
lim("l02", x*(pi/2 - atan(x)), oo, 1)
lim("l03", x**x, 0, 1, side="+")
lim("l04", 1/sin(x)**2 - 1/x**2, 0, R(1, 3))
lim("l05", x - sqrt(x**2 + x), oo, -R(1, 2))
lim("l06", (exp(x) - 1 - x)/x**2, 0, R(1, 2))
lim("l07", ((x + 1)/(x - 1))**x, oo, exp(2))
lim("l08", (tan(x) - sin(x))/x**3, 0, R(1, 2))
lim("l09", x**(1/x), oo, 1)
lim("l10", ((1 + x)**(1/x) - E)/x, 0, -E/2)
lim("l11", sp.factorial(n)**(1/n)/n, oo, exp(-1), var=n)
lim("l12", (x**R(1, 3) - 1)/(sqrt(x) - 1), 1, R(2, 3))
lim("l13", cos(x)**(1/x**2), 0, exp(-R(1, 2)))
lim("l14", x**2*(1 - cos(1/x)), oo, R(1, 2))
lim("l15", sp.gamma(x + R(1, 2))/(sp.gamma(x)*sqrt(x)), oo, 1)
lim("l16", log(x)**2/sqrt(x), oo, 0)
lim("l17", x*log(x), 0, 0, side="+")
lim("l18", (1 + 1/x)**x, oo, E)
lim("l19", (2**x + 3**x)**(1/x), oo, 3)
lim("l20", (sqrt(1 + x) - sqrt(1 - x))/x, 0, 1)


# --------------------------------------------------------------------------
# Rendering problems in each engine's syntax
# --------------------------------------------------------------------------
FUNC_NAMES = {
    "maxima": {"log": "log", "gamma": "gamma", "binomial": "binomial"},
    "giac": {"log": "ln", "gamma": "Gamma", "binomial": "comb"},
    "fricas": {"log": "log", "gamma": "Gamma", "binomial": "binomial"},
}
CONSTS = {
    "maxima": {"pi": "%pi", "E": "%e", "oo": "inf", "-oo": "minf"},
    "giac": {"pi": "pi", "E": "exp(1)", "oo": "+infinity", "-oo": "-infinity"},
    "fricas": {"pi": "%pi", "E": "%e", "oo": "%plusInfinity", "-oo": "%minusInfinity"},
}


def render(e, eng: str) -> str:
    e = sp.S(e)  # problem bounds may be plain ints (our own data, not user input)
    c = CONSTS[eng]
    if e is sp.pi:
        return c["pi"]
    if e is sp.E:
        return c["E"]
    if e is sp.oo:
        return c["oo"]
    if e is sp.S.NegativeInfinity:
        return c["-oo"]
    if e.is_Symbol:
        return e.name
    if e.is_Integer:
        return f"({e})" if e < 0 else str(e)
    if e.is_Rational:
        return f"({e.p}/{e.q})"
    if e.is_Add:
        return "(" + "+".join(render(a, eng) for a in e.args) + ")"
    if e.is_Mul:
        return "(" + "*".join(render(a, eng) for a in e.args) + ")"
    if e.is_Pow:
        if e.base is sp.E:
            return f"exp({render(e.exp, eng)})"
        return f"({render(e.base, eng)})^({render(e.exp, eng)})"
    if isinstance(e, sp.exp):
        return f"exp({render(e.args[0], eng)})"
    name = type(e).__name__
    name = FUNC_NAMES[eng].get(name, name)
    return f"{name}(" + ",".join(render(a, eng) for a in e.args) + ")"


def command(p: dict, eng: str) -> str:
    f, v = render(p["f"], eng), p["var"].name
    kind = p["kind"]
    if kind == "antiderivative":
        return f"integrate({f},{v})" if eng != "fricas" else f"integrate({f},{v})"
    if kind == "definite":
        a, b = render(p["a"], eng), render(p["b"], eng)
        if eng == "fricas":
            return f'integrate({f},{v}={a}..{b},"noPole")'
        return f"integrate({f},{v},{a},{b})"
    if kind in ("sum", "finite_sum"):
        a, b = render(p["a"], eng), render(p["b"], eng)
        if eng == "maxima":
            return f"simplify_sum(sum({f},{v},{a},{b}))"
        if eng == "fricas":
            if kind == "sum":  # FriCAS: closed partial sum, then a limit
                return f"limit(sum({f},{v}={a}..mm),mm=%plusInfinity)"
            return f"sum({f},{v}={a}..{b})"
        return f"sum({f},{v},{a},{b})"
    if kind == "limit":
        pt, side = render(p["point"], eng), p["side"]
        if eng == "maxima":
            return f"limit({f},{v},{pt}" + (",plus)" if side == "+" else ")")
        if eng == "giac":
            return f"limit({f},{v},{pt}" + (",1)" if side == "+" else ")")
        return f"limit({f},{v}={pt}" + (',"right")' if side == "+" else ")")
    raise ValueError(kind)


def script(p: dict, eng: str) -> str:
    cmd = command(p, eng)
    if eng == "maxima":
        return ('display2d:false$ linel:1000000$ load("simplify_sum")$ '
                f'r:{cmd}$ print("@@",string(r))$')
    if eng == "giac":
        return f'r:={cmd};\nprint("@@"+string(r));\n'
    # FriCAS: results of definite integrals and limits are unions.
    if p["kind"] in ("definite", "limit", "sum"):
        out = "unparse((r::OrderedCompletion(Expression(Integer)))::InputForm)"
    else:
        out = "unparse(r::InputForm)"
    return (")set output algebra off\n)set messages type off\n"
            f"r := {cmd}\noutput(\"@@\", {out})\n)quit\n")


def run_external(p: dict, eng: str) -> dict:
    text = script(p, eng)
    if eng == "maxima":
        argv, stdin = ["maxima", "--very-quiet", f"--batch-string={text}"], ""
    elif eng == "giac":
        argv, stdin = ["giac"], text
    else:
        argv, stdin = ["fricas", "-nosman"], text
    t0 = time.time()
    proc = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        out, _ = proc.communicate(stdin, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)  # the engine may have spawned children
        proc.communicate()
        return dict(status="timeout", raw="", seconds=TIMEOUT)
    dt = time.time() - t0
    raw = extract(out, eng)
    if raw == "r":  # the assignment r := ... failed: the engine raised an error
        if re.search(r"\bis divergent", out):
            raw = "divergent"  # Maxima: "defint: integral is divergent."
        elif "pole in path of integration" in out:
            raw = "failed"  # FriCAS refuses; no value claimed
        else:
            raw = None
    return dict(status="ok" if raw else "error", raw=raw or "", seconds=dt)


def extract(out: str, eng: str) -> str | None:
    if eng == "fricas":
        m = re.search(r"@@\s*\n?(.*?)(?:\n\(\d+\) ->|\Z)", out, re.S)
        if not m:
            return "failed" if "from type failed" in out else None
        body = "".join(line.strip() for line in m.group(1).splitlines())
        return body.strip().strip('"') or None
    if eng == "giac":
        m = re.findall(r"^@@(.*)$", out, re.M)
        return m[-1].strip() if m else None
    m = re.findall(r"^@@ (.*)$", out, re.M)
    return m[-1].strip() if m else None


# --------------------------------------------------------------------------
# Converting engine output back to SymPy
# --------------------------------------------------------------------------
UNSOLVED_MARKERS = {
    "maxima": ["integrate(", "'sum", "sum(", "limit(", "simplify_sum(", "und", "ind"],
    "giac": ["integrate(", "sum(", "limit(", "undef", "bounded_function"],
    "fricas": ["integral(", "failed", "potentialPole", "summation(", "sum("],
}


def _fdilog(z):  # FriCAS dilog(z) = Li2(1 - z)
    return sp.polylog(2, 1 - z)


LOCALS = {name: getattr(sp, name) for name in [
    "E", "pi", "I", "oo", "zoo", "EulerGamma", "Catalan", "log", "exp", "sqrt",
    "sin", "cos", "tan", "cot", "sec", "csc", "asin", "acos", "atan", "acot",
    "atan2", "sinh", "cosh", "tanh", "coth", "sech", "csch", "asinh", "acosh",
    "atanh", "erf", "erfi", "erfc", "Ei", "Si", "Ci", "Shi", "Chi", "li",
    "polylog", "gamma", "uppergamma", "lowergamma", "zeta", "polygamma",
    "digamma", "Abs", "sign", "binomial", "factorial", "floor",
]}
LOCALS.update(x=x, n=n, k=k, _fdilog=_fdilog,
              nthRoot=lambda a, m: a**sp.Rational(1, m))


def _postfix_factorial(s: str) -> str:
    while "!" in s:
        i = s.index("!")
        j = i - 1
        if s[j] == ")":
            depth = 0
            while j >= 0:
                depth += {")": 1, "(": -1}.get(s[j], 0)
                if depth == 0:
                    break
                j -= 1
        else:
            while j > 0 and (s[j - 1].isalnum() or s[j - 1] == "_"):
                j -= 1
        s = s[:j] + "factorial(" + s[j:i] + ")" + s[i + 1:]
    return s


def to_sympy(raw: str, eng: str):
    s = raw
    for marker in UNSOLVED_MARKERS[eng]:
        if marker.isalnum():
            pattern = r"\b" + marker + r"\b"
        else:
            pattern = r"(?<![A-Za-z_])" + re.escape(marker)
        if re.search(pattern, s):
            return "unsolved"
    if eng == "maxima":
        s = re.sub(r"li\[(\d+)\]\(", r"polylog(\1,", s)
        s = re.sub(r"psi\[(\d+)\]\(", r"polygamma(\1,", s)
        for a, b in [("%pi", "pi"), ("%e", "E"), ("%i", "I"), ("%gamma", "EulerGamma"),
                     ("expintegral_ei", "Ei"), ("expintegral_si", "Si"),
                     ("expintegral_ci", "Ci"), ("gamma_incomplete", "uppergamma"),
                     ("abs(", "Abs("), ("signum(", "sign(")]:
            s = s.replace(a, b)
        s = re.sub(r"\bminf\b", "(-oo)", s)
        s = re.sub(r"\binf\b", "oo", s)
        s = re.sub(r"\binfinity\b", "zoo", s)
        s = _postfix_factorial(s)
    elif eng == "giac":
        s = s.replace("ln(", "log(").replace("abs(", "Abs(").replace("Gamma(", "gamma(")
        s = s.replace("Zeta(", "zeta(").replace("euler_gamma", "EulerGamma")
        s = s.replace("+infinity", "oo").replace("-infinity", "(-oo)")
        s = re.sub(r"\binfinity\b", "zoo", s)
        s = re.sub(r"\be\b", "E", s)
        s = re.sub(r"\bi\b", "I", s)
    else:
        for a, b in [("pi()", "pi"), ("%pi", "pi"), ("%e", "E"), ("%i", "I"),
                     ("%plusInfinity", "oo"), ("%minusInfinity", "(-oo)"),
                     ("%infinity", "zoo"), ("Gamma(", "gamma("), ("abs(", "Abs("),
                     ("dilog(", "_fdilog(")]:
            s = s.replace(a, b)
    s = s.replace("^", "**")
    if s.startswith("[") or "%" in s:
        return None
    try:
        return sp.parse_expr(s, local_dict=LOCALS)
    except Exception:  # noqa: BLE001 - any parse failure means "unparsed"
        return None


# --------------------------------------------------------------------------
# Verification (independent of every engine)
# --------------------------------------------------------------------------
def close(a: complex, b: complex, tol=1e-10) -> bool:
    return abs(a - b) <= tol * max(1.0, abs(b))


def num(e, subs=None) -> complex:
    # Exact rational sample points + 50 digits: float inputs lose digits to
    # cancellation near poles and caused false "wrong" verdicts.
    if subs:
        subs = {s_: sp.Rational(str(v)) if isinstance(v, float) else v
                for s_, v in subs.items()}
        e = e.subs(subs)
    return complex(sp.N(e, 50))


def verify(p: dict, ans) -> str:
    """Return 'correct' or 'wrong' for a parsed answer."""
    try:
        if ans.has(sp.Integral, sp.Sum, sp.Limit, sp.nan) or ans in (sp.zoo,):
            return "unsolved"
        kind = p["kind"]
        if kind == "antiderivative":
            v = sp.Symbol(p["var"].name, real=True)
            f = p["f"].subs(p["var"], v)
            dF = sp.diff(ans.subs(p["var"], v), v)
            used = 0
            for pt in (0.3, 0.7, 1.3, 2.2, 3.1, 4.7, -0.6, -1.7, -3.4):
                fv = num(f, {v: pt})
                if fv != fv or abs(fv.imag) > 1e-25 or abs(fv) > 1e12:
                    continue  # outside the integrand's real domain
                used += 1
                if not close(num(dF, {v: pt}), fv, 1e-9):
                    return "wrong"
            return "correct" if used >= 2 else "unsolved"
        if kind == "finite_sum":
            for m in (3, 6, 11):
                direct = sum(num(p["f"], {p["var"]: j, n: m}) for j in range(int(p["a"]), m + 1))
                if not close(num(ans, {n: m}), direct):
                    return "wrong"
            return "correct"
        ref = p["ref"]
        if ref in (sp.oo, -sp.oo):
            return "correct" if ans == ref else "wrong"
        return "correct" if close(num(ans), num(ref)) else "wrong"
    except Exception:  # noqa: BLE001 - e.g. evaluation errors on odd output
        return "unparsed"


# --------------------------------------------------------------------------
# SymPy and Rubi run in worker processes (pure Python: SIGALRM timeouts work)
# --------------------------------------------------------------------------
class _Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise _Timeout()


def worker(engine: str):
    signal.signal(signal.SIGALRM, _alarm)
    if engine == "rubi":
        from rubi_integrate import rubi_integrate
        rubi_integrate(x, x)  # load rules before timing
    for p in PROBLEMS:
        if engine == "rubi" and p["kind"] != "antiderivative":
            continue
        t0 = time.time()
        signal.alarm(TIMEOUT)
        try:
            f, v = p["f"], p["var"]
            if engine == "rubi":
                r = rubi_integrate(f, v)
            elif p["kind"] == "antiderivative":
                r = sp.integrate(f, v)
            elif p["kind"] == "definite":
                r = sp.integrate(f, (v, p["a"], p["b"]))
            elif p["kind"] in ("sum", "finite_sum"):
                r = sp.summation(f, (v, p["a"], p["b"]))
            else:
                r = sp.limit(f, v, p["point"], dir=p["side"])
            out = dict(status="ok", raw=sp.srepr(r))
        except _Timeout:
            out = dict(status="timeout", raw="")
        except Exception as e:  # noqa: BLE001
            out = dict(status="error", raw=type(e).__name__)
        finally:
            signal.alarm(0)
        out.update(id=p["id"], seconds=time.time() - t0)
        print(json.dumps(out), flush=True)


def run_worker(engine: str) -> dict[str, dict]:
    cp = subprocess.run([sys.executable, __file__, "--worker", engine],
                        capture_output=True, text=True)
    res = {}
    for line in cp.stdout.splitlines():
        if line.startswith("{"):
            d = json.loads(line)
            res[d.pop("id")] = d
    return res


def classify_python(p, r: dict, engine: str) -> str:
    if r["status"] != "ok":
        return r["status"]
    if "Integral(" in r["raw"]:  # Integral or NonElementaryIntegral: gave up
        return "unsolved"
    expr = sp.sympify(r["raw"])  # srepr produced by our own worker
    if engine == "rubi" and any(type(a).__name__ == "Int" for a in sp.preorder_traversal(expr)):
        return "unsolved"
    return verify(p, expr)


def classify_external(p, r: dict, eng: str) -> str:
    if r["status"] != "ok":
        return r["status"]
    if r["raw"] == "divergent":
        return "correct" if p.get("ref") in (sp.oo, -sp.oo) else "wrong"
    if r["raw"] == "failed":
        return "unsolved"
    expr = to_sympy(r["raw"], eng)
    if expr == "unsolved":
        return "unsolved"
    if expr is None:
        return "unparsed"
    return verify(p, expr)


# --------------------------------------------------------------------------
# Reference self-check and number-theory timing
# --------------------------------------------------------------------------
def self_check() -> list[str]:
    """Check every exact reference against an independent mpmath computation."""
    mpmath.mp.dps = 60
    bad = []
    for p in PROBLEMS:
        kind, ref = p["kind"], p.get("ref")
        if kind in ("antiderivative", "finite_sum") or ref in (sp.oo, -sp.oo):
            continue
        fm = sp.lambdify(p["var"], p["f"], "mpmath")
        refv = mpmath.mpmathify(sp.N(ref, 60))
        if kind == "definite":
            a, b = (mpmath.mpmathify(sp.N(t, 60)) if t not in (sp.oo, -sp.oo)
                    else (mpmath.inf if t == sp.oo else -mpmath.inf) for t in (p["a"], p["b"]))
            vals = [mpmath.quad(fm, [a, b])]
            if b == mpmath.inf:
                vals.append(mpmath.quadosc(fm, [a, b], omega=1))
            ok = any(abs(v - refv) < mpmath.mpf(10)**-8 for v in vals)
        elif kind == "sum":
            ok = abs(mpmath.nsum(fm, [int(p["a"]), mpmath.inf]) - refv) < mpmath.mpf(10)**-10
        else:
            mpmath.mp.dps = 150
            pt = p["point"]
            if pt == sp.oo:
                probes = [mpmath.mpf(10)**40]
            else:
                c = mpmath.mpf(sp.N(pt, 60))
                probes = [c + mpmath.mpf(10)**-30]
                if p["side"] == "+-":
                    probes.append(c - mpmath.mpf(10)**-30)
            ok = all(abs(fm(t) - refv) < mpmath.mpf(10)**-6 for t in probes)
            mpmath.mp.dps = 60
        if not ok:
            bad.append(p["id"])
    return bad


def number_theory_timing() -> list[tuple]:
    p1 = sp.nextprime(10**24 + 7919)
    p2 = sp.nextprime(3 * 10**25 + 104729)
    cases = [("2^128+1", 2**128 + 1), (f"{len(str(p1*p2))}-digit semiprime", p1 * p2)]
    rows = []
    for label, N in cases:
        t0 = time.time()
        try:
            cp = subprocess.run([sys.executable, "-c",
                                 f"import sympy; print(sympy.factorint({N}))"],
                                capture_output=True, text=True, timeout=120)
            sym = f"{time.time() - t0:.2f} s" if cp.returncode == 0 else "error"
        except subprocess.TimeoutExpired:
            sym = "> 120 s (timeout)"
        t0 = time.time()
        cp = subprocess.run(["gp", "-q"], input=f"factor({N})\n", capture_output=True,
                            text=True, timeout=120)
        gp = f"{time.time() - t0:.2f} s"
        rows.append((label, sym, gp))
    return rows


# --------------------------------------------------------------------------
# Report
# --------------------------------------------------------------------------
ENGINES = ["sympy", "rubi", "maxima", "giac", "fricas"]
MARK = {"correct": "✓", "wrong": "**✗ wrong**", "unsolved": "–", "timeout": "⏱",
        "error": "err", "unparsed": "?", "n/a": " "}


def main():
    random.seed(0)
    bad_refs = self_check()
    with ThreadPoolExecutor(max_workers=2) as pool:
        fut_py = {e: pool.submit(run_worker, e) for e in ("sympy", "rubi")}
        ext = {}
        with ThreadPoolExecutor(max_workers=2) as epool:
            jobs = {(p["id"], e): epool.submit(run_external, p, e)
                    for p in PROBLEMS for e in ("maxima", "giac", "fricas")}
            for key, fut in jobs.items():
                ext[key] = fut.result()
        py = {e: f.result() for e, f in fut_py.items()}

    table, answers = {}, {}
    for p in PROBLEMS:
        row = {}
        for e in ENGINES:
            if e in py:
                r = py[e].get(p["id"])
                row[e] = (classify_python(p, r, e), r["seconds"]) if r else ("n/a", 0.0)
                if r and r["status"] == "ok":
                    answers[(p["id"], e)] = sp.sstr(sp.sympify(r["raw"]))
            else:
                r = ext[(p["id"], e)]
                row[e] = (classify_external(p, r, e), r["seconds"])
                answers[(p["id"], e)] = r["raw"]
        table[p["id"]] = row

    print(f"SymPy {sp.__version__}; timeout {TIMEOUT} s per problem per engine.\n")
    if bad_refs:
        print(f"**Reference self-check failed for: {', '.join(bad_refs)}**\n")
    else:
        print("All numeric references passed an independent mpmath self-check.\n")

    kinds = ["antiderivative", "definite", "sum", "finite_sum", "limit"]
    print("## Summary (correct answers, verified independently)\n")
    print("| kind | problems | " + " | ".join(ENGINES) + " | portfolio (union) |")
    print("|---|---|" + "---|" * len(ENGINES) + "---|")
    totals = {e: 0 for e in ENGINES}
    tot_n = tot_union = 0
    wrong = {e: [] for e in ENGINES}
    for kind in kinds:
        ps = [p for p in PROBLEMS if p["kind"] == kind]
        cells = []
        for e in ENGINES:
            c = sum(table[p["id"]][e][0] == "correct" for p in ps)
            applicable = sum(table[p["id"]][e][0] != "n/a" for p in ps)
            totals[e] += c
            cells.append(f"{c}" if applicable else "n/a")
            wrong[e] += [p["id"] for p in ps if table[p["id"]][e][0] == "wrong"]
        union = sum(any(table[p["id"]][e][0] == "correct" for e in ENGINES) for p in ps)
        tot_n += len(ps)
        tot_union += union
        print(f"| {kind} | {len(ps)} | " + " | ".join(cells) + f" | **{union}** |")
    print(f"| **total** | {tot_n} | " + " | ".join(str(totals[e]) for e in ENGINES)
          + f" | **{tot_union}** |")

    print("\n## Wrong answers returned (caught by verification)\n")
    for e in ENGINES:
        print(f"- {e}: {', '.join(wrong[e]) if wrong[e] else 'none'}")
    print("\n| id | engine | answer returned (truncated) | expected |")
    print("|---|---|---|---|")
    for e in ENGINES:
        for pid in wrong[e]:
            p = next(q for q in PROBLEMS if q["id"] == pid)
            got = answers.get((pid, e), "")
            got = (got[:150] + " …") if len(got) > 150 else got
            exp = "an antiderivative" if p["kind"] == "antiderivative" else sp.sstr(p.get("ref"))
            print(f"| {pid} | {e} | `{got.replace('|', '\\|')}` | `{exp}` |")

    print("\n## Median time per solved problem (s)\n")
    for e in ENGINES:
        ts = sorted(t for row in table.values() for (st, t) in [row[e]] if st == "correct")
        print(f"- {e}: {ts[len(ts)//2]:.2f}" if ts else f"- {e}: –")

    print("\n## Per problem\n")
    print("Legend: ✓ correct · ✗ wrong · – no answer · ⏱ timeout · err engine error · ? output not parsed\n")
    print("| id | problem | " + " | ".join(ENGINES) + " |")
    print("|---|---|" + "---|" * len(ENGINES))
    for p in PROBLEMS:
        desc = sp.sstr(p["f"]).replace("|", "\\|")
        if p["kind"] == "definite":
            desc = f"∫ {desc} d{p['var']}, {p['a']}..{p['b']}"
        elif p["kind"] in ("sum", "finite_sum"):
            desc = f"Σ {desc}, {p['var']}={p['a']}..{p['b']}"
        elif p["kind"] == "limit":
            desc = f"lim {desc}, {p['var']}→{p['point']}{'⁺' if p['side'] == '+' else ''}"
        else:
            desc = f"∫ {desc} d{p['var']}"
        cells = [MARK[table[p['id']][e][0]] for e in ENGINES]
        print(f"| {p['id']} | `{desc}` | " + " | ".join(cells) + " |")

    print("\n## Number theory: integer factorization time\n")
    print("| number | SymPy `factorint` | PARI/GP `factor` |")
    print("|---|---|---|")
    for row in number_theory_timing():
        print("| " + " | ".join(row) + " |")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--worker":
        worker(sys.argv[2])
    else:
        main()
