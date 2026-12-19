"""rubi-integrate worker for the Rubi provider spike (runs in its own venv).

Started by ``adapter.py`` as ``<venv>/bin/python -I worker.py``. It does not
import ``incal``: it lives in a separate virtual environment
(``rubi-integrate`` and its dependencies are not dependencies of the engine).

Protocol: one JSON object per line on stdin and stdout.

* Start-up: import ``rubi_integrate``, run one integral to load all rules and
  build the matcher, then print ``{"ready": true, …}`` (versions, timings,
  memory).
* Request: ``{"id", "expr", "var", "symbols", "seconds", "trace"}``. ``expr``
  is an expression tree (see :func:`build`); ``symbols`` maps every symbol name
  to its domain. The answer is ``{"id", "status", "answer", "rules", …}`` with
  ``status`` one of ``ok``, ``unevaluated``, ``timeout``, ``error``.

**No strings are evaluated.** The tree is built node by node from a whitelist
of node kinds and functions (no ``sympify``/``parse_expr``/``eval``). The
answer is printed by :func:`mathematica` (our own printer: SymPy's
``mathematica_code`` prints ``elliptic_f`` as ``EllipticE`` and some functions
in lower case), fully parenthesized; anything outside the table is printed as
``Unknown$name`` so that the reader on the other side rejects it.

**Isolation.** After the rules are loaded the worker becomes a *zygote*: every
request runs in a ``fork()``-ed child (copy-on-write, a few milliseconds) under
an address-space limit, and the child is killed when it passes its deadline.
The zygote itself never integrates, so a timeout does not cost the one-minute
rule load, and every problem starts from the same state (no cache carries over
from one problem to the next).
"""

from __future__ import annotations

import gc
import json
import os
import resource
import select
import signal
import sys
import time
from typing import Any

T_START = time.perf_counter()

import sympy  # noqa: E402

CHILD_EXTRA_BYTES = 3 * 1024**3
"""Address space a child may add to the zygote's (``RLIMIT_AS``)."""


def emit(obj: dict[str, Any]) -> None:
    sys.stdout.write(json.dumps(obj) + "\n")
    sys.stdout.flush()


# -- JSON tree → SymPy (whitelist) -------------------------------------------------------------
UNARY = {
    "sin": sympy.sin,
    "cos": sympy.cos,
    "tan": sympy.tan,
    "cot": sympy.cot,
    "sec": sympy.sec,
    "csc": sympy.csc,
    "arcsin": sympy.asin,
    "arccos": sympy.acos,
    "arctan": sympy.atan,
    "arccot": sympy.acot,
    "arcsec": sympy.asec,
    "arccsc": sympy.acsc,
    "sinh": sympy.sinh,
    "cosh": sympy.cosh,
    "tanh": sympy.tanh,
    "coth": sympy.coth,
    "sech": sympy.sech,
    "csch": sympy.csch,
    "arsinh": sympy.asinh,
    "arcosh": sympy.acosh,
    "artanh": sympy.atanh,
    "exp": sympy.exp,
    "ln": sympy.log,
    "abs": sympy.Abs,
    "erf": sympy.erf,
    "erfc": sympy.erfc,
    "erfi": sympy.erfi,
    "Si": sympy.Si,
    "Ci": sympy.Ci,
    "Shi": sympy.Shi,
    "Chi": sympy.Chi,
    "Ei": sympy.Ei,
    "li": sympy.li,
    "Gamma": sympy.gamma,
    "FresnelS": sympy.fresnels,
    "FresnelC": sympy.fresnelc,
}
"""IR function name → SymPy function. SymPy's ``acot``/``asec``/``acsc`` and
the inverse hyperbolic functions follow Mathematica's (= IR's) branches."""


class TreeError(ValueError):
    """A node kind or function outside the whitelist."""


def build(node: Any, syms: dict[str, sympy.Symbol]) -> sympy.Expr:
    """The SymPy expression of a JSON tree (see ``adapter.to_json``)."""
    if not isinstance(node, list) or not node or not isinstance(node[0], str):
        raise TreeError(f"not a node: {node!r:.80}")
    kind, args = node[0], node[1:]
    if kind == "int":
        (v,) = args
        if not isinstance(v, int) or isinstance(v, bool):
            raise TreeError("int")
        return sympy.Integer(v)
    if kind == "rat":
        p, q = args
        if not (isinstance(p, int) and isinstance(q, int)) or q == 0:
            raise TreeError("rat")
        return sympy.Rational(p, q)
    if kind == "sym":
        (name,) = args
        if name not in syms:
            raise TreeError(f"undeclared symbol {name!r}")
        return syms[name]
    if kind == "const":
        (c,) = args
        table = {"e": sympy.E, "pi": sympy.pi, "i": sympy.I}
        if c not in table:
            raise TreeError(f"constant {c!r}")
        return table[c]
    kids = [build(a, syms) for a in args[1:]] if kind == "fn" else [build(a, syms) for a in args]
    if kind == "add":
        return sympy.Add(*kids)
    if kind == "mul":
        return sympy.Mul(*kids)
    if kind == "neg":
        (a,) = kids
        return -a
    if kind == "frac":
        num, den = kids
        return num / den
    if kind == "pow":
        base, ex = kids
        return sympy.Pow(base, ex)
    if kind == "sqrt":
        (a,) = kids
        return sympy.sqrt(a)
    if kind == "fn":
        name = args[0]
        if name == "log" and len(kids) == 2:  # log_b(z) = ln z / ln b
            return sympy.log(kids[1]) / sympy.log(kids[0])
        if name == "polylog" and len(kids) == 2:
            return sympy.polylog(kids[0], kids[1])
        fn = UNARY.get(name)
        if fn is None or len(kids) != 1:
            raise TreeError(f"function {name!r}/{len(kids)}")
        return fn(kids[0])
    raise TreeError(f"node kind {kind!r}")


def symbols(table: dict[str, str]) -> dict[str, sympy.Symbol]:
    """Plain SymPy symbols, as Rubi's Mathematica symbols carry no assumptions;
    ``positive``/``integer`` domains become SymPy assumptions."""
    out: dict[str, sympy.Symbol] = {}
    for name in sorted(table):
        dom = table[name]
        if dom == "positive":
            out[name] = sympy.Symbol(name, positive=True)
        elif dom == "integer":
            out[name] = sympy.Symbol(name, integer=True)
        elif dom == "natural":
            out[name] = sympy.Symbol(name, integer=True, nonnegative=True)
        else:
            out[name] = sympy.Symbol(name)
    return out


# -- SymPy → Mathematica InputForm (own printer) --------------------------------------------------
MMA_FUNCTIONS = {
    "sin": "Sin",
    "cos": "Cos",
    "tan": "Tan",
    "cot": "Cot",
    "sec": "Sec",
    "csc": "Csc",
    "asin": "ArcSin",
    "acos": "ArcCos",
    "atan": "ArcTan",
    "acot": "ArcCot",
    "asec": "ArcSec",
    "acsc": "ArcCsc",
    "sinh": "Sinh",
    "cosh": "Cosh",
    "tanh": "Tanh",
    "coth": "Coth",
    "sech": "Sech",
    "csch": "Csch",
    "asinh": "ArcSinh",
    "acosh": "ArcCosh",
    "atanh": "ArcTanh",
    "acoth": "ArcCoth",
    "asech": "ArcSech",
    "acsch": "ArcCsch",
    "exp": "Exp",
    "Abs": "Abs",
    "sign": "Sign",
    "erf": "Erf",
    "erfc": "Erfc",
    "erfi": "Erfi",
    "Si": "SinIntegral",
    "Ci": "CosIntegral",
    "Shi": "SinhIntegral",
    "Chi": "CoshIntegral",
    "Ei": "ExpIntegralEi",
    "li": "LogIntegral",
    "gamma": "Gamma",
    "uppergamma": "Gamma",
    "fresnels": "FresnelS",
    "fresnelc": "FresnelC",
    "polylog": "PolyLog",
    "appellf1": "AppellF1",
    "elliptic_f": "EllipticF",
    "elliptic_k": "EllipticK",
    "elliptic_pi": "EllipticPi",
    "LambertW": "ProductLog",
    "expint": "ExpIntegralE",
    "polygamma": "PolyGamma",
    "loggamma": "LogGamma",
    "zeta": "Zeta",
}
"""SymPy class name → Mathematica name, same argument order."""

MMA_HEADS = frozenset(
    {
        # heads that are Mathematica names already (rubi_integrate / sympy_wolfram classes)
        "Int",
        "CannotIntegrate",
        "Unintegrable",
        "Hypergeometric2F1",
        "HypergeometricPFQ",
        "AppellF1",
        "EllipticF",
        "EllipticE",
        "EllipticPi",
        "EllipticK",
        "ExpIntegralEi",
        "ExpIntegralE",
        "LogIntegral",
        "ProductLog",
        "PolyGamma",
        "Zeta",
        "Sign",
        "PolyLog",
        "Gamma",
        "Erf",
        "Erfi",
        "FresnelS",
        "FresnelC",
        "SinIntegral",
        "CosIntegral",
        "SinhIntegral",
        "CoshIntegral",
    }
)


def mathematica(e: Any) -> str:
    """Fully parenthesized Mathematica InputForm of a SymPy expression."""
    if isinstance(e, sympy.Integer):
        v = int(e)
        return str(v) if v >= 0 else f"(-{-v})"
    if isinstance(e, sympy.Rational):
        sign = "-" if e.p < 0 else ""
        return f"({sign}{abs(e.p)}/{e.q})"
    if isinstance(e, sympy.Float):
        return f"Unknown$Float[{e}]"
    if e is sympy.E:
        return "E"
    if e is sympy.pi:
        return "Pi"
    if e is sympy.I:
        return "I"
    if isinstance(e, sympy.Dummy):
        return f"Unknown$Dummy[{e.name}]"
    if isinstance(e, sympy.Symbol):
        return e.name
    if isinstance(e, sympy.Add):
        return "(" + "+".join(mathematica(a) for a in e.args) + ")"
    if isinstance(e, sympy.Mul):
        return "(" + "*".join(mathematica(a) for a in e.args) + ")"
    if isinstance(e, sympy.Pow):
        b, x = e.args
        if x == sympy.Rational(1, 2):
            return f"Sqrt[{mathematica(b)}]"
        return f"({mathematica(b)}^{mathematica(x)})"
    if isinstance(e, sympy.log):
        if len(e.args) != 1:
            return f"Unknown$log[{','.join(mathematica(a) for a in e.args)}]"
        return f"Log[{mathematica(e.args[0])}]"
    if isinstance(e, sympy.hyper):
        ap = ",".join(mathematica(a) for a in e.ap)
        bq = ",".join(mathematica(b) for b in e.bq)
        return f"HypergeometricPFQ[{{{ap}}},{{{bq}}},{mathematica(e.argument)}]"
    if isinstance(e, sympy.elliptic_e):
        return f"EllipticE[{','.join(mathematica(a) for a in e.args)}]"
    if isinstance(e, sympy.Function) or (isinstance(e, sympy.Basic) and e.args):
        name = type(e).__name__
        head = MMA_FUNCTIONS.get(name) or (name if name in MMA_HEADS else f"Unknown${name}")
        return f"{head}[{','.join(mathematica(a) for a in e.args)}]"
    if e is sympy.zoo or e is sympy.nan or e is sympy.oo or e is -sympy.oo:
        return f"Unknown${e}"
    return f"Unknown${type(e).__name__}"


def heads(e: Any) -> list[str]:
    """The sorted function-head names in ``e`` (for the log)."""
    found = {
        type(a).__name__
        for a in sympy.preorder_traversal(e)
        if isinstance(a, sympy.Basic)
        and a.args
        and not isinstance(a, (sympy.Add, sympy.Mul, sympy.Pow))
    }
    return sorted(found)


def unevaluated(e: Any) -> list[str]:
    """Markers that mean "no answer": an ``Int`` left, Rubi's give-up heads,
    ``zoo``/``nan``."""
    marks = sorted(
        {type(a).__name__ for a in sympy.preorder_traversal(e)}
        & {"Int", "CannotIntegrate", "Unintegrable"}
    )
    if e.has(sympy.zoo, sympy.nan):
        marks.append("zoo/nan")
    return marks


def rule_list(matched: Any) -> list[Any]:
    """``return_matched_rules`` output as JSON: ``[[module, number] | label, …]``."""
    out: list[Any] = []
    for _result, applied in matched:
        for r in applied:
            if isinstance(r, tuple):
                out.append([str(r[0]), r[1] if isinstance(r[1], int) else str(r[1])])
            else:
                out.append(str(r))
    return out


def trace_list(trace: Any) -> list[dict[str, Any]]:
    """``return_trace`` output as JSON."""
    out = []
    for t in trace:
        rule = t["rule"]
        out.append(
            {
                "depth": t["depth"],
                "status": t["status"],
                "rule": [str(rule[0]), rule[1]] if isinstance(rule, tuple) else str(rule),
                "integrand": mathematica(t["integrand"].args[0]),
            }
        )
    return out


# -- one request ---------------------------------------------------------------------------------
def solve(req: dict[str, Any]) -> dict[str, Any]:
    from rubi_integrate import rubi_integrate

    syms = symbols(req["symbols"])
    expr = build(req["expr"], syms)
    x = syms[req["var"]]
    t0 = time.perf_counter()
    if req.get("trace"):
        result, trace = rubi_integrate(expr, x, return_trace=True)
        extra: dict[str, Any] = {"trace": trace_list(trace)}
        matched_rules: list[Any] = [
            t["rule"] for t in extra["trace"] if str(t["status"]).startswith("accepted")
        ]
    else:
        result, matched = rubi_integrate(expr, x, return_matched_rules=True)
        extra = {}
        matched_rules = rule_list(matched)
    seconds = time.perf_counter() - t0
    marks = unevaluated(result)
    return {
        "status": "unevaluated" if marks else "ok",
        "answer": mathematica(result),
        "sympy": sympy.srepr(result) if len(str(result)) < 4000 else "",
        "marks": marks,
        "heads": heads(result),
        "rules": matched_rules,
        "solve_seconds": round(seconds, 4),
        "input": mathematica(expr),
        **extra,
    }


def vm_bytes() -> int:
    with open("/proc/self/statm") as f:
        return int(f.read().split()[0]) * os.sysconf("SC_PAGE_SIZE")


def rss_mb() -> float:
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE") / 2**20


def run_forked(req: dict[str, Any]) -> dict[str, Any]:
    """Run :func:`solve` in a forked child with a deadline."""
    seconds = float(req.get("seconds", 8.0))
    r, w = os.pipe()
    t0 = time.perf_counter()
    limit = vm_bytes() + CHILD_EXTRA_BYTES
    pid = os.fork()
    if pid == 0:  # the child
        os.close(r)
        cpu0 = os.times()
        try:
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
            out = solve(req)
        except MemoryError:
            out = {"status": "error", "detail": "MemoryError (address-space limit)"}
        except RecursionError:
            out = {"status": "error", "detail": "RecursionError"}
        except BaseException as err:
            out = {"status": "error", "detail": f"{type(err).__name__}: {err}"[:500]}
        cpu1 = os.times()
        out["cpu_seconds"] = round(cpu1.user + cpu1.system - cpu0.user - cpu0.system, 3)
        out["child_rss_mb"] = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1)
        data = (json.dumps(out) + "\n").encode()
        view = memoryview(data)
        while view:
            n = os.write(w, view[:65536])
            view = view[n:]
        os.close(w)
        os._exit(0)
    os.close(w)
    chunks: list[bytes] = []
    deadline = time.monotonic() + seconds
    timed_out = False
    while True:
        left = deadline - time.monotonic()
        if left <= 0:
            timed_out = True
            break
        ready, _, _ = select.select([r], [], [], left)
        if not ready:
            continue
        data = os.read(r, 1 << 20)
        if not data:
            break
        chunks.append(data)
    if timed_out:
        os.kill(pid, signal.SIGKILL)
    os.close(r)
    _, status, usage = os.wait4(pid, 0)
    wall = time.perf_counter() - t0
    child_cpu = round(usage.ru_utime + usage.ru_stime, 3)
    if timed_out:
        return {
            "status": "timeout",
            "detail": f"no answer within {seconds:g} s",
            "wall": round(wall, 4),
            "child_cpu": child_cpu,
        }
    text = b"".join(chunks).decode()
    if not text.strip():
        sig = os.WTERMSIG(status) if os.WIFSIGNALED(status) else None
        return {"status": "error", "detail": f"child died (signal {sig})", "wall": round(wall, 4)}
    out = json.loads(text)
    out["wall"] = round(wall, 4)
    out["child_cpu"] = child_cpu
    return out


def versions() -> dict[str, str]:
    from importlib.metadata import version

    names = [
        "rubi-integrate",
        "omnimatch",
        "sympy-matching",
        "sympy-wolfram",
        "sympy",
        "mpmath",
        "pydantic",
        "multiset",
    ]
    return {n: version(n) for n in names} | {"python": sys.version.split()[0]}


def main() -> None:
    t0 = time.perf_counter()
    from rubi_integrate import rubi_integrate

    t_import = time.perf_counter() - T_START
    x = sympy.Symbol("x")
    rubi_integrate(x**2, x)  # loads ~7,700 rules and builds the matcher
    t_load = time.perf_counter() - t0
    gc.collect()
    gc.freeze()  # fewer copy-on-write pages in the children
    emit(
        {
            "ready": True,
            "versions": versions(),
            "import_seconds": round(t_import, 2),
            "load_seconds": round(t_load, 2),
            "rss_mb": round(rss_mb(), 1),
            "pid": os.getpid(),
            "hashseed": os.environ.get("PYTHONHASHSEED", "random"),
        }
    )
    for line in sys.stdin:
        if not line.strip():
            continue
        try:
            req = json.loads(line)
        except json.JSONDecodeError as err:
            emit({"status": "error", "detail": f"bad request: {err}"})
            continue
        out = run_forked(req)
        out["id"] = req.get("id")
        emit(out)


if __name__ == "__main__":
    main()
