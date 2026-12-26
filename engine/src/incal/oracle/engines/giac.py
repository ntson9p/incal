"""Giac (GPL-3+, the ``giac`` command of Xcas) as an answer engine.

**Output format.** ``string(r)``: Giac's linear input syntax, which our
grammar (:mod:`.syntax`) reads. It is emitted in tagged chunks by a helper
defined at start-up (``incalemit``), so no line can be split or confused
with Giac's echo of the input (Giac echoes every line it reads, after a
``n>>`` prompt). Errors are caught with ``try … catch`` and reported as a
status, so a failed integration never leaves a stale value behind.

**Normalization table** (:data:`DIALECT`): ``pi``, ``e``, ``i``; ``ln`` and
``log`` are the natural log, ``log10`` the base-10 log; ``exp(1)`` is e;
``sqrt``/``surd(a, n)`` are roots (``surd`` is the real root, ``a^(1/3)``
the principal one, as in Giac); ``Li`` is the logarithmic integral;
``sign(u) = u/|u|``; ``acoth``/``asech``/``acsch`` through reciprocals;
``Gamma(a, x)`` and ``ugamma(a, x)`` are the upper incomplete gamma
function, ``igamma(a, x)`` the lower one, ``Psi(x)`` is ψ and ``Psi(x, n)``
is ψ⁽ⁿ⁾ (checked against mpmath in ``test_engines_live``);
``+infinity``/``-infinity`` (a whole definite answer) are ±∞, ``infinity``
(unsigned) and ``undef`` are no value; ``integrate``/``int``/``limit``/
``sum`` mean unevaluated; ``when``/``piecewise``/``Heaviside``,
``euler_gamma``, ``Zeta``, ``rootof``, … have no IR form.

**Limits** (:func:`limit_outcome`): ``limit(f, x, a)``, from the right
``limit(f, x, a, 1)``, from the left ``limit(f, x, a, -1)``. A whole answer
``+infinity``/``-infinity`` is ±∞; ``infinity`` (no sign: ``1/x`` at 0)
is no value (``divergent``); ``undef`` (``e^{1/x}`` at 0, ``x sin x`` at
∞) and ``bounded_function(k)`` (``sin(1/x)`` at 0: bounded, no limit) say
there is no limit (``no_limit``); the error "Unidirectional limits are
distinct -1,1" (``|x|/x`` at 0) says that the one-sided limits differ
(``sides_differ``).

**Pitfalls handled.** For some definite integrals Giac prints "Error while
checking exact value with approximate value, returning both!" and answers
``[exact, numeric]``: its exact value failed its own numeric check (the
spike's ``∫_0^1 dx/√(x(1−x))`` gave ``[π/16+π/16, 3.14158…]``). That is a
:class:`~incal.oracle.engine.NoAnswer` (``error``), never an answer.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping

from incal.ir.build import PI, E, I
from incal.ir.nodes import Add, Apply, Const, ConstKind, Domain, Expr, Int, Neg, Root, Sym
from incal.oracle.engine import Task
from incal.oracle.engines.base import (
    Outcome,
    Printer,
    PrintError,
    ProcessEngine,
    limit_request,
    odd_index,
)
from incal.oracle.engines.process import CHUNK, Markers, payload, tagged
from incal.oracle.engines.syntax import (
    COMMON_CALLS,
    Dialect,
    Node,
    Reader,
    ReadError,
    gamma_handler,
    root_handler,
    sign_handler,
    special,
    unary,
    via,
)


class GiacPrinter(Printer):
    """IR → Giac input."""

    constants: Mapping[ConstKind, str] = {
        ConstKind.E: "exp(1)",
        ConstKind.PI: "pi",
        ConstKind.I: "i",
        ConstKind.EULER: "euler_gamma",
        ConstKind.INF: "+infinity",
        ConstKind.NEG_INF: "-infinity",
    }
    functions: Mapping[str, str] = {
        **{f: f for f in ("sin", "cos", "tan", "cot", "sec", "csc")},
        **{f: f for f in ("sinh", "cosh", "tanh", "coth", "sech", "csch")},
        "arcsin": "asin",
        "arccos": "acos",
        "arctan": "atan",
        "arccot": "acot",
        "arcsec": "asec",
        "arccsc": "acsc",
        "arsinh": "asinh",
        "arcosh": "acosh",
        "artanh": "atanh",
        "exp": "exp",
        "ln": "ln",
        "abs": "abs",
        "erf": "erf",
        "erfc": "erfc",
        "Si": "Si",
        "Ci": "Ci",
        "Ei": "Ei",
        "li": "Li",
        "Gamma": "Gamma",
        "digamma": "Psi",
    }
    """Giac 1.9 has no ``erfi``, ``Shi``, ``Chi``, Fresnel integrals,
    elliptic integrals or ``polylog`` with a value, and does not evaluate
    ``hypergeom``: those problems are not given to it."""

    def apply(self, e: Apply) -> str:
        if e.fn == "uppergamma":
            a, x = (self.print(arg) for arg in e.args)
            return f"Gamma({a},{x})"
        if e.fn == "polygamma":  # Psi(x, n) = ψ⁽ⁿ⁾(x): the order comes last
            n, x = (self.print(arg) for arg in e.args)
            return f"Psi({x},{n})"
        return super().apply(e)

    def odd_root(self, e: Root) -> str:
        n = odd_index(e)
        if n is None:
            if isinstance(e.index, Int) and e.index.value > 0:
                return f"({self.print(e.radicand)}^(1/{e.index.value}))"  # principal
            raise PrintError("a root with a symbolic index")
        return f"surd({self.print(e.radicand)},{n})"


def _igamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``igamma(a, x) = γ(a, x) = Γ(a) − Γ(a, x)``, the lower incomplete
    gamma function (``igamma(a, x, 1)`` is regularized: not read)."""
    a, x = r.args(nodes, 2, "igamma")
    return Add((Apply("Gamma", (a,)), Neg(Apply("uppergamma", (a, x)))))


def _psi(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``Psi(x) = ψ(x)``; ``Psi(x, n) = ψ⁽ⁿ⁾(x)``, the order last."""
    if len(nodes) == 1:
        return Apply("digamma", (r.convert(nodes[0]),))
    x, n = r.args(nodes, 2, "Psi")
    return Apply("digamma", (x,)) if n == Int(0) else Apply("polygamma", (n, x))


DIALECT = Dialect(
    engine="giac",
    constants={"pi": PI, "e": E, "i": I},
    calls={
        **COMMON_CALLS,
        "ln": unary("ln"),
        "log": unary("ln"),
        "log10": via(lambda u: Apply("log", (Int(10), u)), 1, "log10"),
        "surd": root_handler("surd"),
        "sign": sign_handler,
        "Si": unary("Si"),
        "Ci": unary("Ci"),
        "Ei": unary("Ei"),
        "Li": unary("li"),
        "Gamma": gamma_handler("Gamma"),
        "ugamma": special("uppergamma", "ugamma"),
        "igamma": _igamma,
        "Psi": _psi,
    },
    unevaluated=frozenset({"integrate", "int", "Int", "limit", "sum", "undef"}),
    unsupported={
        "infinity": "an infinite value inside an expression",
        "euler_gamma": "Euler's constant has no IR form yet",
        "when": "piecewise answers have no IR form",
        "piecewise": "piecewise answers have no IR form",
        "ifte": "piecewise answers have no IR form",
        "Heaviside": "the step function has no IR form",
        "Dirac": "the delta function has no IR form",
        "Zeta": "the zeta function has no IR form",
        "Beta": "the beta function has no IR form",
        "rootof": "an implicit algebraic number",
        "LambertW": "the Lambert W function has no IR form",
        "atan2": "atan2 has no IR form",
        "floor": "floor has no IR form",
        "ceil": "ceil has no IR form",
        "re": "real parts have no IR form",
        "im": "imaginary parts have no IR form",
        "conj": "conjugates have no IR form",
        "arg": "arguments have no IR form",
    },
    real_odd_roots=False,
)

_PAIR_WARNING = "returning both"
_KNOWN = {
    Domain.POSITIVE: ">0",
    Domain.NEGATIVE: "<0",
    Domain.INTEGER: ",integer",
    Domain.NATURAL: ",integer",
}
"""What ``assume`` is told about a letter."""

_SIDES = "Unidirectional limits are distinct"


def _version(startup: str, markers: Markers) -> str | None:
    text = tagged(markers, startup).get("version")
    if text is None:
        return None
    m = re.match(r"\s*giac\s+([0-9][0-9.]*)", text)
    return f"giac {m.group(1)}" if m else text.split(",")[0].strip() or None


class GiacEngine(ProcessEngine):
    """Giac behind a warm process pool."""

    name = "giac"

    def default_argv(self) -> tuple[str, ...]:
        return ("giac",)

    def dialect(self) -> Dialect:
        return DIALECT

    def init_script(self, markers: Markers) -> str:
        head, n = markers.head, markers.nonce
        return "\n".join(
            [
                "threads:=1:;",
                f'print("{head}"+"{n}:begin>>"):;',
                # incalemit(prefix, suffix, name, text): the text in tagged chunks
                "incalemit(pre,suf,name,s):={ local k,len; len:=size(s); "
                'print(pre+name+"len:"+string(len)+suf); '
                f"for (k:=0;k<len;k:=k+{CHUNK}) "
                f'{{ print(pre+name+string(k)+":"+mid(s,k,{CHUNK})+suf); }}; return 0; }}:;',
                f'print("{head}"+"{n}:version:"+version()+":{n}>>"):;',
                f'print("{head}"+"{n}:end>>"):;',
                "",
            ]
        )

    def read_version(self, startup: str, markers: Markers) -> str | None:
        return _version(startup, markers)

    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        printer = GiacPrinter(names)
        if task.id == "limit":
            r = limit_request(task, printer)
            side = {"+": ",1", "-": ",-1", None: ""}[r.side]
            call = f"limit({r.body},{r.var},{r.point}{side})"
        else:
            f, v = printer.print(task.expr), printer.print(task.var)
            if task.id == "integral.definite":
                assert task.lower is not None and task.upper is not None
                lo, hi = printer.print(task.lower), printer.print(task.upper)
                call = f"integrate({f},{v},{lo},{hi})"
            else:
                call = f"integrate({f},{v})"
        assumptions = [
            f"assume({name}{_KNOWN[s.domain]}):;"
            for s, name in sorted(names.items(), key=lambda kv: kv[1])
            if s.domain in _KNOWN
        ]

        def script(m: Markers) -> str:
            head, n = m.head, m.nonce
            pre, suf = f'"{head}"+"{n}:"', f'":{n}>>"'
            return "\n".join(
                [
                    f'print("{head}"+"{n}:begin>>"):;',
                    *assumptions,
                    f"try {{ incalq{n}:={call}; incals{n}:=string(incalq{n}); }} "
                    f'catch(incale{n}) {{ incals{n}:="!error"; print(incale{n}); }}:;',
                    f'incalemit({pre},{suf},"a",incals{n}):;',
                    f'print("{head}"+"{n}:end>>"):;',
                    "",
                ]
            )

        return script

    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        answer = payload(markers, text, "a")
        messages = _messages(markers, text)
        if answer is None:
            return Outcome(reason="error", detail=f"giac gave no answer: {messages}", raw=text)
        if answer == "!error":
            if task.id == "limit" and _SIDES in messages:
                return Outcome(reason="sides_differ", detail=f"giac: {messages}", raw=messages)
            return Outcome(reason="error", detail=f"giac: {messages}", raw=messages)
        raw = answer
        if task.id == "limit":
            return limit_outcome(answer, reader)
        if task.id == "integral.definite":
            whole = answer.strip()
            if whole in ("+infinity", "-infinity"):
                inf = ConstKind.INF if whole[0] == "+" else ConstKind.NEG_INF
                return Outcome(answer=Const(inf), raw=raw)
            if whole == "infinity":
                return Outcome(reason="divergent", detail="giac: unsigned infinity", raw=raw)
            if whole.startswith("[") and _PAIR_WARNING in messages:
                return Outcome(
                    reason="error",
                    detail="giac's exact value failed its own numeric check "
                    f"(it answered [exact, numeric]: {whole})",
                    raw=raw,
                )
        try:
            expr = reader.read(answer)
        except ReadError as err:
            return Outcome(reason=err.reason, detail=f"giac: {err.detail}", raw=raw)
        return Outcome(answer=expr, raw=raw)


def limit_outcome(text: str, reader: Reader) -> Outcome:
    """Giac's ``string(r)`` of a limit: ``±infinity``, ``infinity`` (no
    sign), ``undef`` and ``bounded_function(…)`` (no limit), or a value."""
    whole = text.strip()
    if whole in ("+infinity", "-infinity"):
        kind = ConstKind.INF if whole[0] == "+" else ConstKind.NEG_INF
        return Outcome(answer=Const(kind), raw=text)
    if whole == "infinity":
        return Outcome(reason="divergent", detail="giac: unsigned infinity", raw=text)
    if whole == "undef" or whole.startswith("bounded_function"):
        return Outcome(reason="no_limit", detail=f"giac: {whole}", raw=text)
    try:
        expr = reader.read(whole)
    except ReadError as err:
        return Outcome(reason=err.reason, detail=f"giac: {err.detail}", raw=text)
    return Outcome(answer=expr, raw=text)


def _messages(markers: Markers, text: str) -> str:
    """The engine's own messages in a transcript (echoes, prompts and our
    tagged lines removed), for the log. A caught error is printed as
    ``incale<nonce>:<message>``: its message is kept."""
    keep: list[str] = []
    caught = f"incale{markers.nonce}:"
    for raw in text.splitlines():
        line = raw.strip()
        if line.startswith(caught):
            line = line.removeprefix(caught).strip()
        elif markers.nonce in line:
            continue
        if not line or re.match(r"^\d+>>", line):
            continue
        if line.startswith("//") or line in ('"Done"', "0", "Done"):
            continue
        keep.append(line)
    return " ".join(keep)[:2000]


__all__ = ["DIALECT", "GiacEngine", "GiacPrinter", "limit_outcome"]
