"""Maxima (GPL-2, with ``maxima-share``) as an answer engine.

**Output format.** ``string(r)`` with ``display2d: false``: Maxima's own
linear input syntax, read by our grammar (:mod:`.syntax`). It is emitted in
tagged chunks by a helper defined at start-up (``incalemit``); Maxima's
``\\``-newline continuation can therefore never split an answer.

**Questions.** Maxima asks the user ("Is a positive, negative or zero?")
and would read the next request as the answer. At start-up the Lisp
function ``retrieve`` that asks is replaced by one that signals a Maxima
error, so a question becomes ``NoAnswer("unsupported")``. Every request
runs under ``errcatch``; the error message is emitted too.

**Assumptions.** The problem's symbols are declared ``real``; positive
ones ``assume(… > 0)``, integer ones ``integer``. Each request starts with
``forget(facts())``, and the process is recycled after any error (facts
that ``integrate`` makes internally can leak when it fails).

**Normalization table** (:data:`DIALECT`): ``%pi``, ``%e``, ``%i``,
``%phi``; ``log`` is the natural log; ``a^(p/q)`` with odd ``q`` is the
*real* root (Maxima's ``domain: real``, e.g. ``(-8)^(1/3) = -2``);
``expintegral_si/ci/shi/chi/ei/li``, ``fresnel_s/c``, ``gamma``,
``li[s](z) = Li_s(z)``; ``signum(u) = u/|u|``; ``inf``/``minf`` (a whole
definite answer) are ±∞; ``infinity`` (complex infinity), ``und`` and
``ind`` are no value; ``'integrate(…)``, ``'limit(…)`` (noun forms) are
unevaluated; ``%gamma``, ``gamma_incomplete``, ``atan2``, ``psi[n]``,
postfix ``n!``, ``lsum``/``rootsof``, … have no IR form.

**Pitfalls handled.** "defint: integral is divergent." is a divergence
claim, not an answer; "Principal Value" means Maxima returned a Cauchy
principal value of a divergent integral (``∫_0^3 dx/(x-1) = ln 2``), which
is also a divergence claim; indefinite integrals run with ``logabs: true``
so ``∫dx/x = log(abs(x))``.

**Not caught here.** Maxima 5.49 returns some principal values without the
notice: ``0`` for an odd integrand on a symmetric interval across a pole
(``∫_{-1}^1 dx/x``), and ``%i*%pi`` for ``∫_0^π tan x dx``. Such a value
reaches the portfolio as an ordinary candidate, where quadrature cannot
certify it and the singularity scan bars it from agreement
(:mod:`.portfolio`), so it is never accepted.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping

from incal.ir.build import PI, E, I
from incal.ir.nodes import Add, Apply, Const, ConstKind, Domain, Expr, Frac, Int, Root, Sym
from incal.oracle.engine import Task
from incal.oracle.engines.base import Outcome, Printer, PrintError, ProcessEngine
from incal.oracle.engines.process import CHUNK, Markers, payload, tagged
from incal.oracle.engines.syntax import (
    COMMON_CALLS,
    Dialect,
    Node,
    Reader,
    ReadError,
    sign_handler,
    unary,
)


class MaximaPrinter(Printer):
    """IR → Maxima input."""

    constants: Mapping[ConstKind, str] = {
        ConstKind.E: "%e",
        ConstKind.PI: "%pi",
        ConstKind.I: "%i",
        ConstKind.INF: "inf",
        ConstKind.NEG_INF: "minf",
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
        "ln": "log",
        "abs": "abs",
        "erf": "erf",
        "erfc": "erfc",
        "erfi": "erfi",
        "Si": "expintegral_si",
        "Ci": "expintegral_ci",
        "Shi": "expintegral_shi",
        "Chi": "expintegral_chi",
        "Ei": "expintegral_ei",
        "li": "expintegral_li",
        "Gamma": "gamma",
        "FresnelS": "fresnel_s",
        "FresnelC": "fresnel_c",
    }

    def odd_root(self, e: Root) -> str:
        # In Maxima's real domain a^(1/q) with odd q is the real root, as in IR.
        if isinstance(e.index, Int) and e.index.value > 0:
            return f"({self.print(e.radicand)}^(1/{e.index.value}))"
        raise PrintError("a root with a symbolic index")

    def polylog(self, s: Expr, z: Expr) -> str:
        if isinstance(s, Int) and s.value >= 1:
            return f"li[{s.value}]({self.print(z)})"
        raise PrintError("polylog of a non-integer order")


def _polylog(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    s, z = r.args(nodes, 2, "li[s]")
    return Apply("polylog", (s, z))


def _gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    (u,) = r.args(nodes, 1, "gamma")
    return Apply("Gamma", (u,))


DIALECT = Dialect(
    engine="maxima",
    constants={
        "%pi": PI,
        "%e": E,
        "%i": I,
        "%phi": Frac(Add((Int(1), Root(Int(5), Int(2)))), Int(2)),
    },
    calls={
        **COMMON_CALLS,
        "log": unary("ln"),
        "signum": sign_handler,
        "erfi": unary("erfi"),
        "expintegral_si": unary("Si"),
        "expintegral_ci": unary("Ci"),
        "expintegral_shi": unary("Shi"),
        "expintegral_chi": unary("Chi"),
        "expintegral_ei": unary("Ei"),
        "expintegral_li": unary("li"),
        "gamma": _gamma,
        "fresnel_s": unary("FresnelS"),
        "fresnel_c": unary("FresnelC"),
    },
    subscripted={"li": _polylog},
    unevaluated=frozenset({"integrate", "limit", "sum", "diff", "und", "ind"}),
    unsupported={
        "inf": "an infinite value inside an expression",
        "minf": "an infinite value inside an expression",
        "infinity": "complex infinity",
        "%gamma": "Euler's constant has no IR form yet",
        "%catalan": "Catalan's constant has no IR form yet",
        "gamma_incomplete": "the incomplete gamma function has no IR form",
        "expintegral_e1": "the exponential integral E1 has no IR form",
        "expintegral_e": "the exponential integral E_n has no IR form",
        "atan2": "atan2 has no IR form",
        "psi": "the polygamma functions have no IR form",
        "beta": "the beta function has no IR form",
        "zeta": "the zeta function has no IR form",
        "lambert_w": "the Lambert W function has no IR form",
        "lsum": "a sum over roots of a polynomial",
        "rootsof": "an implicit algebraic number",
        "realpart": "real parts have no IR form",
        "imagpart": "imaginary parts have no IR form",
        "conjugate": "conjugates have no IR form",
        "floor": "floor has no IR form",
        "ceiling": "ceiling has no IR form",
        "unit_step": "the step function has no IR form",
        "false": "a truth value",
        "true": "a truth value",
    },
    real_odd_roots=True,
)

_QUESTION = "incal: Maxima asks a question"


def _version(startup: str, markers: Markers) -> str | None:
    text = tagged(markers, startup).get("version")
    return None if text is None else f"maxima {text.strip()}"


class MaximaEngine(ProcessEngine):
    """Maxima behind a warm process pool."""

    name = "maxima"

    def default_argv(self) -> tuple[str, ...]:
        return ("maxima", "--very-quiet")

    def dialect(self) -> Dialect:
        return DIALECT

    def init_script(self, markers: Markers) -> str:
        head, n = markers.head, markers.nonce
        return "\n".join(
            [
                # Must be the very first input: ':lisp' is only seen at the start.
                ":lisp (defun retrieve (msg flag) (declare (ignore msg flag))"
                f' (merror "{_QUESTION}"))',
                "display2d:false$ linel:100000$ stringdisp:false$ ratprint:false$",
                f'print(sconcat("{head}","{n}:begin>>"))$',
                # incalemit(prefix, suffix, name, text): the text in tagged chunks
                "incalemit(pre,suf,name,s):=block([len:slength(s)],"
                'print(sconcat(pre,name,"len:",len,suf)),'
                f"for k:0 step {CHUNK} thru len-1 do "
                f'print(sconcat(pre,name,k,":",substring(s,k+1,min(len,k+{CHUNK})+1),suf)),0)$',
                f'print(sconcat("{head}","{n}:version:",build_info()@version,":{n}>>"))$',
                f'print(sconcat("{head}","{n}:end>>"))$',
                "",
            ]
        )

    def read_version(self, startup: str, markers: Markers) -> str | None:
        return _version(startup, markers)

    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        printer = MaximaPrinter(names)
        f, v = printer.print(task.expr), printer.print(task.var)
        if task.id == "integral.definite":
            assert task.lower is not None and task.upper is not None
            lo, hi = printer.print(task.lower), printer.print(task.upper)
            call, logabs = f"integrate({f},{v},{lo},{hi})", "false"
        else:
            call, logabs = f"integrate({f},{v})", "true"
        declarations: list[str] = []
        for s, name in sorted(names.items(), key=lambda kv: kv[1]):
            if s.domain is Domain.POSITIVE:
                declarations += [f"declare({name},real)$", f"assume({name}>0)$"]
            elif s.domain in (Domain.INTEGER, Domain.NATURAL):
                declarations.append(f"declare({name},integer)$")
                if s.domain is Domain.NATURAL:
                    declarations.append(f"assume({name}>0)$")
            elif s.domain is Domain.REAL:
                declarations.append(f"declare({name},real)$")

        def script(m: Markers) -> str:
            head, n = m.head, m.nonce
            pre, suf = f'sconcat("{head}","{n}:")', f'":{n}>>"'
            return "\n".join(
                [
                    f'print(sconcat("{head}","{n}:begin>>"))$',
                    "forget(facts())$",
                    *declarations,
                    f"logabs:{logabs}$",
                    f"incalr:errcatch({call})$",
                    f'if incalr = [] then incalemit({pre},{suf},"e",string(error))'
                    f' else incalemit({pre},{suf},"a",string(first(incalr)))$',
                    f'print(sconcat("{head}","{n}:end>>"))$',
                    "",
                ]
            )

        return script

    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        error = payload(markers, text, "e")
        if error is not None:
            if _QUESTION in error:
                return Outcome(
                    reason="unsupported",
                    detail="maxima asks for a property of a parameter (sign, integer, …)",
                    raw=error,
                    recycle=True,
                )
            if "divergent" in error:
                return Outcome(
                    reason="divergent", detail=f"maxima: {error}", raw=error, recycle=True
                )
            return Outcome(reason="error", detail=f"maxima: {error}", raw=error, recycle=True)
        answer = payload(markers, text, "a")
        if answer is None:
            return Outcome(reason="error", detail="maxima gave no answer", raw=text[-2000:])
        raw = answer
        if "Principal Value" in text:
            return Outcome(
                reason="divergent",
                detail="maxima returned a Cauchy principal value: the integral itself diverges",
                raw=raw,
            )
        if task.id == "integral.definite":
            whole = answer.strip()
            if whole in ("inf", "minf"):
                kind = ConstKind.INF if whole == "inf" else ConstKind.NEG_INF
                return Outcome(answer=Const(kind), raw=raw)
            if whole == "infinity":
                return Outcome(reason="divergent", detail="maxima: complex infinity", raw=raw)
        try:
            expr = reader.read(answer)
        except ReadError as err:
            return Outcome(reason=err.reason, detail=f"maxima: {err.detail}", raw=raw)
        return Outcome(answer=expr, raw=raw)


__all__ = ["DIALECT", "MaximaEngine", "MaximaPrinter"]
