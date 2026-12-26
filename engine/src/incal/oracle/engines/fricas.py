"""FriCAS (BSD-3) as an answer engine.

**Output format.** ``unparse(r::InputForm)``: FriCAS's own linear input
syntax as a string, read by our grammar (:mod:`.syntax`). The algebra
(2-D) output is switched off; strings are printed by ``output`` in tagged
chunks of 150 characters (``)set output length 245``), because FriCAS
wraps long lines anywhere, even inside a token. The alternatives were
worse: Fortran output wraps at 72 columns with continuation marks and
upper-cases names; TeX and MathML need a much larger grammar; OpenMath is
verbose and incomplete for special functions.

**Definite integrals.** FriCAS answers a union: a value, a list of values,
``"failed"`` or ``"potentialPole"``. A helper (``incalStatus``) turns it
into a status string. On ``potentialPole`` the adapter asks again with
``"noPole"`` (FriCAS then assumes the antiderivative is continuous on the
interval); such answers are often wrong (the spike's
``∫_0^{2π} dx/(cos x + 2) = π/√3``) and are only kept if the portfolio
verifies them.

**Limits** (:func:`limit_outcome`): ``limit(f::Expression(Integer), x =
a)``, from one side with ``"right"`` or ``"left"``. FriCAS answers a union
too, which the request turns into a status string: ``value:…`` (a value;
``plusInfinity()``/``minusInfinity()`` are ±∞), ``sides`` (a record of the
two one-sided limits, which differ: ``1/x`` at 0, ``e^{1/x}`` at 0; no
value, ``sides_differ``) or ``failed`` (``sin(1/x)`` at 0: there is no limit,
``no_limit``). An error ("catdef: division by zero" for ``|x|/x`` at 0)
leaves the status unset.

**Cases on the parameters.** An antiderivative may come as a list, one
per case on the signs of the parameters (``∫dx/(a + b x²)``: a ``log``
form for ``ab < 0`` and an ``atan`` form for ``ab > 0``). Every case is
read; the first is the answer and the rest are alternatives, which the
portfolio verifies in order until one passes. A case is right only where
its own condition holds, and FriCAS does not print the conditions, so
verification, which samples the parameters, decides.

**State.** Every request uses fresh variable names (``incalR<nonce>``), so
a failed assignment never leaves an earlier value behind (the answer is
then the bare name, read as FriCAS's error; "implementation incomplete"
means it cannot integrate); the workspace grows, so processes are
recycled after a few dozen problems.

**Normalization table** (:data:`DIALECT`): ``pi()`` and ``%pi``, ``exp(1)``
and ``%e``, ``%i`` and ``complex(a, b) = a + b i``; ``log`` is the natural
log; ``a^(p/q)`` with odd ``q`` is the real root (FriCAS's roots are
algebraic: the real branch is the one that makes a real antiderivative);
``nthRoot(a, n)``; ``dilog(z) = Li₂(1 − z)`` (FriCAS's convention);
``fresnelS``/``fresnelC`` are ``∫_0^x sin(πt²/2)dt``/``cos``; the elliptic
integrals take the sine of the amplitude, ``ellipticF(z, m) = F(arcsin z |
m)``, ``ellipticE(z, m)``, ``ellipticPi(z, n, m) = Π(n; arcsin z | m)``,
with the parameter ``m = k²``, and ``ellipticK(m)``, ``ellipticE(m)`` are
the complete ones (checked against mpmath in ``test_engines_live``; FriCAS's
own float values of ``ellipticE`` for ``m > 1`` and of ``ellipticPi`` for
``m < 0`` are wrong, so only the symbolic answers are used);
``Gamma(a, x)`` is the upper incomplete gamma function, ``polygamma(n, x)``
is ``ψ⁽ⁿ⁾(x)``, ``hypergeometricF([a, b], [c], z)`` is ``₂F₁``;
``plusInfinity()``/``minusInfinity()`` (a whole definite answer) are ±∞;
``integral(…)`` is unevaluated; ``rootOf``/``rootSum`` (``%%U0``
symbols), ``float(…)`` and functions without an IR form are unsupported.
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping

from incal.ir.build import PI, E, I
from incal.ir.nodes import Add, Apply, Const, ConstKind, Expr, Int, Mul, Neg, Root, Sym
from incal.oracle.engine import Case, Task
from incal.oracle.engines.base import (
    LimitRequest,
    Outcome,
    Printer,
    PrintError,
    ProcessEngine,
    limit_request,
)
from incal.oracle.engines.process import CHUNK, Markers, payload
from incal.oracle.engines.syntax import (
    COMMON_CALLS,
    Dialect,
    Handler,
    ListNode,
    Node,
    Reader,
    ReadError,
    gamma_handler,
    hypergeometric_handler,
    parse,
    root_handler,
    special,
    unary,
)


class FricasPrinter(Printer):
    """IR → FriCAS input."""

    constants: Mapping[ConstKind, str] = {
        ConstKind.E: "%e",
        ConstKind.PI: "%pi",
        ConstKind.I: "%i",
        ConstKind.INF: "%plusInfinity",
        ConstKind.NEG_INF: "%minusInfinity",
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
        "erfi": "erfi",
        "Si": "Si",
        "Ci": "Ci",
        "Shi": "Shi",
        "Chi": "Chi",
        "Ei": "Ei",
        "li": "li",
        "Gamma": "Gamma",
        "FresnelS": "fresnelS",
        "FresnelC": "fresnelC",
    }

    def apply(self, e: Apply) -> str:
        if e.fn == "erfc" and len(e.args) == 1:  # FriCAS 1.3 has no erfc
            return f"(1-erf({self.print(e.args[0])}))"
        special = self.special(e)
        if special is not None:
            return special
        return super().apply(e)

    def special(self, e: Apply) -> str | None:
        """The special functions FriCAS has, in its conventions (see the
        module docstring); ``None`` for everything else."""
        args = [self.print(a) for a in e.args]
        if e.fn in ("EllipticK", "digamma") or (e.fn == "EllipticE" and len(args) == 1):
            name = {"EllipticK": "ellipticK", "EllipticE": "ellipticE", "digamma": "digamma"}
            return f"{name[e.fn]}({args[0]})"
        if e.fn in ("EllipticF", "EllipticE", "EllipticPi"):
            # FriCAS takes the sine of the amplitude, F(arcsin z | m)
            if e.fn == "EllipticPi" and len(args) == 2:
                return f"ellipticPi(1,{args[0]},{args[1]})"  # Π(n | m) = Π(n; π/2 | m)
            amplitude = e.args[-2]
            if not (isinstance(amplitude, Apply) and amplitude.fn == "arcsin"):
                raise PrintError(f"{e.fn} with an amplitude that is not arcsin(z)")
            z = self.print(amplitude.args[0])
            if e.fn == "EllipticPi":
                return f"ellipticPi({z},{args[0]},{args[2]})"
            return f"{'ellipticF' if e.fn == 'EllipticF' else 'ellipticE'}({z},{args[1]})"
        if e.fn == "hyp2f1":
            return f"hypergeometricF([{args[0]},{args[1]}],[{args[2]}],{args[3]})"
        if e.fn == "uppergamma":
            return f"Gamma({args[0]},{args[1]})"
        if e.fn == "polygamma":
            return f"polygamma({args[0]},{args[1]})"
        if e.fn == "besselj":
            return f"besselJ({args[0]},{args[1]})"
        return None

    def odd_root(self, e: Root) -> str:
        if isinstance(e.index, Int) and e.index.value > 0:
            return f"({self.print(e.radicand)}^(1/{e.index.value}))"
        raise PrintError("a root with a symbolic index")

    def polylog(self, s: Expr, z: Expr) -> str:
        if s == Int(2):
            return f"dilog((1-{self.print(z)}))"  # FriCAS: dilog(w) = Li2(1 - w)
        return f"polylog({self.print(s)},{self.print(z)})"


def _pi(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    r.args(nodes, 0, "pi")
    return PI


def _complex(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    re_part, im_part = r.args(nodes, 2, "complex")
    zero = Int(0)
    if im_part == zero:
        return re_part
    imag: Expr = I if im_part == Int(1) else Mul((im_part, I))
    return imag if re_part == zero else Add((re_part, imag))


def _dilog(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    (z,) = r.args(nodes, 1, "dilog")
    return Apply("polylog", (Int(2), Add((Int(1), Neg(z)))))


def _polylog(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    s, z = r.args(nodes, 2, "polylog")
    return Apply("polylog", (s, z))


def _elliptic(fn: str, name: str) -> Handler:
    """``ellipticF(z, m) = F(arcsin z | m)``, ``ellipticE(z, m) = E(arcsin z | m)``
    and ``ellipticPi(z, n, m) = Π(n; arcsin z | m)``: FriCAS integrates
    from 0 to ``z`` in the variable ``t = sin θ``. One argument: ``K(m)``,
    ``E(m)``."""

    def build(r: Reader, nodes: tuple[Node, ...]) -> Expr:
        if fn == "EllipticE" and len(nodes) == 1:
            return Apply("EllipticE", (r.convert(nodes[0]),))
        if fn == "EllipticPi":
            z, n, m = r.args(nodes, 3, name)
            return Apply("EllipticPi", (n, Apply("arcsin", (z,)), m))
        z, m = r.args(nodes, 2, name)
        return Apply(fn, (Apply("arcsin", (z,)), m))

    return build


DIALECT = Dialect(
    engine="fricas",
    constants={"%pi": PI, "%e": E, "%i": I},
    calls={
        **COMMON_CALLS,
        "pi": _pi,
        "log": unary("ln"),
        "nthRoot": root_handler("nthRoot"),
        "complex": _complex,
        "erfi": unary("erfi"),
        "Si": unary("Si"),
        "Ci": unary("Ci"),
        "Shi": unary("Shi"),
        "Chi": unary("Chi"),
        "Ei": unary("Ei"),
        "li": unary("li"),
        "Gamma": gamma_handler("Gamma"),
        "digamma": special("digamma", "digamma"),
        "polygamma": special("polygamma", "polygamma"),
        "ellipticF": _elliptic("EllipticF", "ellipticF"),
        "ellipticE": _elliptic("EllipticE", "ellipticE"),
        "ellipticPi": _elliptic("EllipticPi", "ellipticPi"),
        "ellipticK": special("EllipticK", "ellipticK"),
        "hypergeometricF": hypergeometric_handler("hypergeometricF"),
        "fresnelS": unary("FresnelS"),
        "fresnelC": unary("FresnelC"),
        "dilog": _dilog,
        "polylog": _polylog,
        "besselJ": special("besselj", "besselJ"),
    },
    unevaluated=frozenset({"integral", "limit", "summation", "sum", "failed"}),
    unsupported={
        "plusInfinity": "an infinite value inside an expression",
        "minusInfinity": "an infinite value inside an expression",
        "infinity": "complex infinity",
        "%plusInfinity": "an infinite value inside an expression",
        "%minusInfinity": "an infinite value inside an expression",
        "rootOf": "an implicit algebraic number",
        "rootSum": "a sum over roots of a polynomial",
        "float": "an inexact number",
        "atan2": "atan2 has no IR form",
        "sign": "sign has no IR form in FriCAS output",
        "Beta": "the beta function has no IR form",
        "besselY": "Bessel functions have no IR form",
        "besselI": "Bessel functions have no IR form",
        "besselK": "Bessel functions have no IR form",
        "lambertW": "the Lambert W function has no IR form",
    },
    real_odd_roots=True,
)

_STATUS_FN = (
    'incalStatus(r) == (r case f1 => concat("value:", unparse((r.f1)::InputForm));'
    ' r case f2 => "list"; r case fail => "failed"; "pole")'
)


class FricasEngine(ProcessEngine):
    """FriCAS behind a warm process pool."""

    name = "fricas"
    address_limit = False  # GCL 2.7 reserves its heap at start-up (process.py)

    def default_argv(self) -> tuple[str, ...]:
        return ("fricas", "-nosman")

    def dialect(self) -> Dialect:
        return DIALECT

    def init_script(self, markers: Markers) -> str:
        head, n = markers.head, markers.nonce
        return "\n".join(
            [
                ")set output algebra off",
                ")set messages type off",
                ")set output length 245",
                ")set history off",
                # incalEmit(prefix, suffix, name, text): the text in tagged chunks
                "incalEmit(pre, suf, name, s) == (n := #s;"
                ' output(concat [pre, name, "len:", string n, suf]);'
                f" for k in 0..(n-1) by {CHUNK} repeat"
                f' output(concat [pre, name, string k, ":", s((k+1)..min(n, k+{CHUNK})), suf]))',
                _STATUS_FN,
                # compile both helpers now, not during the first request
                'incalEmit("", "", "warm", "")',
                "incalStatus(integrate(incalw, incalw = 0..1))",
                f'output(concat ["{head}", "{n}:begin>>"])',
                ")version",
                f'output(concat ["{head}", "{n}:end>>"])',
                "",
            ]
        )

    def read_version(self, startup: str, markers: Markers) -> str | None:
        m = re.search(r"FriCAS\s+([0-9][0-9.]*)", startup)
        return f"fricas {m.group(1)}" if m else None

    def request(self, task: Task, names: Mapping[Sym, str]) -> Callable[[Markers], str]:
        printer = FricasPrinter(names)
        if task.id == "limit":
            return _limit_script(limit_request(task, printer))
        f, v = printer.print(task.expr), printer.print(task.var)
        definite = task.id == "integral.definite"
        if definite:
            assert task.lower is not None and task.upper is not None
            rng = f"{v} = {printer.print(task.lower)}..{printer.print(task.upper)}"

        def script(m: Markers) -> str:
            head, n = m.head, m.nonce
            emit = f'incalEmit(concat ["{head}", "{n}:"], ":{n}>>", '
            lines = [f'output(concat ["{head}", "{n}:begin>>"])']
            if definite:
                lines += [
                    f'incalS{n} := "error"',
                    f"incalR{n} := integrate({f}, {rng})",
                    f"incalS{n} := incalStatus(incalR{n})",
                    f"incalP{n} := incalS{n}",
                    f'if incalP{n} = "pole" then incalQ{n} := integrate({f}, {rng}, "noPole")',
                    f'if incalP{n} = "pole" then incalS{n} := '
                    f'concat("nopole:", incalStatus(incalQ{n}))',
                    f'{emit}"s", incalS{n})',
                ]
            else:
                lines += [
                    f'incalA{n} := "!error"',
                    f"incalR{n} := integrate({f}, {v})",
                    f"incalA{n} := unparse(incalR{n}::InputForm)",
                    f'{emit}"a", incalA{n})',
                ]
            lines += [f'output(concat ["{head}", "{n}:end>>"])', ""]
            return "\n".join(lines)

        return script

    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        messages = _messages(markers, text)
        if task.id == "limit":
            status = payload(markers, text, "a")
            if status is None:
                detail = f"fricas gave no status: {messages}"
                return Outcome(reason="error", detail=detail, raw=text)
            if status == "!error" or status.startswith("incalR"):
                return Outcome(reason="error", detail=f"fricas: {messages}", raw=messages)
            return limit_outcome(status, reader)
        if task.id == "integral.definite":
            status = payload(markers, text, "s")
            if status is None:
                return Outcome(
                    reason="error", detail=f"fricas gave no status: {messages}", raw=text
                )
            return self._definite(status, messages, reader)
        answer = payload(markers, text, "a")
        if answer is None:
            return Outcome(reason="error", detail=f"fricas gave no answer: {messages}", raw=text)
        if answer in ("!error", f"incalR{markers.nonce}"):
            # an error inside integrate leaves incalR unassigned, and unparse
            # then prints the bare name
            if "implementation incomplete" in messages:
                return Outcome(reason="unevaluated", detail=f"fricas: {messages}", raw=messages)
            return Outcome(reason="error", detail=f"fricas: {messages}", raw=messages)
        if answer.startswith("["):
            return _cases(reader, answer)
        return _read(reader, answer)

    def _definite(self, status: str, messages: str, reader: Reader) -> Outcome:
        nopole = status.startswith("nopole:")
        body = status.removeprefix("nopole:")
        if body.startswith("value:"):
            value = body.removeprefix("value:").strip()
            if value in ("plusInfinity()", "minusInfinity()"):
                kind = ConstKind.INF if value.startswith("plus") else ConstKind.NEG_INF
                return Outcome(answer=Const(kind), raw=status)
            return _read(reader, value, raw=status)
        if body == "failed":
            return Outcome(reason="unevaluated", detail="fricas: failed", raw=status)
        if body == "list":
            return Outcome(
                reason="unsupported", detail="fricas answered with several values", raw=status
            )
        if body == "pole" or nopole:
            return Outcome(
                reason="unevaluated",
                detail="fricas: potential pole in the interval",
                raw=f"{status} {messages}".strip(),
            )
        if "pole in path of integration" in messages:
            return Outcome(
                reason="unevaluated",
                detail="fricas: pole in path of integration",
                raw=messages,
            )
        return Outcome(reason="error", detail=f"fricas: {messages}", raw=messages)


_LIMIT_TYPE = "OrderedCompletion(Expression(Integer))"


def _limit_script(r: LimitRequest) -> Callable[[Markers], str]:
    """``limit(f::Expression(Integer), x = a[, "right"|"left"])``; the union
    it answers becomes a status string (``value:…``, ``sides`` for a record
    of the two one-sided limits, ``failed``)."""
    side = {"+": ', "right"', "-": ', "left"', None: ""}[r.side]
    call = f"limit(({r.body})::Expression(Integer), {r.var} = {r.point}{side})"

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        emit = f'incalEmit(concat ["{head}", "{n}:"], ":{n}>>", '
        res = f"incalR{n}"
        value = f'concat("value:", unparse(({res}::{_LIMIT_TYPE})::InputForm))'
        status = (
            f'if {res} case "failed" then "failed" else if {res} case {_LIMIT_TYPE} '
            f'then {value} else "sides"'
        )
        return "\n".join(
            [
                f'output(concat ["{head}", "{n}:begin>>"])',
                f'incalA{n} := "!error"',
                f"{res} := {call}",
                f"incalA{n} := {status}",
                f'{emit}"a", incalA{n})',
                f'output(concat ["{head}", "{n}:end>>"])',
                "",
            ]
        )

    return script


def limit_outcome(status: str, reader: Reader) -> Outcome:
    """FriCAS's status string of a limit (see :func:`_limit_script`):
    ``failed`` (no limit), ``sides`` (the one-sided limits differ), or
    ``value:`` and ``plusInfinity()``, ``minusInfinity()`` or a value."""
    whole = status.strip()
    if whole == "failed":
        return Outcome(reason="no_limit", detail="fricas: failed", raw=status)
    if whole == "sides":
        return Outcome(
            reason="sides_differ", detail="fricas: the one-sided limits differ", raw=status
        )
    value = whole.removeprefix("value:")
    if value in ("plusInfinity()", "minusInfinity()"):
        kind = ConstKind.INF if value.startswith("plus") else ConstKind.NEG_INF
        return Outcome(answer=Const(kind), raw=status)
    return _read(reader, value, raw=status)


def _read(reader: Reader, text: str, raw: str | None = None) -> Outcome:
    try:
        expr = reader.read(text)
    except ReadError as err:
        return Outcome(reason=err.reason, detail=f"fricas: {err.detail}", raw=raw or text)
    return Outcome(answer=expr, raw=raw or text)


def _cases(reader: Reader, text: str) -> Outcome:
    """A list of antiderivatives, one per case on the parameters: every case
    that reads, the first as the answer."""
    try:
        tree = parse(text)
    except ReadError as err:
        return Outcome(reason=err.reason, detail=f"fricas: {err.detail}", raw=text)
    if not isinstance(tree, ListNode) or not tree.items:
        return Outcome(reason="unsupported", detail="fricas: an unexpected list", raw=text)
    read: list[Expr] = []
    first_error: ReadError | None = None
    for item in tree.items:
        try:
            read.append(reader.convert(item))
        except ReadError as err:
            first_error = first_error or err
    if not read:
        assert first_error is not None
        detail = f"fricas: no case of {len(tree.items)} reads: {first_error.detail}"
        return Outcome(reason=first_error.reason, detail=detail, raw=text)
    return Outcome(answer=read[0], alternatives=tuple(Case(e) for e in read[1:]), raw=text)


def _messages(markers: Markers, text: str) -> str:
    """FriCAS's own messages in a transcript (prompts and tagged lines
    removed), for the log."""
    keep: list[str] = []
    for raw in text.splitlines():
        line = re.sub(r"^(\(\d+\) ->\s*)+", "", raw.strip()).strip()
        if line and markers.nonce not in line:
            keep.append(line)
    return " ".join(keep)[:2000]


__all__ = ["DIALECT", "FricasEngine", "FricasPrinter", "limit_outcome"]
