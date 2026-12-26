"""Maxima (GPL-2, with ``maxima-share``) as an answer engine.

**Output format.** ``string(r)`` with ``display2d: false``: Maxima's own
linear input syntax, read by our grammar (:mod:`.syntax`). It is emitted in
tagged chunks by a helper defined at start-up (``incalemit``); Maxima's
``\\``-newline continuation can therefore never split an answer.

**Questions, answered case by case** (ADR-0015). Maxima asks the user
("Is a*b positive or negative?", "Is n equal to -1?") and would read the
next request as the reply. At start-up the Lisp function ``retrieve`` that
asks is replaced: it looks the question up in a table of replies
(``incalanswers``, keyed by Maxima's own text of the question, printed
with ``stringdisp: true``), and a question it has no reply for is stored
(``incalq``, emitted as the ``q`` payload) and becomes a Maxima error.
Replies go through Maxima's own bookkeeping (``asksign`` records them as
facts for the rest of that ``integrate``).

For an indefinite integral the adapter then searches the replies depth
first, one run of ``integrate`` per node, each run giving the replies on
its path (:class:`_Search`). The question text is read by our grammar
(:func:`read_question`), never evaluated, and each reply carries an IR
condition:

* "Is u positive, negative or zero?", "… positive or negative?":
  ``positive`` (``u > 0``), then ``negative`` (``u < 0``); "… positive or
  zero?" and "… negative or zero?" only the sign; "… zero or nonzero?"
  ``nonzero`` (``u ≠ 0``). "Zero" holds on a set of measure zero and is
  never chosen;
* "Is u equal to v?": ``no`` (``u ≠ v``);
* "Is n an integer?": ``no``, without a condition: like "zero", the
  integers are a set of measure zero (the verifier's sample points are
  mostly not integers, so an answer is not checked there reliably);
* anything else ("Is n an even number?"), a question about the variable
  of integration or about no parameter: no reply, the search ends there.

Every answer found is a :class:`~incal.oracle.engine.Case` with the
conditions of its path (``u ≠ 0`` is left out where ``u > 0`` or ``u < 0``
says more); the first is the candidate, the others its alternatives. The
portfolio verifies each case only where its conditions hold. Bounds:
:data:`MAX_ROUNDS` runs (16), :data:`MAX_CASES` answers (4),
:data:`MAX_QUESTIONS` nested questions (8), all within the request's
deadline (a run that times out ends the search with the cases found so
far); a reply Maxima does not accept (it asks again) stops the run after
100 replies. Definite integrals are not searched: a question there is
``NoAnswer("unsupported")`` with the question in its detail. Every
request runs under ``errcatch``; the error message is emitted too.

**Assumptions.** The problem's symbols are declared ``real``; positive
ones ``assume(… > 0)``, integer ones ``integer``. Each run starts with
``forget(facts())``, and the process is recycled after any error or
question (facts that ``integrate`` makes internally can leak when it
fails, and a reply "not an integer" is a global declaration).

**Normalization table** (:data:`DIALECT`): ``%pi``, ``%e``, ``%i``,
``%phi``; ``log`` is the natural log; ``a^(p/q)`` with odd ``q`` is the
*real* root (Maxima's ``domain: real``, e.g. ``(-8)^(1/3) = -2``);
``expintegral_si/ci/shi/chi/ei/li``, ``fresnel_s/c``, ``gamma``,
``li[s](z) = Li_s(z)``; ``signum(u) = u/|u|``; the special functions
in their own conventions, which are the IR's (checked against mpmath in
``test_engines_live``): ``elliptic_f(φ, m)``, ``elliptic_e(φ, m)``,
``elliptic_pi(n, φ, m)`` with the amplitude φ and the parameter
``m = k²``, ``elliptic_kc(m)``, ``elliptic_ec(m)``,
``hypergeometric([a, b], [c], z) = ₂F₁``, ``gamma_incomplete(a, x)`` (upper)
and its ``_lower``/``_regularized``/``_generalized`` forms,
``expintegral_e(n, x)``, ``expintegral_e1(x)``, ``psi[0](x) = ψ(x)``,
``psi[n](x) = ψ⁽ⁿ⁾(x)``; ``inf``/``minf`` (a whole definite answer) are
±∞; ``infinity`` (complex infinity), ``und`` and ``ind`` are no value;
``'integrate(…)``, ``'limit(…)`` (noun forms) are unevaluated; ``%gamma``,
``atan2``, postfix ``n!``, ``lsum``/``rootsof``, … have no IR form.

**Limits** (:func:`limit_outcome`): ``limit(f, x, a)``, from the right
``limit(f, x, a, plus)``, from the left ``limit(f, x, a, minus)``, with the
symbols declared as for integrals. A whole answer ``inf``/``minf`` is ±∞;
``infinity`` (complex infinity: ``1/x`` at 0, and ``log x`` at 0 from both
sides) is no value (``divergent``); ``und`` (``|x|/x`` and ``e^{1/x}`` at
0) and ``ind`` (bounded: ``sin(1/x)`` at 0) say there is no limit
(``no_limit``); the noun ``'limit(…)`` is unevaluated. A question about a
parameter is not answered (``unsupported``).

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

import threading
from collections.abc import Callable, Mapping
from dataclasses import dataclass, replace

from incal.ir.build import PI, E, I
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Gt,
    Int,
    Lt,
    Ne,
    Neg,
    Root,
    Sym,
)
from incal.ir.normal import canonical_key
from incal.oracle.engine import Case, Task
from incal.oracle.engines.base import (
    Outcome,
    Printer,
    PrintError,
    ProcessEngine,
    limit_request,
)
from incal.oracle.engines.process import (
    CHUNK,
    EngineProcess,
    Markers,
    ProcessError,
    payload,
    tagged,
)
from incal.oracle.engines.syntax import (
    COMMON_CALLS,
    Dialect,
    ListNode,
    Name,
    Node,
    Reader,
    ReadError,
    Str,
    hypergeometric_handler,
    parse,
    sign_handler,
    special,
    unary,
)
from incal.present.text import to_text


class MaximaPrinter(Printer):
    """IR → Maxima input."""

    constants: Mapping[ConstKind, str] = {
        ConstKind.E: "%e",
        ConstKind.PI: "%pi",
        ConstKind.I: "%i",
        ConstKind.EULER: "%gamma",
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

    def apply(self, e: Apply) -> str:
        args = [self.print(a) for a in e.args]
        if e.fn == "EllipticPi" and len(args) == 2:  # Π(n | m) = Π(n; π/2 | m)
            return f"elliptic_pi({args[0]},%pi/2,{args[1]})"
        if e.fn == "hyp2f1":
            return f"hypergeometric([{args[0]},{args[1]}],[{args[2]}],{args[3]})"
        if e.fn == "digamma":
            return f"psi[0]({args[0]})"
        if e.fn == "polygamma":
            order = e.args[0]
            if not (isinstance(order, Int) and order.value >= 0):
                raise PrintError("psi[n] with an order that is not an integer ≥ 0")
            return f"psi[{order.value}]({args[1]})"
        name = _SPECIAL_NAMES.get((e.fn, len(args)))
        if name is not None:
            return f"{name}({','.join(args)})"
        return super().apply(e)


_SPECIAL_NAMES = {
    ("EllipticF", 2): "elliptic_f",
    ("EllipticE", 2): "elliptic_e",
    ("EllipticE", 1): "elliptic_ec",
    ("EllipticK", 1): "elliptic_kc",
    ("EllipticPi", 3): "elliptic_pi",
    ("uppergamma", 2): "gamma_incomplete",
    ("expint", 2): "expintegral_e",
    ("besselj", 2): "bessel_j",
}
"""Special functions with the same arguments in Maxima and IR."""


def _polylog(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    s, z = r.args(nodes, 2, "li[s]")
    return Apply("polylog", (s, z))


def _gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    (u,) = r.args(nodes, 1, "gamma")
    return Apply("Gamma", (u,))


def _psi(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``psi[0](x) = ψ(x)``, ``psi[n](x) = ψ⁽ⁿ⁾(x)``."""
    n, x = r.args(nodes, 2, "psi[n]")
    return Apply("digamma", (x,)) if n == Int(0) else Apply("polygamma", (n, x))


def _lower_gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``gamma_incomplete_lower(a, x) = Γ(a) − Γ(a, x)``."""
    a, x = r.args(nodes, 2, "gamma_incomplete_lower")
    return Add((Apply("Gamma", (a,)), Neg(Apply("uppergamma", (a, x)))))


def _regularized_gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``gamma_incomplete_regularized(a, x) = Γ(a, x)/Γ(a)``."""
    a, x = r.args(nodes, 2, "gamma_incomplete_regularized")
    return Frac(Apply("uppergamma", (a, x)), Apply("Gamma", (a,)))


def _generalized_gamma(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    """``gamma_incomplete_generalized(a, x₁, x₂) = Γ(a, x₁) − Γ(a, x₂)``."""
    a, x1, x2 = r.args(nodes, 3, "gamma_incomplete_generalized")
    return Add((Apply("uppergamma", (a, x1)), Neg(Apply("uppergamma", (a, x2)))))


def _e1(r: Reader, nodes: tuple[Node, ...]) -> Expr:
    (x,) = r.args(nodes, 1, "expintegral_e1")
    return Apply("expint", (Int(1), x))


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
        "elliptic_f": special("EllipticF", "elliptic_f"),
        "elliptic_e": special("EllipticE", "elliptic_e", (2,)),
        "elliptic_ec": special("EllipticE", "elliptic_ec", (1,)),
        "elliptic_kc": special("EllipticK", "elliptic_kc"),
        "elliptic_pi": special("EllipticPi", "elliptic_pi", (3,)),
        "hypergeometric": hypergeometric_handler("hypergeometric"),
        "gamma_incomplete": special("uppergamma", "gamma_incomplete"),
        "gamma_incomplete_lower": _lower_gamma,
        "gamma_incomplete_regularized": _regularized_gamma,
        "gamma_incomplete_generalized": _generalized_gamma,
        "expintegral_e": special("expint", "expintegral_e"),
        "expintegral_e1": _e1,
        "bessel_j": special("besselj", "bessel_j"),
    },
    subscripted={"li": _polylog, "psi": _psi},
    unevaluated=frozenset({"integrate", "limit", "sum", "diff", "und", "ind"}),
    unsupported={
        "inf": "an infinite value inside an expression",
        "minf": "an infinite value inside an expression",
        "infinity": "complex infinity",
        "%gamma": "Euler's constant has no IR form yet",
        "%catalan": "Catalan's constant has no IR form yet",
        "atan2": "atan2 has no IR form",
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
_NOT_ACCEPTED = "incal: Maxima did not accept an answer"

MAX_ROUNDS = 16
"""Runs of ``integrate`` for one problem, the first included: each answers
the questions asked so far and may ask one more."""
MAX_CASES = 4
"""Answers collected for one problem (one per case on the parameters)."""
MAX_QUESTIONS = 8
"""Nested questions answered on the way to one case."""
_MAX_REPLIES = 100
"""Replies given in one run of ``integrate``; more means that Maxima asks
the same question again and again (it did not accept the reply)."""

_RETRIEVE = (
    # Maxima's own RETRIEVE reads the user's reply. This one looks the
    # question up in $INCALANSWERS (pairs [text, reply], the text printed
    # with stringdisp: true); a question it has no reply for is stored in
    # $INCALQ and becomes an error.
    ":lisp (progn (defvar $incalanswers '((mlist))) (defvar $incalq nil)"
    " (defvar $incalreplies 0)"
    " (defun retrieve (msg flag) (declare (ignore flag))"
    " (let* ((q (if (and (consp msg) (consp (car msg)) (eq (caar msg) 'mtext))"
    " (cons '(mlist) (cdr msg)) msg))"
    " (key (let (($stringdisp t)) (coerce (mstring q) 'string)))"
    " (hit (find key (cdr $incalanswers) :key #'cadr :test #'equal)))"
    f' (cond ((null hit) (setq $incalq key) (merror "{_QUESTION}"))'
    f' ((> (incf $incalreplies) {_MAX_REPLIES}) (merror "{_NOT_ACCEPTED}"))'
    " (t (caddr hit))))))"
)


# -- questions ------------------------------------------------------------------------------
@dataclass(frozen=True)
class Reply:
    """A reply to one of Maxima's questions, and what it means for the
    parameters."""

    word: str
    """What Maxima is told: ``pos``, ``neg``, ``nonzero``, ``no``."""
    label: str
    """The reply for people (``positive``)."""
    condition: Expr | None
    """The condition on the parameters (``a b > 0``); None when it
    restricts the parameters only on a set of measure zero (``n`` is not
    an integer)."""


@dataclass(frozen=True)
class Question:
    """A question Maxima asked while integrating."""

    key: str
    """Maxima's text of the question (a list of strings and expressions,
    printed with ``stringdisp: true``), sent back with the reply."""
    text: str
    """The question for people: ``Is a*b positive or negative?``."""
    replies: tuple[Reply, ...]
    """The replies to try, in order; none when incal does not answer it."""


_SIGN_REPLIES: Mapping[str, tuple[tuple[str, str], ...]] = {
    " positive, negative or zero?": (("pos", "positive"), ("neg", "negative")),
    " positive or negative?": (("pos", "positive"), ("neg", "negative")),
    " positive or zero?": (("pos", "positive"),),
    " negative or zero?": (("neg", "negative"),),
    " zero or nonzero?": (("nonzero", "nonzero"),),
}
"""Generic replies to the sign questions of Maxima's ``asksign``: the
"zero" case holds only on a set of measure zero and is never chosen."""


def _sign_condition(word: str, e: Expr) -> Expr:
    zero = Int(0)
    return {"pos": Gt(e, zero), "neg": Lt(e, zero)}.get(word, Ne(e, zero))


def read_question(key: str, reader: Reader, var: Sym) -> Question:
    """What Maxima asks in ``key``, read by our grammar (never evaluated).

    * ``Is u positive, negative or zero?`` (and the narrower sign
      questions): ``u > 0``, then ``u < 0``; ``u ≠ 0`` for "zero or
      nonzero";
    * ``Is u equal to v?``: no, ``u ≠ v``;
    * ``Is n an integer?``: no, without a condition (the integers are a
      set of measure zero, like the "zero" reply that is never chosen).

    A question about the variable of integration, about no parameter at
    all, or of any other kind gets no reply."""
    try:
        node = parse(key)
    except ReadError:
        return Question(key, key, ())
    items = node.items if isinstance(node, ListNode) else ()
    words = [i.text if isinstance(i, Str) else "" for i in items]
    try:
        if len(items) == 3 and words[0] == "Is " and words[2] in _SIGN_REPLIES:
            u, kind = reader.convert(items[1]), words[2]
            replies = tuple(
                Reply(word, label, _sign_condition(word, u)) for word, label in _SIGN_REPLIES[kind]
            )
            return _question(key, f"Is {to_text(u)}{kind}", replies, (u,), var)
        if len(items) == 5 and words[0::2] == ["Is ", " equal to ", "?"]:
            u, v = reader.convert(items[1]), reader.convert(items[3])
            text = f"Is {to_text(u)} equal to {to_text(v)}?"
            return _question(key, text, (Reply("no", "no", Ne(u, v)),), (u, v), var)
        if len(items) == 5 and words[0::2] == ["Is ", " an ", "?"] and items[3] == Name("integer"):
            u = reader.convert(items[1])
            text = f"Is {to_text(u)} an integer?"
            return _question(key, text, (Reply("no", "no", None),), (u,), var)
    except ReadError:
        pass
    return Question(key, key, ())


def _question(
    key: str, text: str, replies: tuple[Reply, ...], about: tuple[Expr, ...], var: Sym
) -> Question:
    """The question, with replies only when it is about the parameters."""
    symbols = {s for e in about for s in e.free_symbols()}
    return Question(key, text, replies if symbols and var not in symbols else ())


Step = tuple[Question, Reply]
"""A question and the reply given to it."""


def path_conditions(path: tuple[Step, ...]) -> tuple[Expr, ...]:
    """The conditions of the replies on ``path``, each once, in order;
    ``u ≠ 0`` is left out where ``u > 0`` or ``u < 0`` says more."""
    conditions = [r.condition for _, r in path if r.condition is not None]
    signed = {
        canonical_key(c.lhs) for c in conditions if isinstance(c, (Gt, Lt)) and c.rhs == Int(0)
    }
    out: dict[str, Expr] = {}
    for c in conditions:
        if isinstance(c, Ne) and c.rhs == Int(0) and canonical_key(c.lhs) in signed:
            continue
        out.setdefault(canonical_key(c), c)
    return tuple(out.values())


def _said(path: tuple[Step, ...]) -> str:
    return "; ".join(f"{q.text} {r.label}" for q, r in path)


def _string(text: str) -> str:
    """``text`` as a Maxima string literal."""
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'


# -- the engine -----------------------------------------------------------------------------
def _version(startup: str, markers: Markers) -> str | None:
    text = tagged(markers, startup).get("version")
    return None if text is None else f"maxima {text.strip()}"


@dataclass(frozen=True)
class _Call:
    """The parts of a request that do not change between runs."""

    call: str
    logabs: str
    declarations: tuple[str, ...]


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
                _RETRIEVE,  # must be the very first input: ':lisp' is only seen at the start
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
        return _script(_call(task, names), ())

    def exchange(
        self,
        task: Task,
        names: Mapping[Sym, str],
        script: Callable[[Markers], str],
        proc: EngineProcess,
        *,
        deadline: float,
        cancel: threading.Event | None,
    ) -> Outcome:
        """One run; when Maxima asks about the parameters of an indefinite
        integral, more runs that answer its questions, case by case."""
        reader = self.reader(names)
        markers, text = proc.run(script, deadline, cancel)
        outcome = self.interpret(task, markers, text, reader)
        key = payload(markers, text, "q")
        if outcome.answer is not None or key is None or task.id != "integral.indefinite":
            return outcome
        search = _Search(self, task, _call(task, names), proc, reader)
        return search.run(read_question(key, reader, task.var), outcome, deadline, cancel)

    def interpret(self, task: Task, markers: Markers, text: str, reader: Reader) -> Outcome:
        error = payload(markers, text, "e")
        if error is not None:
            if _QUESTION in error:
                key = payload(markers, text, "q")
                asked = "" if key is None else f": {read_question(key, reader, task.var).text}"
                return Outcome(
                    reason="unsupported",
                    detail=f"maxima asks for a property of a parameter{asked}",
                    raw=key or error,
                    recycle=True,
                )
            if "divergent" in error and task.id != "limit":
                return Outcome(
                    reason="divergent", detail=f"maxima: {error}", raw=error, recycle=True
                )
            return Outcome(reason="error", detail=f"maxima: {error}", raw=error, recycle=True)
        answer = payload(markers, text, "a")
        if answer is None:
            return Outcome(reason="error", detail="maxima gave no answer", raw=text[-2000:])
        raw = answer
        if task.id == "limit":
            return limit_outcome(answer, reader)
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


def limit_outcome(text: str, reader: Reader) -> Outcome:
    """Maxima's ``string(r)`` of a limit: ``inf``/``minf``, ``infinity``
    (complex infinity), ``und``/``ind`` (no limit), a noun form, or a value."""
    whole = text.strip()
    if whole in ("inf", "minf"):
        kind = ConstKind.INF if whole == "inf" else ConstKind.NEG_INF
        return Outcome(answer=Const(kind), raw=text)
    if whole == "infinity":
        return Outcome(reason="divergent", detail="maxima: complex infinity", raw=text)
    if whole in ("und", "ind"):
        return Outcome(reason="no_limit", detail=f"maxima: {whole}", raw=text)
    try:
        expr = reader.read(whole)
    except ReadError as err:
        return Outcome(reason=err.reason, detail=f"maxima: {err.detail}", raw=text)
    return Outcome(answer=expr, raw=text)


def _call(task: Task, names: Mapping[Sym, str]) -> _Call:
    printer = MaximaPrinter(names)
    if task.id == "limit":
        r = limit_request(task, printer)
        side = {"+": ",plus", "-": ",minus", None: ""}[r.side]
        call, logabs = f"limit({r.body},{r.var},{r.point}{side})", "false"
    elif task.id == "integral.definite":
        assert task.lower is not None and task.upper is not None
        f, v = printer.print(task.expr), printer.print(task.var)
        lo, hi = printer.print(task.lower), printer.print(task.upper)
        call, logabs = f"integrate({f},{v},{lo},{hi})", "false"
    else:
        f, v = printer.print(task.expr), printer.print(task.var)
        call, logabs = f"integrate({f},{v})", "true"
    declarations: list[str] = []
    for s, name in sorted(names.items(), key=lambda kv: kv[1]):
        if s.domain in (Domain.POSITIVE, Domain.NEGATIVE):
            side = ">" if s.domain is Domain.POSITIVE else "<"
            declarations += [f"declare({name},real)$", f"assume({name}{side}0)$"]
        elif s.domain in (Domain.INTEGER, Domain.NATURAL):
            declarations.append(f"declare({name},integer)$")
            if s.domain is Domain.NATURAL:
                declarations.append(f"assume({name}>0)$")
        elif s.domain is Domain.REAL:
            declarations.append(f"declare({name},real)$")
    return _Call(call, logabs, tuple(declarations))


def _script(c: _Call, path: tuple[Step, ...]) -> Callable[[Markers], str]:
    """One run of ``integrate`` that gives the replies on ``path``."""
    replies = ",".join(f"[{_string(q.key)},'{r.word}]" for q, r in path)

    def script(m: Markers) -> str:
        head, n = m.head, m.nonce
        pre, suf = f'sconcat("{head}","{n}:")', f'":{n}>>"'
        return "\n".join(
            [
                f'print(sconcat("{head}","{n}:begin>>"))$',
                "forget(facts())$",
                *c.declarations,
                f"logabs:{c.logabs}$",
                f"incalanswers:[{replies}]$ incalq:false$ incalreplies:0$",
                f"incalr:errcatch({c.call})$",
                f'if incalr = [] and stringp(incalq) then incalemit({pre},{suf},"q",incalq)$',
                f'if incalr = [] then incalemit({pre},{suf},"e",string(error))'
                f' else incalemit({pre},{suf},"a",string(first(incalr)))$',
                f'print(sconcat("{head}","{n}:end>>"))$',
                "",
            ]
        )

    return script


class _Search:
    """Maxima's questions answered case by case: a depth-first search over
    the replies (``positive`` before ``negative``, so the case where every
    parameter is positive tends to come first), one run of ``integrate``
    per node, within :data:`MAX_ROUNDS` runs, :data:`MAX_CASES` answers,
    :data:`MAX_QUESTIONS` nested questions and the request's deadline."""

    def __init__(
        self, engine: MaximaEngine, task: Task, call: _Call, proc: EngineProcess, reader: Reader
    ) -> None:
        self.engine = engine
        self.task = task
        self.call = call
        self.proc = proc
        self.reader = reader

    def run(
        self, first: Question, asked: Outcome, deadline: float, cancel: threading.Event | None
    ) -> Outcome:
        stack: list[tuple[Step, ...]] = [((first, r),) for r in reversed(first.replies)]
        cases: list[Case] = []
        raws: list[str] = []
        ends: list[Outcome] = []  # dead ends, in the order they were found
        if not first.replies:
            ends.append(asked)
        rounds = 1
        while stack and rounds < MAX_ROUNDS and len(cases) < MAX_CASES:
            path = stack.pop()
            rounds += 1
            try:
                markers, text = self.proc.run(_script(self.call, path), deadline, cancel)
            except ProcessError:
                if not cases:
                    raise
                break  # the process is gone; keep the cases found so far
            out = self.engine.interpret(self.task, markers, text, self.reader)
            if out.answer is not None:
                cases.append(Case(out.answer, path_conditions(path)))
                raws.append(f"{_said(path)}: {out.raw}")
                continue
            key = payload(markers, text, "q")
            question = None if key is None else read_question(key, self.reader, self.task.var)
            if question is None or not question.replies or len(path) >= MAX_QUESTIONS:
                ends.append(replace(out, detail=f"{out.detail} (after: {_said(path)})"))
                continue
            stack.extend((*path, (question, r)) for r in reversed(question.replies))
        if cases:
            return Outcome(
                answer=cases[0].answer,
                conditions=cases[0].conditions,
                alternatives=tuple(cases[1:]),
                raw="\n".join(raws),
                recycle=True,
            )
        if ends:
            return replace(ends[0], recycle=True)
        return Outcome(
            reason="unsupported",
            detail=f"maxima asks more questions than incal answers ({rounds} runs): {first.text}",
            raw=asked.raw,
            recycle=True,
        )


__all__ = [
    "DIALECT",
    "MAX_CASES",
    "MAX_QUESTIONS",
    "MAX_ROUNDS",
    "MaximaEngine",
    "MaximaPrinter",
    "Question",
    "Reply",
    "limit_outcome",
    "path_conditions",
    "read_question",
]
