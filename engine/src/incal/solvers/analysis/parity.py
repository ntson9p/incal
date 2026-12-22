r"""Even, odd or neither (ADR-0018, P4.9b).

The steps: where ``f`` is defined, and that this domain is symmetric about
0 (the conditions do not change when ``x`` becomes ``-x``); then
``f(-x)``, simplified, compared with ``f(x)`` and ``-f(x)``. When it is
neither, a point ``a`` shows it (``f(-a) \ne f(a)`` and
``f(-a) \ne -f(a)``), or a point of the domain whose opposite is not in it.
The solver decides with values at a few points; the claim certificate
(:mod:`incal.verify.analysis`) proves the answer.
"""

from __future__ import annotations

from fractions import Fraction

import mpmath

from incal.algebra.simplify import simplified, simplify
from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Step
from incal.ir.build import neg, num
from incal.ir.nodes import REALS, Apply, Claim, Eq, Expr, In, Meta, Sym, Tuple
from incal.ir.subst import substitute
from incal.solvers.analysis.common import AnalysisError, fact
from incal.verify.analysis import (
    WITNESSES,
    Definition,
    conjunction,
    function_domain,
    parity_witness,
)
from incal.verify.evaluate import mp_value

DIGITS = 30
TOLERANCE = mpmath.mpf(10) ** -20


def _reflect(c: Expr, x: Sym) -> Expr:
    """A condition with ``x`` replaced by ``-x``, each side simplified."""
    assert hasattr(c, "lhs") and hasattr(c, "rhs")
    lhs = simplified(substitute(c.lhs, {x: neg(x)}))
    rhs = simplified(substitute(c.rhs, {x: neg(x)}))
    return type(c)(lhs, rhs)  # type: ignore[call-arg]


def _agrees(d: Definition, sign: int) -> bool:
    """``f(-a) = sign·f(a)`` at every witness point where both are defined
    (and at three of them at least)."""
    x, seen = d.x, 0
    with mpmath.workdps(DIGITS):
        for a in WITNESSES:
            u = _real(mp_value(d.body, {x: _mp(-a)}))
            v = _real(mp_value(d.body, {x: _mp(a)}))
            if u is None or v is None:
                continue
            if abs(u - sign * v) > TOLERANCE * (1 + abs(v)):
                return False
            seen += 1
    return seen >= 3


def _mp(a: Fraction) -> mpmath.mpf:
    return mpmath.mpf(a.numerator) / a.denominator


def _real(v: object) -> mpmath.mpf | None:
    if v is None or not mpmath.isfinite(v) or abs(mpmath.im(v)) > TOLERANCE:
        return None
    return mpmath.re(v)


def solve_parity(d: Definition, ctx: Context) -> Derivation:
    """Steps to ``f`` is even, odd or neither."""
    x = d.x
    own = function_domain(d.body, x)
    if own is None:
        raise AnalysisError("parity-unsupported", "a function whose domain is not modelled")
    f = Sym(d.name)
    steps: list[Step] = []
    if not own:
        steps.append(
            fact(
                "fn.domain-conditions",
                "fn-parity-domain-all",
                d.equation,
                In(x, REALS),
                {"f": d.call},
            )
        )
    else:
        stated = conjunction(own, x)
        steps.append(
            fact(
                "fn.domain-conditions",
                "fn-parity-domain",
                d.equation,
                stated,
                {"f": d.call, "conditions": stated},
            )
        )
        witness = parity_witness(d)
        if witness is not None and witness[1] == "domain":
            a = num(witness[0])
            steps.append(
                fact(
                    "fn.parity-neither",
                    "fn-parity-not-symmetric",
                    stated,
                    Claim("neither", (f,)),
                    {"a": a, "minus_a": num(-witness[0]), "f": f},
                )
            )
            return _derivation(d, steps)
        reflected = conjunction(tuple(_reflect(c, x) for c in own), x)
        steps.append(
            fact(
                "fn.symmetric-domain",
                "fn-parity-symmetric",
                stated,
                reflected,
                {"conditions": stated, "reflected": reflected},
            )
        )
    minus = Apply(d.name, (neg(x),))
    written = substitute(d.body, {x: neg(x)})
    steps.append(
        fact("fn.parity-substitute", "fn-parity-substitute", minus, written, {"value": written})
    )
    found = next(iter(simplify.run(written, ctx)), None)
    if found is not None and found.steps:
        steps.extend(found.steps)
        value = found.result
    else:
        value = written
    even, odd = _agrees(d, 1), _agrees(d, -1)
    if even and odd:
        steps.append(_recognize(value, d.call, d))
        claim: Expr = Tuple((Claim("even", (f,)), Claim("odd", (f,))), Meta(hints=("parts",)))
        steps.append(
            fact("fn.parity", "fn-parity-both", Eq(minus, d.call), claim, {"f": f, "value": value})
        )
    elif even:
        steps.append(_recognize(value, d.call, d))
        steps.append(
            fact("fn.parity", "fn-parity-even", Eq(minus, d.call), Claim("even", (f,)), {"f": f})
        )
    elif odd:
        target = neg(d.call)
        factored = neg(d.body)
        if value != factored:
            steps.append(
                fact(
                    "fn.parity-factor",
                    "fn-parity-factor",
                    value,
                    factored,
                    {"value": factored},
                    level=Level.MINOR,
                )
            )
        steps.append(_recognize(factored, target, d))
        steps.append(
            fact("fn.parity", "fn-parity-odd", Eq(minus, target), Claim("odd", (f,)), {"f": f})
        )
    else:
        steps.append(_neither(d, value, f))
    return _derivation(d, steps)


def _recognize(value: Expr, call: Expr, d: Definition) -> Step:
    """``value`` is ``f(x)`` (or ``-f(x)``)."""
    return fact(
        "fn.parity-recognize",
        "fn-parity-recognize",
        value,
        call,
        {"value": value, "call": call, "f": d.call},
        level=Level.MINOR,
    )


def _neither(d: Definition, value: Expr, f: Sym) -> Step:
    witness = parity_witness(d)
    if witness is None:
        raise AnalysisError("parity-undecided", "no point shows that f is neither even nor odd")
    a = witness[0]
    at_a = simplified(d.at(num(a)))
    at_minus_a = simplified(d.at(num(-a)))
    return fact(
        "fn.parity",
        "fn-parity-neither",
        value,
        Claim("neither", (f,)),
        {
            "value": value,
            "call": d.call,
            "minus_call": neg(d.call),
            "a": num(a),
            "fa": Eq(Apply(d.name, (num(a),)), at_a),
            "fma": Eq(Apply(d.name, (num(-a),)), at_minus_a),
            "f": f,
        },
    )


def _derivation(d: Definition, steps: list[Step]) -> Derivation:
    return Derivation(d.equation, steps[-1].after, tuple(steps), float(len(steps)))


__all__ = ["solve_parity"]
