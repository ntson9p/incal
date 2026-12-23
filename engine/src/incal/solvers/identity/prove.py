r"""Proofs of identities ``L = R`` in one variable (ADR-0018 §7).

**Search.** Each side is rewritten by the stages of
:mod:`incal.solvers.identity.stages` in a fixed order, branching where a
stage offers a choice (the forms of ``\cos 2u``) and, at the end, into the
conjugate and one-function branches. Every form a side reaches is kept with
the moves that led to it. The two sides **meet** at a form both reach (the
same once tidied); the meeting with the fewest moves in all wins (on a tie,
the one where one side needs fewer).

**The proof.** The chain starts from the side that needs more moves (the
more complicated one) and goes to the meeting form, then on to the other
side by that side's moves read backwards. When the other side needs at most
:data:`ONE_SIDE_BACK` moves, this is one chain from one side to the other
(``one_side``); otherwise each side is shown rewritten to the common form
(``both_sides``). A proof of a double-angle formula by itself (one step
that cites it) is redone through the sum formulas.

**The last resort** (``difference``): ``L - R`` in sines and cosines of the
smallest angle, as one fraction; in its numerator, a polynomial in ``s =
\sin w`` and ``c = \cos w``, every ``s^2`` becomes ``1 - c^2``. What is left
is ``p(c) + s\,q(c)``, which is 0 for every ``w`` only when ``p = q = 0``: so
for an identity the numerator expands to 0 (and for anything else it does
not, and the last resort fails).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Final

from incal.algebra.terms import Term, read_sum, write_sum
from incal.core.rules import Context
from incal.core.steps import Level, Msg, Param, Step, StepKind
from incal.ir.build import num
from incal.ir.nodes import Add, Apply, Expr, Frac, Int, Mul, Neg, Pow, Rat, Sym
from incal.ir.normal import canonical_key
from incal.solvers.analysis.common import fact
from incal.solvers.identity.stages import (
    MAX_PASSES,
    Move,
    Setting,
    cancel_stage,
    clear_stage,
    conjugate_stage,
    expand_stage,
    factor_stage,
    key,
    meet_key,
    multiple_stage,
    one_fraction_stage,
    power,
    pythagorean_stage,
    reduction_stage,
    shift_stage,
    simplify_stage,
    sin_cos_stage,
    smallest_angle,
    split,
    substitute_stage,
    tidy,
    values_stage,
)

JOINT: Final = 2
"""What a step between two forms written differently counts as in a
meeting (it is often a cancellation and a regrouping)."""
ONE_SIDE_BACK: Final = 2
"""The most moves of the other side read backwards in a one-side proof."""
TWO_SIDES: Final = 2
"""What showing both sides rewritten costs in a meeting: one chain from one
side to the other is preferred (ADR-0018 §7)."""
MAX_FORMS: Final = 400
"""The most forms kept for one side."""
MAX_TERMS: Final = 200
"""The most terms of the last resort's numerator."""
MAX_POWER: Final = 12
"""The highest power the last resort multiplies out."""

Stage = Callable[[Expr, Setting], list[Move]]


@dataclass(frozen=True)
class Form:
    """A form of a side and the moves from the side to it."""

    expr: Expr
    moves: tuple[tuple[Expr, Move], ...] = ()


@dataclass(frozen=True)
class Proof:
    """``method`` is ``one_side``, ``both_sides`` or ``difference``;
    ``start`` is ``left`` or ``right`` (the side the chain starts from)."""

    method: str
    steps: tuple[Step, ...]
    start: str = "left"


class _Forms:
    def __init__(self, s: Setting) -> None:
        self.s = s
        self.all: list[Form] = []
        self.best: dict[str, int] = {}

    def keep(self, f: Form) -> bool:
        k = key(f.expr)
        if k in self.best and self.best[k] <= len(f.moves):
            return False
        if len(self.all) >= MAX_FORMS:
            return False
        self.best[k] = len(f.moves)
        self.all.append(f)
        return True

    def run(self, forms: list[Form], stage: Stage) -> tuple[list[Form], bool]:
        out: list[Form] = []
        changed = False
        for f in forms:
            moves = stage(f.expr, self.s)
            if not moves or any(m.optional for m in moves):
                out.append(f)
            if not moves:
                continue
            for m in moves:
                g = Form(m.after, (*f.moves, (f.expr, m)))
                if key(g.expr) == key(f.expr):
                    # only the way it is written changed: go on from it
                    if len(self.all) >= MAX_FORMS:
                        continue
                    self.all.append(g)
                    out.append(g)
                    changed = True
                elif self.keep(g):
                    out.append(g)
                    changed = True
        return out, changed

    def repeat(self, forms: list[Form], stages: tuple[Stage, ...]) -> list[Form]:
        for _ in range(MAX_PASSES):
            any_change = False
            for stage in stages:
                forms, changed = self.run(forms, stage)
                any_change = any_change or changed
            if not any_change:
                break
        return forms


def _stages(
    *, via_sum: bool
) -> tuple[tuple[Stage, ...], Stage, tuple[Stage, ...], tuple[Stage, ...]]:
    def multiple(e: Expr, s: Setting) -> list[Move]:
        return multiple_stage(e, s, via_sum=via_sum)

    before = (
        values_stage,
        reduction_stage,
        shift_stage,
        pythagorean_stage,
        sin_cos_stage,
        shift_stage,
    )
    tidy_up = (clear_stage, simplify_stage, one_fraction_stage, simplify_stage)
    loop = (
        clear_stage,
        expand_stage,
        factor_stage,
        pythagorean_stage,
        cancel_stage,
        simplify_stage,
    )
    return before, multiple, tidy_up, loop


def _sin(e: Expr, s: Setting) -> list[Move]:
    return substitute_stage(e, s, "sin")


def _cos(e: Expr, s: Setting) -> list[Move]:
    return substitute_stage(e, s, "cos")


def explore(side: Expr, s: Setting, *, via_sum: bool = False) -> list[Form]:
    """Every form the stages take ``side`` to, with its moves."""
    before, multiple, tidy_up, loop = _stages(via_sum=via_sum)
    forms = _Forms(s)
    start = Form(side)
    forms.keep(start)
    current = [start]
    for stage in before:
        current, _ = forms.run(current, stage)
    for _ in range(MAX_PASSES):
        current, changed = forms.run(current, multiple)
        if not changed:
            break
    for stage in tidy_up:
        current, _ = forms.run(current, stage)
    current = forms.repeat(current, loop)
    after_conjugate = (pythagorean_stage, cancel_stage, simplify_stage)
    for branch, then in ((conjugate_stage, after_conjugate), (_sin, loop), (_cos, loop)):
        for f in list(current):
            moved, changed = forms.run([f], branch)
            if changed:
                forms.repeat([g for g in moved if g is not f], then)
    return forms.all


def meeting(left: list[Form], right: list[Form]) -> tuple[Form, Form] | None:
    """The forms of the two sides that are the same once tidied, with the
    fewest steps in all: a step between two forms written differently counts
    (on a tie, the meeting without one, then the one where one side needs
    fewer moves)."""
    index: dict[str, list[Form]] = {}
    for g in right:
        index.setdefault(meet_key(g.expr), []).append(g)
    chosen: tuple[tuple[int, int, int, int], Form, Form] | None = None
    for f in left:
        for g in index.get(meet_key(f.expr), ()):
            joint = 0 if same_order(f.expr, g.expr) else JOINT
            n, m = len(f.moves), len(g.moves)
            two = TWO_SIDES if min(n, m) > ONE_SIDE_BACK else 0
            cost = (n + m + joint + two, joint, min(n, m), -n)
            if chosen is None or cost < chosen[0]:
                chosen = (cost, f, g)
    return None if chosen is None else (chosen[1], chosen[2])


def same_order(a: Expr, b: Expr) -> bool:
    """``a`` and ``b`` differ at most in the order of terms or factors."""
    return a == b or canonical_key(a) == canonical_key(b)


def _forward(before: Expr, m: Move) -> Step:
    return fact(m.rule, m.message, before, m.after, m.params, level=m.level)


def _backward(before: Expr, m: Move) -> Step:
    return fact(m.rule, m.back, m.after, before, m.params, level=m.level)


def _joint(a: Expr, b: Expr, s: Setting) -> list[Step]:
    """From ``a`` to ``b`` (the same once tidied): the simplifications and
    cancellations in between, then the way ``b`` is written."""
    steps: list[Step] = []
    current = a
    for _ in range(MAX_PASSES):
        if current == b:
            return steps
        moves = cancel_stage(current, s) or simplify_stage(current, s)
        if not moves:
            break
        steps.append(_forward(current, moves[0]))
        current = moves[0].after
    if current != b:
        steps.extend(_rewritten(current, b))
    return steps


def _rewritten(a: Expr, b: Expr) -> list[Step]:
    """The steps from ``a`` to ``b``, the same once tidied, or once a fraction
    over a number is split: the fraction (tidied) is split or written as one."""
    ta, tb = tidy(a), tidy(b)
    if key(a) != key(b) and isinstance(ta, Frac) != isinstance(tb, Frac):
        fraction = tb if isinstance(tb, Frac) else ta
        assert isinstance(fraction, Frac)
        params: dict[str, Param] = {"denominator": fraction.den}
        if fraction is tb:
            steps = [fact("id.one-fraction", "id-one-fraction", a, tb, params, level=Level.MINOR)]
            return steps + _as_written(tb, b)
        back = "id-one-fraction-back"
        return [
            *_as_written(a, ta),
            fact("id.one-fraction", back, ta, b, params, level=Level.MINOR),
        ]
    return _as_written(a, b)


def _as_written(a: Expr, b: Expr) -> list[Step]:
    """From ``a`` to ``b``, the same once tidied (none when equal)."""
    if a == b:
        return []
    message = "id-simplify" if tidy(a) == b else "id-simplify-back"
    return [fact("id.simplify", message, a, b, level=Level.MINOR)]


def _group(rule: str, message: str, before: Expr, after: Expr, children: list[Step]) -> Step:
    return Step(
        rule_id=rule,
        kind=StepKind.GROUP,
        level=Level.MAJOR,
        title=Msg.of(f"{message}.title"),
        explanation=Msg.of(message),
        before=before,
        after=after,
        children=tuple(children),
    )


def _is_named_formula(first: Form, second: Form) -> bool:
    moves = (*first.moves, *second.moves)
    return len(moves) == 1 and moves[0][1].rule == "id.double-angle"


def prove(lhs: Expr, rhs: Expr, x: Sym, ctx: Context) -> Proof | None:
    """A proof that ``lhs = rhs`` by rewriting, or ``None`` when the sides do
    not meet (then :func:`difference` is the last resort)."""
    s = Setting(x, smallest_angle((lhs, rhs), x), ctx)
    found = meeting(explore(lhs, s), explore(rhs, s))
    if found is not None and _is_named_formula(*found):
        found = meeting(explore(lhs, s, via_sum=True), explore(rhs, s, via_sum=True)) or found
    if found is None:
        return None
    a, b = found
    start = "left"
    if len(b.moves) > len(a.moves):
        a, b, start = b, a, "right"
    first, other = (lhs, rhs) if start == "left" else (rhs, lhs)
    forward = [_forward(before, m) for before, m in a.moves]
    back = [_backward(before, m) for before, m in reversed(b.moves)]
    if len(b.moves) <= ONE_SIDE_BACK:
        joint: list[Step] = []
        if same_order(a.expr, b.expr) and a.expr != b.expr and (forward or back):
            # the meeting forms differ only in order: the step before ends in the other
            if forward:
                forward[-1] = replace(forward[-1], after=b.expr)
            else:
                back[0] = replace(back[0], before=a.expr)
        else:
            joint = _joint(a.expr, b.expr, s)
        steps = [*forward, *joint, *back]
        if not steps:
            steps = [fact("id.simplify", "id-simplify", first, other, level=Level.MINOR)]
        return Proof("one_side", tuple(steps), start)
    own = [_forward(before, m) for before, m in b.moves]
    if key(a.expr) != key(b.expr):
        # the sides meet once a fraction over a number is split: the other
        # side ends where the first one does
        own.extend(_rewritten(b.expr, a.expr))
    end = a.expr if own and own[-1].after == a.expr else b.expr
    groups = [
        _group("id.side", f"id-{start}-side", first, a.expr, forward),
        _group("id.side", f"id-{'right' if start == 'left' else 'left'}-side", other, end, own),
    ]
    return Proof("both_sides", tuple(groups), start)


# -- the last resort ----------------------------------------------------------------------------
Poly2 = dict[tuple[int, int], Fraction]
"""A polynomial in ``s`` and ``c``: ``(i, j) -> `` the coefficient of ``s^i c^j``."""


def _clean(p: Poly2) -> Poly2:
    return {m: v for m, v in sorted(p.items()) if v}


def _times(p: Poly2, q: Poly2) -> Poly2 | None:
    out: Poly2 = {}
    for (i, j), u in p.items():
        for (k, m), v in q.items():
            mono = (i + k, j + m)
            out[mono] = out.get(mono, Fraction(0)) + u * v
    out = _clean(out)
    return out if len(out) <= MAX_TERMS else None


def _poly(e: Expr, sin: Expr, cos: Expr) -> Poly2 | None:
    """``e`` as a polynomial in ``s = sin`` and ``c = cos``, multiplied out
    exactly (``None`` when it is not one, or too large)."""
    k = canonical_key(e)
    if k == canonical_key(sin):
        return {(1, 0): Fraction(1)}
    if k == canonical_key(cos):
        return {(0, 1): Fraction(1)}
    if isinstance(e, Int):
        return _clean({(0, 0): Fraction(e.value)})
    if isinstance(e, Rat):
        return _clean({(0, 0): Fraction(e.p, e.q)})
    if isinstance(e, Neg):
        p = _poly(e.arg, sin, cos)
        return None if p is None else {m: -v for m, v in p.items()}
    if isinstance(e, Frac) and isinstance(e.den, Int) and e.den.value != 0:
        p = _poly(e.num, sin, cos)
        return None if p is None else {m: v / e.den.value for m, v in p.items()}
    if isinstance(e, Add):
        out: Poly2 = {}
        for t in e.terms:
            p = _poly(t, sin, cos)
            if p is None:
                return None
            for m, v in p.items():
                out[m] = out.get(m, Fraction(0)) + v
        return _clean(out)
    if isinstance(e, Mul):
        acc: Poly2 | None = {(0, 0): Fraction(1)}
        for f in e.factors:
            p = _poly(f, sin, cos)
            if p is None or acc is None:
                return None
            acc = _times(acc, p)
        return acc
    if isinstance(e, Pow) and isinstance(e.exp, Int) and 0 <= e.exp.value <= MAX_POWER:
        base = _poly(e.base, sin, cos)
        acc = {(0, 0): Fraction(1)}
        for _ in range(e.exp.value):
            if base is None or acc is None:
                return None
            acc = _times(acc, base)
        return acc
    return None


def _written(p: Poly2, sin: Expr, cos: Expr) -> Expr:
    """The polynomial written out, highest powers of the sine first."""
    if not p:
        return Int(0)
    terms = []
    for (i, j), v in sorted(p.items(), key=lambda kv: (-kv[0][0], -kv[0][1])):
        factors = tuple((b, Fraction(n)) for b, n in ((sin, i), (cos, j)) if n)
        terms.append(Term(v, factors))
    return write_sum(terms)


def _reduced(p: Poly2) -> Poly2:
    """Every ``s^2`` replaced by ``1 - c^2``: a polynomial of degree at most 1 in ``s``."""
    out: Poly2 = {}
    for (i, j), v in p.items():
        k, e = divmod(i, 2)
        # (1 - c^2)^k = sum C(k, m) (-1)^m c^{2m}
        from math import comb  # noqa: PLC0415

        for m in range(k + 1):
            mono = (e, j + 2 * m)
            out[mono] = out.get(mono, Fraction(0)) + v * comb(k, m) * (-1) ** m
    return {m: v for m, v in out.items() if v}


def _substituted(e: Expr, sin: Expr, cos: Expr) -> Expr:
    """``e`` with ``s^{2k + e}`` written ``s^e (1 - c^2)^k`` (shown before expanding)."""
    square = Add((Int(1), Neg(power(cos, 2))))
    parts: list[Expr] = []
    for t in read_sum(e):
        factors: list[Expr] = []
        for b, x in t.factors:
            assert isinstance(x, Fraction)
            n = int(x)
            if canonical_key(b) == canonical_key(sin) and n >= 2:
                k, odd = divmod(n, 2)
                if odd:
                    factors.append(sin)
                factors.append(square if k == 1 else Pow(square, Int(k)))
            else:
                factors.append(b if n == 1 else power(b, n))
        size = abs(t.coef)
        shown = [num(size)] if size != 1 or not factors else []
        body: Expr = (
            Mul((*shown, *factors)) if len(shown) + len(factors) > 1 else (shown or factors)[0]
        )
        parts.append(Neg(body) if t.coef < 0 else body)
    return parts[0] if len(parts) == 1 else Add(tuple(parts))


def difference(lhs: Expr, rhs: Expr, x: Sym, ctx: Context) -> Proof | None:
    """``L - R`` brought to 0 (module docstring)."""
    s = Setting(x, smallest_angle((lhs, rhs), x), ctx)
    w = s.of(s.unit)
    sin, cos = Apply("sin", (w,)), Apply("cos", (w,))
    start = Add((lhs, Neg(rhs)))
    before, multiple, tidy_up, _loop = _stages(via_sum=False)
    current = Form(start)
    for stage in (*before, *[multiple] * MAX_PASSES, *tidy_up):
        moves = stage(current.expr, s)
        if moves:
            m = moves[0]
            current = Form(m.after, (*current.moves, (current.expr, m)))
    top, bottom = split(current.expr)
    p = _poly(top, sin, cos)
    if p is None or _reduced(p):
        return None
    steps = [_forward(b, m) for b, m in current.moves]

    def over(n: Expr) -> Expr:
        return n if bottom == Int(1) else Frac(n, bottom)

    here = current.expr
    if p and any(i >= 2 for i, _ in p):
        expanded = over(_written(p, sin, cos))
        if expanded != here:
            steps.append(fact("id.expand", "id-expand", here, expanded))
            here = expanded
        shown = over(_substituted(_written(p, sin, cos), sin, cos))
        steps.append(
            fact(
                "id.substitute",
                "id-substitute-all",
                here,
                shown,
                {"identity": _pyth_identity(sin, cos)},
            )
        )
        steps.append(fact("id.expand", "id-expand-zero", shown, Int(0)))
    elif here != Int(0):
        steps.append(fact("id.expand", "id-expand-zero", here, Int(0)))
    group = _group("id.difference", "id-difference", start, Int(0), steps)
    return Proof("difference", (group,))


def _pyth_identity(sin: Expr, cos: Expr) -> Expr:
    from incal.ir.nodes import Eq  # noqa: PLC0415

    return Eq(power(sin, 2), Add((Int(1), Neg(power(cos, 2)))))


__all__ = ["ONE_SIDE_BACK", "Form", "Proof", "difference", "explore", "meeting", "prove"]
