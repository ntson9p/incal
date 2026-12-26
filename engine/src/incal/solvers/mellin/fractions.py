r"""Inverse transforms of rational functions, also with a factor ``b^s``.

``\frac{1}{s-r}`` is the transform of ``x^{-r}`` for ``0 < x < 1`` when ``s > r``, and of
``-x^{-r}`` for ``x > 1`` when ``s < r``.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import factorial

from incal.algebra.terms import expand
from incal.core.steps import Param, Step
from incal.ir.nodes import Apply, Expr, Int, Pow
from incal.ir.subst import free_letters
from incal.solvers.laplace.common import Work as LaplaceWork
from incal.solvers.laplace.fractions import Simple, read_fraction, simple_fractions
from incal.solvers.mellin.common import (
    ONE,
    ZERO,
    Found,
    MellinError,
    Strip,
    Work,
    factors,
    less,
    ln,
    minus,
    neat,
    power,
    product,
    quotient,
    root,
    shortened,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.mellin.forms import read_form
from incal.solvers.mellin.functions import short_root
from incal.solvers.mellin.settled import ordered
from incal.solvers.odes.common import evaluated, terms_of


@dataclass(frozen=True)
class Part:
    """``b^s\\,\\frac{c}{(s-r)^j}`` and the function that belongs to it"""

    f: Expr
    value: Expr
    key: str
    at: Expr | None
    is_right: bool
    b: Expr = ONE


def _of(w: Work) -> LaplaceWork:
    return LaplaceWork(w.x, w.s, w.ctx, w.conditions, needs=w.needs)


def _groups(w: Work, f: Expr) -> dict[Expr, list[Expr]] | None:
    """The rational part for every ``b^s``"""
    out: dict[Expr, list[Expr]] = {}
    for t in terms_of(tidy(expand(f))):
        above: list[Expr] = []
        below: list[Expr] = []
        base = ONE
        for e, under in factors(t):
            if w.s not in free_letters(e) or not isinstance(e, Pow) or w.s in free_letters(e.base):
                (below if under else above).append(e)
                continue
            form = read_form(w, e)
            if form is None or form.gammas or form.lines or form.others or form.square != ZERO:
                return None
            c, b = form.constant(), form.base()
            (below if under else above).append(c)
            base = neat(quotient(base, b) if under else product(base, b))
        out.setdefault(base, []).append(quotient(product(*above), product(*below)))
    return out


def is_rational(w: Work, f: Expr) -> bool:
    """A sum of ``b^sR(s)`` with quotients ``R`` of polynomials"""
    if any(isinstance(n, Apply) and w.s in free_letters(n) for _, n in f.walk()):
        return False
    groups = _groups(w, f)
    if groups is None:
        return False
    return all(read_fraction(_of(w), total(*g)) is not None for g in groups.values())


def from_fractions(w: Work, f: Expr, strip: Strip | None) -> tuple[Found, Strip]:
    groups = _groups(w, f)
    assert groups is not None
    pieces: list[tuple[Expr, Simple | Expr]] = []
    for b, items in groups.items():
        r = read_fraction(_of(w), total(*items))
        if r is None or len(r.top) > len(r.below):
            raise MellinError("mellin-unknown-inverse")
        if len(r.top) == len(r.below):
            c = neat(quotient(r.top[-1], r.below[-1]))
            pieces.append((b, c))
            r = read_fraction(_of(w), tidy(less(total(*items), c)))
            if r is None:
                raise MellinError("mellin-unknown-inverse")
            if not r.factors:
                continue
        parts = simple_fractions(_of(w), r)
        if parts is None:
            raise MellinError("mellin-unknown-inverse")
        pieces += [(b, p) for p in parts]
    places = [p.factor.at for _, p in pieces if isinstance(p, Simple)]
    if strip is None:
        strip = shortened(w, Strip(tuple(dict.fromkeys(places)), ()))
    rows: list[Part] = []
    for b, p in pieces:
        if b != ONE and not w.is_positive(b):
            raise MellinError("mellin-unknown-inverse")
        rows += _impulses(w, b, p) if not isinstance(p, Simple) else _rows(w, b, p, strip)
    return _told(w, f, rows), strip


def _impulses(w: Work, b: Expr, c: Expr) -> list[Part]:
    """``cb^s \\to cb\\,\\delta(x-b)``"""
    f = tidy(product(c, ONE if b == ONE else Pow(b, w.s)))
    value = tidy(product(neat(product(c, b)), Apply("impulse", (less(w.x, b),))))
    return [Part(f, value, "impulse", None, True)]


def _is_right(w: Work, at: Expr, strip: Strip) -> bool:
    """The strip is on the right of the pole."""
    if any(w.same(at, a) or w.side(less(a, at)) > 0 for a in strip.low):
        return True
    if any(w.same(at, b) or w.side(less(at, b)) > 0 for b in strip.high):
        return False
    raise MellinError("mellin-strip-pole", {"a": at})


def _rows(w: Work, b: Expr, p: Simple, strip: Strip) -> list[Part]:
    x, s = w.x, w.s
    at, j = p.factor.at, p.j
    is_right = _is_right(w, at, strip)
    front = ONE if b == ONE else Pow(b, s)
    f = tidy(product(front, p.expression(s)))
    u = x if b == ONE else tidy(quotient(x, b))
    jump = Apply("step", (tidy(less(b, x) if is_right else less(x, b)),))
    shift = ONE if at == ZERO else tidy(power(u, neat(minus(at))))
    if p.factor.gamma is None:
        c = neat(quotient(p.top[0], Int(factorial(j - 1))))
        logs = ONE if j == 1 else power(ln(u), Int(j - 1))
        sign = -1 if (j % 2 == 0) == is_right else 1
        c = c if sign > 0 else neat(minus(c))
        value = tidy(product(c, shift, logs, jump))
        return [Part(f, value, "pole" if j == 1 else "pole-power", at, is_right, b)]
    if j != 1:
        raise MellinError("mellin-unknown-inverse")
    c0 = p.top[0]
    c1 = p.top[1] if len(p.top) > 1 else ZERO
    if w.side(p.factor.gamma) < 0:
        return _two_poles(w, b, (c0, c1), p, strip)
    size = neat(evaluated(root(p.factor.gamma)))
    rest = neat(total(c0, product(c1, at)))
    turn = tidy(product(size, ln(u)))
    wave = total(
        product(c1, Apply("cos", (turn,))),
        minus(product(short_root(neat(quotient(rest, size))), Apply("sin", (turn,)))),
    )
    value = tidy(product(shift, wave, jump))
    return [Part(f, value if is_right else tidy(minus(value)), "waves", at, is_right, b)]


def _two_poles(w: Work, b: Expr, top: tuple[Expr, Expr], p: Simple, strip: Strip) -> list[Part]:
    """``(s-\\alpha)^2 - 2`` has the zeros ``\\alpha \\pm \\sqrt2``."""
    from incal.solvers.laplace.fractions import Factor  # noqa: PLC0415 - only here

    assert p.factor.gamma is not None
    size = neat(evaluated(root(neat(minus(p.factor.gamma)))))
    out: list[Part] = []
    for sign in (1, -1):
        at = neat(total(p.factor.at, product(Int(sign), size)))
        c = neat(quotient(total(product(top[1], at), top[0]), product(Int(2 * sign), size)))
        if c != ZERO:
            out += _rows(w, b, Simple((c,), Factor(at, None, 1), 1), strip)
    return out


# -- the steps -------------------------------------------------------------------------------------
def _told(w: Work, f: Expr, rows: list[Part]) -> Found:
    goal = w.back(f)
    split = total(*(r.f for r in rows))
    steps: list[Step] = []
    now: Expr = goal
    if len(rows) > 1 or tidy(split) != tidy(f):
        after = w.back(split)
        if after != goal:
            steps.append(step("inverse-fractions", goal, after))
            now = after
    if len(rows) == 1:
        steps.append(_row_step(w, rows[0], now))
    else:
        parts = [split_constant(r.f, w.s) for r in rows]
        apart = total(*(product(c, w.back(g)) for c, g in parts))
        whole = total(*(r.value for r in rows))
        children = [_row_step(w, r, w.back(r.f)) for r in rows]
        steps.append(step("inverse-linear", now, apart))
        steps.append(step("inverse-each", apart, whole, {}, children))
    found = Found(goal, steps[-1].after, tuple(steps))
    short = _joined(rows)
    return found.then(short, lambda a, b: step("inverse-join", a, b))


def _row_step(w: Work, r: Part, before: Expr) -> Step:
    params: dict[str, Param] = {}
    if r.at is not None:
        params["at"] = r.at
        params["below"] = tidy(less(w.s, r.at))
    side = "" if r.key == "impulse" else ("-right" if r.is_right else "-left")
    if r.b != ONE:
        params["b"] = r.b
        side += "-scaled"
    return step(f"inverse-{r.key}{side}", before, r.value, params)


def _joined(rows: list[Part]) -> Expr:
    """``(1-x)u(1-x)`` for ``u(1-x) - xu(1-x)``"""
    groups: dict[Expr | None, list[Expr]] = {}
    for r in rows:
        jump: Expr | None = None
        rest: list[Expr] = []
        below: list[Expr] = []
        for e, under in factors(r.value):
            if isinstance(e, Apply) and e.fn == "step" and not under:
                jump = e
            else:
                (below if under else rest).append(e)
        if jump is None:
            groups.setdefault(None, []).append(r.value)
        else:
            groups.setdefault(jump, []).append(quotient(product(*rest), product(*below)))
    out = []
    for jump, items in groups.items():
        inside = ordered(tidy(total(*items)))
        out.append(inside if jump is None else product(inside, jump))
    return total(*out)


__all__ = ["from_fractions", "is_rational"]
