r"""The table of Z transforms, with the general rule for each use of it.

========================  =========================================  ===============
``1``                     ``\frac{z}{z-1}``                          ``|z| > 1``
``\delta[n-k]``           ``z^{-k}``                                 ``z \ne 0``
``a^n``                   ``\frac{z}{z-a}``                          ``|z| > |a|``
``n``                     ``\frac{z}{(z-1)^2}``                      ``|z| > 1``
``n^2``                   ``\frac{z(z+1)}{(z-1)^3}``                 ``|z| > 1``
``n^3``                   ``\frac{z(z^2+4z+1)}{(z-1)^4}``            ``|z| > 1``
``na^n``                  ``\frac{az}{(z-a)^2}``                     ``|z| > |a|``
``n^2a^n``                ``\frac{az(z+a)}{(z-a)^3}``                ``|z| > |a|``
``\sin bn``               ``\frac{z\sin b}{z^2-2z\cos b+1}``         ``|z| > 1``
``\cos bn``               ``\frac{z(z-\cos b)}{z^2-2z\cos b+1}``     ``|z| > 1``
``a^n\sin bn``            ``\frac{az\sin b}{z^2-2az\cos b+a^2}``     ``|z| > |a|``
``a^n\cos bn``            ``\frac{z(z-a\cos b)}{z^2-2az\cos b+a^2}`` ``|z| > |a|``
``\frac{a^n}{n!}``        ``e^{a/z}``                                ``z \ne 0``
``\frac1n u[n-1]``        ``\ln\frac{z}{z-1}``                       ``|z| > 1``
``\binom nk``             ``\frac{z}{(z-1)^{k+1}}``                  ``|z| > 1``
``\frac{a^n}{(2n)!}``     ``\cosh\sqrt{\frac az}``                   ``z \ne 0``
``\frac{a^n}{(2n+1)!}``   ``\sqrt{\frac za}\sinh\sqrt{\frac az}``    ``z \ne 0``
``\frac{(-1)^n}{2n+1}``   ``\sqrt z\arctan\frac{1}{\sqrt z}``       ``|z| > 1``
========================  =========================================  ===============
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Final

from incal.algebra.terms import expand
from incal.core.steps import Param
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Domain,
    Expr,
    Frac,
    Int,
    Neg,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.laplace.common import exponential, square, whole
from incal.solvers.laplace.fractions import square_root
from incal.solvers.odes.common import evaluated, neat, terms_of
from incal.solvers.z.common import (
    ONE,
    PI,
    TWO,
    ZERO,
    E,
    Found,
    Work,
    depends,
    factors,
    less,
    minus,
    power,
    product,
    quotient,
    split_constant,
    step,
    tidy,
    total,
)
from incal.solvers.z.forms import arranged, settled

WAVES: Final = ("sin", "cos", "sinh", "cosh")


# -- the factors of a sequence ----------------------------------------------------------------
@dataclass
class Parts:
    """``c\\,n^p a^n`` times other factors"""

    c: Expr = ONE
    p: int = 0
    base: Expr = ONE
    """``a``, or 1"""
    waves: list[Apply] = field(default_factory=list)
    steps: list[Apply] = field(default_factory=list)
    spikes: list[Apply] = field(default_factory=list)
    others: list[Expr] = field(default_factory=list)
    below: list[Expr] = field(default_factory=list)

    @property
    def is_plain(self) -> bool:
        """Only ``c n^p a^n``"""
        return not (self.waves or self.steps or self.spikes or self.others or self.below)

    def rest(self) -> Expr:
        """Everything except ``c``, ``n^p`` and ``a^n``"""
        above = product(*self.others, *self.waves, *self.steps, *self.spikes)
        return quotient(above, product(*self.below))


def line(w: Work, u: Expr) -> tuple[Expr, Expr] | None:
    """``k`` and ``b`` for ``u = kn + b``"""
    slope: list[Expr] = []
    rest: list[Expr] = []
    parts = [y for y, below in factors(u) if not below]
    if parts.count(w.t) == 1 and len(parts) == len(factors(u)):  # keeps the order in aTn
        rest_ = [y for y in parts if y != w.t]
        if all(isinstance(y, Sym) for y in rest_):
            return product(*rest_), ZERO
    for x in terms_of(tidy(expand(u))):
        c, g = split_constant(x, w.t)
        if g == ONE:
            rest.append(c)
        elif g == w.t:
            slope.append(c)
        else:
            return None
    return neat(total(*slope)), neat(total(*rest))


def parts_of(w: Work, f: Expr) -> Parts:
    out = Parts()
    front: list[Expr] = []
    under: list[Expr] = []
    bases: list[tuple[Expr, bool]] = []
    for x, below in factors(f):
        if not depends(x, w.t):
            (under if below else front).append(x)
            continue
        if x == w.t and not below:
            out.p += 1
            continue
        if isinstance(x, Pow):
            k = rational_value(x.exp)
            if x.base == w.t and k is not None and k.denominator == 1 and (k > 0) != below:
                out.p += abs(int(k))
                continue
            found = _exponential(w, x)
            if found is not None:
                a, c = found
                bases.append((a, below))
                (under if below else front).append(c)
                continue
        if not below and isinstance(x, Apply):
            if x.fn in WAVES:
                out.waves.append(x)
                continue
            if x.fn == "step":
                out.steps.append(x)
                continue
            if x.fn == "impulse":
                out.spikes.append(x)
                continue
        (out.below if below else out.others).append(x)
    out.c = neat(quotient(product(*front), product(*under)))
    if bases:
        out.base = joined_base(
            [a for a, below in bases if not below], [a for a, below in bases if below]
        )
    return out


def joined_base(above: list[Expr], below: list[Expr]) -> Expr:
    """``\\frac{a}{b}`` for ``\\frac{a^n}{b^n}``, ``e^{a+b}`` for ``e^{an}e^{bn}``"""
    rates = [
        (x.exp if up else minus(x.exp))
        for up, side in ((True, above), (False, below))
        for x in side
        if isinstance(x, Pow) and x.base == E
    ]
    rest = [
        [x for x in side if not (isinstance(x, Pow) and x.base == E)] for side in (above, below)
    ]
    turn = Pow(E, tidy(total(*rates))) if rates else ONE
    if isinstance(turn, Pow) and turn.exp == ZERO:
        turn = ONE
    front = neat(quotient(product(*rest[0]), product(*rest[1])))
    return turn if front == ONE else product(front, turn)


def _exponential(w: Work, x: Pow) -> tuple[Expr, Expr] | None:
    """``a^k`` and ``a^b`` for ``a^{kn+b}``"""
    if depends(x.base, w.t):
        return None
    found = line(w, x.exp)
    if found is None:
        return None
    k, b = found
    if x.base == E or (isinstance(x.base, Const) and x.base.kind is ConstKind.E):
        return Pow(E, k), (ONE if b == ZERO else Pow(E, b))
    base = x.base if k == ONE else neat(Pow(x.base, k))
    return base, (ONE if b == ZERO else neat(Pow(x.base, b)))


# -- values ----------------------------------------------------------------------------------
def power_image(p: int, a: Expr, z: Expr) -> Expr | None:
    """The transform of ``n^p a^n`` for ``p \\le 3``"""
    below = less(z, a)
    if p == 0:
        return quotient(z, below)
    if p == 1:
        return quotient(product(a, z), power(below, TWO))
    if p == 2:
        return quotient(product(a, z, tidy(total(z, a))), power(below, Int(3)))
    if p == 3 and a == ONE:
        top = product(z, tidy(total(power(z, TWO), product(Int(4), z), ONE)))
        return quotient(top, power(below, Int(4)))
    return None


def wave_image(fn: str, a: Expr, b: Expr, z: Expr) -> Expr:
    """The transform of ``a^n \\cos bn`` and the other three"""
    even = "cosh" if fn.endswith("h") else "cos"
    middle = neat(evaluated(Apply(even, (b,))))
    side = neat(evaluated(Apply(fn, (b,))))
    below = total(power(z, TWO), minus(tidy(product(TWO, a, z, middle))), square(a))
    if fn in ("sin", "sinh"):
        letters = isinstance(side, Apply)
        top = product(a, z, side) if letters else product(side, a, z)
    else:
        top = product(z, less(z, neat(product(a, middle))))
    out = quotient(tidy(top) if fn in ("sin", "sinh") else top, tidy(below))
    return arranged(out, z) if isinstance(z, Sym) else out


def _row(value: Expr) -> Expr:
    """``\\frac{2z}{(z-2)^2}``: numbers worked out, nothing multiplied out"""
    if not isinstance(value, Frac):
        return tidy(value)
    above = tidy(value.num)
    if isinstance(above, Frac):
        return quotient(above.num, product(above.den, tidy(value.den)))
    return quotient(above, tidy(value.den))


@dataclass(frozen=True)
class Entry:
    """One use of the table: the value, the general rule, its letters and where it holds."""

    value: Expr
    rule: tuple[Expr, Expr] | None = None
    where: tuple[tuple[Sym, Expr], ...] = ()
    key: str = "table"


def _general(w: Work, special: Expr, choices: str) -> tuple[Sym, bool]:
    """A letter for the general rule, and whether it stands for something else here."""
    if isinstance(special, Sym):
        return special, False
    return w.new_letter(choices), True


def entry(w: Work, f: Expr) -> Entry | None:
    """The row of the table for ``f``, with nothing in front of it."""
    x = parts_of(w, f)
    if x.c != ONE:
        return None
    n, z = w.t, w.s
    if w.two_sided:
        x.steps = [s for s in x.steps if s.args != (n,)]
    if x.is_plain:
        return _power_row(w, x)
    if len(x.waves) == 1 and not (x.p or x.steps or x.spikes or x.others or x.below):
        return _wave_row(w, x)
    if len(x.spikes) == 1 and f == x.spikes[0]:
        return _spike_row(w, x.spikes[0])
    if x.others == [] and len(x.below) == 1 and not (x.p or x.waves or x.spikes):
        return _below_row(w, x)
    if len(x.others) == 1 and not (x.p or x.waves or x.steps or x.spikes or x.below):
        (g,) = x.others
        if isinstance(g, Apply) and g.fn == "binomial" and x.base == ONE:
            return _binomial_row(w, g, n, z)
    return None


def _power_row(w: Work, x: Parts) -> Entry | None:
    n, z = w.t, w.s
    value = power_image(x.p, x.base, z)
    if value is None:
        return None
    if x.base == ONE:
        if x.p == 0:
            return Entry(value, key="table-one")
        g = power(n, Int(x.p))
        return Entry(value, (g, value))
    value = arranged(_row(value), z)
    if isinstance(x.base, Pow) and x.base.base == E:
        rate = x.base.exp
        a, other = _general(w, rate, "a b c k")
        general = exponential(a, n)
        root_ = Pow(E, a)
        said = power_image(x.p, root_, z)
        g = product(power(n, Int(x.p)), general)
        assert said is not None
        return Entry(value, (g, said), ((a, rate),) if other else ())
    a, other = _general(w, x.base, "a b c k")
    said = power_image(x.p, a, z)
    assert said is not None
    g = product(power(n, Int(x.p)), Pow(a, n))
    return Entry(value, (g, said), ((a, x.base),) if other else ())


def _wave_row(w: Work, x: Parts) -> Entry | None:
    n, z = w.t, w.s
    (g,) = x.waves
    found = line(w, g.args[0])
    if found is None or found[1] != ZERO or found[0] == ZERO:
        return None
    speed = found[0]
    if g.fn in ("sin", "cos") and whole(neat(quotient(speed, PI))) is not None:
        return None  # \\cos n\\pi = (-1)^n
    value = settled(wave_image(g.fn, x.base, speed, z), z)
    b, other = _general(w, speed, "b c k")
    where = [(b, speed)] if other else []
    if x.base == ONE:
        one = (Apply(g.fn, (product(b, n),)), wave_image(g.fn, ONE, b, z))
        return Entry(value, one, tuple(where))
    a, more = _general(w, x.base, "a c d p")
    if more:
        where = [(a, x.base), *where]
    rule = (
        product(Pow(a, n), Apply(g.fn, (product(b, n),))),
        wave_image(g.fn, a, b, z),
    )
    return Entry(value, rule, tuple(where))


def _spike_row(w: Work, g: Apply) -> Entry | None:
    n, z = w.t, w.s
    found = line(w, g.args[0])
    if found is None or found[0] != ONE or len(g.args) > 1:
        return None
    place = tidy(minus(found[1]))
    if place == ZERO:
        return Entry(ONE, key="table-impulse-zero")
    k = whole(place)
    if k is None and not isinstance(place, Sym):
        return None
    if k is None and not w.two_sided:
        w.need_place(place)
    value = power(z, tidy(minus(place)))
    name = next((c for c in ("k", "m", "j", "p") if c not in w.used and c != n.name), None)
    if isinstance(place, Sym) or name is None:
        return Entry(value, (w.pulse(less(n, place)), value))
    letter = Sym(name, Domain.INTEGER)
    rule = (w.pulse(less(n, letter)), power(z, minus(letter)))
    return Entry(value, rule, ((letter, place),))


def _below_row(w: Work, x: Parts) -> Entry | None:
    """``\\frac{a^n}{n!}`` and ``\\frac{a^n}{n}u[n-1]``"""
    n, z = w.t, w.s
    (d,) = x.below
    if d == Apply("factorial", (n,)) and not x.steps:
        value = Pow(E, quotient(x.base, z))
        a, other = (ONE, False) if x.base == ONE else _general(w, x.base, "a b c k")
        rule = (quotient(power(a, n) if a != ONE else ONE, d), Pow(E, quotient(a, z)))
        return Entry(value, rule, ((a, x.base),) if other and isinstance(a, Sym) else ())
    if d == n and len(x.steps) == 1 and x.steps[0].args == (less(n, ONE),):
        log = Apply("ln", (quotient(z, less(z, x.base)),))
        a, other = (ONE, False) if x.base == ONE else _general(w, x.base, "a b c k")
        g = product(quotient(power(a, n) if a != ONE else ONE, n), x.steps[0])
        said = (g, Apply("ln", (quotient(z, less(z, a)),)))
        return Entry(log, said, ((a, x.base),) if other and isinstance(a, Sym) else ())
    return None if x.steps else _root_row(w, x, d)


def _root_row(w: Work, x: Parts, d: Expr) -> Entry | None:
    """``\frac{a^n}{(2n)!}``, ``\frac{a^n}{(2n+1)!}`` and ``\frac{(-1)^n}{2n+1}``: functions of
    ``\\sqrt{\frac az}``"""
    n, z = w.t, w.s
    if isinstance(x.base, Pow) or depends(x.base, n):
        return None
    turned = _is_negative(x.base)
    size = neat(minus(x.base)) if turned else x.base
    plain = square_root(size)
    root = quotient(plain, Root(z, TWO)) if plain else Root(quotient(size, z), TWO)
    front = quotient(Root(z, TWO), plain) if plain else Root(quotient(z, size), TWO)
    even, odd = ("cos", "sin") if turned else ("cosh", "sinh")
    twice = product(TWO, n)
    if d == Apply("factorial", (twice,)):
        value: Expr = Apply(even, (root,))
    elif d == Apply("factorial", (total(twice, ONE),)):
        value = product(front, Apply(odd, (root,)))
    elif d == total(twice, ONE) and turned:
        value = product(front, Apply("arctan", (root,)))
    else:
        return None
    top = ONE if x.base == ONE else power(x.base, n)
    return Entry(value, (quotient(top, d), value))


def _is_negative(a: Expr) -> bool:
    k = rational_value(a)
    return k < 0 if k is not None else isinstance(a, Neg)


def _binomial_row(w: Work, g: Apply, n: Sym, z: Sym) -> Entry | None:
    top, low = g.args
    if top == n and not depends(low, n):
        k = whole(low)
        if k is None and not isinstance(low, Sym):
            return None
        value = quotient(z, power(less(z, ONE), neat(total(low, ONE))))
        if isinstance(low, Sym):
            return Entry(value, (g, value))
        name = next((c for c in ("k", "m", "j", "p") if c not in w.used and c != n.name), "k")
        letter = Sym(name, Domain.INTEGER)
        rule = (
            Apply("binomial", (n, letter)),
            quotient(z, Pow(less(z, ONE), total(letter, ONE))),
        )
        return Entry(value, rule, ((letter, low),))
    if low == n and not depends(top, n):
        value = Pow(Add((ONE, quotient(ONE, z))), top)
        return Entry(value, (g, value))
    return None


def from_table(w: Work, f: Expr) -> Found | None:
    """One line of the table"""
    found = entry(w, f)
    if found is None:
        return None
    goal = w.goal(f)
    params: dict[str, Param] = {"n": w.t}
    key = found.key
    if found.rule is not None:
        g, value = found.rule
        from incal.ir.nodes import Eq  # noqa: PLC0415

        params["rule"] = Eq(w.goal(g), value)
        if found.where:
            key = "table-with" if len(found.where) == 1 else "table-with-two"
            for (letter, special), (name, said) in zip(
                found.where, (("a", "value"), ("b", "other")), strict=False
            ):
                params[name] = letter
                params[said] = special
    return Found(goal, found.value, (step(key, goal, found.value, params),))


__all__ = ["WAVES", "Entry", "Parts", "from_table", "line", "parts_of", "power_image", "wave_image"]
