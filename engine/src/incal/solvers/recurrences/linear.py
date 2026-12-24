r"""Linear recurrences with constant coefficients (P5.7).

``a_{n+2} - 5a_{n+1} + 6a_n = g(n)`` in the way of a textbook:

1. all elements on the left (``rec.standard``);
2. the solutions with 0 on the right: ``h_n = r^n`` gives the characteristic
   equation, whose roots give the general solution (``rec.characteristic``,
   ``rec.roots``, ``rec.general``);
3. one solution of the whole recurrence, found with unknown coefficients in the
   form of ``g(n)``, times ``n^s`` when it solves the recurrence with 0 on the
   right (``rec.particular``);
4. both together (``rec.sum``), and the constants from the first values
   (``rec.constants``, ``rec.result``).
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Final

from incal.algebra.factorials import shifted
from incal.core.rules import Context
from incal.core.steps import Level, Step, VStatus
from incal.ir.build import add, mul, neg, sub
from incal.ir.nodes import (
    Add,
    Apply,
    Const,
    ConstKind,
    Eq,
    Expr,
    Frac,
    Int,
    Mul,
    Neg,
    Or,
    Pow,
    Sym,
)
from incal.ir.sequences import elements
from incal.ir.subst import substitute
from incal.solvers.equation.solver import solve_equation
from incal.solvers.recurrences.common import (
    Linear,
    Names,
    RecurrenceError,
    Solution,
    fact,
    flat,
    formula,
    listed,
    positive_first,
    shortest,
    system,
    times,
    worked,
)
from incal.solvers.recurrences.exact import (
    Basis,
    Radical,
    angle,
    basis,
    constant_of,
    expression,
    inverse_matrix,
    roots,
)
from incal.solvers.system.common import items_of
from incal.solvers.system.solver import solve_system
from incal.verify.check import equivalent
from incal.verify.constants import (
    ONE,
    ZERO,
    Num,
    UndecidedError,
    UnsupportedError,
    inverse,
)
from incal.verify.exponential_polynomials import Complex, ExpPoly, read
from incal.verify.recurrences import Initial, Recurrence

IMAGINARY: Final = Const(ConstKind.I)
UNKNOWNS: Final = "A B D E F G H J K L M P Q R S U V W"
_UNDECIDED: Final = (UndecidedError, UnsupportedError)


@dataclass(frozen=True)
class Part:
    """A solution with its coefficient."""

    coefficient: Expr
    of: Basis


def solve_constant(rec: Recurrence, lin: Linear, names: Names, ctx: Context) -> Solution | None:
    """Steps to the closed form of a linear recurrence with constant
    coefficients, or ``None`` when its roots or its right side have no form
    here."""
    coefficients = [constant_of(lin.coefficient(lin.low + i), rec.n) for i in range(lin.order + 1)]
    known = [c for c in coefficients if c is not None]
    if len(known) != len(coefficients) or lin.order < 1:
        return None
    try:
        right = read(lin.right, rec.n)
        found = roots(known)
    except _UNDECIDED:
        return None
    if found is None or not _only(right, rec.n):
        return None
    standard = lin.written(rec)
    steps: list[Step] = []
    (eq,) = rec.equations
    if eq != standard:
        steps.append(fact("rec.standard", "rec-standard", eq, standard))
    name = lin.name
    if not lin.is_homogeneous:
        name = names.new("h u v")
        plain = lin.written(rec, name, Int(0))
        one = names.new("p q w")
        params = {
            "whole": rec.element(lin.name, rec.n),
            "plain": rec.element(name, rec.n),
            "one": rec.element(one, rec.n),
        }
        steps.append(fact("rec.split", "rec-split", standard, plain, params))
    general, found, made, r = _homogeneous(rec, lin, name, found, names, ctx)
    steps += made
    parts = [Part(c, b) for c, b in zip(names.constants(len(general)), general, strict=True)]
    constants = tuple(p.coefficient for p in parts if isinstance(p.coefficient, Sym))
    written = write(parts, rec.n)
    plain_form = formula(rec, name, written)
    key = _general_key(found)
    letters = {"r": r}
    steps.append(fact("rec.general", key, lin.written(rec, name, Int(0)), plain_form, letters))
    extra: Expr = Int(0)
    if not lin.is_homogeneous:
        made_one = _particular(rec, lin, one, right, found, names, ctx)
        if made_one is None:
            return None
        extra, step = made_one
        steps.append(step)
        both = Eq(
            rec.element(lin.name, rec.n),
            add(rec.element(name, rec.n), rec.element(one, rec.n)),
        )
        whole = formula(rec, lin.name, flat(written, extra))
        steps.append(fact("rec.sum", "rec-sum", both, whole))
    return _with_values(rec, lin, parts, constants, extra, steps, names, ctx)


def _only(right: ExpPoly, n: Sym) -> bool:
    """No other letters in ``g(n)``, and whole powers of ``n``."""
    return all(
        all(s == n and k == int(k) and k > 0 for s, k in letters) for _, letters in right.parts
    )


# -- the characteristic equation -------------------------------------------------------------------
def _homogeneous(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence, lin: Linear, name: str, found: list[Radical], names: Names, ctx: Context
) -> tuple[list[Basis], list[Radical], list[Step], Sym]:
    """The solutions with 0 on the right, and the steps to the roots."""
    r = Sym(names.new("r t s x"))
    power = [Pow(r, Int(i)) if i > 1 else r if i else Int(1) for i in range(lin.order + 1)]
    terms = [
        times(lin.coefficients[lin.low + i], power[i]) if i else lin.coefficients[lin.low]
        for i in range(lin.order, -1, -1)
        if lin.low + i in lin.coefficients
    ]
    equation = Eq(add(*terms), Int(0))
    plain = lin.written(rec, name, Int(0))
    lowest = shifted(rec.n, lin.low)
    params = {
        "try": Eq(rec.element(name, rec.n), Pow(r, rec.n)),
        "factor": Pow(r, lowest),
        "r": r,
    }
    steps = [fact("rec.characteristic", "rec-characteristic", plain, equation, params)]
    solved = solve_equation(equation, r, ctx)
    ordered = _in_order_of(found, None if solved is None else solved.result, r, rec.n)
    said = _roots_said(ordered, r)
    children: tuple[Step, ...] = ()
    if solved is not None and solved.result == said:
        children = solved.steps
    key = "rec-roots"
    if any(not x.is_real for x in ordered):
        key = "rec-roots-complex"
        if len(ordered) == 1 and ordered[0].times == 1 and lin.order == 2:
            key = "rec-roots-complex-pair"
    elif any(x.times > 1 for x in ordered):
        key = "rec-roots-double" if len(ordered) == 1 and lin.order == 2 else "rec-roots-repeated"
    more: dict[str, Expr | str | int] = {}
    if key == "rec-roots-repeated":
        x = next(x for x in ordered if x.times > 1)
        more = {"root": _root_expr(x), "times": x.times}
    steps.append(fact("rec.roots", key, equation, said, more, children=children))
    for x in ordered:
        if not x.is_real:
            polar = Eq(_root_expr(x), _polar(x))
            steps.append(
                fact(
                    "rec.polar",
                    "rec-polar",
                    Eq(r, _root_expr(x)),
                    polar,
                    {
                        "size": expression(x.size),
                        "angle": _angle_times(angle(x), Int(1)),
                        "r": r,
                        "n": rec.n,
                    },
                )
            )
    return basis(ordered), ordered, steps, r


def _in_order_of(found: list[Radical], said: Expr | None, r: Sym, n: Sym) -> list[Radical]:
    """The roots in the order in which the equation solver names them."""
    items = said.items if isinstance(said, Or) else (said,)
    values = [constant_of(i.rhs, n) for i in items if isinstance(i, Eq) and i.lhs == r]
    out = []
    for v in values:
        x = next((x for x in found if v is not None and x.is_real and _same(x.value.re, v)), None)
        if x is not None and x not in out:
            out.append(x)
    rest = [x for x in found if x not in out]
    rest.sort(key=lambda x: (not x.is_real, -float(x.value.re.value())))
    return [*out, *rest]


def _same(a: Num, b: Num) -> bool:
    return (a - b).is_nothing


def _root_expr(x: Radical, *, below: bool = False) -> Expr:
    """``1 + 2i`` (``1 - 2i`` with ``below``)."""
    re = expression(x.value.re)
    if x.is_real:
        return re
    return _with_i(x.value.re, x.value.im, below)


def _with_i(re: Num, im: Num, below: bool) -> Expr:
    size = expression(im)
    whole: Expr = IMAGINARY
    if isinstance(size, Frac):
        top = IMAGINARY if size.num == Int(1) else mul(size.num, IMAGINARY)
        whole = Frac(top, size.den)
    elif size != Int(1):
        whole = mul(size, IMAGINARY)
    whole = neg(whole) if below else whole
    if re == ZERO:
        return whole
    front = expression(re)
    if (
        isinstance(front, (Frac, Neg))
        and isinstance(size, Frac)
        and (front.arg if isinstance(front, Neg) else front).children()[1:] == (size.den,)
    ):
        inner = front.arg if isinstance(front, Neg) else front
        assert isinstance(inner, Frac)
        top = neg(inner.num) if isinstance(front, Neg) else inner.num
        bare = whole.arg if isinstance(whole, Neg) else whole
        assert isinstance(bare, Frac)
        return Frac(add(top, neg(bare.num) if below else bare.num), size.den)
    return add(front, whole)


def _roots_said(found: Sequence[Radical], r: Sym) -> Expr:
    out: list[Expr] = []
    for x in found:
        out.append(Eq(r, _root_expr(x)))
        if not x.is_real:
            out.append(Eq(r, _root_expr(x, below=True)))
    return out[0] if len(out) == 1 else Or(tuple(out))


def _polar(x: Radical) -> Expr:
    """``\\sqrt{2}(\\cos\\frac{\\pi}{4} + i\\sin\\frac{\\pi}{4})``"""
    at = _angle_times(angle(x), Int(1))
    turned = add(Apply("cos", (at,)), mul(IMAGINARY, Apply("sin", (at,))))
    size = expression(x.size)
    return turned if size == Int(1) else mul(size, turned)


def _angle_times(at: Expr, n: Expr) -> Expr:
    """``\\frac{3n\\pi}{4}``, ``n\\arctan 2``."""
    if isinstance(at, Mul) and isinstance(at.factors[0], Frac):
        front, pi = at.factors[0], at.factors[-1]
        top = pi if n == Int(1) else mul(n, pi)
        if front.num != Int(1):
            top = mul(front.num, *(top.factors if isinstance(top, Mul) else (top,)))
        return Frac(top, front.den)
    return at if n == Int(1) else mul(n, at)


def _general_key(found: Sequence[Radical]) -> str:
    if any(not x.is_real for x in found):
        return "rec-general-complex"
    if any(x.times > 1 for x in found):
        return "rec-general-repeated"
    return "rec-general" if len(found) > 1 else "rec-general-one"


# -- the solutions written -------------------------------------------------------------------------
def write(parts: Iterable[Part], n: Sym) -> Expr:
    """``(C_1 + C_2 n) \\cdot 3^n + …``: the solutions of one root together."""
    groups: dict[Radical, list[Part]] = {}
    for p in parts:
        if p.coefficient != Int(0):
            groups.setdefault(p.of.root, []).append(p)
    return flat(*(_group(x, found, n) for x, found in groups.items()))


def _group(x: Radical, parts: list[Part], n: Sym) -> Expr:
    if x.is_real:
        front, back = _shifted_root(x, parts, n)
        return _product(front, back)
    waves = []
    for wave in ("cos", "sin"):
        front = _in_powers([p for p in parts if p.of.wave == wave], n)
        if front != Int(0):
            at = _angle_times(angle(x), n)
            waves.append(_product(front, Apply(wave, (at,))))
    inner = add(*waves)
    size = expression(x.size)
    if size == Int(1):
        return inner
    return _product(Pow(size, n), inner) if len(waves) > 1 else _wave(Pow(size, n), inner)


def _wave(power: Expr, e: Expr) -> Expr:
    """``c R^n \\cos n\\theta``: the number, the power, then the function."""
    if isinstance(e, Neg):
        return neg(_wave(power, e.arg))
    if isinstance(e, Mul):
        return mul(*e.factors[:-1], power, e.factors[-1])
    return mul(power, e)


def _shifted_root(x: Radical, parts: list[Part], n: Sym) -> tuple[Expr, Expr]:
    """The coefficient and the power of a root: ``\\frac{1}{\\sqrt{5}}
    \\rho^{n+1}`` for ``\\frac{5 + \\sqrt{5}}{10} \\rho^n``."""
    root = expression(x.value.re)
    if x.value.re == ONE:
        return _in_powers(parts, n), Int(1)
    if len(parts) == 1 and not parts[0].of.k and not x.is_rational:
        c = constant_of(parts[0].coefficient, n)
        if c is not None and len(c.parts) > 1:
            for j in (1, -1, 2, -2):
                step = x.value.re if j < 0 else inverse(x.value.re)
                other = c
                for _ in range(abs(j)):
                    other = other * step
                if len(other.parts) == 1:
                    return expression(other), Pow(root, shifted(n, j))
    return _in_powers(parts, n), Pow(root, n)


def _in_powers(parts: list[Part], n: Sym) -> Expr:
    """``C_1 + C_2 n + C_3 n^2``"""
    out = []
    for p in sorted(parts, key=lambda p: p.of.k):
        power = Int(1) if not p.of.k else n if p.of.k == 1 else Pow(n, Int(p.of.k))
        if power == Int(1):
            out.append(p.coefficient)
        elif isinstance(p.coefficient, Sym):
            out.append(mul(p.coefficient, power))
        else:
            out.append(times(p.coefficient, power))
    return add(*out) if out else Int(0)


def _product(front: Expr, back: Expr) -> Expr:
    if back == Int(1):
        return front
    if front == Int(1):
        return back
    if isinstance(front, Neg):
        return neg(_product(front.arg, back))
    return mul(front, back)


def collected(e: Expr, n: Sym) -> Expr | None:
    """``e`` written as a sum of solutions ``n^k \\rho^n`` with their
    coefficients, or ``None`` for another kind of expression."""
    try:
        value = read(e, n)
        found: dict[Basis, list[Expr]] = {}
        for (rho, letters), c in value.parts.items():
            sign = rho.im.sign()
            powers = dict(letters)
            k = powers.pop(n, Fraction(0))
            if sign < 0:
                continue
            if k.denominator != 1 or any(j.denominator != 1 for j in powers.values()):
                return None
            waves = (
                {"": c.re}
                if not sign
                else {
                    "cos": c.re.scaled(Fraction(2)),
                    "sin": c.im.scaled(Fraction(-2)),
                }
            )
            more = [s if j == 1 else Pow(s, Int(int(j))) for s, j in powers.items()]
            for wave, size in waves.items():
                if not size.is_nothing:
                    front = expression(size)
                    whole = times(front, mul(*more) if more[1:] else more[0]) if more else front
                    found.setdefault(Basis(Radical(rho, 1), int(k), wave), []).append(whole)
        parts = [Part(flat(*terms), b) for b, terms in found.items()]
        if any(p.coefficient.free_symbols() for p in parts):
            return write(parts, n)
        return _final(parts, Int(0), n)
    except _UNDECIDED:
        return None


# -- one solution of the whole recurrence ----------------------------------------------------------
def _particular(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence,
    lin: Linear,
    name: str,
    right: ExpPoly,
    found: list[Radical],
    names: Names,
    ctx: Context,
) -> tuple[Expr, Step] | None:
    """``p_n`` by unknown coefficients."""
    n = rec.n
    powers: dict[Complex, int] = {}
    for rho, letters in right.parts:
        up = rho if rho.im.sign() >= 0 else Complex(rho.re, -rho.im)
        powers[up] = max(powers.get(up, 0), int(dict(letters).get(n, Fraction(0))))
    unknowns: list[Sym] = []
    guess: list[Expr] = []
    raised = 0
    for rho, degree in powers.items():
        known = next((x for x in found if _same_root(x.value, rho)), None)
        times_ = 0 if known is None else known.times
        raised = max(raised, times_)
        x = Radical(rho, 1)
        parts = []
        for wave in ("",) if x.is_real else ("cos", "sin"):
            for k in range(degree, -1, -1):
                letter = Sym(names.new(UNKNOWNS))
                unknowns.append(letter)
                parts.append(Part(letter, Basis(x, k, wave)))
        guess.append(_guessed(x, parts, times_, n))
    form = add(*guess)
    whole = lin.written(rec, name)
    put = Eq(_put(whole.lhs, name, form, n), whole.rhs)
    equations = _compared(put, unknowns, n)
    if equations is None:
        return None
    solved = _solved_for(equations, unknowns, ctx)
    if solved is None:
        return None
    values, more = solved
    value = flat(*(_known(g, values, n) for g in guess))
    key = "rec-guess" if not raised else "rec-guess-raised"
    guess_step = fact(
        "rec.guess",
        key,
        whole,
        formula(rec, name, form),
        {"right": lin.right, "power": n if (raised or 1) == 1 else Pow(n, Int(raised))},
    )
    children = [
        guess_step,
        fact("rec.put-in", "rec-put-in", whole, put, {"form": formula(rec, name, form)}),
        fact("rec.compare", "rec-compare", put, system(equations), {"n": n}),
    ]
    if more is not None:
        children.append(more)
    answer = formula(rec, name, value)
    step = fact("rec.particular", "rec-particular", whole, answer, children=tuple(children))
    return value, step


def _known(guess: Expr, values: dict[Expr, Expr], n: Sym) -> Expr:
    """A part of the form with the values of its letters."""
    found = substitute(guess, dict(values))
    if not any(isinstance(e, Apply) and e.fn in ("cos", "sin") for _, e in found.walk()):
        return worked(found)
    factors = found.factors if isinstance(found, Mul) else (found,)
    waves = next(f for f in factors if not _is_power(f, n))
    front = [f for f in factors if f is not waves]
    terms = []
    for t in waves.terms if isinstance(waves, Add) else (waves,):
        inner = t.factors if isinstance(t, Mul) else (t,)
        c = worked(mul(*inner[:-1])) if len(inner) > 1 else Int(1)
        if c != Int(0):
            terms.append(_product(c, inner[-1]))
    if len(terms) != 1 or not front:
        inside = add(*terms) if terms else Int(0)
        return mul(*front, inside) if front else inside
    return _wave(mul(*front) if len(front) > 1 else front[0], terms[0])


def _is_power(e: Expr, n: Sym) -> bool:
    return e == n or isinstance(e, Pow)


def _same_root(a: Complex, b: Complex) -> bool:
    return (a.re - b.re).is_nothing and (a.im - b.im).is_nothing


def _guessed(x: Radical, parts: list[Part], raised: int, n: Sym) -> Expr:
    """``n^s (An + B) \\rho^n``"""
    if x.is_real:
        front = _falling(parts, n)
        back = Int(1) if x.value.re == ONE else Pow(expression(x.value.re), n)
        out = [front]
    else:
        at = _angle_times(angle(x), n)
        waves = [
            _product(_falling([p for p in parts if p.of.wave == w], n), Apply(w, (at,)))
            for w in ("cos", "sin")
        ]
        out = [add(*waves)]
        size = expression(x.size)
        back = Int(1) if size == Int(1) else Pow(size, n)
    if raised:
        power = n if raised == 1 else Pow(n, Int(raised))
        out = [out[0], power] if isinstance(out[0], Sym) else [power, out[0]]
    if back != Int(1):
        out.append(back)
    return mul(*out) if len(out) > 1 else out[0]


def _falling(parts: list[Part], n: Sym) -> Expr:
    """``An^2 + Bn + D``"""
    return add(
        *(
            p.coefficient
            if not p.of.k
            else mul(p.coefficient, n if p.of.k == 1 else Pow(n, Int(p.of.k)))
            for p in parts
        )
    )


def _put(e: Expr, name: str, form: Expr, n: Sym) -> Expr:
    """The form in the place of the elements of ``name``."""
    known: dict[Expr, Expr] = {
        x: substitute(form, {n: x.args[0]}) for x in elements(e) if x.fn == name
    }
    return substitute(e, known)


def _compared(put: Eq, letters: Sequence[Sym], n: Sym) -> list[Expr] | None:
    """The coefficients of ``n^k \\rho^n`` on both sides, as equations."""
    try:
        left, right = read(put.lhs, n), read(put.rhs, n)
    except _UNDECIDED:
        return None
    sides: list[dict[tuple[Complex, int], dict[Sym | None, Complex]]] = [{}, {}]
    for side, value in zip(sides, (left, right), strict=True):
        for (rho, powers), c in value.parts.items():
            if rho.im.sign() < 0:
                continue
            of_n = int(dict(powers).get(n, Fraction(0)))
            letter = next((s for s, _ in powers if s in letters), None)
            if len(powers) > (of_n > 0) + (letter is not None):
                return None
            side.setdefault((rho, of_n), {})[letter] = c
    out: list[Expr] = []
    keys = dict.fromkeys(k for side in sides for k in side)
    grouped = dict.fromkeys(rho for rho, _ in keys)
    for rho in grouped:
        for k in sorted((k for r, k in keys if r == rho), reverse=True):
            waves = ("re",) if rho.im == ZERO else ("re", "im")
            for wave in waves:
                eq = _equation(sides, (rho, k), letters, wave)
                if eq is not None:
                    out.append(eq)
    return out


def _equation(
    sides: list[dict[tuple[Complex, int], dict[Sym | None, Complex]]],
    key: tuple[Complex, int],
    letters: Sequence[Sym],
    wave: str,
) -> Expr | None:
    def part(c: Complex | None) -> Num:
        if c is None:
            return ZERO
        if key[0].im == ZERO:
            return c.re
        # a cos + b sin = 2 Re(c rho^n) with c = (a - bi)/2
        return c.re.scaled(Fraction(2)) if wave == "re" else c.im.scaled(Fraction(-2))

    left, right = (side.get(key, {}) for side in sides)
    terms = [(part(left.get(s)), s) for s in letters if not part(left.get(s)).is_nothing]
    value = part(right.get(None)) - part(left.get(None))
    if not terms:
        return None
    lhs = add(*(times(expression(c), s) for c, s in terms))
    return Eq(lhs, expression(value) if not value.is_nothing else Int(0))


def _solved_for(
    equations: list[Expr], letters: Sequence[Sym], ctx: Context
) -> tuple[dict[Expr, Expr], Step | None] | None:
    """The values of the letters, and a step for finding them."""
    if all(isinstance(e, Eq) and e.lhs in letters and not e.rhs.free_symbols() for e in equations):
        return {e.lhs: e.rhs for e in equations if isinstance(e, Eq)}, None
    goal = system(equations)
    if len(letters) == 1 and isinstance(goal, Eq):
        found = solve_equation(goal, letters[0], ctx)
    else:
        found = solve_system(goal, tuple(letters), ctx)
    if found is None:
        return None
    values = values_of(found.result, letters)
    if values is None:
        return None
    step = fact("rec.solve", "rec-solve", goal, found.result, children=found.steps)
    return values, step


def values_of(said: Expr, letters: Sequence[Sym]) -> dict[Expr, Expr] | None:
    """``A = 2``, ``B = 3`` as a table."""
    out: dict[Expr, Expr] = {}
    for item in items_of(said):
        if not isinstance(item, Eq) or item.lhs not in letters:
            return None
        out[item.lhs] = item.rhs
    return out if set(out) == set(letters) else None


# -- the first values ------------------------------------------------------------------------------
def _with_values(  # noqa: PLR0917 - the parts of the method
    rec: Recurrence,
    lin: Linear,
    parts: list[Part],
    constants: tuple[Sym, ...],
    extra: Expr,
    steps: list[Step],
    names: Names,
    ctx: Context,
) -> Solution:
    n = rec.n
    general = flat(write(parts, n), extra)
    whole = formula(rec, lin.name, general)
    if not rec.initial:
        return Solution({lin.name: general}, tuple(steps), constants)
    used, pivots = _independent(rec.initial, parts)
    at = [_equation_at(i, parts, extra, n) for i in used]
    wanted = tuple(constants[i] for i in pivots)
    values = _exact_constants(used, pivots, parts, extra, n)
    goal = system(at)
    solved = (
        solve_equation(at[0], wanted[0], ctx)
        if len(at) == 1 and isinstance(at[0], Eq)
        else solve_system(goal, wanted, ctx)
    )
    said = None if solved is None else values_of(solved.result, wanted)
    if values is None:
        if said is None:
            raise RecurrenceError("recurrence-no-formula")
        values = [said[c] for c in wanted]
    known = dict(zip(wanted, values, strict=True))
    result = system(Eq(c, v) for c, v in known.items())
    children = [
        fact("rec.values", "rec-values", listed_values(rec, used), goal, {"formula": whole})
    ]
    if solved is not None and solved.steps and said is not None and _agree(said, known):
        children.append(fact("rec.solve", "rec-solve", goal, solved.result, children=solved.steps))
        if any(said[c] != v for c, v in known.items()) and goal != result:
            children.append(
                fact("rec.write", "rec-write", solved.result, result, level=Level.MINOR)
            )
    key = "rec-constants" if len(wanted) > 1 else "rec-constant"
    steps.append(fact("rec.constants", key, whole, result, children=tuple(children)))
    left = tuple(c for c in constants if c not in known)
    final = [Part(known.get(p.coefficient, p.coefficient), p.of) for p in parts]  # type: ignore[call-overload]
    value = _final(final, extra, n)
    done = formula(rec, lin.name, value)
    steps.append(fact("rec.result", "rec-put-constants", whole, done))
    return Solution({lin.name: value}, tuple(steps), left)


def listed_values(rec: Recurrence, used: Sequence[Initial]) -> Expr:
    return listed(Eq(rec.element(i.name, Int(i.place)), i.value) for i in used)


def _agree(said: dict[Expr, Expr], known: dict[Sym, Expr]) -> bool:
    return all(
        equivalent(said[c], v).status in (VStatus.PASSED, VStatus.NUMERIC) for c, v in known.items()
    )


def _equation_at(i: Initial, parts: list[Part], extra: Expr, n: Sym) -> Expr:
    """The general solution at the place of a first value."""
    left = []
    for p in parts:
        c = p.of.at(i.place)
        if not c.is_nothing:
            left.append(times(expression(c), p.coefficient))
    more = worked(substitute(extra, {n: Int(i.place)}))
    if more != Int(0):
        left.append(more)
    return Eq(add(*left) if left else Int(0), i.value)


def _independent(given: Sequence[Initial], parts: list[Part]) -> tuple[list[Initial], list[int]]:
    """The first values that fix a constant each, and which ones."""
    used: list[Initial] = []
    rows: list[list[Num]] = []
    pivots: list[int] = []
    for i in sorted(given, key=lambda i: i.place):
        row = [p.of.at(i.place) for p in parts]
        for r, c in zip(rows, pivots, strict=True):
            row = _less(row, row[c], r)
        pivot = next((k for k, x in enumerate(row) if not x.is_nothing), None)
        if pivot is None:
            continue
        head = inverse(row[pivot])
        row = [x * head for x in row]
        rows = [_less(r, r[pivot], row) for r in rows]
        rows.append(row)
        pivots.append(pivot)
        used.append(i)
    return used, pivots


def _less(row: list[Num], q: Num, other: list[Num]) -> list[Num]:
    """``row - q \\cdot other``"""
    found = [x - q * y for x, y in zip(row, other, strict=True)]
    return [ZERO if x.is_nothing else x for x in found]


def _exact_constants(
    used: Sequence[Initial], pivots: list[int], parts: list[Part], extra: Expr, n: Sym
) -> list[Expr] | None:
    """The constants as a textbook writes them, when the first values are
    numbers and fix them all."""
    if len(pivots) != len(parts):
        return None
    rows = [[parts[c].of.at(i.place) for c in pivots] for i in used]
    try:
        back = inverse_matrix(rows)
    except _UNDECIDED:
        return None
    if back is None:
        return None
    right = [sub(i.value, substitute(extra, {n: Int(i.place)})) for i in used]
    known = [constant_of(v, n) for v in right]
    out: list[Expr] = []
    for row in back:
        terms: list[Expr] = []
        total = ZERO
        for x, v, e in zip(row, known, right, strict=True):
            if v is not None:
                total = total + x * v
            elif not x.is_nothing:
                terms.append(times(expression(x), worked(e)))
        if not total.is_nothing:
            terms.append(expression(total))
        out.append(add(*terms) if terms else Int(0))
    return out


def _final(parts: list[Part], extra: Expr, n: Sym) -> Expr:
    """The closed form: the terms with rational roots worked out together."""
    plain = [p for p in parts if p.of.root.is_rational and p.of.root.is_real]
    others = [p for p in parts if p not in plain]
    front = write(others, n)
    small = any(_is_small(p.of.root) for p in plain)
    back = flat(write(plain, n), extra)
    back = positive_first(back) if small or back == Int(0) else shortest(back)
    if front == Int(0):
        return back
    if back == Int(0):
        return positive_first(front)
    return positive_first(flat(front, back))


def _is_small(x: Radical) -> bool:
    """``-\\frac{1}{2}``, whose power is not written as ``\\frac{1}{(-2)^n}``."""
    q = x.value.re.rational
    return q is not None and q < 0 and q.denominator != 1


__all__ = ["Part", "collected", "solve_constant", "values_of", "write"]
