r"""The domain of a function (ADR-0018, P4.9b).

The steps a teacher writes: what each part of the function needs to be
defined (a denominator is not 0, the radicand of an even root is not
negative, a logarithm has a positive argument, ``\tan u`` needs
``\cos u \ne 0``, …), all of these together, then the conditions solved.
Conditions that are inequalities are solved together (the inequality
solver, ADR-0017 §5); a condition ``c \ne 0`` with ``c`` trigonometric
leaves out the solutions of ``c = 0`` (the equation solver), a family of
points ``x \ne a + bk``. The answer is ``x \in S`` or, with such families,
``x \in S`` and ``x \ne a + bk``.
"""

from __future__ import annotations

from dataclasses import replace

from incal.core.rules import Context
from incal.core.steps import Derivation, Level, Param, Step
from incal.ir.build import num
from incal.ir.nodes import (
    EMPTY_SET,
    REALS,
    And,
    Apply,
    Domain,
    Eq,
    Expr,
    Frac,
    In,
    Int,
    Interval,
    Le,
    Ne,
    Or,
    Pow,
    Root,
    Sym,
)
from incal.ir.normal import rational_value
from incal.solvers.analysis.common import AnalysisError, fact
from incal.solvers.equation import solve_equation
from incal.solvers.inequality import solve_inequality
from incal.verify.analysis import Definition, conjunction, interval_items, part_conditions

TRIG = frozenset({"sin", "cos", "tan", "cot", "sec", "csc"})


def domain_parts(d: Definition) -> list[tuple[Expr, tuple[Expr, ...]]] | None:
    """The parts of the body that need a condition, each with its
    conditions, in the order they are written (``None``: a part whose domain
    is not modelled). A part whose conditions were all met before is left
    out (``\\frac{1}{x} + \\frac{2}{x}``)."""
    seen: set[Expr] = set()
    out: list[tuple[Expr, tuple[Expr, ...]]] = []
    for _, n in d.body.walk():
        conditions = part_conditions(n, d.x)
        if conditions is None:
            return None
        if conditions and any(c not in seen for c in conditions):
            seen.update(conditions)
            out.append((n, conditions))
    return out


def _part_message(n: Expr) -> tuple[str, dict[str, Param]]:
    """The message key of a part, and what it names."""
    if isinstance(n, Frac):
        return "fn-domain-denominator", {"denominator": n.den}
    if isinstance(n, Root):
        return "fn-domain-root", {"radicand": n.radicand}
    if isinstance(n, Pow):
        q = rational_value(n.exp)
        if q is None:
            return "fn-domain-variable-power", {"base": n.base, "power": n}
        if q.denominator == 1:
            return "fn-domain-negative-power", {"base": n.base, "power": n}
        if q < 0:
            return "fn-domain-power-positive", {"base": n.base, "power": n}
        return "fn-domain-power", {"base": n.base, "power": n}
    if isinstance(n, Apply):
        key = {
            "ln": "fn-domain-log",
            "log": "fn-domain-log",
            "tan": "fn-domain-cos",
            "sec": "fn-domain-cos",
            "cot": "fn-domain-sin",
            "csc": "fn-domain-sin",
            "arcsin": "fn-domain-arcsin",
            "arccos": "fn-domain-arcsin",
            "artanh": "fn-domain-artanh",
            "arcosh": "fn-domain-arcosh",
        }.get(n.fn, "fn-domain-part")
        return key, {"part": n, "argument": n.args[-1]}
    return "fn-domain-part", {"part": n}


def _shown(n: Expr, conditions: tuple[Expr, ...]) -> Expr:
    """The conditions of a part as a teacher writes them: ``-1 \\le u \\le
    1`` for ``\\arcsin u``."""
    if isinstance(n, Apply) and n.fn in ("arcsin", "arccos") and len(n.args) == 1:
        u = n.args[0]
        return And((Le(num(-1), u), Le(u, Int(1))))
    return conditions[0] if len(conditions) == 1 else And(conditions)


def _periodic(c: Expr, x: Sym) -> bool:
    return isinstance(c, Ne) and any(
        isinstance(n, Apply) and n.fn in TRIG and not n.free_of(x) for _, n in c.walk()
    )


def _items(s: Expr) -> tuple[Expr, ...]:
    return s.items if isinstance(s, And) else (s,)


def _join(items: list[Expr], x: Sym) -> Expr:
    return conjunction(tuple(items), x)


def solve_domain(d: Definition, ctx: Context) -> Derivation:
    """Steps from the definition to the domain (in the interval, if any).
    Raises :class:`AnalysisError` when a part's domain is not modelled or
    the conditions cannot be solved."""
    x = d.x
    parts = domain_parts(d)
    if parts is None:
        raise AnalysisError(
            "domain-unsupported", "a part of the function whose domain is not modelled"
        )
    children = []
    for n, conditions in parts:
        key, params = _part_message(n)
        shown = _shown(n, conditions)
        children.append(
            fact("fn.domain-part", key, n, shown, {**params, "condition": shown}, level=Level.MINOR)
        )
    found: dict[Expr, None] = {}
    for _, conditions in parts:
        for c in conditions:
            found[c] = None
    interval = interval_items(d.interval)
    if d.interval is not None:
        children.append(
            fact(
                "fn.domain-interval",
                "fn-domain-interval",
                d.interval,
                d.interval,
                {"interval": d.interval},
                level=Level.MINOR,
            )
        )
    plain = [c for c in (*found, *interval) if not _periodic(c, x)]
    periodic = [c for c in found if _periodic(c, x)]
    if not plain and not periodic:
        top = fact("fn.domain-conditions", "fn-domain-all", d.equation, In(x, REALS), {"f": d.call})
        return Derivation(d.equation, In(x, REALS), (top,), 1.0)

    def conditions_step(stated: Expr) -> Step:
        return fact(
            "fn.domain-conditions",
            "fn-domain-conditions",
            d.equation,
            stated,
            {"f": d.call, "conditions": stated},
            children=tuple(children),
        )

    stated = _join([*plain, *periodic], x)
    steps: list[Step] = [conditions_step(stated)]
    current = list(_items(stated))
    if plain:
        try:
            current = _solve_plain(plain, periodic, x, ctx, steps)
        except AnalysisError:
            # ``\ln x \ne 0``: not an inequality the solver reads, so its
            # equation is solved and its solutions left out, as for a family
            moved = [c for c in plain if _transcendental(c, x)]
            if not moved:
                raise
            plain = [c for c in plain if c not in moved]
            periodic = [*moved, *periodic]
            stated = _join([*plain, *periodic], x)
            steps[:] = [conditions_step(stated)]
            current = (
                _solve_plain(plain, periodic, x, ctx, steps) if plain else list(_items(stated))
            )
    for c in periodic:
        current = _leave_out(c, current, x, ctx, steps)
    current = _members(current, x, ctx, steps)
    result = _join(current, x)
    return Derivation(d.equation, result, tuple(steps), float(len(steps)))


def _transcendental(c: Expr, x: Sym) -> bool:
    """``u \ne 0`` with a function (not ``|·|``) or a power with ``x`` in
    the exponent in ``u``."""
    return isinstance(c, Ne) and any(
        (isinstance(n, Apply) and n.fn != "abs" and not n.free_of(x))
        or (isinstance(n, Pow) and not n.exp.free_of(x))
        for _, n in c.walk()
    )


def _members(current: list[Expr], x: Sym, ctx: Context, steps: list[Step]) -> list[Expr]:
    """In a bounded interval, a family of points left out is replaced by its
    members there (``x \\in (0, 2\\pi)`` and ``x \ne \\pi k``: ``x \ne \\pi``).
    Left as it is when a member is an end that belongs to the interval, or
    the members cannot be listed."""
    from incal.verify.chart import family_members  # noqa: PLC0415 - verify imports solvers

    sets = [c for c in current if isinstance(c, In) and isinstance(c.set, Interval)]
    families = [
        c
        for c in current
        if isinstance(c, Ne)
        and c.lhs == x
        and any(s.domain is Domain.INTEGER for s in c.rhs.free_symbols())
    ]
    if len(sets) != 1 or not families:
        return current
    interval = sets[0].set
    assert isinstance(interval, Interval)
    new: list[Expr] = []
    found: list[Expr] = []
    for c in current:
        if c not in families:
            new.append(c)
            continue
        assert isinstance(c, Ne)
        listed = family_members(c.rhs, interval)
        if listed is None:
            return current
        tidy = [_tidy(m, ctx) for m in listed]
        added = [Ne(x, m) for m in tidy if Ne(x, m) not in new]
        new.extend(added)
        found.extend(m for m in tidy if m not in found)
    shown = _join(new, x)
    key = "fn-domain-members" if found else "fn-domain-members-none"
    params: dict[str, Param] = {"interval": interval, "family": _join(list(families), x)}
    if found:
        equations: list[Expr] = [Eq(x, m) for m in found]
        params["points"] = equations[0] if len(equations) == 1 else Or(tuple(equations))
    steps.append(fact("fn.domain-members", key, _join(current, x), shown, params))
    return new


def _tidy(value: Expr, ctx: Context) -> Expr:
    """A member ``a + bk`` at a number ``k``, worked out."""
    from incal.algebra.values import evaluate  # noqa: PLC0415 - a small helper

    found = next(iter(evaluate.run(value, ctx)), None)
    return found.result if found is not None else value


def _solve_plain(
    plain: list[Expr], periodic: list[Expr], x: Sym, ctx: Context, steps: list[Step]
) -> list[Expr]:
    """The inequality conditions solved together; the conditions that leave
    out families of points stand beside them unchanged. A root that is not
    0 is first read as its radicand that is not 0."""
    plain = _nonzero_radicands(plain, periodic, x, steps)
    goal = _join(plain, x)
    found = solve_inequality(goal, x, ctx)
    if found is None:
        raise AnalysisError("domain-unsolved", "the conditions of the domain could not be solved")
    for s in found.steps:
        if periodic:
            s = _beside(s, periodic, x)  # noqa: PLW2901 - the same step, with the rest
        steps.append(s)
    return [found.result, *periodic]


def _vanishes_with(e: Expr) -> Expr | None:
    """``u`` for a root or positive power of ``u`` that is 0 exactly when
    ``u`` is, where it is defined (``\\sqrt[n]{u}``, ``u^{p/q}`` with
    ``p/q > 0``, ``|u|``)."""
    if isinstance(e, Root):
        return e.radicand
    if isinstance(e, Pow):
        q = rational_value(e.exp)
        if q is not None and q > 0 and q.denominator > 1:
            return e.base
    if isinstance(e, Apply) and e.fn == "abs":
        return e.args[0]
    return None


def _nonzero_radicands(
    plain: list[Expr], periodic: list[Expr], x: Sym, steps: list[Step]
) -> list[Expr]:
    """``\\sqrt{u} \\ne 0`` becomes ``u \\ne 0``: where the root is defined,
    it is 0 only when ``u`` is (a step, when there is such a condition)."""
    out: list[Expr] = []
    shown: list[tuple[Expr, Expr]] = []
    for c in plain:
        u = _vanishes_with(c.lhs) if isinstance(c, Ne) and c.rhs == Int(0) else None
        if u is None:
            out.append(c)
            continue
        out.append(Ne(u, Int(0)))
        shown.append((c, out[-1]))
    if not shown:
        return plain
    for before, after in shown:
        steps.append(
            fact(
                "fn.domain-nonzero",
                "fn-domain-nonzero",
                _join([*plain, *periodic], x),
                _join([*(after if c is before else c for c in plain), *periodic], x),
                {"condition": before, "radicand": after},
                level=Level.MINOR,
            )
        )
        plain = [after if c is before else c for c in plain]
    return out


def _beside(s: Step, others: list[Expr], x: Sym) -> Step:
    """A step on some of the conditions, shown with the others."""
    return replace(
        s,
        before=_join([*_items(s.before), *others], x),
        after=_join([*_items(s.after), *others], x),
        focus_before=((),),
        focus_after=((),),
    )


def _leave_out(c: Expr, current: list[Expr], x: Sym, ctx: Context, steps: list[Step]) -> list[Expr]:
    """``c \\ne 0`` becomes ``x \\ne a + bk`` for each family of solutions
    of ``c = 0`` (nothing when it has none)."""
    assert isinstance(c, Ne)
    equation = Eq(c.lhs, c.rhs)
    found = solve_equation(equation, x, ctx)
    if found is None:
        raise AnalysisError("domain-unsolved", "the conditions of the domain could not be solved")
    result = found.result
    if isinstance(result, In) and result.set == REALS:
        raise AnalysisError("domain-unsolved", "a condition that is never met")
    items = result.items if isinstance(result, Or) else (result,)
    excluded: list[Expr] = []
    for item in items:
        if isinstance(item, In) and item.element == x and item.set == EMPTY_SET:
            continue
        if not (isinstance(item, Eq) and item.lhs == x and item.rhs.free_of(x)):
            raise AnalysisError(
                "domain-unsolved", "the conditions of the domain could not be solved"
            )
        excluded.append(Ne(x, item.rhs))
    new = [i for e in current for i in ([*excluded] if e == c else [e])]
    if new == current:
        return current
    families = any(s.domain is Domain.INTEGER for e in excluded for s in e.free_symbols())
    shown = _join(excluded, x) if excluded else In(x, REALS)
    steps.append(
        fact(
            "fn.domain-leave-out",
            "fn-domain-leave-out" if families else "fn-domain-leave-out-points",
            _join(current, x),
            _join(new, x) if new else In(x, REALS),
            {"condition": c, "equation": equation, "solutions": result, "excluded": shown},
            children=found.steps,
        )
    )
    return new or [In(x, REALS)]


__all__ = ["domain_parts", "solve_domain"]
