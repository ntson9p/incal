"""incal IR <-> kernel form, and incal steps from a Rubi derivation."""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from fractions import Fraction

import kernel as K
from incal.core.steps import Level, Msg, Step, StepKind
from incal.ir.build import PI, E, I, num
from incal.ir.nodes import (
    Add,
    Apply,
    At,
    Const,
    ConstKind,
    Expr,
    Frac,
    Gt,
    Int,
    Integral,
    Lt,
    Mul,
    Neg,
    Pow,
    Rat,
    Root,
    Sym,
)
from incal.algebra.terms import is_positive
from mma import Ex
from rubi import Solved
from ruleset import show


def realify(e: Expr) -> Expr:
    """Real forms: ``ln|u|`` and
    ``artanh u = ½ ln|(1 + u)/(1 - u)|``: Rubi's antiderivatives are right
    up to a complex constant, incal's must be real wherever the integrand
    is (docs/13 §3.5). A compile-time pass over every rule output."""
    return _real_logs(_artanh(e))


def _real_logs(e: Expr) -> Expr:
    """``ln u → ln|u|`` (as incal's realify; its arcosh rewrite is left out:
    ``ln|u + √(u²-1)|`` is wrong for ``1/(√(u-1)√(u+1))`` when ``u < -1``)."""
    kids = e.children()
    if kids:
        new = tuple(_real_logs(k) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    if isinstance(e, Apply) and e.fn == "ln" and len(e.args) == 1:
        (u,) = e.args
        if not (isinstance(u, Apply) and u.fn == "abs") and not is_positive(u):
            return Apply("ln", (Apply("abs", (u,)),))
    return e


def _artanh(e: Expr) -> Expr:
    kids = e.children()
    if kids:
        new = tuple(_artanh(k) for k in kids)
        if new != kids:
            e = e.rebuild(new)
    if isinstance(e, Apply) and e.fn == "artanh" and len(e.args) == 1:
        (u,) = e.args
        q = Frac(Add((Int(1), u)), Add((Int(1), Neg(u))))
        return Frac(Apply("ln", (Apply("abs", (q,)),)), Int(2))
    return e


class NoIR(ValueError):
    """A kernel expression with no incal IR form (Hypergeometric2F1 …)."""


_FN_TO_M = {
    "sin": "Sin", "cos": "Cos", "tan": "Tan", "cot": "Cot", "sec": "Sec", "csc": "Csc",
    "sinh": "Sinh", "cosh": "Cosh", "tanh": "Tanh", "coth": "Coth", "sech": "Sech", "csch": "Csch",
    "arcsin": "ArcSin", "arccos": "ArcCos", "arctan": "ArcTan", "arsinh": "ArcSinh",
    "arcosh": "ArcCosh", "artanh": "ArcTanh", "ln": "Log", "abs": "Abs",
}
_M_TO_FN = {v: k for k, v in _FN_TO_M.items()}


def from_ir(e: Expr) -> object:
    if isinstance(e, Int):
        return Fraction(e.value)
    if isinstance(e, Rat):
        return Fraction(e.p, e.q)
    if isinstance(e, Sym):
        return e.name
    if isinstance(e, Const):
        return {ConstKind.E: "E", ConstKind.PI: "Pi", ConstKind.I: "I"}[e.kind]
    if isinstance(e, Add):
        return K.plus(*(from_ir(t) for t in e.terms))
    if isinstance(e, Mul):
        return K.times(*(from_ir(t) for t in e.factors))
    if isinstance(e, Neg):
        return K.neg(from_ir(e.arg))
    if isinstance(e, Frac):
        return K.div(from_ir(e.num), from_ir(e.den))
    if isinstance(e, Pow):
        return K.power(from_ir(e.base), from_ir(e.exp))
    if isinstance(e, Root):
        idx = from_ir(e.index)
        return K.power(from_ir(e.radicand), K.power(idx, K.MONE))
    if isinstance(e, Apply):
        if e.fn == "exp":
            return K.power("E", from_ir(e.args[0]))
        if e.fn in _FN_TO_M:
            return K.reval(Ex(_FN_TO_M[e.fn], tuple(from_ir(a) for a in e.args)))
    if isinstance(e, Integral) and e.lower is None:
        return Ex("Int", (from_ir(e.expr), from_ir(e.var)))
    raise NoIR(f"no kernel form for {type(e).__name__}")


class ToIR:
    """Kernel form -> IR; ``Subst[Int[g, y], y, v]`` becomes
    ``At(∫g(u) du, u, v)`` with a fresh ``u``."""

    def __init__(self, avoid: set[str]) -> None:
        self.avoid = set(avoid)
        self._names = (n for n in itertools.chain(["u", "v", "w", "t", "s"], (f"u_{i}" for i in itertools.count(1))))

    def fresh(self) -> str:
        for n in self._names:
            if n not in self.avoid:
                self.avoid.add(n)
                return n
        raise AssertionError

    def __call__(self, e: object) -> Expr:
        if isinstance(e, Fraction):
            return num(e)
        if isinstance(e, str):
            if e == "Pi":
                return PI
            if e == "E":
                return E
            if e == "I":
                return I
            if "$" in e:
                raise NoIR(f"local symbol {e}")
            return Sym(e)
        if not isinstance(e, Ex):
            raise NoIR(repr(e))
        h = e.h
        if h == "Plus":
            terms: list[Expr] = []
            for t in e.args:
                c, r = K.coef_rest(t)
                if c < 0:
                    terms.append(Neg(self(K.times(-c, r))))
                else:
                    terms.append(self(t))
            return Add(tuple(terms))
        if h == "Times":
            c, _ = K.coef_rest(e)
            factors = e.args[1:] if K.is_num(e.args[0]) else e.args
            sign = c < 0
            c = abs(c)
            numer: list[Expr] = []
            denom: list[Expr] = []
            if c.numerator != 1:
                numer.append(Int(c.numerator))
            if c.denominator != 1:
                denom.append(Int(c.denominator))
            for f in factors:
                if isinstance(f, Ex) and f.h == "Power" and K.is_num(f.args[1]) and f.args[1] < 0:
                    denom.append(self(K.power(f.args[0], -f.args[1])))
                else:
                    numer.append(self(f))
            top: Expr = Int(1) if not numer else numer[0] if len(numer) == 1 else Mul(tuple(numer))
            out: Expr = top
            if denom:
                out = Frac(top, denom[0] if len(denom) == 1 else Mul(tuple(denom)))
            return Neg(out) if sign else out
        if h == "Power":
            b, x = e.args
            if K.is_num(x) and x < 0:
                return Frac(Int(1), self(K.power(b, -x)))
            if b == "E":
                return Apply("exp", (self(x),))
            if x == Fraction(1, 2):
                return Root(self(b), Int(2))
            return Pow(self(b), self(x))
        if h == "Int":
            g, y = e.args
            return Integral(self(g), Sym(y))  # type: ignore[arg-type]
        if h == "Subst":
            inner, y, v = e.args
            assert isinstance(inner, Ex) and inner.h == "Int"
            u = self.fresh()
            g = K.replace_all(inner.args[0], {y: u})
            return At(Integral(self(g), Sym(u)), Sym(u), self(v))
        if isinstance(h, str) and h in _M_TO_FN and len(e.args) == 1:
            return Apply(_M_TO_FN[h], (self(e.args[0]),))
        if h == "ArcCoth" and len(e.args) == 1:
            return Apply("artanh", (Frac(Int(1), self(e.args[0])),))
        if h == "Log" and len(e.args) == 2:
            return Apply("log", (self(e.args[0]), self(e.args[1])))
        raise NoIR(f"{h} has no IR form")


def condition_ir(a: object, to_ir: ToIR) -> Expr:
    from rubi import Assumption

    assert isinstance(a, Assumption)
    lhs = to_ir(a.expr)
    return Gt(lhs, Int(0)) if a.sign == ">" else Lt(lhs, Int(0))


@dataclass
class Derivation:
    steps: list[Step]  # one per rule application (pre-order)
    answer: Expr
    conditions: list[Expr]


def build_steps(s: Solved, x_ir: Sym, avoid: set[str]) -> Derivation:
    """The rule applications of ``s`` as incal steps (local: each states
    ``∫u dx = rhs`` for the integral it rewrites), pre-order, plus the
    back-substitutions of ``Subst``."""
    to_ir = ToIR(avoid)
    steps: list[Step] = []
    conditions: list[Expr] = []

    def visit(n: Solved) -> None:
        before = Integral(to_ir(n.integrand), Sym(n.x))
        after = realify(to_ir(n.rhs))
        conds = tuple(condition_ir(a, to_ir) for a in n.assumptions)
        conditions.extend(conds)
        steps.append(
            Step(
                rule_id=n.rule.id,
                kind=StepKind.REWRITE,
                level=Level.MAJOR,
                title=Msg.of("rubi-rule.title", {"section": n.rule.section}),
                explanation=Msg.of("rubi-rule", {"rule": n.rule.text}),
                before=before,
                after=after,
                focus_before=((),),
                focus_after=((),),
                conditions_added=conds,
                method_note=n.rule.text,
            )
        )
        for kind, point, child in n.children:
            visit(child)
            if kind == "subst":
                u = to_ir.fresh()
                g_ir = to_ir(K.replace_all(child.result, {child.x: u}))
                back_before = At(g_ir, Sym(u), to_ir(point))
                from rubi import Integrator  # noqa: F401

                back_before = realify(back_before)
                back_after = realify(to_ir(K.reval(K.replace_all(child.result, {child.x: point}))))
                steps.append(
                    Step(
                        rule_id="rubi.subst",
                        kind=StepKind.REWRITE,
                        level=Level.MINOR,
                        title=Msg.of("rubi-subst.title"),
                        explanation=Msg.of("rubi-subst", {"u": Sym(u), "g": to_ir(point)}),
                        before=back_before,
                        after=back_after,
                        focus_before=((),),
                        focus_after=((),),
                    )
                )

    visit(s)
    return Derivation(steps, realify(to_ir(s.result)), conditions)


def render_step(st: Step) -> str:
    from incal.present.latex import to_latex

    status = st.verification.status.value if st.verification else "-"
    lines = [f"**{st.rule_id}** ({status})"]
    if st.method_note:
        lines.append(f"  rule: `{st.method_note}`")
    lines.append(f"  $${to_latex(st.before)} = {to_latex(st.after)}$$")
    if st.conditions_added:
        lines.append("  assuming " + ", ".join(f"${to_latex(c)}$" for c in st.conditions_added))
    return "\n".join(lines)


def show_k(e: object) -> str:
    return show(e)
