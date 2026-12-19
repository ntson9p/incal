"""Solve one problem with the compiled subset: LaTeX in, verified answer
and incal steps out. ``python solve.py '<latex>'`` prints the steps."""

from __future__ import annotations

import dataclasses
import functools
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path

import kernel as K
import ruleset
from bridge import Derivation, NoIR, build_steps, from_ir, render_step
from incal.ir.nodes import Expr, Integral, Sym
from incal.parse import parse_latex
from incal.verify import antiderivative, verify_step
from rubi import Integrator, NoAnswer

SUBSET_SECTIONS = ("1.1.1.1", "1.1.1.2", "1.1.1.3", "1.1.1.4", "1.1.2.1", "1.1.2.2", "1.1.3.1", "1.1.3.2", "1.2.1.1")
"""The compiled subset: chapter 1.1.1 (linear binomial products) and the
sections its rules hand integrals to (quadratic and general binomials,
quadratic trinomials). Loaded in Rubi's order, after the integrand
simplification rules (9.1: constant factors, sums, degenerate binomials)."""

SIMPLIFICATION_FILE = "9 Miscellaneous/9.1 Integrand simplification rules"


def subset_files() -> list[str]:
    loaded = ruleset.loaded_files()
    out = [SIMPLIFICATION_FILE]
    for f in loaded:
        base = f.rsplit("/", 1)[-1]
        if any(base.startswith(s + " ") for s in SUBSET_SECTIONS):
            out.append(f)
    return out


@functools.lru_cache(maxsize=1)
def compiled() -> tuple[list[ruleset.Rule], dict[str, list[tuple[object, object]]]]:
    files = subset_files()
    rules, failures = ruleset.load(files)
    assert not failures, failures
    helpers = ruleset.load_helpers(files)
    # Mathematica evaluates the left side of a definition before storing it
    # (1/((a+b x)(c+d x)) -> (a+b x)^-1 (c+d x)^-1, Sqrt[u] -> u^(1/2)):
    rules = [dataclasses.replace(r, lhs=K.reval(r.lhs)) for r in rules]
    helpers = {h: [(K.reval(lhs), rhs) for lhs, rhs in defs] for h, defs in helpers.items()}
    return rules, helpers


@dataclass
class Outcome:
    status: str  # answered | no_rule | missing | no_ir | error | time
    answer: Expr | None = None
    derivation: Derivation | None = None
    steps_verified: dict[str, int] = field(default_factory=dict)
    answer_status: str = ""  # verification of the final answer (unconditional)
    answer_status_cond: str = ""  # under the recorded assumptions
    detail: str = ""
    seconds: float = 0.0
    rules_used: list[str] = field(default_factory=list)
    missing: dict[str, int] = field(default_factory=dict)


def solve(goal: Integral, seconds: float = 20.0, verify_steps: bool = True) -> Outcome:
    t0 = time.perf_counter()
    rules, helpers = compiled()
    it = Integrator(rules, helpers, seconds=seconds)
    out = Outcome(status="error")
    try:
        u = from_ir(goal.expr)
        x = goal.var.name
        solved = it.integrate(u, x)
    except NoAnswer as err:
        out.status = "no_rule" if str(err).startswith("no rule") else "time" if "limit" in str(err) else "unintegrable"
        out.detail = str(err)[:300]
    except NoIR as err:
        out.status = "no_ir"
        out.detail = str(err)
    except (RecursionError, K.Indeterminate, ZeroDivisionError) as err:
        out.status = "error"
        out.detail = f"{type(err).__name__}: {err}"[:300]
    else:
        try:
            avoid = {s.name for s in goal.free_symbols()} | {goal.var.name}
            d = build_steps(solved, goal.var, avoid)
        except NoIR as err:
            out.status = "no_ir"
            out.detail = str(err)
        else:
            out.status = "answered"
            out.answer = d.answer
            out.derivation = d
            v = antiderivative(goal.expr, d.answer, goal.var)
            out.answer_status = v.status.value
            out.detail = v.method[:300]
            if d.conditions and v.status.value != "passed":
                vc = antiderivative(goal.expr, d.answer, goal.var, conditions=tuple(_unique(d.conditions)))
                out.answer_status_cond = vc.status.value
            else:
                out.answer_status_cond = v.status.value
            if verify_steps:
                checked = []
                for st in d.steps:
                    checked.append(verify_step(st))
                d.steps = checked
                counts: dict[str, int] = {}
                for st in checked:
                    k = st.verification.status.value if st.verification else "unknown"
                    counts[k] = counts.get(k, 0) + 1
                out.steps_verified = counts
    out.rules_used = sorted(it.stats.rule_uses)
    out.missing = dict(it.stats.missing)
    out.seconds = round(time.perf_counter() - t0, 3)
    return out


def _unique(items: list[Expr]) -> list[Expr]:
    seen: list[Expr] = []
    for i in items:
        if i not in seen:
            seen.append(i)
    return seen


def main(latex: str) -> None:
    goal = parse_latex(latex).expr
    assert isinstance(goal, Integral)
    o = solve(goal)
    print(o.status, o.answer_status, o.answer_status_cond, o.seconds, o.detail)
    if o.derivation:
        from incal.present.latex import to_latex

        for st in o.derivation.steps:
            print(render_step(st))
        print("answer:", to_latex(o.answer))  # type: ignore[arg-type]
    print("missing:", o.missing)


if __name__ == "__main__":
    sys.setrecursionlimit(20000)
    main(sys.argv[1])
