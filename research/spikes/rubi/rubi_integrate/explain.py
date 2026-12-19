"""Step traces of rubi-integrate for a few problems (runs in the rubi venv).

    <venv>/bin/python -I explain.py requests.json > examples.md

``requests.json`` is written by ``examples.py`` (JSON trees, as for the
worker). For every problem this prints what ``return_matched_rules`` and
``return_trace`` give, and a step list: each *accepted* rule on the
reduction, its section and number, the sub-integral it was applied to, its
pattern, side conditions and replacement, and the concrete result of applying
that one rule to that sub-integral (re-applied here with a one-rule matcher,
because the trace records the integrand but not the rule's result).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import sympy
from sympy.core.parameters import _exp_is_pow
from worker import build, symbols
from worker import mathematica as _mathematica


def mathematica(e: object) -> str:
    """The worker's printer, for display: Rubi's own heads (``Subst``,
    ``InertSin`` …) without the ``Unknown$`` marker that makes the answer
    reader reject them."""
    return _mathematica(e).replace("Unknown$", "")


def main() -> None:
    from omnimatch.expressions.expressions import to_omnimatch_expression
    from rubi_integrate import rubi_integrate
    from rubi_integrate.base_objects import (
        _defer_expensive_guard,
        build_tracing_replacer,
        format_trace,
        load_rule_patterns,
    )
    from sympy_matching.conversion import omnimatch_to_sympy

    t0 = time.perf_counter()
    rubi_integrate(sympy.Symbol("x") ** 2, sympy.Symbol("x"))
    rules = {(r.module_name, r.rule_number): r for r in load_rule_patterns("**")}
    print(f"<!-- rules loaded in {time.perf_counter() - t0:.1f} s; {len(rules)} rules -->\n")

    def apply_one(rule: Any, integrand: Any) -> str:
        replacer = build_tracing_replacer([rule], defer_constraint=_defer_expensive_guard)
        with _exp_is_pow(True):
            for replacement, subst in replacer.matcher.match(to_omnimatch_expression(integrand)):
                try:
                    result_mp, _ = replacement(**subst)
                except StopIteration:
                    continue
                return mathematica(omnimatch_to_sympy(result_mp))
        return "(the rule does not apply on its own here)"

    for req in json.loads(Path(sys.argv[1]).read_text()):
        syms = symbols(req["symbols"])
        expr = build(req["expr"], syms)
        x = syms[req["var"]]
        print(f"### `{req['id']}`: {req['latex']}\n")
        t = time.perf_counter()
        result, matched = rubi_integrate(expr, x, return_matched_rules=True)
        print(f"Answer ({time.perf_counter() - t:.2f} s): `{mathematica(result)}`\n")
        print("`return_matched_rules`:\n")
        print("```")
        for _res, applied in matched:
            for r in applied:
                print(r)
        print("```\n")
        _, trace = rubi_integrate(expr, x, return_trace=True)
        print(f"`return_trace` ({len(trace)} records), rendered with `format_trace`:\n")
        print("```")
        print(format_trace(trace))
        print("```\n")
        print("Steps (accepted rules, innermost first, as the trace records them):\n")
        k = 0
        for rec in trace:
            if not str(rec["status"]).startswith("accepted"):
                continue
            k += 1
            rule_id = rec["rule"]
            integrand = rec["integrand"]
            indent = "  " * rec["depth"]
            if not isinstance(rule_id, tuple):
                print(
                    f"{indent}{k}. *{rule_id}* (preprocessing, not a Rubi rule) on "
                    f"`Int[{mathematica(integrand.args[0])}, x]`"
                )
                continue
            rule = rules.get((rule_id[0], rule_id[1]))
            if rule is None:
                print(f"{indent}{k}. {rule_id} (rule object not found)")
                continue
            cond = ", ".join(str(c) for c in rule.constraints) or "none"
            print(
                f"{indent}{k}. **{rule_id[0]}, rule {rule_id[1]}** on "
                f"`Int[{mathematica(integrand.args[0])}, x]`"
            )
            print(f"{indent}   - pattern `{rule.pattern}` → `{rule.replacement}`")
            print(f"{indent}   - conditions: `{cond}`")
            print(f"{indent}   - result: `{apply_one(rule, integrand)}`")
        print()


if __name__ == "__main__":
    main()
