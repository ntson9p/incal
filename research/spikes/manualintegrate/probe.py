"""How often does SymPy's manualintegrate give a complete, verified step tree
where the native rules fail? (Rubi-sample rows, from the baseline progress log.)"""
import re, sys, time
from pathlib import Path
from incal.bench import parity
from incal.parse import parse_latex
from incal.ir.nodes import Integral
from incal.oracle.sympy_adapter import to_sympy, from_sympy
from incal.oracle.limits import time_limit
from incal.oracle.errors import OracleTimeoutError
from incal.verify import antiderivative
from incal.core.steps import VStatus
from sympy.integrals import manualintegrate as mi

def rule_names(rule, out):
    out.append(type(rule).__name__)
    for v in vars(rule).values():
        if isinstance(v, mi.Rule):
            rule_names(v, out)
        elif isinstance(v, (list, tuple)):
            for w in v:
                if isinstance(w, mi.Rule):
                    rule_names(w, out)
                elif isinstance(w, tuple):
                    for z in w:
                        if isinstance(z, mi.Rule):
                            rule_names(z, out)
    return out

native_failed = []
for line in open(sys.argv[1]):
    m = re.match(r"\[\d+/1200\] (\S+): (\S+) \((.*)\)", line)
    if m and m.group(3) != "full_steps":
        native_failed.append(m.group(1))
probs = {p.id: p for p in parity.load_sample(Path("tests/corpora/rubi_sample_v1.toml"))}
ids = native_failed[:: max(1, len(native_failed) // int(sys.argv[2]))]
stats = {"tried": 0, "complete": 0, "verified": 0, "timeout": 0, "error": 0}
from collections import Counter
kinds = Counter()
for i in ids:
    p = probs[i]
    try:
        node = parse_latex(p.latex).expr
    except Exception:
        continue
    if not isinstance(node, Integral):
        continue
    stats["tried"] += 1
    f, x = node.expr, node.var
    try:
        with time_limit(8):
            steps = mi.integral_steps(to_sympy(f), to_sympy(x))
            names = rule_names(steps, [])
            if "DontKnowRule" in names:
                continue
            stats["complete"] += 1
            F = from_sympy(steps.eval())
    except OracleTimeoutError:
        stats["timeout"] += 1; continue
    except Exception as e:
        stats["error"] += 1; continue
    v = antiderivative(f, F, x)
    if v.status != VStatus.FAILED and v.status != VStatus.UNKNOWN:
        stats["verified"] += 1
        kinds.update(set(names))
        print("OK", i, p.latex[:70], len(names), "rules")
print(stats)
print(kinds.most_common(25))
