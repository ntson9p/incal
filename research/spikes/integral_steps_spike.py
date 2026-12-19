"""Spike: how far does SymPy's manualintegrate (rule-tree integrator) go on
textbook antiderivatives, compared with SymPy's full integrate()?

For each integrand we record:
  * steps  - integral_steps() returned a tree with no DontKnowRule
             (i.e. a complete human-style derivation exists)
  * answer - integrate() returned an antiderivative with no Integral left
  * verify - d/dx(manual result) - integrand is 0, proved by simplify()
             ("symbolic") or only by high-precision sampling ("numeric")
and the rule names used, to see how "textbook" the derivations are.

Usage: python integral_steps_spike.py > integral_steps_results.md
"""
import signal
import time
from collections import Counter

import sympy as sp
from sympy.integrals.manualintegrate import integral_steps, manualintegrate

x = sp.Symbol("x")
a = sp.Symbol("a", positive=True)

# Typical first/second-year calculus exercises, grouped by textbook section.
CASES = {
    "basic": [
        x**5, 1/x, sp.sqrt(x), 1/x**3, sp.exp(3*x), 2**x, sp.cos(4*x),
        1/sp.cos(x)**2, 1/(1+x**2), 1/sp.sqrt(1-x**2), (x**2+1)**2, (x+1)/x,
    ],
    "u-substitution": [
        x*sp.exp(x**2), sp.sin(x)**3*sp.cos(x), 2*x/(x**2+1), sp.log(x)/x,
        sp.exp(x)/(1+sp.exp(x)), x*sp.sqrt(x+1), sp.tan(x),
        sp.cos(sp.sqrt(x))/sp.sqrt(x), x**2*(x**3+1)**10, 1/(x*sp.log(x)),
        sp.exp(1/x)/x**2, sp.sin(2*x)/(1+sp.cos(x)**2),
    ],
    "by parts": [
        x*sp.exp(x), x*sp.sin(x), sp.log(x), x**2*sp.cos(x), sp.atan(x),
        sp.exp(x)*sp.sin(x), x*sp.log(x), sp.asin(x), x**3*sp.exp(x**2),
        sp.log(x)**2, sp.exp(2*x)*sp.cos(3*x), x/sp.cos(x)**2,
    ],
    "trig integrals": [
        sp.sin(x)**2, sp.cos(x)**3, sp.sin(x)**2*sp.cos(x)**2,
        sp.tan(x)**2, 1/sp.cos(x), sp.sec(x)**3, sp.tan(x)**3*sp.sec(x),
        sp.sin(3*x)*sp.cos(5*x), sp.cot(x), sp.sin(x)**5, 1/sp.sin(x),
        sp.tan(x)**4,
    ],
    "trig substitution": [
        sp.sqrt(1-x**2), sp.sqrt(x**2+1), 1/(x**2*sp.sqrt(4-x**2)),
        x**3/sp.sqrt(x**2+4), sp.sqrt(x**2-1)/x, 1/(x**2+4)**sp.Rational(3, 2),
        1/sp.sqrt(x**2+2*x+5), sp.sqrt(9-x**2)/x**2,
    ],
    "partial fractions": [
        1/(x**2-1), (x+3)/(x**2-x-2), 1/(x*(x+1)**2), (x**2+1)/(x**3-x),
        1/(x**3+1), (2*x+3)/(x**2+2*x+5), x**4/(x**2+1), 1/(x**4-1),
        (3*x**2+2)/(x*(x**2+1)), 1/(x**2+x+1),
    ],
    "rationalizing / misc": [
        1/(1+sp.sqrt(x)), sp.sqrt(x)/(1+x), 1/(sp.exp(x)+sp.exp(-x)),
        1/(1+sp.exp(x)), sp.sqrt(1+sp.exp(x)), x/(1+x**4), sp.exp(sp.sqrt(x)),
        1/(sp.sin(x)+sp.cos(x)), 1/(2+sp.cos(x)), x*sp.atan(x),
    ],
    "non-elementary (answer uses special functions)": [
        sp.exp(-x**2), sp.sin(x)/x, sp.exp(x)/x, 1/sp.log(x), sp.sin(x**2),
    ],
}


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def with_timeout(fn, seconds=20):
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(seconds)
    try:
        return fn()
    finally:
        signal.alarm(0)


def rule_names(rule, acc):
    """Collect rule class names from a manualintegrate rule tree."""
    acc[type(rule).__name__] += 1
    # SymPy <=1.14 rules are dataclasses with __dict__; 1.15 uses __slots__.
    fields = {}
    for klass in type(rule).__mro__:
        for name in getattr(klass, "__slots__", ()):
            if hasattr(rule, name):
                fields[name] = getattr(rule, name)
    fields.update(getattr(rule, "__dict__", {}))
    for v in fields.values():
        items = v if isinstance(v, (list, tuple)) else [v]
        for item in items:
            if hasattr(item, "integrand") and hasattr(item, "variable"):
                rule_names(item, acc)
            elif isinstance(item, tuple):
                for sub in item:
                    if hasattr(sub, "integrand"):
                        rule_names(sub, acc)
    return acc


def numeric_zero(expr, points=(0.31, 0.77, 1.43, 2.71, 3.9)):
    """Heuristic check: |expr| tiny at sample points where it is real-valued."""
    used = 0
    for p in points:
        v = complex(expr.subs(x, p).evalf(30))
        if v != v or abs(v.imag) > 1e-20:  # nan, or outside the real domain
            continue
        used += 1
        if abs(v.real) > 1e-15:
            return False
    return used >= 2


def analyse(f):
    row = {"steps": False, "answer": False, "verify": "-", "rules": "", "t": 0.0}
    t0 = time.time()
    try:
        tree = with_timeout(lambda: integral_steps(f, x))
        names = rule_names(tree, Counter())
        row["steps"] = "DontKnowRule" not in names
        row["rules"] = ", ".join(n.replace("Rule", "") for n in sorted(names))
        if row["steps"]:
            F = with_timeout(lambda: manualintegrate(f, x))
            diff = sp.diff(F, x) - f
            ok = with_timeout(lambda: sp.simplify(diff) == 0)
            if ok:
                row["verify"] = "symbolic"
            else:
                row["verify"] = "numeric" if numeric_zero(diff) else "**FAIL**"
    except Timeout:
        row["rules"] = "timeout"
    except Exception as e:  # noqa: BLE001
        row["rules"] = f"error {type(e).__name__}"
    try:
        G = with_timeout(lambda: sp.integrate(f, x))
        row["answer"] = not G.has(sp.Integral)
    except Exception:  # noqa: BLE001 - includes Timeout
        pass
    row["t"] = time.time() - t0
    return row


def main():
    print(f"SymPy {sp.__version__}\n")
    totals = Counter()
    rule_usage = Counter()
    for section, fs in CASES.items():
        print(f"\n### {section}\n")
        print("| integrand | full steps | integrate() answer | derivative check | rules used |")
        print("|---|---|---|---|---|")
        for f in fs:
            r = analyse(f)
            totals["n"] += 1
            totals["steps"] += r["steps"]
            totals["answer"] += r["answer"]
            totals["ms"] += int(r["t"] * 1000)
            totals["max_ms"] = max(totals["max_ms"], int(r["t"] * 1000))
            totals[f"{section}/n"] += 1
            totals[f"{section}/steps"] += r["steps"]
            for name in r["rules"].split(", "):
                if name:
                    rule_usage[name] += 1
            print(f"| `{sp.sstr(f)}` | {'yes' if r['steps'] else '**no**'} | "
                  f"{'yes' if r['answer'] else 'no'} | {r['verify']} | {r['rules']} |")
    print("\n### Summary\n")
    print("| section | problems | complete step trees |")
    print("|---|---|---|")
    for section in CASES:
        print(f"| {section} | {totals[section + '/n']} | {totals[section + '/steps']} |")
    print(f"| **total** | {totals['n']} | {totals['steps']} "
          f"({100*totals['steps']/totals['n']:.0f}%) |")
    print(f"\nintegrate() produced a closed form for {totals['answer']}/{totals['n']}.")
    print(f"\nWall time for the whole run: {totals['ms'] / 1000:.1f} s; "
          f"slowest problem {totals['max_ms'] / 1000:.1f} s.")
    print("\nRule usage (number of problems whose tree contains the rule):\n")
    print(", ".join(f"{k} {v}" for k, v in rule_usage.most_common()))


if __name__ == "__main__":
    main()
