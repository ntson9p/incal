"""Rubi's rule files read into a rule table, with statistics.

Rules are read in Rubi's own load order (``Rubi.m``: "The order of loading
the rule-files below is crucial"). A rule is ``Int[lhs, x_Symbol] := rhs``
with an optional ``/; condition`` (``Condition`` may also sit inside
``With``/``Module`` on the right side). Rules wrapped in
``If[TrueQ[$LoadShowSteps], shown, plain]`` contribute their plain form.

Rule ids: ``rubi.<section>.<n>`` where ``<section>`` is the number of the
rule file (``1.1.1.2``) and ``<n>`` the 1-based position of the rule in it.

Run as a script for the statistics (rules per section, utility functions by
use): ``python ruleset.py [--json out.json]``.
"""

from __future__ import annotations

import json
import os
import re
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from mma import Ex, ParseError, Str, parse

# A checkout of https://github.com/RuleBasedIntegration/Rubi (the spike used
# commit 61e9c18, Rubi 4.17.3.0); RUBI_DIR points at its ``Rubi`` folder.
RUBI = Path(os.environ.get("RUBI_DIR", "/tmp/claude-0/s/933203307685/scratchpad/rubi/rules/Rubi"))
RULE_DIR = RUBI / "IntegrationRules"


@dataclass(frozen=True)
class Rule:
    id: str
    section: str  # "1.1.1.2"
    file: str
    index: int
    lhs: object  # the integrand pattern
    var: object  # the x_Symbol pattern
    rhs: object  # right side, Conditions included
    cond: object | None  # the outer condition (None: none)
    text: str  # the rule as written (one line)


def loaded_files() -> list[str]:
    """The rule files Rubi.m loads, in load order (relative, without .m)."""
    src = (RUBI / "Rubi.m").read_text("utf-8")
    out: list[str] = []
    for m in re.finditer(r"^\s*(\(\*)?\s*LoadRules\[FileNameJoin\[\{([^}]*)\}\]\]", src, re.M):
        if m.group(1):
            continue  # commented out
        parts = re.findall(r'"([^"]*)"', m.group(2))
        if not parts or parts[0].startswith("$"):
            continue
        out.append("/".join(parts))
    return out


def section_of(path: str) -> str:
    base = path.rsplit("/", 1)[-1]
    m = re.match(r"(\d+(?:\.\d+)*)", base)
    return m.group(1) if m else base


def _flatten_statements(st: object) -> list[object]:
    if isinstance(st, Ex) and st.h == "CompoundExpression":
        out: list[object] = []
        for a in st.args:
            out.extend(_flatten_statements(a))
        return out
    if isinstance(st, Ex) and st.h == "If" and len(st.args) == 3:
        test = st.args[0]
        if isinstance(test, Ex) and test.h == "TrueQ" and test.args == ("$LoadShowSteps",):
            return _flatten_statements(st.args[2])
    return [st]


def _rule_texts(text: str) -> list[str]:
    """Rough one-line source texts of the Int definitions (for display)."""
    from mma import strip_comments

    body = strip_comments(text)
    chunks = re.split(r"\n\s*\n", body)
    out = []
    for c in chunks:
        c = " ".join(c.split())
        if c.startswith("Int["):
            out.append(c)
    return out


def load_helpers(files: list[str]) -> dict[str, list[tuple[object, object]]]:
    """Non-``Int`` definitions in rule files (``IntLinearQ[…] := …``):
    head -> [(lhs pattern, rhs)] in definition order."""
    out: dict[str, list[tuple[object, object]]] = {}
    for rel in files:
        for st in parse(_read(rel)):
            for s in _flatten_statements(st):
                if isinstance(s, Ex) and s.h in ("SetDelayed", "Set"):
                    lhs, rhs = s.args
                    if isinstance(lhs, Ex) and isinstance(lhs.h, str) and lhs.h != "Int":
                        out.setdefault(lhs.h, []).append((lhs, rhs))
    return out


def _read(rel: str) -> str:
    path = RULE_DIR / f"{rel}.m"
    return path.read_text("utf-8")


def load(files: list[str] | None = None) -> tuple[list[Rule], dict[str, int]]:
    """The rules of ``files`` (default: every loaded file), in load order,
    and the number of statements per file that failed to parse."""
    rules: list[Rule] = []
    failures: dict[str, int] = {}
    for rel in files or loaded_files():
        path = RULE_DIR / f"{rel}.m"
        text = path.read_text("utf-8")
        try:
            statements = parse(text)
        except ParseError:
            statements = []
            # parse statement by statement (blank-line separated chunks)
            for chunk in re.split(r"\n\s*\n", text):
                try:
                    statements.extend(parse(chunk))
                except ParseError:
                    failures[rel] = failures.get(rel, 0) + 1
        sec = section_of(rel)
        n = 0
        for st in statements:
            for s in _flatten_statements(st):
                if not (isinstance(s, Ex) and s.h == "SetDelayed"):
                    continue
                lhs, rhs = s.args
                if not (isinstance(lhs, Ex) and lhs.h == "Int" and len(lhs.args) == 2):
                    continue
                n += 1
                cond = None
                if isinstance(rhs, Ex) and rhs.h == "Condition":
                    cond = rhs.args[1]
                rules.append(
                    Rule(
                        id=f"rubi.{sec}.{n}",
                        section=sec,
                        file=rel,
                        index=n,
                        lhs=lhs.args[0],
                        var=lhs.args[1],
                        rhs=rhs,
                        cond=cond,
                        text=show(s),
                    )
                )
    return rules, failures


# -- display in InputForm ------------------------------------------------------------
_PREC = {
    "SetDelayed": 40,
    "Condition": 130,
    "Or": 205,
    "And": 215,
    "Not": 230,
    "Equal": 290,
    "Unequal": 290,
    "Less": 290,
    "Greater": 290,
    "LessEqual": 290,
    "GreaterEqual": 290,
    "Plus": 310,
    "Star": 390,
    "Times": 400,
    "Power": 590,
}
_INFIX = {
    "SetDelayed": " := ",
    "Condition": " /; ",
    "Or": " || ",
    "And": " && ",
    "Equal": " == ",
    "Unequal": " != ",
    "Less": " < ",
    "Greater": " > ",
    "LessEqual": " <= ",
    "GreaterEqual": " >= ",
    "Star": " \u2217 ",
}


def show(e: object, prec: int = 0) -> str:
    """``e`` in Mathematica InputForm (for messages and reports)."""
    if isinstance(e, Fraction):
        s = str(e.numerator) if e.denominator == 1 else f"{e.numerator}/{e.denominator}"
        if e < 0 or e.denominator != 1:
            return f"({s})" if prec > 310 else s
        return s
    if isinstance(e, Str):
        return f'"{e.text}"'
    if isinstance(e, str):
        return e
    assert isinstance(e, Ex)
    h = e.h
    if h == "Pattern":
        name, blank = e.args
        return f"{name}{show(blank)}"
    if h in ("Blank", "BlankSequence", "BlankNullSequence"):
        us = {"Blank": "_", "BlankSequence": "__", "BlankNullSequence": "___"}[h]
        return us + (show(e.args[0]) if e.args else "")
    if h == "Optional" and len(e.args) == 1:
        return show(e.args[0]) + "."
    if h == "List":
        return "{" + ", ".join(show(a) for a in e.args) + "}"
    if h == "Not":
        return "!" + show(e.args[0], 230)
    if h == "Plus":
        s = show(e.args[0], 310)
        for a in e.args[1:]:
            t = show(a, 311)
            s += (" - " + t[1:]) if t.startswith("-") else (" + " + t)
        return f"({s})" if prec > 310 else s
    if h == "Times":
        num: list[str] = []
        den: list[str] = []
        sign = ""
        for a in e.args:
            if a == Fraction(-1):
                sign = "-"
                continue
            if isinstance(a, Ex) and a.h == "Power" and isinstance(a.args[1], Fraction) and a.args[1] < 0:
                k = -a.args[1]
                den.append(show(a.args[0], 590) if k == 1 else show(Ex("Power", (a.args[0], k)), 400))
                continue
            if isinstance(a, Fraction) and a.denominator != 1:
                if a.numerator != 1:
                    num.append(str(abs(a.numerator)))
                if a < 0:
                    sign = "-" if not sign else ""
                den.append(str(a.denominator))
                continue
            num.append(show(a, 400))
        s = sign + ("*".join(num) if num else "1")
        if den:
            s += "/" + (den[0] if len(den) == 1 else "(" + "*".join(den) + ")")
        return f"({s})" if prec > 400 or (prec > 310 and sign) else s
    if h == "Power":
        b, x = e.args
        if x == Fraction(1, 2):
            return f"Sqrt[{show(b)}]"
        if x == Fraction(-1):
            return f"1/{show(b, 591)}"
        s = f"{show(b, 591)}^{show(x, 591)}"
        return f"({s})" if prec > 590 else s
    if isinstance(h, str) and h in _INFIX:
        p = _PREC[h]
        s = _INFIX[h].join(show(a, p + 1) for a in e.args)
        return f"({s})" if prec > p else s
    return f"{show(h)}[{', '.join(show(a) for a in e.args)}]"


# -- statistics -------------------------------------------------------------------------
_STRUCTURAL = {
    "Plus", "Times", "Power", "List", "Pattern", "Blank", "Optional", "Condition",
    "Int", "And", "Or", "Not", "Set", "Equal", "Unequal", "Less", "Greater",
    "LessEqual", "GreaterEqual", "BlankSequence", "BlankNullSequence", "CompoundExpression",
    "Rule", "Part", "SetDelayed",
}
_MATH = {
    "Sqrt", "Log", "Exp", "Sin", "Cos", "Tan", "Cot", "Sec", "Csc", "Sinh", "Cosh", "Tanh",
    "Coth", "Sech", "Csch", "ArcSin", "ArcCos", "ArcTan", "ArcCot", "ArcSec", "ArcCsc",
    "ArcSinh", "ArcCosh", "ArcTanh", "ArcCoth", "ArcSech", "ArcCsch", "Erf", "Erfc", "Erfi",
    "Gamma", "Hypergeometric2F1", "AppellF1", "EllipticF", "EllipticE", "EllipticPi",
    "PolyLog", "ExpIntegralEi", "ExpIntegralE", "SinIntegral", "CosIntegral", "SinhIntegral",
    "CoshIntegral", "LogIntegral", "FresnelS", "FresnelC", "ProductLog", "Zeta", "PolyGamma",
    "LogGamma", "HypergeometricPFQ", "Abs", "Sign", "Real", "I", "Pi", "E", "Erfc",
    "Hypergeometric1F1", "Beta", "BesselJ", "Derivative",
}


def heads(e: object, counter: Counter[str]) -> None:
    if isinstance(e, Ex):
        if isinstance(e.h, str):
            counter[e.h] += 1
        else:
            heads(e.h, counter)
        for a in e.args:
            heads(a, counter)


def utility_definitions() -> list[str]:
    """Names defined at top level in IntegrationUtilityFunctions.m."""
    text = (RUBI / "IntegrationUtilityFunctions.m").read_text("utf-8")
    from mma import strip_comments

    body = strip_comments(text)
    names = re.findall(r"^([A-Z][A-Za-z0-9]*)\[[^\n]*?\]\s*:?=", body, re.M)
    return sorted(set(names))


def statistics() -> dict[str, object]:
    files = loaded_files()
    rules, failures = load(files)
    per_section: Counter[str] = Counter()
    per_chapter: Counter[str] = Counter()
    for r in rules:
        per_section[r.section] += 1
        per_chapter[r.file.split("/", 1)[0]] += 1
    use: Counter[str] = Counter()  # number of rules using each head
    for r in rules:
        c: Counter[str] = Counter()
        heads(r.rhs, c)
        for h in c:
            use[h] += 1
    defined = set(utility_definitions())
    utility_use = {h: n for h, n in use.items() if h not in _STRUCTURAL and h not in _MATH}
    return {
        "files": len(files),
        "rules": len(rules),
        "parse_failures": failures,
        "rules_per_chapter": dict(per_chapter),
        "rules_per_section": dict(sorted(per_section.items(), key=lambda kv: [int(p) if p.isdigit() else p for p in kv[0].split(".")])),
        "utility_functions_defined": len(defined),
        "utility_use": dict(sorted(utility_use.items(), key=lambda kv: -kv[1])),
        "math_use": {h: n for h, n in sorted(use.items(), key=lambda kv: -kv[1]) if h in _MATH},
        "used_and_defined": len([h for h in utility_use if h in defined]),
    }


if __name__ == "__main__":
    stats = statistics()
    if "--json" in sys.argv:
        Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(stats, indent=1))
    print(f"files {stats['files']}, rules {stats['rules']}, parse failures {stats['parse_failures']}")
    print("per chapter:", stats["rules_per_chapter"])
    print("utility functions defined:", stats["utility_functions_defined"], "used in rules:", len(stats["utility_use"]))  # type: ignore[arg-type]
    for h, n in list(stats["utility_use"].items())[:60]:  # type: ignore[union-attr]
        print(f"  {n:5d} {h}")
