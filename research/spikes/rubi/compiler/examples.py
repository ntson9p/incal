"""Render the step lists of a few problems (Markdown with LaTeX):
``python examples.py > examples.md``."""

from __future__ import annotations

import sys

from bridge import render_step
from incal.ir.nodes import Integral
from incal.parse import parse_latex
from incal.present.latex import to_latex

import solve

EXAMPLES = [
    ("rubi-1.1.1.2-1067", r"\int \frac{\sqrt{1 + x}}{\sqrt{1 - x}}\,dx"),
    ("rubi-1.1.1.2-0393", r"\int \frac{x}{(a + bx)^{\frac{1}{3}}}\,dx"),
    ("rubi-1.1.1.3-0197", r"\int \frac{(c + kx)^{3}}{x^{3}(a + bx)}\,dx"),
    ("rubi-1.1.1.2-1533", r"\int \frac{1}{\sqrt{-2 + bx}\sqrt{2 + bx}}\,dx"),
]


def main() -> None:
    sys.setrecursionlimit(20000)
    for pid, latex in EXAMPLES:
        goal = parse_latex(latex).expr
        assert isinstance(goal, Integral)
        o = solve.solve(goal)
        print(f"### {pid}: ${latex}$\n")
        print(f"status: {o.status}; final answer verified: {o.answer_status}"
              f" (under the recorded assumptions: {o.answer_status_cond}); {o.seconds} s\n")
        if o.derivation is not None:
            for i, st in enumerate(o.derivation.steps, 1):
                print(f"{i}. " + render_step(st).replace("\n", "\n   ") + "\n")
            print(f"**Answer:** ${to_latex(o.answer)}$\n")  # type: ignore[arg-type]
            if o.derivation.conditions:
                print("Assumptions recorded from Rubi's syntactic sign tests: "
                      + ", ".join(f"${to_latex(c)}$" for c in o.derivation.conditions) + "\n")


if __name__ == "__main__":
    main()
