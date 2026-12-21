"""Inequalities in one unknown (ADR-0017, work package P4.6)."""

from incal.solvers.inequality.forms import inequality_form, is_set_answer, set_form
from incal.solvers.inequality.solver import solve_inequality

__all__ = ["inequality_form", "is_set_answer", "set_form", "solve_inequality"]
