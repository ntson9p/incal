r"""Solving an equation in one unknown (ADR-0017).

Each method returns a derivation from the equation to its solved form
(``x = a``, ``x = a \text{ or } x = b``, ``x \in \varnothing``,
``x \in \mathbb{R}``), or ``None`` when it does not apply. Every step
states an equation with the same real solutions as the one before it,
which :mod:`incal.verify.relations` checks.

The methods, tried in order:

1. :mod:`.isolate`: equations that are linear once both sides are
   multiplied out (including those that reduce to a true or a false
   statement), and pure powers ``a x^n + b = c x^n + d``, ended by a root;
   :mod:`.real_linear`: linear equations whose numbers are real but not
   all rational (``2x + \\sqrt{3} = 5``), with a surd denominator
   rationalized; :mod:`.literal`: equations with parameters (letters
   other than the unknown, ADR-0017 §8) that are linear, a pure power or
   a quadratic in the unknown, under the conditions their steps state;
2. :mod:`.polynomial`: other polynomial equations, by factoring and the
   zero product, or the quadratic formula; each factor is solved by these
   same methods;
3. :mod:`.rational`: the unknown in a denominator; the equation is
   multiplied by the least common denominator, with the zeros of the
   denominators excluded;
4. :mod:`.radical`: a root of the unknown, isolated and raised to its
   index (with ``B \geq 0`` kept for an even root);
5. :mod:`.absolute`: an absolute value, isolated and split into two cases
   (with ``B \geq 0`` kept);
6. :mod:`.exponential`: the unknown in an exponent: equal powers of one
   base, a power equal to a number (by a logarithm when it is not a
   power of the base), or a polynomial in one power;
7. :mod:`.logarithmic`: the unknown inside logarithms of one base,
   combined into one on each side, then removed by the definition of the
   logarithm or by equating the arguments (with ``u > 0`` kept);
8. :mod:`.trigonometric`: the unknown inside trigonometric functions: one
   function isolated and its general solution (families ``x = a + p k``
   for every integer ``k``), a polynomial in one function, and ``\\sin``
   and ``\\cos`` together (a common factor, dividing by a power of
   ``\\cos``, the Pythagorean identity, double angles).

9. :mod:`.factored`: a product or a fraction equal to 0 whose factors are
   not all polynomials (``e^{-x}(1 - x) = 0``), each factor or the
   numerator set to 0 where the product is defined.

Methods 3 to 9 solve what they leave by these same methods; 3 to 7 and 9
then check the candidates against the conditions they kept
(:mod:`.conditions`).

10. :mod:`.numeric`, only when asked (``numeric=True``, after the answer
   engines found no exact answer): numerical roots, by Sturm's theorem for
   a polynomial and by interval arithmetic otherwise (ADR-0017 §7).
"""

from __future__ import annotations

from functools import partial

from incal.core.rules import Context
from incal.core.steps import Derivation
from incal.ir.nodes import Eq, Sym
from incal.solvers.equation.absolute import solve_absolute
from incal.solvers.equation.common import is_solved
from incal.solvers.equation.exponential import solve_exponential
from incal.solvers.equation.factored import solve_factored
from incal.solvers.equation.isolate import solve_linear, solve_power
from incal.solvers.equation.literal import solve_literal
from incal.solvers.equation.logarithmic import solve_logarithmic
from incal.solvers.equation.numeric import solve_numeric
from incal.solvers.equation.polynomial import solve_polynomial
from incal.solvers.equation.radical import solve_radical
from incal.solvers.equation.rational import solve_rational
from incal.solvers.equation.real_linear import solve_real_linear
from incal.solvers.equation.trigonometric import solve_trigonometric


def solve_equation(
    goal: Eq, x: Sym, ctx: Context, *, numeric: bool = False, digits: int = 4
) -> Derivation | None:
    """Steps from ``goal`` to its real solutions in ``x``, or ``None``. With
    ``numeric``, numerical roots (:mod:`.numeric`) to ``digits`` significant
    digits are the last method, in every equation the other methods leave
    (a factor, a case)."""
    if is_solved(goal, x):
        return Derivation.identity(goal)
    for method in (solve_linear, solve_power, solve_real_linear, solve_literal):
        found = method(goal, x, ctx)
        if found is not None:
            return found
    solve = partial(solve_equation, numeric=True, digits=digits) if numeric else solve_equation
    for other in (
        solve_polynomial,
        solve_rational,
        solve_radical,
        solve_absolute,
        solve_exponential,
        solve_logarithmic,
        solve_trigonometric,
        solve_factored,
    ):
        found = other(goal, x, ctx, solve)
        if found is not None:
            return found
    return solve_numeric(goal, x, ctx, digits) if numeric else None
