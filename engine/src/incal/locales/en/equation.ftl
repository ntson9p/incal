# Equations (incal.solvers.equation, ADR-0017).
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.
# Every step keeps the same solutions; the texts say why where it matters.

eq-simplify-sides = We multiply out and collect like terms on each side.
    .title = Simplify each side

eq-cancel = Both sides have { $term }, so we subtract it from both sides; the solutions stay the same.
    .title = Cancel { $term } on both sides

eq-swap-sides = We swap the two sides, so that the unknown is on the left.
    .title = Swap the sides

eq-subtract = We subtract { $term } from both sides; the solutions stay the same.
    .title = Subtract { $term } from both sides

eq-add = We add { $term } to both sides; the solutions stay the same.
    .title = Add { $term } to both sides

eq-divide = We divide both sides by { $c }; it is not zero, so the solutions stay the same.
    .title = Divide both sides by { $c }

eq-multiply = We multiply both sides by { $c }; it is not zero, so the solutions stay the same.
    .title = Multiply both sides by { $c }

eq-identity = The two sides are equal whatever { $x } is, so every real number is a solution.
    .title = Every real number is a solution

eq-contradiction = The two sides differ whatever { $x } is, so there is no solution.
    .title = No solution

## Routing errors

route-solve-form = Write an equation to solve, for example 2x+3=7.
route-solve-calculus = Equations with derivatives, integrals or limits in them are not supported yet.
route-solve-no-unknown = The equation has no unknown to solve for.
route-solve-parameters = Equations with several letters are not supported yet; write an equation in one unknown, for example x^2-5x+6=0.
