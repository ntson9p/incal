# Engine-level messages: sub-problems, combining, gaps and groups.
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.

core-subproblem = We work out { $problem } on its own; it equals { $result }.
    .title = Find { $problem }

core-combine = We put the results of the parts back together.
    .title = Combine the results

core-gap = { $engine } computes this part; step-by-step rules for it are not available yet.
    .title = Computed without steps

core-check = We check the answer: its derivative must be the integrand, { $integrand }.
    .title = Check by differentiating

core-check-reorder = This is the integrand, with its terms in another order.
    .title = This is the integrand

core-check-integrand = This simplifies to the integrand.
    .title = This is the integrand

core-check-common-denominator = We put the fractions over a common denominator and cancel the common factors: this gives { $result }.
    .title = Use a common denominator

simplify = We tidy up the result.
    .title = Simplify

## Routing errors

route-unknown-task = This task is not known. Use "auto", "differentiate", "integrate", "limit", "tangent_line", "normal_line", "implicit_differentiate" or "solve".
route-unsupported = This kind of problem is not supported yet. Write it as a derivative, an integral, a limit or an equation in one unknown, for example d/dx(x^2), ∫ x^2 dx, lim_(x→0) sin(x)/x or 2x+3=7, or choose a task such as "differentiate" or "integrate".
route-integrate-form = Write the expression to integrate, for example x^2, or an integral such as ∫ x^2 dx.
route-limit-form = Write a limit with its variable and point, for example lim_(x→0) sin(x)/x.
route-point-form = Write the point after a comma, as x = a or as (a, b), for example x^2, x=1.
route-line-needs-point = A tangent or normal line needs a point: write the curve, a comma and the point, for example x^2, x=1.
route-point-not-on-curve = The point is not on the curve, so there is no tangent or normal line there.
route-implicit-needs-equation = Implicit differentiation needs an equation in x and y, for example x^2+y^2=25.
route-implicit-variables = Implicit differentiation needs an equation in two variables, x and y.

route-ambiguous-variable = The expression has several variables; we cannot tell which one to differentiate by. Write the derivative explicitly, for example with d/dx.

route-conditions-form = Write one problem, and after it only conditions on its letters, for example \int x^n\,dx,\ n > 0.
route-conditions-task = Conditions after a comma are read for integrals, limits and derivatives only.
route-conditions-variable = The variable of a limit, or of an integral between bounds, has no value of its own. Give conditions on the other letters only.
route-conditions-never = The given conditions exclude each other, or leave single numbers only, so there is nothing to work out.
route-conditions-value = To give a letter a value, write the value in the problem itself, for example \int x^{ "{" }-1{ "}" }\,dx for \int x^n\,dx with n = -1.

route-order-too-high = Derivatives of order higher than 10 are not supported yet.

solve-too-deep = The expression is nested too deeply for the solver.

solve-out-of-memory = Solving this problem needs more memory than the solver may use.

## Routing assumptions

assume-explicit-function = We read the equation as y given as a function of x and find dy/dx.
assume-transform-letter = The usual letter for the result, s for a transform and t for an inverse transform, stands for a number in this problem. So the result is a function of another letter, written in brackets after the transform.
