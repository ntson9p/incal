# Differential equations (ADR-0020).

# -- what the input can be
route-ode-form = Write a differential equation and the values given for it, for example y'=2xy,\ y(0)=1.
route-ode-calculus = Differential equations with integrals, limits or sums in them are not supported yet.
route-ode-real = Differential equations with complex numbers are not supported yet.
route-ode-partial = Equations with partial derivatives are not supported yet.
route-ode-variable = All functions of a differential equation have the same variable.
route-ode-unknown = One of the functions is not known. Write the function itself, for example \(x^2\) in place of \(P(x)\).
route-ode-delay = Equations with the value of a function at another point, such as \(y(x-1)\), are not supported yet.
route-ode-letter = The function and a number are written with the same letter. Use another letter for one of them.
route-ode-count = Each unknown function needs one differential equation: one for y, two for x and y.
route-ode-system = Systems of more than two differential equations are not supported yet.
route-ode-order = Differential equations of order higher than 10 are not supported yet.
route-ode-place = The values of a differential equation are given at numbers, for example y(0)=1.
route-ode-value-order = A value is given for a derivative that is higher than the highest one in the equation.
route-ode-twice = A value is given twice.

# -- readings
assume-ode-function = We read y as a function, because the equation has a derivative of an expression with y in it.

# -- what the pipeline says
ode-not-yet = This is a differential equation. We cannot solve differential equations yet.
ode-system-not-yet = This is a system of differential equations. We cannot solve differential equations yet.
