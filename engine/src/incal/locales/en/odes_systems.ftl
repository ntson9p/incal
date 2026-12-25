# Systems of two linear differential equations (P5.12, ADR-0020).

ode-system-nonlinear = In this system the functions and their derivatives are multiplied with each other, or stand inside of other functions. Such systems usually have no formula for all solutions. With starting values at one place, such as x(0) = 1 and y(0) = 2, we look for the first terms of the solution and for decimal values.
ode-system-dependent = The two equations of this system are not independent: one follows from the other. So one of the functions can be chosen freely, and there is no formula for all solutions.
ode-system-free = The two equations of this system say nothing about { $v } alone. So { $v } can be chosen freely, and there is no formula for all solutions.

# -- two equations
ode-system-differentiate = We differentiate the equation, so that it has { $top } in it like the other one.
    .title = Differentiate the equation
ode-system-differentiate-more = We differentiate the equation { $times } times, so that it has { $top } in it like the other one.
    .title = Differentiate the equation
ode-system-subtract = Both equations have the same term with { $top }. So we subtract one from the other, and { $top } cancels.
    .title = Subtract the equations
ode-system-add = The terms with { $top } differ only in the sign. So we add the equations, and { $top } cancels.
    .title = Add the equations
ode-system-combine = We multiply \({ $one }\) by { $p } and \({ $two }\) by { $r }. Then both have the same term with { $top }. So we subtract one from the other, and { $top } cancels.
    .title = Combine the equations
ode-system-combine-add = We multiply \({ $one }\) by { $p } and \({ $two }\) by { $r }. Then the terms with { $top } differ only in the sign. So we add the equations, and { $top } cancels.
    .title = Combine the equations
ode-system-combine-one = We multiply \({ $one }\) by { $p }. Then both equations have the same term with { $top }. So we subtract one from the other, and { $top } cancels.
    .title = Combine the equations
ode-system-combine-one-add = We multiply \({ $one }\) by { $p }. Then the terms with { $top } differ only in the sign. So we add the equations, and { $top } cancels.
    .title = Combine the equations
ode-system-nothing = All terms with { $u } cancel.
    .title = Work out both sides
ode-system-contradiction = This is false: \({ $statement }\) does not hold on any interval. It follows from the two equations, so they contradict each other. The system has no solution.
    .title = See that there is no solution

# -- one function by the other one
ode-system-express = This equation has { $v } without a derivative. So we can solve it for { $v }.
    .title = Solve for { $v }
ode-system-rate = The other equation has a derivative of { $v } in it. So we differentiate.
    .title = Differentiate { $v }
ode-system-put = We put this into the other equation. Then { $u } is the only unknown function in it.
    .title = Put { $v } into the other equation
ode-system-arrange = We bring all terms with { $u } to the left side, the highest derivative first, and the rest to the right side.
    .title = Write the equation in order
ode-system-arrange-times = We bring all terms with { $u } to the left side, the highest derivative first, and the rest to the right side. Then we multiply the equation by { $factor }.
    .title = Write the equation in order

# -- equations for one function
ode-system-solve = { $u } is the only unknown function in this equation. So we solve it on its own.
    .title = Solve the equation for { $u }
ode-system-solve-next = { $constants } is a fixed number here, so { $u } is the only unknown function in this equation. We solve it on its own.
    .title = Solve the equation for { $u }
ode-system-solve-next-several = { $constants } are fixed numbers here, so { $u } is the only unknown function in this equation. We solve it on its own.
    .title = Solve the equation for { $u }
ode-system-solve-values = { $u } is the only unknown function in this equation. So we solve it on its own, with { $given }.
    .title = Solve the equation for { $u }
ode-system-rest = We try the constants { $solution }. Their derivatives are 0, so the equations become { $there }, which is true. These constants are the starting values, and no other solution has them.
    .title = See that both functions stay at their starting values
ode-system-rest-one = We try the constant { $solution }. Its derivatives are 0, so this equation becomes { $there }, which is true for every { $u }. The constant is the starting value of { $v }. So { $v } does not change.
    .title = See that { $v } stays at its starting value
ode-system-direct = This equation has no derivatives, so it says what { $u } is.
    .title = Solve for { $u }
ode-system-rates = For the other function we also need derivatives of { $u }. So we differentiate.
    .title = Differentiate { $u }
ode-system-put-known = We put the formula for { $u } into the other equation. Then { $v } is the only unknown function in it.
    .title = Put { $u } into the other equation
ode-system-other = We put the formula for { $u } in. This gives { $v } without new constants.
    .title = Find { $v }
ode-system-other-rates = We put the formulas for { $u } and its derivatives in. This gives { $v } without new constants.
    .title = Find { $v }
ode-system-together = Each choice of the constants gives one solution, a pair of functions, and there are no others.
    .title = Write down the solutions
ode-system-together-values = Together the two functions solve the system and have the given values. No other solution has them.
    .title = Write down the solution

# -- given values
ode-system-start-all = We put the constants into both formulas.
    .title = Write down the solution
ode-system-interval = The formulas, their derivatives and the equations have values for { $where }. This is the largest such interval with \({ $x } = { $at }\) in it.
    .title = Find where the solution holds
ode-system-bars = For { $where } the sign of \({ $u }\) does not change. So we can write the formulas without \({ $bars }\).
    .title = Leave out the absolute value
