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
route-ode-integral = The integral of an unknown function must go from 0 to the variable, for example \(\int_0^t y(\tau)\,d\tau\).
route-ode-count = Each unknown function needs one differential equation: one for y, two for x and y.
route-ode-system = Systems of more than two differential equations are not supported yet.
route-ode-order = Differential equations of order higher than 10 are not supported yet.
route-ode-place = The values of a differential equation are given at numbers, for example y(0)=1.
route-ode-value-order = A value is given for a derivative that is higher than the highest one in the equation.
route-ode-twice = A value is given twice.

# -- readings
assume-ode-function = We read y as a function, because the equation has a derivative of an expression with y in it.

# -- what the pipeline says
ode-no-formula = We do not find a formula for the solutions of this differential equation. Many differential equations do not have one.
ode-values-not-used = The solutions are { $solutions }. But we do not find the one with { $given }.
ode-any-constant = { $constant } is any number.
ode-values-apart = The solution with { $first } holds only for { $where }, and the other value is given outside of this interval.
ode-one-constant = { $constant } is any number. A starting value would fix it.

# -- reading the equation
ode-solve-slope = We solve the equation for { $slope }.
    .title = Solve for { $slope }
ode-front = For { $solutions } the factor of the derivative is 0, and so is the rest of the equation. So this is a solution. We set it aside, because next we divide by this factor.
    .title = Look where the factor of the derivative is 0
ode-factor = We write the right side as a product: one factor has only { $x } in it, the other only { $y }.
    .title = Write the right side as a product
ode-factor-root = We look at { $where }. There the root is a product of a root with { $x } and a root with { $y }.
    .title = Split the root

# -- direct integration
ode-integrate = There is no { $y } on the right side, so { $y } is an antiderivative of it.
    .title = Integrate the right side
ode-integrated = We work out the integral. { $c } can be any number.
    .title = Work out the integral
ode-zero-slope = The derivative is 0 everywhere, so { $y } is constant. { $c } can be any number.
    .title = Integrate the right side

# -- separable equations
ode-constant = For { $k } the right side is 0, whatever { $x } is. A constant has the derivative 0, so this constant is a solution: { $solutions }. We set it aside, because next we divide by the part with { $y }.
    .title = Find the constant solution
ode-constants = For { $k } the right side is 0, whatever { $x } is. A constant has the derivative 0, so these constants are solutions: { $solutions }. We set them aside, because next we divide by the part with { $y }.
    .title = Find the constant solutions
ode-separate = We bring everything with { $y } to the side of the derivative, and everything with { $x } to the other side.
    .title = Separate the variables
ode-integrate-both = We integrate both sides. On the left side { $y } is now the variable, because the derivative of { $y } times \(d{ $x }\) is \(d{ $y }\).
    .title = Integrate both sides
ode-integrated-both = We work out both integrals. One constant { $c } is enough for the two sides.
    .title = Work out the integrals

# -- from a relation to a formula
ode-solve-scale = We divide by the number on the left side.
    .title = Simplify
ode-solve-scale-constant = We bring the numbers to the right side. { $c } times a number, or plus a number, is again any number, so we keep the name { $c }.
    .title = Simplify
ode-solve-y = We solve for { $y }.
    .title = Solve for { $y }
ode-solve-y-constant = We solve for { $y }. { $c } times a number, or plus a number, is again any number, so we keep the name { $c }.
    .title = Solve for { $y }
ode-solve-invert = We take the reciprocal of both sides.
    .title = Take the reciprocal
ode-solve-invert-constant = We take the reciprocal of both sides. { $c } times a number, or plus a number, is again any number, so we keep the name { $c }.
    .title = Take the reciprocal
ode-solve-logs = We write the logarithms as one, with \(\ln a + \ln b = \ln(ab)\) and \(\ln a - \ln b = \ln\frac{ "{" }a{ "}" }{ "{" }b{ "}" }\). If we multiply the equation by a number for this, { $c } takes it up.
    .title = Combine the logarithms
ode-solve-ln = We take \(e\) to the power of both sides: { $between }. Without the absolute value, the factor is \(\pm e^{ "{" }{ $c }{ "}" }\). This can be any number except 0. We call it { $c } again.
    .title = Undo the logarithm
ode-solve-ln-back = We take \(e\) to the power of both sides: { $between }. Without the absolute value, the factor is \(\pm e^{ "{" }{ $c }{ "}" }\). This can be any number except 0. We call it { $c } again. With \({ $c } = 0\) we get back { $back }, which we had set aside. So { $c } can be any number.
    .title = Undo the logarithm
ode-solve-ln-positive = We take \(e\) to the power of both sides: { $between }. The factor \(e^{ "{" }{ $c }{ "}" }\) is a positive number. We call it { $c } again.
    .title = Undo the logarithm
ode-solve-exp = We take \(e\) to the power of both sides.
    .title = Undo the logarithm
ode-solve-exp-signs = We take \(e\) to the power of both sides. Without the absolute value there are two signs.
    .title = Undo the logarithm
ode-solve-take-ln = We take the logarithm of both sides.
    .title = Take the logarithm
ode-solve-complete-square = We complete the square, so that { $y } stands in one place only. { $c } takes up the numbers.
    .title = Complete the square
ode-solve-over-root = We square both sides and solve for the square: \({ $square }\). Before we square, { $y } has the same sign as the right side, so there is only one root.
    .title = Solve for { $y }
ode-solve-square-root = We take the square root of both sides. Both signs are possible.
    .title = Take the square root
ode-solve-even-root = We take the root of degree { $n } of both sides. Both signs are possible.
    .title = Take the root
ode-solve-root = We take the root of degree { $n } of both sides. { $n } is odd, so there is only one.
    .title = Take the root
ode-solve-raise = We raise both sides to the power { $n }.
    .title = Undo the root
ode-solve-raise-where = We raise both sides to the power { $n }. The left side was not negative, so the right side was not either: { $where }.
    .title = Undo the root
ode-solve-power = We raise both sides to the power { $n }. The left side was not negative, so the right side was not either: { $where }.
    .title = Undo the power
ode-solve-power-signs = We raise both sides to the power { $n }. Both signs are possible.
    .title = Undo the power
ode-solve-sinh = We know this logarithm: up to a number, which { $c } takes up, it is the inverse function of \(\sinh\). So we take \(\sinh\) of both sides.
    .title = Undo the logarithm
ode-solve-inverse = We take { $g } of both sides, which undoes { $f }.
    .title = Undo the inverse function
ode-solve-inverse-where = We take { $g } of both sides, which undoes { $f }. The inverse function has only some values, so this holds for { $where }.
    .title = Undo the inverse function
ode-together = The answer has every solution, also the one that we had set aside: { $others }.
    .title = Write down all solutions
ode-together-flat = On { $others } the factor of { $rate } is 0. So we have to look at this case on its own. It solves the equation too.
    .title = Add the constant solution

# -- linear equations
ode-standard = We bring the terms with { $y } to the left side and divide by the factor of { $slope }.
    .title = Write the equation in standard form
ode-factor-of-integration = The equation is linear: \({ $y }\) and its derivative occur only to the first power. The factor of { $y } is { $p }. We work out the integrating factor \({ $mu } = e^{ "{" }{ $integral }{ "}" } = e^{ "{" }{ $exponent }{ "}" }\); the constant and the sign of { $mu } do not matter.
    .title = Find the integrating factor
ode-factor-of-integration-positive = The equation is linear: \({ $y }\) and its derivative occur only to the first power. The factor of { $y } is { $p }. The equation has values only for \({ $x } > 0\), so \(\left|{ $x }\right| = { $x }\). We work out the integrating factor \({ $mu } = e^{ "{" }{ $integral }{ "}" } = e^{ "{" }{ $exponent }{ "}" }\); the constant does not matter.
    .title = Find the integrating factor
ode-multiply = We multiply the equation by { $mu }. By the product rule, the left side is now the derivative of { $left }.
    .title = Multiply by the integrating factor
ode-product-rule = By the product rule, the left side is already the derivative of { $left }.
    .title = Read the left side as a derivative
ode-integrate-product = We integrate both sides. { $c } can be any number.
    .title = Integrate both sides
ode-divide = We divide by { $factor }.
    .title = Solve for { $y }

# -- exact equations
ode-exact-form = We bring everything to one side.
    .title = Write the equation with 0 on the right side
ode-exact-form-times = We multiply by { $factor } and bring everything to one side.
    .title = Write the equation without a fraction and with 0 on the right side
ode-exact-test = We call the part without the derivative \(M = { $m }\) and the factor of the derivative \(N = { $n }\). The derivative of \(M\) for { $y } and the derivative of \(N\) for { $x } are the same: { $both }. So the equation is exact: there is a function \(F({ $x }, { $y })\) with the derivatives \(M\) for { $x } and \(N\) for { $y }.
    .title = Check that the equation is exact
ode-exact-factor-x = The derivative of \(M\) for { $y } and the derivative of \(N\) for { $x } are not the same, so the equation is not exact. But their difference divided by \(N\), { $of }, depends on { $v } only. So \({ $mu } = e^{ "{" }{ $integral }{ "}" }\) makes the equation exact.
    .title = Find an integrating factor
ode-exact-factor-y = The derivative of \(M\) for { $y } and the derivative of \(N\) for { $x } are not the same, so the equation is not exact. But the second minus the first, divided by \(M\), { $of }, depends on { $v } only. So \({ $mu } = e^{ "{" }{ $integral }{ "}" }\) makes the equation exact.
    .title = Find an integrating factor
ode-exact-factor-powers = The equation is not exact, but \(M\) and \(N\) are sums of powers of { $x } and { $y }. So we look for a factor \({ $mu } = { $x }^a { $y }^b\). We compare the coefficients in the derivative of \({ $mu }M\) for { $y } and in the derivative of \({ $mu }N\) for { $x }. They are the same for \(a = { $a }\) and \(b = { $b }\).
    .title = Find an integrating factor
ode-exact-factor-circle = The equation is not exact. But \(\frac{ "{" }x\,dy - y\,dx{ "}" }{ "{" }x^2 + y^2{ "}" }\) is the differential of \(\arctan\frac{ "{" }y{ "}" }{ "{" }x{ "}" }\). So we try the factor \({ $mu } = \frac{ "{" }1{ "}" }{ "{" }{ $square }{ "}" }\), and the equation becomes exact.
    .title = Find an integrating factor
ode-exact-multiply = We multiply the equation by { $mu }.
    .title = Multiply by the integrating factor
ode-exact-integrate = The derivative of { $f } for { $v } is { $one }. We integrate this for { $v }. The other letter { $w } is a number for this, so the constant can depend on it: { $g }.
    .title = Integrate for { $v }
ode-exact-compare = The derivative of { $f } for { $w } has to be { $two }.
    .title = Compare the derivative for { $w }
ode-exact-rest = We solve for the derivative of { $g }. { $v } drops out.
    .title = Solve for the derivative of { $g }
ode-exact-integrate-rest = We integrate for { $w }. Any constant will do, so we take 0.
    .title = Find { $g }
ode-exact-function = We put { $g } in.
    .title = Write down { $f }
ode-exact-relation = Along a solution, the derivative of { $f } is 0, so { $f } is constant there.
    .title = Write down the solutions
ode-solve-x = The other letter, { $x }, is easy to free, so we solve for it.
    .title = Solve for { $x }

# -- substitutions
ode-bernoulli-form = We write the equation as \({ $y }' + P({ $x }){ $y } = Q({ $x }){ $y }^n\).
    .title = Recognise a Bernoulli equation
ode-aside = We can check at once that { $solutions } is a solution. We set it aside, because next we divide by a power of { $y }.
    .title = Find the constant solution
ode-bernoulli = This is a Bernoulli equation with \(n = { $n }\). We divide it by { $power } and put \({ $u } = { $psi }\). Then { $du } is { $m } times the derivative of { $y } divided by { $power }. We multiply by { $m }, and the equation for { $u } is linear.
    .title = Substitute \({ $u } = { $psi }\)
ode-homogeneous = The right side depends only on the quotient \({ $psi }\). So we put \({ $y } = { $back }\). By the product rule, the derivative of { $y } is { $u } plus { $front } times { $du }.
    .title = Substitute \({ $u } = { $psi }\)
ode-shifted = The two lines on the right side meet where \({ $x } = { $h }\) and \({ $y } = { $k }\). Measured from this point, the right side depends only on a quotient. So we put \({ $y } = { $back }\). Then the derivative of { $y } is { $u } plus { $front } times { $du }.
    .title = Substitute \({ $u } = { $psi }\)
ode-line = On the right side, { $x } and { $y } occur only together, in \({ $psi }\). So we put \({ $u } = { $psi }\). Then \({ $du } = { $rate }\), and we put in the right side of the equation.
    .title = Substitute \({ $u } = { $psi }\)
ode-combination = We put \({ $u } = { $psi }\). By the chain rule, \({ $du } = { $rate }\). When we put in the derivative of { $y } from the equation, only { $x } and { $u } are left on the right side.
    .title = Substitute \({ $u } = { $psi }\)
ode-riccati-one = This is a Riccati equation: the right side is a polynomial of degree 2 in { $y }. One solution is found by trying simple functions. We put { $solution } into the equation, and it holds.
    .title = Find one solution
ode-riccati = From one solution we get the others with { $back }. The terms without { $u } cancel, and the equation for { $u } is linear.
    .title = Substitute { $back }
ode-inner = We solve this equation for { $u } on its own.
    .title = Solve the equation for { $u }
ode-inner-linear = We solve this linear equation for { $u } on its own.
    .title = Solve the equation for { $u }
ode-back = We put \({ $u } = { $psi }\) in again.
    .title = Go back to { $y }
ode-solve-clear = We divide by the factor of { $c } and simplify.
    .title = Write the relation with { $x } and { $y }
ode-solve-gather = We bring the terms with { $x } to the left side and combine them.
    .title = Collect the terms
ode-solve-join-logs = We bring the logarithm of { $front } to the left side and put the two logarithms together.
    .title = Combine the logarithms

# -- equations that are not linear in y'
ode-clairaut-form = We solve the equation for { $y }.
    .title = Write the equation in Clairaut's form
ode-clairaut = This is Clairaut's equation. We differentiate it, and { $slope } cancels on both sides: one factor of what is left is the second derivative. When it is 0, { $slope } is a constant { $c }, and we put { $c } for { $slope } in the equation. The solutions are lines.
    .title = Find the lines
ode-envelope = The other factor is 0 when { $where }. We solve this for the derivative and put it into the equation. This gives one more solution, a curve that touches all the lines.
    .title = Find the curve that the lines touch
ode-slopes = The equation has degree 2 in { $slope }. We solve it for { $slope }. Each of the two values gives an equation of its own.
    .title = Solve for { $slope }
ode-slopes-one = We solve the equation for { $slope }. There is one real value.
    .title = Solve for { $slope }
ode-slopes-several = We solve the equation for { $slope }. Each of the values gives an equation of its own.
    .title = Solve for { $slope }
ode-slopes-factors = The left side is a product. It is 0 when one of its factors is 0, so each factor gives an equation of its own.
    .title = Set each factor to 0
ode-both-signs = We put \({ $put }\). Because \(\cosh^2 u - 1 = \sinh^2 u\), the root disappears, and the equation becomes \(u' = \pm { $rate }\). The sign of \(u\) does not matter, because \(\cosh(-u) = \cosh u\). So one of the two is enough.
    .title = Solve for both signs at once
ode-both-signs-sinh = We put \({ $put }\). Because \(1 + \sinh^2 u = \cosh^2 u\), the root disappears, and the equation becomes \(u' = \pm { $rate }\). The sign of \(u\) does not matter, because \(\sinh^2 u\) is even. So one of the two is enough.
    .title = Solve for both signs at once
ode-both-signs-cosh = We put \({ $put }\). Because \(\cosh^2 u - 1 = \sinh^2 u\), the root disappears, and the equation becomes \(u' = \pm { $rate }\). The sign of \(u\) does not matter, because \(\cosh^2 u\) is even. So one of the two is enough.
    .title = Solve for both signs at once
ode-both-signs-cos = We put \({ $put }\). Because \(\frac{ "{" }1{ "}" }{ "{" }\cos^2 u{ "}" } - 1 = \tan^2 u\), the root disappears, and the equation becomes \(u' = \pm { $rate }\). The sign of \(u\) does not matter, because \(\cos^2 u\) is even. So one of the two is enough.
    .title = Solve for both signs at once
ode-both-signs-two = We put \({ $put }\), and \({ $other }\) for the other sign. Because \(1 + \sinh^2 u = \cosh^2 u\), the root disappears in both cases, and the equation becomes \(u' = \pm { $rate }\). The sign of \(u\) does not matter, because \(\sinh^2 u\) and \(\cosh^2 u\) are even. So one of the two signs is enough.
    .title = Solve for both signs at once
ode-both-signs-none = The expression under the root is negative for every \(y \ne 0\). So only \(y = 0\) is left.
    .title = Only y = 0 is possible
ode-both-signs-power = We put \({ $put }\). Then the equation becomes \(u' = \pm 1\), so \(u = C \pm x\). The sign of \(u\) does not matter, because \(u^2\) is even. So one of the two is enough.
    .title = Solve for both signs at once
ode-case = We solve { $slope } on its own.
    .title = Solve { $slope }
ode-cases = The solutions of the equation are those of both cases.
    .title = Put the cases together
ode-cases-same = The formula of one case also has the solutions of the other case.
    .title = Put the cases together

# -- starting values
ode-start-part = The solution with { $given } is one of these. We look at { $part }.
    .title = Choose the solution
ode-start-sign = We look for the solution with { $given }. Here the value of { $y } can only be { $part } with this sign.
    .title = Choose the sign
ode-start-put = We put \({ $x } = { $at }\) and \({ $y } = { $value }\) into the solution.
    .title = Use the starting value { $given }
ode-start-constant = We solve this for { $c }.
    .title = Find { $c }
ode-start-constant-is = So { $c } is { $value }.
    .title = Find { $c }
ode-start-solution = We put \({ $c } = { $value }\) into the solution.
    .title = Write down the solution with the starting value
ode-start-any = This is true for every value of { $c }. So each of these solutions has the starting value.
    .title = Look at the constant
ode-start-several = Each of these solutions has the starting value.
    .title = Put the solutions together
ode-letter-value = The other value is given to find { $k }. We solve this for { $k }.
    .title = Find { $k }
ode-letter-solution = We put \({ $k } = { $value }\) into the solution.
    .title = Write down the solution with both values
ode-start-contradiction = This gives { $false }, which is false. The solution with { $first } is the only one, and it does not have the value { $given }. So no solution has both values.
    .title = Compare the two values
ode-start-interval = The formula, its derivative and the equation have values for { $where }. This is the largest such interval with \({ $x } = { $at }\) in it.
    .title = Find where the solution holds
ode-start-needs = The formula holds from \({ $x } = { $at }\) on to both sides as long as { $where }.
    .title = Find where the solution holds
ode-start-bars = For { $where } the sign of \({ $u }\) does not change. So we can write the formula without \({ $bars }\).
    .title = Leave out the absolute value
ode-start-edge = At \({ $x } = { $at }\) the equation has no value. The formula solves it for { $where }, and it goes to the given value at \({ $x } = { $at }\).
    .title = Find where the solution holds
ode-start-side = This formula solves the equation only for { $where }. On the other side of \({ $x } = { $at }\) it does not.
    .title = Find where the solution holds
ode-start-none = We put \({ $x } = { $at }\) and \({ $y } = { $value }\) into the equation. This gives { $false }, which is false for every slope. So no solution has the value { $given }.
    .title = Try the starting value
ode-start-no-value = At { $given } a part of the equation has no value: { $part }. So no solution can start there.
    .title = Try the starting value
ode-start-at-edge = The equation has no value at the starting place. The solution has the given value there, and it solves the equation next to this place.
ode-start-singular = At { $given } a part of the equation has no value: { $part }. So the equation does not say which solution starts there, and we do not find one.
ode-several-solutions = More than one solution can have the starting value here: the theorem that there is only one needs a slope that changes smoothly with { $y }, and at this point it does not. Solutions can also be joined at this point.
ode-own-root = The left side is { $w } plus a root. Times { $w } minus the root it gives a term without a root, so we know { $w } minus the root as well. Half of the sum is { $w }. We get { $curve }, and with both signs of the root this family has all solutions of the two cases.
    .title = Solve for { $y }

# Answers with the slope as a parameter
ode-with-parameter = { $p } is the slope { $slope }: each value of { $p } gives one point of a solution.
ode-parameter = We write { $p } for the slope { $slope } and solve the equation for { $w }.
    .title = Take the slope as a parameter
ode-parameter-rate = We differentiate both sides with respect to { $v }. The left side becomes { $slope }, which is { $p }.
    .title = Differentiate the equation
ode-parameter-by-y = We differentiate both sides with respect to { $v }. The left side becomes 1 divided by the slope { $p }.
    .title = Differentiate the equation
ode-parameter-turned = We solve this for the derivative and turn it over. Now { $v } is a function of { $p }.
    .title = An equation for { $v } as a function of { $p }
ode-parameter-solve = We solve this equation for { $u } on its own.
    .title = Solve the equation for { $u }
ode-parameter-back = We put { $u } into the equation for { $w }. Each value of { $p } now gives one point of a solution, the point where its slope is { $p }.
    .title = Both coordinates
ode-parameter-lines = We divided by an expression that is 0 when { $where }. Such a slope does not change, so it gives a line.
    .title = Solutions with a constant slope
