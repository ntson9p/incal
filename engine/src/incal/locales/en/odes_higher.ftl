# Differential equations of the second and higher order (ADR-0020 §6).

# -- the form of a linear equation
ode-arrange = We bring all terms with { $y } to the left side, the highest derivative first, and the rest to the right side.
    .title = Write the equation in order
ode-arrange-over = We divide the equation by { $factor }.
    .title = Divide the equation
ode-arrange-times = We multiply the equation by { $factor }. Then each derivative has the power of { $x } in front that belongs to its order.
    .title = Multiply the equation

# -- the two parts of the solution
ode-split = The equation is linear. When we subtract two of its solutions, the right side drops out: the difference solves the equation with 0 on the right side. So every solution is \({ $y } = { $y_h } + { $y_p }\), where { $y_p } is one solution of the whole equation and { $y_h } is any solution of { $equation }. We start with { $y_h }.
    .title = Split the solution into two parts
ode-sum = We add the two parts. These are all solutions.
    .title = Add the two parts

# -- the characteristic equation
ode-characteristic = Each derivative of an exponential function is a multiple of it. So we try \({ $y_h } = { $try }\): each derivative brings one factor { $r }. We divide by { $try }, which is never 0. What is left is the characteristic equation.
    .title = Find the characteristic equation
ode-characteristic-powers = In each term the power of { $x } fits the order of the derivative. So we try a power, \({ $y_h } = { $try }\): each term is then a multiple of { $try }. We divide by it, and { $products } is left. We multiply this out.
    .title = Find the characteristic equation
ode-roots = We solve the characteristic equation.
    .title = Solve the characteristic equation
ode-roots-double = We solve the characteristic equation. It is a square, so { $root } is a double root.
    .title = Solve the characteristic equation
ode-roots-one = We solve the characteristic equation. { $root } is its only root, and it counts { $times } times.
    .title = Solve the characteristic equation
ode-roots-repeated = We solve the characteristic equation. The root { $root } counts { $times } times.
    .title = Solve the characteristic equation
ode-roots-complex-pair = The characteristic equation has no real roots. We solve it with complex numbers, where \(i^2 = -1\).
    .title = Solve the characteristic equation
ode-roots-complex = Not all roots of the characteristic equation are real. We solve it with complex numbers, where \(i^2 = -1\).
    .title = Solve the characteristic equation
ode-roots-complex-repeated = We solve the characteristic equation with complex numbers, where \(i^2 = -1\). The root { $root } and the one with the other sign of \(i\) count { $times } times each.
    .title = Solve the characteristic equation
ode-roots-complex-and-repeated = Not all roots of the characteristic equation are real. We solve it with complex numbers, where \(i^2 = -1\). The root { $root } counts { $times } times.
    .title = Solve the characteristic equation
ode-char-factor = We write the left side as a product.
    .title = Factor
ode-char-square = We solve for \({ $r }^2\). The square of { $r } is negative, so the roots are { $root }.
    .title = Take the square root
ode-char-formula = The quadratic formula with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\) gives the roots. The number under the root is \(b^2 - 4ac = { $d }\). It is negative, so \(i\) comes in.
    .title = Use the quadratic formula

# -- the solutions with 0 on the right side
ode-general-part = Each root { $r } gives the solution \(e^{ "{" }{ $r }{ $x }{ "}" }\). The equation is linear with 0 on the right side, so sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-repeated = The root { $r } gives the solution \(e^{ "{" }{ $r }{ $x }{ "}" }\). It counts several times, and each time more gives another solution with one more factor { $x }. Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-complex = A pair of roots \(a \pm bi\) gives the two real solutions \(e^{ "{" }a{ $x }{ "}" }\cos b{ $x }\) and \(e^{ "{" }a{ $x }{ "}" }\sin b{ $x }\), because \(e^{ "{" }(a + bi){ $x }{ "}" } = e^{ "{" }a{ $x }{ "}" }(\cos b{ $x } + i\sin b{ $x })\). Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-mixed = A real root { $r } gives the solution \(e^{ "{" }{ $r }{ $x }{ "}" }\), and a pair \(a \pm bi\) gives \(e^{ "{" }a{ $x }{ "}" }\cos b{ $x }\) and \(e^{ "{" }a{ $x }{ "}" }\sin b{ $x }\). A root that counts several times gives each time another solution with one more factor { $x }. Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions

# -- the same for powers
ode-place = The factor \({ $u }\) of the highest derivative is 0 at some places, and there we cannot divide by it. We look for the solutions with \({ $where }\). There we have \({ $sign }\).
    .title = Choose where to look
ode-first-integral = The equation says that \({ $whole }\): with the product rule, this derivative gives the terms of the equation. We integrate both sides. { $c } can be any number, and an equation of a lower order is left.
    .title = Integrate the whole equation
ode-known-solution = We look for one solution of a simple form first: a polynomial, a power of { $x }, an exponential function. We put \({ $y_1 }\) into the equation, and both sides are 0. So this is a solution.
    .title = Find one solution by trying
ode-known-pair = The factors are polynomials. We look for solutions that are a product of simple functions and a polynomial \(P\): powers from the places where the factor of the highest derivative is 0, an exponential function from large { $x }. The forms \({ $y } = { $form }\) and \({ $y } = { $other }\) fit. We put them into the equation and compare the powers of { $x }, which gives the numbers in the polynomials. Both sides are the same for the two functions, so they are solutions.
    .title = Find two solutions by trying
ode-known-pair-one = The factors are polynomials. We look for solutions that are a product of simple functions and a polynomial \(P\). The form \({ $y } = { $form }\) fits. We put it into the equation and compare the powers of { $x }, which gives the numbers in the polynomial, in two ways. Both sides are the same for the two functions, so they are solutions.
    .title = Find two solutions by trying
ode-known-pair-waves = The factors are polynomials. We look for solutions with a sine and a cosine, because the solutions go up and down for large { $x }. The form \({ $y } = { $form }\) with polynomials \(P\) and \(Q\) fits. We put it into the equation and compare the terms, which gives the numbers in the polynomials, in two ways. Both sides are the same for the two functions, so they are solutions.
    .title = Find two solutions by trying
ode-reduce = For a second solution we try \({ $y } = { $u }{ $y_1 }\). Because { $y_1 } is a solution, the terms with { $u } drop out, and an equation of the first order for { $du } is left. Its solution is \({ $du } = \frac{ "{" }e^{ "{" }-\int p\,d{ $x }{ "}" }{ "}" }{ "{" }y_1^2{ "}" }\), where \(p = { $p }\) is the factor of the first derivative after we divide by the factor of the second one.
    .title = Lower the order with the known solution
ode-second-solution = We integrate, and get \({ $y_2 } = { $u }{ $y_1 }\). A number in front plays no role, so we leave it out.
    .title = Find the second solution
ode-general-part-known = Neither of the two solutions is a multiple of the other one. The equation is linear with 0 on the right side, so sums and multiples of solutions are solutions too. There are two constants, as many as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-powers = Each root { $r } gives a power as a solution. The bars make it one for negative numbers too. The equation is linear with 0 on the right side, so sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-powers-plain = Each root { $r } gives a power as a solution. The equation is linear with 0 on the right side, so sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-powers-repeated = The root { $r } gives a power as a solution. It counts several times, and each time more gives another solution with one more factor { $t }. Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-powers-complex = For a pair of roots \(a \pm bi\) we write the power as \(e^{ "{" }{ $r }{ $t }{ "}" }\). Its real parts are the two solutions: the power with the exponent \(a\), times the cosine or the sine of \(b{ $t }\). Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions
ode-general-part-powers-mixed = A real root gives a power as a solution. A pair of roots \(a \pm bi\) gives the power with the exponent \(a\), times the cosine or the sine of \(b{ $t }\). A root that counts several times gives each time another solution with one more factor { $t }. Sums and multiples of solutions are solutions too. There are as many constants as the order of the equation, so these are all.
    .title = Write down the solutions

# -- undetermined coefficients
ode-rewrite = We write the right side as a sum of terms that we know a solution for.
    .title = Rewrite the right side
ode-rewrite-roots = A root of a root is one root: we multiply the indices.
    .title = Write one root
ode-particular = Now we look for one solution { $y_p } of the whole equation. We choose a form with unknown numbers in it and find the numbers.
    .title = Find one solution
ode-particular-sum = Now we look for one solution { $y_p } of the whole equation. We find a solution for each part of the right side. The equation is linear, so their sum { $sum } is a solution for the whole right side.
    .title = Find one solution
ode-part = We find a solution { $y_p } for the part { $right } of the right side.
    .title = Find a solution for { $right }
ode-guess = Derivatives of { $right } are functions of the same kind. So we look for a solution of this kind, with unknown numbers.
    .title = Choose the form of the solution
ode-guess-constant = The right side is a number. So we look for a solution that is a number.
    .title = Choose the form of the solution
ode-guess-raised = Derivatives of { $right } are functions of the same kind. But a function of this kind already solves the equation with 0 on the right side, so it cannot give { $right }. We multiply by { $power }.
    .title = Choose the form of the solution
ode-guess-rates = We work out the derivatives of { $y_p }.
    .title = Differentiate
ode-put-in = We put { $y_p } and its derivatives into the equation.
    .title = Put them into the equation
ode-compare = Both sides are the same for every { $x } only when the numbers in front of the same functions are the same.
    .title = Compare the numbers
ode-compare-one = Both sides are the same for every { $x } only when the numbers in front of the function are the same.
    .title = Compare the numbers
ode-unknowns = We solve for the unknown numbers.
    .title = Find the numbers
ode-unknowns-pair = The first equation times { $p } minus the second one times { $q } has only { $A } in it. The first one times { $q } plus the second one times { $p } has only { $B } in it.
    .title = Find { $A } and { $B }

# -- variation of parameters
ode-variation = Now we look for one solution { $y_p } of the whole equation. We take the solutions of the equation with 0 on the right side and replace the constants by functions: \({ $y_p } = { $sum }\).
    .title = Find one solution by variation of parameters
ode-leading = We divide by { $factor }, so that the highest derivative has the factor 1.
    .title = Divide the equation
ode-wronskian = We call the solutions { $first } to { $last }. Their Wronskian \({ $W }\) is the determinant with these functions in the first row and their derivatives below.
    .title = Work out the Wronskian
ode-wronskian-two = We take \({ $first }\) and \({ $last }\). Their Wronskian is \({ $W } = y_1y_2' - y_2y_1'\).
    .title = Work out the Wronskian
ode-rates = We ask for \(u_1'y_1 + u_2'y_2 = 0\). Then the equation says \(u_1'y_1' + u_2'y_2' = { $f }\). These two equations give \(u_1' = -\frac{ "{" }y_2 \cdot { $f }{ "}" }{ "{" }{ $W }{ "}" }\) and \(u_2' = \frac{ "{" }y_1 \cdot { $f }{ "}" }{ "{" }{ $W }{ "}" }\).
    .title = Find the derivatives of the new functions
ode-rates-many = We ask that the terms with the derivatives of the new functions add up to 0 in all lower derivatives of { $y_p }. Then the equation says that they add up to { $f } in the last one. Cramer's rule solves this system.
    .title = Find the derivatives of the new functions
ode-rate-integrals = We integrate. We need only one solution, so we leave out the constants.
    .title = Integrate

# -- a new function, a new variable
ode-new-function = We take the term with the first derivative out. With the factor 1 in front of the highest derivative, the first one has the factor { $p }. So we put { $named } with \({ $factor } = e^{ "{" }-\frac{ "{" }1{ "}" }{ "{" }2{ "}" }\int { $p }\,dx{ "}" }\). Then the terms with the first derivative of { $v } cancel, and the equation for { $v } is simple.
    .title = Put in a new function
ode-substitute-function = The square of { $slope } has the factor { $factor } when the equation is solved for the second derivative. For a new unknown { $named } this term goes away: \({ $du } = { $rate } \cdot { $slope }\), and { $ddu } follows with the product rule. We put them in and get an equation that is linear in { $u }.
    .title = Put in a new unknown
ode-values-for = For \({ $psi }\) the given values { $given } say { $values }.
    .title = Carry the given values over
ode-turn = Where { $slope } is 0, the solution can turn round, and then { $slope } has the other sign. So we solve the equation for both signs at once.
    .title = Allow both signs
ode-back-solved = We put \({ $u } = { $psi }\) in again and solve for { $y }.
    .title = Go back to { $y }
ode-new-variable = When the highest derivative has the factor 1, the function { $y } has the factor { $q }. A new variable whose derivative is the square root of this, up to a number, can make all factors constant. So we take { $named }, with the derivative { $rate }. By the chain rule \({ $slope } = { $rate } \cdot { $dt }\), and the second derivative follows with the product rule. We put them in and divide by { $scale }.
    .title = Put in a new variable
ode-new-variable-plain = When the highest derivative has the factor 1, the function { $y } has the factor { $q }. A new variable whose derivative is the square root of this, up to a number, can make all factors constant. So we take { $named }, with the derivative { $rate }. By the chain rule \({ $slope } = { $rate } \cdot { $dt }\), and the second derivative follows with the product rule. We put them in.
    .title = Put in a new variable
ode-back-function = We put the solution { $v } into { $named }.
    .title = Go back to { $y }
ode-back-variable = We put { $named } in again.
    .title = Go back to { $x }

# -- lower orders
ode-integrate-once = We integrate both sides. { $c } can be any number.
    .title = Integrate to get { $left }
ode-integrate-again = We integrate again. The constants are integrated too, and { $c } can be any number.
    .title = Integrate to get { $left }
ode-rename = A constant divided by a number is again any number, so we keep its name.
    .title = Simplify the constants
ode-rename-square = We complete the square, so that { $y } stands in one place only. A number that is added to { $c } or divides it gives any number again, so we keep its name.
    .title = Complete the square
ode-rename-tangent = We use { $formula }. The tangent of a constant is any number, so we call it { $c } again. Where it has no value, the last form is left.
    .title = Write the tangent of the sum without arctan
ode-lower = There is no { $y } in the equation, only its derivatives. So we put \({ $v } = { $slope }\). Then \({ $dv } = { $next }\), and the equation for { $v } has a lower order.
    .title = Put { $v } for { $slope }
ode-lower-in-function = There is no { $x } in the equation. So we look at the derivative as a function of { $y }: \({ $slope } = { $v }({ $y })\). By the chain rule \({ $second } = { $rate } \cdot { $slope } = { $v }{ $rate }\). This gives an equation of the first order for { $v }.
    .title = Put { $v } for { $slope }
ode-lower-ratio = Every term has the same number of factors { $y }, { $slope } and { $second }. So we put \({ $v } = { $ratio }\). Then \({ $slope } = { $first_form }\) and \({ $second } = { $second_form }\). Now { $y } is a factor of every term, and we divide by its power. The equation for { $v } is of the first order. The function \({ $y } = 0\) is a solution as well.
    .title = Put { $v } for { $ratio }
ode-again = We solve this equation for { $y } on its own.
    .title = Solve the equation for { $y }
ode-collect = The solutions are those of all cases.
    .title = Put the cases together
ode-collect-only = We put the solutions into the given equation: { $wrong } does not solve it. It came in because we divided by { $slope }, which is 0 there.
    .title = Leave out what is no solution
ode-rename-all = A constant times a number is again any number, so we keep its name.
    .title = Simplify the constants
ode-rename-grouped = We take each constant out of its terms.
    .title = Put the terms with the same constant together
ode-constant-zero = In the integral we divide by { $c }. So we look at \({ $c } = 0\) on its own.
    .title = Look at { $c } = 0 on its own
ode-constant-positive = The number under the root cannot be negative, so { $c } is positive. We write \({ $c }^2\) for it.
    .title = { $c } is positive
ode-constant-sign = The integral depends on the sign of { $c }. So we write \({ $c }^2\) for a positive number, 0, and \(-{ $c }^2\) for a negative number.
    .title = Distinguish the sign of { $c }

# -- given values
ode-rest = We try the constant { $solution }. Its derivatives are 0, so the equation becomes { $there }, which is true. The constant has the given values { $given } too.
    .title = See that a constant is the solution
ode-start-part-of = The solution with the given values is one of these. We look at { $part }.
    .title = Choose the solution
ode-general-rates = The values are given for a derivative too. So we differentiate the solutions.
    .title = Differentiate the solutions
ode-start-system = We put the given values { $given } into the formulas.
    .title = Use the given values
ode-start-constants = We solve for the constants.
    .title = Find the constants
ode-start-constants-free = We solve for the constants. The equations do not fix all of them.
    .title = Find the constants
ode-start-all = We put the constants into the solution.
    .title = Write down the solution
ode-start-impossible = These equations contradict each other: no constants solve all of them. So no solution has the values { $given }.
    .title = See that there is no solution

# -- the answer
ode-several-constants = { $constants } are any numbers.
ode-several-with-values = More than one solution can have the given values: at some place the equation does not say what the highest derivative of { $y } is, or this value does not change smoothly with { $y } and its derivatives. Solutions can be joined there.
