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

## Powers and roots (x^n = k)

eq-root-zero = A power is 0 only when its base is 0.
    .title = Take the root

eq-root-negative = An even power of a real number is never negative, so \({ $power } = { $k }\) has no real solution.
    .title = No real solution

eq-square-root = The numbers whose square is \({ $k }\) are \({ $root }\) and \(-{ $root }\).
    .title = Take the square root

eq-even-root = The real numbers whose { $n }th power is \({ $k }\) are \({ $root }\) and \(-{ $root }\).
    .title = Take the { $n }th root

eq-cube-root = Every real number has exactly one real cube root, so \({ $x } = { $root }\).
    .title = Take the cube root

eq-odd-root = An odd power takes each real value exactly once, so \({ $x } = { $root }\).
    .title = Take the { $n }th root

## Polynomial equations

eq-factor-out = Every term has the factor { $factor }, so we take it out.
    .title = Take out { $factor }

eq-factor-root = We try the divisors of the constant term \({ $constant }\): the left side is 0 at \({ $x } = { $root }\), so { $factor } is a factor. Dividing by it leaves { $quotient }.
    .title = Take out the factor { $factor }

eq-factor-root-rational = By the rational root theorem, a rational root is \(\pm p/q\) with \(p\) dividing the constant term \({ $constant }\) and \(q\) dividing the leading coefficient \({ $leading }\). The left side is 0 at \({ $x } = { $root }\), so { $factor } is a factor. Dividing by it leaves { $quotient }.
    .title = Take out the factor { $factor }

eq-factor-sum-product = We look for two numbers whose product is \({ $product }\) and whose sum is \({ $sum }\): \({ $p }\) and \({ $q }\). So \({ $poly } = { $factored }\).
    .title = Factor { $poly }

eq-factor-sum-product-square = This is a quadratic in { $u }. We look for two numbers whose product is \({ $product }\) and whose sum is \({ $sum }\): \({ $p }\) and \({ $q }\). So \({ $poly } = { $factored }\).
    .title = Factor { $poly }

eq-factor-ac = We look for two numbers whose product is \(ac = { $product }\) and whose sum is \(b = { $sum }\): \({ $p }\) and \({ $q }\). Splitting the middle term with them and grouping gives \({ $poly } = { $factored }\).
    .title = Factor { $poly }

eq-factor-ac-square = This is a quadratic in { $u }. We look for two numbers whose product is \(ac = { $product }\) and whose sum is \(b = { $sum }\): \({ $p }\) and \({ $q }\). Splitting the middle term with them and grouping gives \({ $poly } = { $factored }\).
    .title = Factor { $poly }

eq-zero-product = A product is 0 exactly when one of its factors is 0.
    .title = Set each factor equal to 0

eq-zero-power = A power is 0 exactly when its base is 0.
    .title = Set the base equal to 0

eq-solve-each = We solve each equation on its own; the solutions are those of all of them together.
    .title = Solve each equation

eq-same-solutions = Some of the equations have the same solution; we list it once.
    .title = List each solution once

eq-quadratic-formula = The quadratic does not factor over the rational numbers, so we use the quadratic formula \({ $x } = {"\\frac{-b \\pm \\sqrt{b^2 - 4ac}}{2a}"}\) with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\). The discriminant \(b^2 - 4ac = { $d }\) is positive, so there are two solutions.
    .title = Use the quadratic formula

eq-quadratic-formula-double = We use the quadratic formula with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\). The discriminant \(b^2 - 4ac\) is 0, so there is one solution, \({ $x } = -b/(2a)\).
    .title = Use the quadratic formula

eq-no-real-root = For this quadratic \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\). The discriminant \(b^2 - 4ac = { $d }\) is negative, so there is no real solution.
    .title = No real solution

eq-no-real-root-square = This is a quadratic in { $u } with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\). Its discriminant \(b^2 - 4ac = { $d }\) is negative, so { $u } has no real value and there is no real solution.
    .title = No real solution

eq-quadratic-formula-square = This is a quadratic in { $u } that does not factor over the rational numbers. The quadratic formula with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\) gives its two values; the discriminant is \(b^2 - 4ac = { $d }\).
    .title = Use the quadratic formula for { $u }

eq-simplify-roots = We take the perfect squares out of the square root and reduce the fractions.
    .title = Simplify the solutions

## Conditions and candidates (rational, radical and absolute-value equations)

eq-check-kept = Each candidate satisfies \({ $condition }\), so we keep them all.
    .title = Check the candidates

eq-check-kept-one = The candidate satisfies \({ $condition }\), so we keep it.
    .title = Check the candidate

eq-check-rejected-one = The candidate \({ $x } = { $value }\) does not satisfy \({ $condition }\), so we reject it; the rest satisfy it.
    .title = Check the candidates

eq-check-rejected-many = The candidates in \({ $values }\) do not satisfy \({ $condition }\), so we reject them; the rest satisfy it.
    .title = Check the candidates

eq-check-empty-one = The candidate \({ $x } = { $value }\) does not satisfy \({ $condition }\), so we reject it, and there is no solution.
    .title = Check the candidate

eq-check-empty-many = None of the candidates in \({ $values }\) satisfies \({ $condition }\), so there is no solution.
    .title = Check the candidates

## Rational equations

eq-state-domain = A denominator cannot be 0, so we keep \({ $condition }\) and check the solutions against it at the end.
    .title = Exclude the zeros of the denominators

eq-clear-denominators = We multiply both sides by the least common denominator \({ $lcd }\) and cancel. It is not 0 for these values of { $x }, so the solutions stay the same.
    .title = Multiply both sides by { $lcd }

eq-clear-denominators-nonzero = We multiply both sides by the least common denominator \({ $lcd }\) and cancel. It is never 0, so the solutions stay the same.
    .title = Multiply both sides by { $lcd }

## Roots of the unknown

eq-swap-sides-root = We swap the two sides, so that the root is on the left.
    .title = Swap the sides

eq-isolate-root = We move the other terms to the right side, so that the root stands alone.
    .title = Isolate the root

eq-square-both = We square both sides. A square root is never negative, so the right side cannot be either: we keep \({ $condition }\) and check the solutions against it at the end.
    .title = Square both sides

eq-raise-even = We raise both sides to the power { $n }. An even root is never negative, so the right side cannot be either: we keep \({ $condition }\) and check the solutions against it at the end.
    .title = Raise both sides to the power { $n }

eq-square-both-number = We square both sides. The right side \({ $value }\) is not negative, so the solutions stay the same.
    .title = Square both sides

eq-raise-even-number = We raise both sides to the power { $n }. The right side \({ $value }\) is not negative, so the solutions stay the same.
    .title = Raise both sides to the power { $n }

eq-square-both-roots = We square both sides. A square root is defined only for a radicand that is not negative, so we keep \({ $condition }\) (the other radicand is then equal to it) and check the solutions against it at the end.
    .title = Square both sides

eq-raise-even-roots = We raise both sides to the power { $n }. An even root is defined only for a radicand that is not negative, so we keep \({ $condition }\) (the other radicand is then equal to it) and check the solutions against it at the end.
    .title = Raise both sides to the power { $n }

eq-cube-both = We cube both sides. Every real number has exactly one real cube root, so the solutions stay the same.
    .title = Cube both sides

eq-raise-odd = We raise both sides to the power { $n }. An odd root takes each real value exactly once, so the solutions stay the same.
    .title = Raise both sides to the power { $n }

eq-root-never-negative = An even root is never negative, so it cannot equal \({ $value }\): there is no solution.
    .title = No solution

## Absolute values

eq-swap-sides-abs = We swap the two sides, so that the absolute value is on the left.
    .title = Swap the sides

eq-isolate-abs = We move the other terms to the right side, so that the absolute value stands alone.
    .title = Isolate the absolute value

eq-abs-split = An absolute value is never negative, so the right side cannot be either: we keep \({ $condition }\) and check the solutions against it at the end. Then the expression inside the absolute value equals the right side or its opposite.
    .title = Split into two cases

eq-abs-split-number = The numbers with absolute value \({ $value }\) are \({ $value }\) and its opposite, so there are two cases.
    .title = Split into two cases

eq-abs-split-abs = Two numbers have the same absolute value exactly when they are equal or opposite, so there are two cases.
    .title = Split into two cases

eq-abs-zero = An absolute value is 0 only when the expression inside it is 0.
    .title = Remove the absolute value

eq-abs-negative = An absolute value is never negative, so it cannot equal \({ $value }\): there is no solution.
    .title = No solution

## Exponential equations

eq-swap-sides-power = We swap the two sides, so that the power is on the left.
    .title = Swap the sides

eq-isolate-power = We move the other terms to the right side, so that the power stands alone.
    .title = Isolate the power

eq-exp-positive = A power of a positive base is always positive, so it cannot equal \({ $value }\): there is no solution.
    .title = No solution

eq-write-as-power = We write \({ $value }\) as a power of the same base, \({ $power }\).
    .title = Write { $value } as { $power }

eq-same-base = We write both powers with the same base { $base }.
    .title = Use the base { $base }

eq-equate-exponents = A power of { $base } takes each positive value exactly once, so two equal powers of { $base } have equal exponents.
    .title = Set the exponents equal

eq-take-ln = The number on the right is not a simple power of \(e\), so we take the natural logarithm of both sides; \(\ln\) undoes the power of \(e\).
    .title = Take the natural logarithm

eq-take-log = The number on the right is not a simple power of { $base }, so we take the logarithm to base { $base } of both sides; it undoes the power of { $base }.
    .title = Take the logarithm to base { $base }

eq-power-polynomial = We write every power in terms of \({ $t }\): powers of one base multiply by adding their exponents, and a power of a power multiplies them.
    .title = Write it in terms of { $t }

eq-collect-power = We move every term to the left side and collect the powers of \({ $t }\), so the equation is a polynomial in \({ $t }\).
    .title = Collect the terms

eq-collect-power-one = We collect the terms in \({ $t }\) on the left side and the numbers on the right.
    .title = Collect the terms

eq-factor-power = We factor the polynomial in \({ $t }\).
    .title = Factor

## Logarithmic equations

eq-swap-sides-log = We swap the two sides, so that the logarithm is on the left.
    .title = Swap the sides

eq-isolate-log = We move the other terms to the right side, so that the logarithm stands alone.
    .title = Isolate the logarithm

eq-ln-definition = By the definition of the natural logarithm, the logarithm of a number is { $value } exactly when the number is \({ $power }\). That is positive, so the logarithm is defined at every solution.
    .title = Use the definition of the logarithm

eq-log-definition = By the definition of the logarithm to base { $base }, the logarithm of a number is { $value } exactly when the number is \({ $power }\). That is positive, so the logarithm is defined at every solution.
    .title = Use the definition of the logarithm

eq-equate-logs = A logarithm takes each value exactly once, so the arguments are equal. Both logarithms must be defined: we keep \({ $condition }\) (the other argument is then equal to it) and check the solutions against it at the end.
    .title = Set the arguments equal

eq-equate-logs-number = A logarithm takes each value exactly once, so the arguments are equal. The number inside the other logarithm is positive, so the logarithm is defined at every solution.
    .title = Set the arguments equal

eq-equate-logs-stated = A logarithm takes each value exactly once, so the arguments are equal. Both are positive where the conditions hold.
    .title = Set the arguments equal

eq-state-domain-log = A logarithm is defined only for a positive argument, so we keep \({ $condition }\) and check the solutions against it at the end. The rules that combine logarithms hold under these conditions.
    .title = Keep the arguments positive

eq-log-arrange = We gather the logarithms with positive coefficients on each side.
    .title = Rearrange the logarithms

eq-log-number = We write \({ $value }\) as a logarithm with the same base, \({ $log }\).
    .title = Write { $value } as a logarithm

eq-log-combine = We combine the logarithms on each side into one: a sum of logarithms is the logarithm of the product, and \(c \log u = \log u^c\).
    .title = Combine the logarithms

## Routing errors

route-solve-form = Write an equation to solve, for example 2x+3=7.
route-solve-calculus = Equations with derivatives, integrals or limits in them are not supported yet.
route-solve-no-unknown = The equation has no unknown to solve for.
route-solve-parameters = Equations with several letters are not supported yet; write an equation in one unknown, for example x^2-5x+6=0.
