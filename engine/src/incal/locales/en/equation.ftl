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

## Routing errors

route-solve-form = Write an equation to solve, for example 2x+3=7.
route-solve-calculus = Equations with derivatives, integrals or limits in them are not supported yet.
route-solve-no-unknown = The equation has no unknown to solve for.
route-solve-parameters = Equations with several letters are not supported yet; write an equation in one unknown, for example x^2-5x+6=0.
