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

eq-rationalize = We multiply the top and the bottom by { $c }, so that the denominator has no root; the value stays the same.
    .title = Rationalize the denominator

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

eq-zero-fraction = A fraction is 0 exactly when its numerator is 0 and its denominator is not 0.
    .title = Set the numerator equal to 0

eq-fraction-never-zero = The numerator { $value } is not 0, so the fraction is never 0: there is no solution.
    .title = The fraction is never 0

eq-state-domain-factors = The product is defined only where each factor is, so we keep \({ $condition }\) and check the solutions against it at the end.
    .title = Where the product is defined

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

eq-reduce-roots = We collect like terms and reduce the fractions.
    .title = Simplify the solutions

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

## Trigonometric equations

eq-swap-sides-trig = We swap the two sides, so that the trigonometric function is on the left.
    .title = Swap the sides

eq-isolate-trig = We move the other terms to the right side, so that the trigonometric function stands alone.
    .title = Isolate the trigonometric function

eq-trig-general-sin = On the unit circle the sine is the height of the point, and it equals { $c } at two angles in one turn, { $first } and { $second }. The sine repeats every \(2\pi\), so the solutions are these angles plus \(2\pi { $k }\), for every integer { $k }.
    .title = Write the general solution

eq-trig-general-sin-one = On the unit circle the sine is the height of the point, and it equals { $c } only at { $angle } in one turn. The sine repeats every \(2\pi\), so the solutions are this angle plus \(2\pi { $k }\), for every integer { $k }.
    .title = Write the general solution

eq-trig-general-sin-zero = The sine is 0 exactly at the multiples of \(\pi\), so \({ $u } = \pi { $k }\) for every integer { $k }.
    .title = Write the general solution

eq-trig-general-sin-inverse = { $c } is not the sine of a special angle, so we use the inverse sine: \(\arcsin\) gives the angle between \(-\pi/2\) and \(\pi/2\) with that sine, and \(\pi\) minus it has the same sine. The sine repeats every \(2\pi\), so adding \(2\pi { $k }\) gives every solution, for every integer { $k }.
    .title = Write the general solution

eq-trig-general-cos = On the unit circle the cosine is the first coordinate of the point, and it equals { $c } at two angles in one turn, { $first } and { $second }. The cosine repeats every \(2\pi\), so the solutions are these angles plus \(2\pi { $k }\), for every integer { $k }.
    .title = Write the general solution

eq-trig-general-cos-one = On the unit circle the cosine is the first coordinate of the point, and it equals { $c } only at { $angle } in one turn. The cosine repeats every \(2\pi\), so the solutions are this angle plus \(2\pi { $k }\), for every integer { $k }.
    .title = Write the general solution

eq-trig-general-cos-zero = The cosine is 0 exactly at { $angle } and at every multiple of \(\pi\) away from it, so \({ $u } = { $angle } + \pi { $k }\) for every integer { $k }.
    .title = Write the general solution

eq-trig-general-cos-inverse = { $c } is not the cosine of a special angle, so we use the inverse cosine: \(\arccos\) gives the angle between 0 and \(\pi\) with that cosine, and its mirror image below the horizontal axis has the same cosine. The cosine repeats every \(2\pi\), so adding \(2\pi { $k }\) gives every solution, for every integer { $k }.
    .title = Write the general solution

eq-trig-general-tan = The tangent equals { $c } at { $angle }, and it repeats every \(\pi\), so the solutions are this angle plus \(\pi { $k }\), for every integer { $k }.
    .title = Write the general solution

eq-trig-general-tan-inverse = { $c } is not the tangent of a special angle, so we use the inverse tangent: \(\arctan\) gives the angle between \(-\pi/2\) and \(\pi/2\) with that tangent. The tangent repeats every \(\pi\), so adding \(\pi { $k }\) gives every solution, for every integer { $k }.
    .title = Write the general solution

eq-trig-range-sin = The sine is always between \(-1\) and 1, so it never equals { $c }: there is no solution.
    .title = No solution

eq-trig-range-cos = The cosine is always between \(-1\) and 1, so it never equals { $c }: there is no solution.
    .title = No solution

eq-trig-range-sec = The secant is one over the cosine, which is between \(-1\) and 1, so the secant is never strictly between \(-1\) and 1 and never equals { $c }: there is no solution.
    .title = No solution

eq-trig-range-csc = The cosecant is one over the sine, which is between \(-1\) and 1, so the cosecant is never strictly between \(-1\) and 1 and never equals { $c }: there is no solution.
    .title = No solution

eq-trig-reciprocal-sec = The secant is one over the cosine, so the equation says that the cosine of the same angle is one over { $c }.
    .title = Use the cosine

eq-trig-reciprocal-csc = The cosecant is one over the sine, so the equation says that the sine of the same angle is one over { $c }.
    .title = Use the sine

eq-trig-reciprocal-cot = The cotangent is one over the tangent, so the equation says that the tangent of the same angle is one over { $c }.
    .title = Use the tangent

eq-trig-cot-zero = The cotangent is the cosine over the sine, so it is 0 exactly where the cosine is 0.
    .title = Use the cosine

eq-trig-relabel = As { $k } runs through all the integers, so does \(-{ $k }\), so we write each family with a plus sign.
    .title = Tidy the families

eq-trig-collect = We move every term to the left side.
    .title = Move every term to the left

eq-trig-divide-cos = Where the cosine is 0 the sine is \(\pm 1\), and the equation does not hold there, so no solution has cosine 0. We divide both sides by { $power } and use \(\tan = \sin/\cos\).
    .title = Divide by the cosine

eq-trig-divide-cos-power = Every term has the same degree in the sine and the cosine. Where the cosine is 0 the sine is \(\pm 1\), and the equation does not hold there, so no solution has cosine 0. We divide both sides by { $power } and use \(\tan = \sin/\cos\).
    .title = Divide by a power of the cosine

eq-trig-pythagorean = We use \(\sin^2 + \cos^2 = 1\), in the form { $identity }, so that only one trigonometric function is left.
    .title = Use the Pythagorean identity

eq-trig-double-angle = We use the double-angle formula { $identity }, so that every trigonometric function has the same angle.
    .title = Use the double-angle formula

eq-trig-combine = The solutions repeat with a shorter period, so we write them as fewer families, still for every integer { $k }.
    .title = Combine the families

eq-trig-shift = Adding a whole number of periods to the first angle gives the same family, since { $k } plus an integer runs through all the integers too. So we write each first angle between 0 and its period, and list the families in order.
    .title = Tidy the families

eq-trig-shift-one = Adding a whole number of periods to the first angle gives the same family, since { $k } plus an integer runs through all the integers too. So we write the first angle between 0 and the period.
    .title = Tidy the family

eq-trig-order = We list the families in order of their first angle.
    .title = Order the families

## Numerical roots (ADR-0017 §7)

eq-numeric-no-root = We count the real roots of { $f } with Sturm's theorem: there are none, so the equation has no real solution.
    .title = No real solution

eq-numeric-no-root-other = With interval arithmetic we show that { $f } is never 0: on every piece of the real line its values stay on one side of 0, and so they do beyond the ends.
    .title = No real solution

eq-bracket-roots-polynomial = This polynomial has no rational root and does not factor into pieces we can solve exactly, so we find its roots numerically. We write \(f(x)\) for { $f }. Sturm's theorem counts { $count } real roots, and the signs { $signs } put each one in its own interval.
    .title = Locate the roots

eq-bracket-roots-polynomial-one = This polynomial has no rational root and does not factor into pieces we can solve exactly, so we find its root numerically. We write \(f(x)\) for { $f }. Sturm's theorem counts one real root, and the signs { $signs } put it in this interval.
    .title = Locate the root

eq-bracket-roots-polynomial-multiple = This polynomial has no rational root and does not factor into pieces we can solve exactly, so we find its roots numerically. Sturm's theorem, applied to { $f } without its repeated factors, counts { $count } real roots, each in its own interval.
    .title = Locate the roots

eq-bracket-roots-polynomial-multiple-one = This polynomial has no rational root and does not factor into pieces we can solve exactly, so we find its root numerically. Sturm's theorem, applied to { $f } without its repeated factors, counts one real root, in this interval.
    .title = Locate the root

eq-bracket-roots = No exact method solves this equation, so we find its solutions numerically. We write \(f(x)\) for { $f }. With interval arithmetic we show that \(f\) changes sign ({ $signs }) and is monotonic on each interval, so each holds exactly one solution, and that \(f\) is not 0 anywhere else.
    .title = Locate the solutions

eq-bracket-roots-one = No exact method solves this equation, so we find its solution numerically. We write \(f(x)\) for { $f }. With interval arithmetic we show that \(f\) changes sign ({ $signs }) and is monotonic on this interval, so it holds exactly one solution, and that \(f\) is not 0 anywhere else.
    .title = Locate the solution

eq-bracket-roots-window = No exact method solves this equation, so we find its solutions numerically. We write \(f(x)\) for { $f }. With interval arithmetic we show that \(f\) changes sign ({ $signs }) and is monotonic on each interval, so each holds exactly one solution, and that \(f\) is not 0 anywhere else for { $window }. Beyond that we cannot rule solutions out, so we solve only there.
    .title = Locate the solutions

eq-bracket-roots-window-one = No exact method solves this equation, so we find its solution numerically. We write \(f(x)\) for { $f }. With interval arithmetic we show that \(f\) changes sign ({ $signs }) and is monotonic on this interval, so it holds exactly one solution, and that \(f\) is not 0 anywhere else for { $window }. Beyond that we cannot rule solutions out, so we solve only there.
    .title = Locate the solution

eq-refine-roots = We halve each interval again and again, keeping the half where \(f\) changes sign, until both ends round to the same value. Each solution is within half a unit of the last digit shown.
    .title = Approximate the roots

eq-refine-roots-one = We halve the interval again and again, keeping the half where \(f\) changes sign, until both ends round to the same value. The solution is within half a unit of the last digit shown.
    .title = Approximate the root

eq-refine-roots-multiple = We halve each interval again and again, keeping the half that holds the root by Sturm's count, until both ends round to the same value. Each root is within half a unit of the last digit shown.
    .title = Approximate the roots

eq-refine-roots-multiple-one = We halve the interval again and again, keeping the half that holds the root by Sturm's count, until both ends round to the same value. The root is within half a unit of the last digit shown.
    .title = Approximate the root

eq-refine-roots-exact = We halve each interval again and again, keeping the half where \(f\) changes sign, until both ends round to the same value. Each solution is within half a unit of the last digit shown, except { $exact }: substituted, each makes \(f\) exactly 0, so they are exact solutions.
    .title = Approximate the roots

eq-refine-roots-exact-one = We halve each interval again and again, keeping the half where \(f\) changes sign, until both ends round to the same value. Each solution is within half a unit of the last digit shown, except { $exact }: substituted, it makes \(f\) exactly 0, so it is an exact solution.
    .title = Approximate the roots

eq-refine-roots-one-exact = We halve the interval again and again, keeping the half where \(f\) changes sign, until it is small. It holds { $exact }: substituted, it makes \(f\) exactly 0, so it is an exact solution.
    .title = Find the root

answer-incomplete = We searched for solutions only for { $window }; there may be others outside it.

## Parameters (ADR-0017 §8)

eq-parameter-domain = The equation is defined only when { $condition }, so we solve it for those values of the parameters.
    .title = Where the equation is defined

eq-clear-denominators-parameter = We multiply both sides by the least common denominator \({ $lcd }\) and cancel. It is not 0 where the equation is defined, so the solutions stay the same.
    .title = Multiply both sides by { $lcd }

eq-factor-unknown = We take out { $x }, the common factor of the terms that have it.
    .title = Factor out { $x }

eq-divide-parameter = We divide both sides by { $c }. That needs { $condition }; the case { $excluded } is left out.
    .title = Divide both sides by { $c }

eq-multiply-parameter = We multiply both sides by { $c }. That needs { $condition }; the case { $excluded } is left out.
    .title = Multiply both sides by { $c }

eq-square-root-parameter = The numbers whose square is \({ $k }\) are \({ $root }\) and \(-{ $root }\). They are real when { $condition }; when { $excluded } there is no real solution.
    .title = Take the square root

eq-even-root-parameter = The real numbers whose { $n }th power is \({ $k }\) are \({ $root }\) and \(-{ $root }\). They are real when { $condition }; when { $excluded } there is no real solution.
    .title = Take the { $n }th root

eq-quadratic-formula-parameter = We use the quadratic formula \({ $x } = {"\\frac{-b \\pm \\sqrt{b^2 - 4ac}}{2a}"}\) with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\); the discriminant is \(b^2 - 4ac = { $d }\). The formula gives the real solutions when { $condition }; the case { $excluded } is left out.
    .title = Use the quadratic formula

eq-quadratic-formula-parameter-real = We use the quadratic formula \({ $x } = {"\\frac{-b \\pm \\sqrt{b^2 - 4ac}}{2a}"}\) with \(a = { $a }\), \(b = { $b }\) and \(c = { $c }\). The discriminant \(b^2 - 4ac = { $d }\) is never negative, so the solutions are real.
    .title = Use the quadratic formula

ineq-parameter-domain = The inequality is defined only when { $condition }, so we solve it for those values of the parameters.
    .title = Where the inequality is defined

ineq-divide-parameter = We divide both sides by { $c }. It is positive when { $condition }, and then the inequality keeps its direction; the case { $excluded } is left out.
    .title = Divide both sides by { $c }

ineq-multiply-parameter = We multiply both sides by { $c }. It is positive when { $condition }, and then the inequality keeps its direction; the case { $excluded } is left out.
    .title = Multiply both sides by { $c }

ineq-divide-parameter-negative = We divide both sides by { $c }. It is negative when { $condition }, and then the inequality sign turns around; the case { $excluded } is left out.
    .title = Divide both sides by { $c } and turn the sign around

ineq-multiply-parameter-negative = We multiply both sides by { $c }. It is negative when { $condition }, and then the inequality sign turns around; the case { $excluded } is left out.
    .title = Multiply both sides by { $c } and turn the sign around

answer-main-case = This answer holds when { $condition }. The case { $excluded } is not solved here.

## Routing errors

route-solve-form = Write an equation or an inequality to solve, for example 2x+3=7 or 2x+3<7.
route-solve-calculus = Equations and inequalities with derivatives, integrals or limits in them are not supported yet.
route-solve-no-unknown = There is no unknown to solve for.
route-solve-unknown = We cannot tell which letter to solve for. Write it after a comma, for example A=\pi r^2, r (one letter for an equation, one for each unknown of a system).
route-solve-unknown-absent = Each letter after the comma must be an unknown of the problem, written once, for example x+y=a, x-y=b, x, y.
