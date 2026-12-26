# Integral rules (incal.solvers.integral).
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.

## Local rules

int-constant = The integrand does not depend on { $x }, and the integral of a constant is the constant times { $x }: { $formula }.
    .title = Integrate the constant

int-sum = The integral of a sum or difference is the sum or difference of the integrals: { $formula }.
    .title = Apply the sum rule

int-negation = A minus sign can be taken out of the integral: { $formula }.
    .title = Take the minus sign out

int-constant-multiple = A constant factor can be taken out of the integral: { $formula }.
    .title = Take the constant { $c } out

int-linear = The argument \({ $u }\) is linear, so we use the table integral { $formula } and divide by the coefficient \({ $a }\) of { $x }.
    .title = Use a table integral with a linear argument

## Table of integrals

int-table-power = We use the power rule for integrals { $formula }, which holds for every exponent except −1.
    .title = Apply the power rule

int-table-reciprocal = We use { $formula }; the absolute value makes the formula hold for negative values too.
    .title = Integral of the reciprocal

int-table-absolute = We use { $formula }. The derivative of \(|x|\) is 1 for positive and −1 for negative values, so the formula holds on both sides of 0.
    .title = Integral with an absolute value

int-table-exp = We use the integral of the exponential function: { $formula }.
    .title = Integral of the exponential

int-table-exp_base = We use the integral of an exponential with another base: { $formula }.
    .title = Integral of an exponential

int-table-sin = We use the integral of the sine: { $formula }.
    .title = Integral of the sine

int-table-cos = We use the integral of the cosine: { $formula }.
    .title = Integral of the cosine

int-table-tan = We use the integral of the tangent: { $formula }.
    .title = Integral of the tangent

int-table-cot = We use the integral of the cotangent: { $formula }.
    .title = Integral of the cotangent

int-table-sec = We use the integral of the secant: { $formula }.
    .title = Integral of the secant

int-table-csc = We use the integral of the cosecant: { $formula }.
    .title = Integral of the cosecant

int-table-sinh = We use the integral of the hyperbolic sine: { $formula }.
    .title = Integral of the hyperbolic sine

int-table-cosh = We use the integral of the hyperbolic cosine: { $formula }.
    .title = Integral of the hyperbolic cosine

int-table-tanh = We use the integral of the hyperbolic tangent: { $formula }.
    .title = Integral of the hyperbolic tangent

int-table-coth = We use the integral of the hyperbolic cotangent: { $formula }.
    .title = Integral of the hyperbolic cotangent

int-table-sech = We use the integral of the hyperbolic secant: { $formula }. Differentiating the right side gives back the integrand, because \(1 + \sinh^2 x = \cosh^2 x\).
    .title = Integral of the hyperbolic secant

int-table-csch = We use the integral of the hyperbolic cosecant: { $formula }.
    .title = Integral of the hyperbolic cosecant

int-table-sec2 = The secant squared is the derivative of the tangent: { $formula }.
    .title = Integral of the secant squared

int-table-csc2 = The cosecant squared is minus the derivative of the cotangent: { $formula }.
    .title = Integral of the cosecant squared

int-table-sech2 = The hyperbolic secant squared is the derivative of the hyperbolic tangent: { $formula }.
    .title = Integral of the hyperbolic secant squared

int-table-csch2 = The hyperbolic cosecant squared is minus the derivative of the hyperbolic cotangent: { $formula }.
    .title = Integral of the hyperbolic cosecant squared

int-table-sec_tan = The product of the secant and the tangent is the derivative of the secant: { $formula }.
    .title = Integral of secant times tangent

int-table-csc_cot = The product of the cosecant and the cotangent is minus the derivative of the cosecant: { $formula }.
    .title = Integral of cosecant times cotangent

int-table-sech_tanh = We use { $formula }.
    .title = Integral of hyperbolic secant times hyperbolic tangent

int-table-csch_coth = We use { $formula }.
    .title = Integral of hyperbolic cosecant times hyperbolic cotangent

int-table-arctan = We use the table integral { $formula }, an inverse tangent.
    .title = Use the inverse tangent formula

int-table-arcsin = We use the table integral { $formula }, an inverse sine.
    .title = Use the inverse sine formula

int-table-ln_sqrt = We use the table integral { $formula }.
    .title = Use the logarithm formula for a square root

int-table-ln_quotient = We use the table integral { $formula }, which comes from splitting the fraction into two simple fractions.
    .title = Use the logarithm formula for a difference of squares

int-table-ln_quotient_minus = We use the table integral { $formula }, which comes from splitting the fraction into two simple fractions.
    .title = Use the logarithm formula for a difference of squares

## Special functions (integrals without an elementary antiderivative)

int-special-erf = This integral has no elementary antiderivative. It defines the error function { $definition }, so { $formula }.
    .title = Use the error function

int-special-erfi = This integral has no elementary antiderivative. It defines the imaginary error function { $definition }, so { $formula }.
    .title = Use the imaginary error function

int-special-ei = This integral has no elementary antiderivative. It defines the exponential integral { $definition } (a principal value for \({ $x } > 0\)), so { $formula }.
    .title = Use the exponential integral

int-special-si = This integral has no elementary antiderivative. It defines the sine integral { $definition }, so { $formula }.
    .title = Use the sine integral

int-special-ci = This integral has no elementary antiderivative. It defines the cosine integral { $definition } for \({ $x } > 0\). The cosine integral is not real for negative arguments, so we take the absolute value; because the cosine is even, the formula then holds for negative \({ $x }\) too: { $formula }.
    .title = Use the cosine integral

int-special-shi = This integral has no elementary antiderivative. It defines the hyperbolic sine integral { $definition }, so { $formula }.
    .title = Use the hyperbolic sine integral

int-special-chi = This integral has no elementary antiderivative. It is written with the hyperbolic cosine integral { $definition } for \({ $x } > 0\). That function is not real for negative arguments, so we take the absolute value; because the hyperbolic cosine is even, the formula then holds for negative \({ $x }\) too: { $formula }.
    .title = Use the hyperbolic cosine integral

int-special-li = This integral has no elementary antiderivative. It defines the logarithmic integral { $definition } (a principal value for \({ $x } > 1\)), so { $formula }.
    .title = Use the logarithmic integral

int-special-linear = The argument \({ $u }\) is linear, so we use { $formula } with \({ $x }\) replaced by \({ $u }\), and divide by the coefficient \({ $a }\) of \({ $x }\). The integral has no elementary antiderivative; it is written with the special function { $definition }.
    .title = Use a special function with a linear argument

int-special-shifted = The argument \({ $u }\) differs from \({ $x }\) by a constant, so we use { $formula } with \({ $x }\) replaced by \({ $u }\). The integral has no elementary antiderivative; it is written with the special function { $definition }.
    .title = Use a special function with a shifted argument

int-exp-square = We write the exponent as a square, \({ $q } = { $square }\), so that the integrand matches a table entry with a linear argument.
    .title = Write the exponent as a square

int-exp-complete-square = We complete the square in the exponent, \({ $q } = { $square }\). The constant part of the exponent gives the constant factor { $c }, which we take out of the integral.
    .title = Complete the square in the exponent

int-exp-shift = We write \({ $old } = { $new }\), so that the exponent matches the denominator, and take the constant { $c } out of the integral.
    .title = Match the exponent to the denominator

int-double-angle-product = We use the double angle formula { $identity } to turn the product into a single sine.
    .title = Use the double angle formula

## Substitution

int-substitution = We substitute \({ $u } = { $g }\), integrate in \({ $u }\) and substitute back.
    .title = Substitute \({ $u } = { $g }\)

int-sub-rewrite = With \({ $u } = { $g }\) we have \(d{ $u } = { $du }\,d{ $x }\), so the integral can be written in terms of \({ $u }\) alone.
    .title = Rewrite the integral in terms of \({ $u }\)

int-sub-inverse = With \({ $u } = { $g }\) we have \({ $x } = { $phi }\) and \(d{ $x } = { $dphi }\,d{ $u }\), so the integral can be written in terms of \({ $u }\) alone.
    .title = Rewrite the integral in terms of \({ $u }\)

int-sub-back = We substitute back \({ $u } = { $g }\).
    .title = Substitute back

## Integration by parts

int-parts = We integrate by parts, \(\int u\,dv = uv - \int v\,du\), with \(u = { $u }\) and \(dv = { $dv }\,d{ $x }\): then \(du = { $du }\,d{ $x }\) and \(v = { $v }\).
    .title = Integrate by parts

int-parts-collect = The new integral is a multiple of the one we started with: we write it as \({ $k }\) times { $integral }.
    .title = Recognize the original integral

int-parts-cyclic = The integral { $integral } appears on both sides of the equation. We move it to the left side and divide by \({ $factor }\).
    .title = Solve for the integral

## Rewriting the integrand

int-rewrite-simplify = We simplify the integrand first: { $f } = { $g }.
    .title = Simplify the integrand

int-exp-log = We split the exponent and write each exponential of a logarithm as a power, { $rule }, which holds wherever the logarithm is defined: { $f } = { $g }.
    .title = Exponentials of logarithms

int-fourth-powers = The denominator is a difference of two squares, so we split the fraction into two with { $a } squared: { $f } = { $g }.
    .title = Split the fraction

int-one-root = We put both linear terms under one root, { $root }, which holds wherever the integrand has a value: { $f } = { $g }.
    .title = One root

int-root-as-power = We write the root as a power, { $rule }; both sides are defined for the same values, where the base is not negative.
    .title = Write the root as a power

int-trig-rational = We write everything in terms of the sine and the cosine, use { $identity } and cancel, so that the integrand becomes a sum of simple powers: { $f } = { $g }.
    .title = Simplify with trigonometric identities

int-trig-tan-sec = We write the quotient of powers as powers of the tangent and the secant (or the cotangent and the cosecant): { $f } = { $g }.
    .title = Rewrite with the tangent and the secant

int-hyperbolic-rational = We write everything in terms of the hyperbolic sine and cosine, use { $identity } and cancel, so that the integrand becomes a sum of simple powers: { $f } = { $g }.
    .title = Simplify with hyperbolic identities

int-hyperbolic-tan-sec = We write the quotient of powers as powers of the hyperbolic tangent and secant (or cotangent and cosecant): { $f } = { $g }.
    .title = Rewrite with the hyperbolic tangent and secant

int-hyperbolic-exp = We write the hyperbolic function with exponentials, { $identity }, and multiply out, so that the powers of \(e\) combine: { $f } = { $g }.
    .title = Write with exponentials

int-hyperbolic-exp-log = We write the hyperbolic function with exponentials, { $identity }. An exponential of a logarithm is a power, so only powers are left: { $f } = { $g }.
    .title = Write with exponentials

int-double-angle-expand = We write the double angle in terms of the single angle, { $identity }, so that every factor has the same argument: { $f } = { $g }.
    .title = Expand the double angle

int-exp-combine = Exponentials with the same exponent combine into one, since a^x b^x = (ab)^x and a^x / b^x = (a/b)^x: { $f } = { $g }.
    .title = Combine the exponentials

int-exp-cancel = Every exponential is a power of the same one, so the fraction cancels like a fraction of polynomials: { $f } = { $g }.
    .title = Cancel the common factor

int-reduction-quadratic = We use the reduction formula { $formula } with { $u } in place of u, k = { $k } and n = { $n }; it comes from integrating by parts and lowers the power by one.
    .title = Use the reduction formula

int-reduction-quadratic-factor = With { $q } the factor { $a } goes in front of the integral. We use the reduction formula { $formula } with { $u } in place of u, k = { $k } and n = { $n }; it comes from integrating by parts and lowers the power by one.
    .title = Use the reduction formula

int-expand = We multiply out the integrand, so that each term can be integrated on its own: { $f } = { $g }.
    .title = Expand the integrand

int-minus-in-front = The denominator { $q } is negative for every value of the variable. We write the minus sign in front: { $f } = { $g }.
    .title = Write the minus sign in front

int-complete-square = We complete the square, { $q } = { $square }, to get a form from the table of integrals.
    .title = Complete the square

int-complete-square-letters = We complete the square. To avoid fractions we multiply by { $four } first: \( { $four }({ $q }) = { $square } \). This gives a form from the table of integrals.
    .title = Complete the square

int-clear-fractions = There is a fraction inside the denominator. We multiply the numerator and the denominator by { $d }: { $f } = { $g }.
    .title = Clear the fraction in the denominator

int-clear-exponential = We multiply the numerator and the denominator by { $d }: { $f } = { $g }. Then the numerator is the derivative of the denominator, up to a constant factor.
    .title = Multiply by { $d }

int-divide-exponential = We divide by the denominator { $q }: it goes { $c } times into the numerator { $top }, and { $r } is left. So { $f } = { $g }.
    .title = Divide by the denominator

int-conjugate = We multiply the numerator and the denominator by the conjugate { $conjugate }. Since (a + b)(a − b) = a² − b², the denominator becomes { $product }, and the roots move to the numerator: { $f } = { $g }.
    .title = Multiply by the conjugate

int-divide = The degree of the numerator is not less than the degree of the denominator, so we divide the polynomials first: the quotient is { $q } and the remainder is { $r }.
    .title = Divide the polynomials

int-partial-fractions = We factor the denominator and split the fraction into partial fractions: { $decomposition }.
    .title = Use partial fractions

int-split-derivative = We split the numerator into a multiple of the derivative of the denominator, { $dd }, plus a constant, so that one part integrates to a logarithm.
    .title = Split off the derivative of the denominator
int-split-derivative-power = We split the numerator into a multiple of { $dd }, the derivative of { $d }, plus a constant. The first part is then a power of { $d } times its derivative.
    .title = Split off the derivative of the quadratic

int-partial-fractions-linear = The denominator is a product of different linear factors, so the fraction splits into one fraction per factor. We find each numerator by covering up its factor and putting the root of that factor into the rest: { $decomposition }.
    .title = Use partial fractions

int-partial-fractions-biquadratic = The denominator { $d } has no real roots, but as a difference of squares, { $squares }, it factors into two quadratics: { $factored }. We split the fraction into partial fractions over them: { $decomposition }.
    .title = Factor the quartic and use partial fractions

int-exp-clear = We multiply the numerator and the denominator by { $factor }, which clears the negative powers of the exponential: { $f } = { $g }. Then a substitution gives a rational function.
    .title = Multiply by { $factor }

## Trigonometric integrals

int-trig-odd-power = The power of { $fn } is odd: we keep one factor { $fn } and write the rest in terms of { $other } with the Pythagorean identity, ready for a substitution.
    .title = Use the Pythagorean identity

int-trig-power-reduce = The powers are even, so we lower them with { $sin2 } and { $cos2 }.
    .title = Reduce the powers

int-tan-power = We take out two factors of { $fn } and use the Pythagorean identity \(\tan^2 u = \sec^2 u - 1\) (or \(\cot^2 u = \csc^2 u - 1\)).
    .title = Use the Pythagorean identity

int-sec-even = The power of the secant is even: we keep \(\sec^2 u\) and write the rest with \(\sec^2 u = 1 + \tan^2 u\), ready for the substitution \(t = \tan u\).
    .title = Use the Pythagorean identity

int-tan-odd-sec = The power of the tangent is odd: we keep \(\sec u \tan u\) and write the rest with \(\tan^2 u = \sec^2 u - 1\), ready for the substitution \(t = \sec u\).
    .title = Use the Pythagorean identity

int-product-to-sum = We turn the product into a sum with a product-to-sum identity: { $f } = { $g }.
    .title = Use a product-to-sum identity

int-reciprocal-trig = We replace each reciprocal of a trigonometric function by the matching function, for example \(1/\sec u = \cos u\) and \(1/\csc u = \sin u\).
    .title = Use the reciprocal identities

int-sin-cos = We write every trigonometric function with sines and cosines; the integrand then simplifies.
    .title = Write in terms of sine and cosine

int-sec-reduction = We use the reduction formula { $formula }, which lowers the power by 2 and leaves an integral we already know how to finish.
    .title = Use the reduction formula

int-double-angle = The answer contains double angles, which we write with single angles: \(\sin 2{ $t } = 2\sin { $t }\cos { $t }\) and \(\cos 2{ $t } = \cos^2 { $t } - \sin^2 { $t }\). Then every function of \({ $t }\) can be read off the right triangle.
    .title = Expand the double angles

int-harmonic-form = We write the sum of a sine and a cosine as one sine, { $identity }, so that the integrand becomes a power of a cosecant.
    .title = Write the sum as a single sine

int-weierstrass = No identity simplifies this rational function of the sine and cosine, so we substitute \({ $t } = { $value }\) (the Weierstrass substitution): it turns the integrand into a rational function of \({ $t }\).
    .title = Substitute { $t } = { $value }

int-weierstrass-rewrite = With \({ $t } = { $value }\) we have { $sin }, { $cos } and \(d{ $x } = { $dx }\,d{ $t }\). The substitution is one-to-one for { $branch }, so we work on that interval; the answer holds on every interval between two consecutive odd multiples of \(\pi\), each with its own constant.
    .title = Rewrite in terms of { $t }

int-weierstrass-back = We substitute back \({ $t } = { $value }\).
    .title = Substitute back

## Trigonometric substitution

int-trig-substitution-sin = The integrand contains { $root }, the square root of a constant minus a square. We substitute { $sub }, because \(1 - \sin^2 { $t } = \cos^2 { $t }\) removes the root.
    .title = Substitute { $sub }

int-trig-substitution-tan = The integrand contains { $root }, the square root of a square plus a constant. We substitute { $sub }, because \(1 + \tan^2 { $t } = \sec^2 { $t }\) removes the root.
    .title = Substitute { $sub }

int-trig-substitution-sec = The integrand contains { $root }, the square root of a square minus a constant. We substitute { $sub }, because \(\sec^2 { $t } - 1 = \tan^2 { $t }\) removes the root.
    .title = Substitute { $sub }

int-trig-sub-sin = With \({ $x } = { $phi }\) we have \(d{ $x } = { $dphi }\,d{ $t }\) and \({ $root } = { $value }\). No absolute value is needed: we take \(-\pi/2 \le { $t } \le \pi/2\), where \(\cos { $t } \ge 0\).
    .title = Rewrite the integral in terms of \({ $t }\)

int-trig-sub-tan = With \({ $x } = { $phi }\) we have \(d{ $x } = { $dphi }\,d{ $t }\) and \({ $root } = { $value }\). No absolute value is needed: we take \(-\pi/2 < { $t } < \pi/2\), where \(\sec { $t } > 0\).
    .title = Rewrite the integral in terms of \({ $t }\)

int-trig-sub-sec = With \({ $x } = { $phi }\) we have \(d{ $x } = { $dphi }\,d{ $t }\) and \({ $root } = { $value }\). No absolute value is needed: we take \(0 \le { $t } < \pi/2\) on the positive branch and \(\pi \le { $t } < 3\pi/2\) on the negative one, where \(\tan { $t } \ge 0\).
    .title = Rewrite the integral in terms of \({ $t }\)

int-trig-sub-back-sin = From { $ratio } we draw a right triangle and read off the other trigonometric functions of \({ $t }\) in terms of \({ $x }\); also { $theta }.
    .title = Substitute back

int-trig-sub-back-tan = From { $ratio } we draw a right triangle and read off the other trigonometric functions of \({ $t }\) in terms of \({ $x }\); also { $theta }.
    .title = Substitute back

int-trig-sub-back-sec = From { $ratio } we draw a right triangle and read off the other trigonometric functions of \({ $t }\) in terms of \({ $x }\). For \({ $t }\) itself we use { $theta }; on the negative branch the two differ by \(\pi\), a constant that the constant of integration absorbs.
    .title = Substitute back

## Definite integrals

int-ftc = We find an antiderivative \(F({ $x }) = { $F }\) of the integrand. It is continuous on the whole interval from \({ $a }\) to \({ $b }\), so by the fundamental theorem of calculus the integral is \(F({ $b }) - F({ $a })\).
    .title = Apply the fundamental theorem of calculus

int-evaluate-bounds = We put in the upper bound \({ $x } = { $b }\) and subtract the value at the lower bound \({ $x } = { $a }\).
    .title = Substitute the bounds

int-odd-symmetry = The integrand is odd, { $formula }, and the interval is symmetric about 0. The parts on the two sides of 0 cancel, so the integral is 0.
    .title = Use symmetry: the integrand is odd

int-abs-split = The expression { $g } inside the absolute value changes sign at { $points }. We split the integral there, so that on each part the sign stays the same and the absolute value can be removed.
    .title = Split where the absolute value changes sign

int-abs-split-several = The expressions { $g } inside the absolute values change sign only at { $points }. We split the integral there, so that on each part every sign stays the same and the absolute values can be removed.
    .title = Split where the absolute values change sign

int-abs-sign = For { $x } between { $a } and { $b } we have { $sign }, so { $formula }.
    .title = Remove the absolute value

int-add-parts = We add the values of the parts.
    .title = Add the parts

int-removable-cancel = The numerator and the denominator have the common factor { $factor }. Cancelling it gives { $formula } for { $points }. Only single points are affected, and they do not change the integral.
    .title = Cancel the common factor

int-removable-conjugate = We multiply the numerator and the denominator by the conjugate { $conjugate }: { $product }, and cancelling the common factor gives { $result } for { $points }. Only single points are affected, and they do not change the integral.
    .title = Multiply by the conjugate

int-improper-infinite = The interval is unbounded, so the integral is defined as a limit: we integrate over a bounded interval, with \({ $t }\) in place of { $point }, then take the limit as \({ $t }\) tends to { $point }.
    .title = Write the improper integral as a limit

int-improper-endpoint = The integrand is not defined at \({ $x } = { $point }\), so the integral is improper there. It is defined as a limit: we integrate with \({ $t }\) in place of { $point }, inside the interval, then let \({ $t }\) approach { $point }.
    .title = Write the improper integral as a limit

int-improper-split = The integral is improper at { $improper }. We split it at { $points }, so that each part is improper at one end only; the integral converges only if every part does.
    .title = Split the improper integral

int-improper-diverges = The limit is { $value }, not a finite number, so the integral diverges.
    .title = The integral diverges

int-improper-parts-diverge = A part diverges to { $value } and no part diverges the other way, so the whole integral diverges to { $value }.
    .title = The integral diverges

int-improper-no-value = One part diverges to { $plus } and another to { $minus }. So the integral diverges, and it has no value: a sum of { $plus } and { $minus } is not defined.
    .title = The integral diverges

int-improper-part-no-value = One part of the integral diverges and has no value, so the whole integral has none.
    .title = The integral diverges

## Finishing

int-constant-of-integration = Every antiderivative differs from this one by a constant, so we add an arbitrary constant { $c }.
    .title = Add the constant of integration
