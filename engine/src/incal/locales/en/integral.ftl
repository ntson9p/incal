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

int-expand = We multiply out the integrand, so that each term can be integrated on its own: { $f } = { $g }.
    .title = Expand the integrand

int-complete-square = We complete the square, { $q } = { $square }, to get a form from the table of integrals.
    .title = Complete the square

int-divide = The degree of the numerator is not less than the degree of the denominator, so we divide the polynomials first: the quotient is { $q } and the remainder is { $r }.
    .title = Divide the polynomials

int-partial-fractions = We factor the denominator and split the fraction into partial fractions: { $decomposition }.
    .title = Use partial fractions

int-split-derivative = We split the numerator into a multiple of the derivative of the denominator, { $dd }, plus a constant, so that one part integrates to a logarithm.
    .title = Split off the derivative of the denominator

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

## Finishing

int-constant-of-integration = Every antiderivative differs from this one by a constant, so we add an arbitrary constant { $c }.
    .title = Add the constant of integration
