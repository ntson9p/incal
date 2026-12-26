# Derivative rules (incal.solvers.derivative).

diff-constant = { $c } does not depend on { $x }, and the derivative of a constant is zero: { $formula }.
    .title = Derivative of a constant

diff-identity = The derivative of { $x } with respect to itself is 1.
    .title = Derivative of { $x }

diff-power = We use the power rule { $formula } with \(n = { $n }\).
    .title = Apply the power rule

diff-root-as-power = We write the root as a power, { $formula }, so that the power and chain rules apply.
    .title = Write the root as a power

diff-reciprocal-as-power = We write the fraction as a power with a negative exponent, { $formula }, so that the power and chain rules apply.
    .title = Write the fraction as a power

diff-negation = A minus sign can be taken out of the derivative: { $formula }.
    .title = Take the minus sign out

diff-constant-multiple = A constant factor can be taken out of the derivative: { $formula }.
    .title = Take the constant { $c } out

diff-constant-divisor = Dividing by a constant is multiplying by its reciprocal, which can be taken out of the derivative: { $formula }.
    .title = Take the constant divisor out

diff-sum = The derivative of a sum or difference is the sum or difference of the derivatives: { $formula }.
    .title = Apply the sum rule

diff-higher-order = A derivative of order { $order } is the derivative of the derivative of order one less: { $formula }.
    .title = Differentiate one order at a time

## Product, quotient and chain rules

diff-product = We use the product rule: { $formula }.
    .title = Apply the product rule

diff-quotient = We use the quotient rule: { $formula }.
    .title = Apply the quotient rule

diff-chain = The function has an inner part, so we use the chain rule with { $name } = { $u }: { $formula }.
    .title = Apply the chain rule

diff-log-diff = Both the base and the exponent depend on { $x }, so we use logarithmic differentiation: with y equal to the power, ln y is a product, and differentiating gives { $formula }.
    .title = Use logarithmic differentiation

diff-log-change-base = The base of the logarithm depends on { $x }, so we change to natural logarithms: { $formula }.
    .title = Change the base of the logarithm

## Table of derivatives

diff-sin = We use the derivative of the sine: { $formula }.
    .title = Derivative of the sine

diff-cos = We use the derivative of the cosine: { $formula }.
    .title = Derivative of the cosine

diff-tan = We use the derivative of the tangent: { $formula }.
    .title = Derivative of the tangent

diff-cot = We use the derivative of the cotangent: { $formula }.
    .title = Derivative of the cotangent

diff-sec = We use the derivative of the secant: { $formula }.
    .title = Derivative of the secant

diff-csc = We use the derivative of the cosecant: { $formula }.
    .title = Derivative of the cosecant

diff-arcsin = We use the derivative of the inverse sine: { $formula }.
    .title = Derivative of the inverse sine

diff-arccos = We use the derivative of the inverse cosine: { $formula }.
    .title = Derivative of the inverse cosine

diff-arctan = We use the derivative of the inverse tangent: { $formula }.
    .title = Derivative of the inverse tangent

diff-arccot = We use the derivative of the inverse cotangent: { $formula }.
    .title = Derivative of the inverse cotangent

diff-arcsec = We use the derivative of the inverse secant: { $formula }.
    .title = Derivative of the inverse secant

diff-arccsc = We use the derivative of the inverse cosecant: { $formula }.
    .title = Derivative of the inverse cosecant

diff-sinh = We use the derivative of the hyperbolic sine: { $formula }.
    .title = Derivative of the hyperbolic sine

diff-cosh = We use the derivative of the hyperbolic cosine: { $formula }.
    .title = Derivative of the hyperbolic cosine

diff-tanh = We use the derivative of the hyperbolic tangent: { $formula }.
    .title = Derivative of the hyperbolic tangent

diff-coth = We use the derivative of the hyperbolic cotangent: { $formula }.
    .title = Derivative of the hyperbolic cotangent

diff-sech = We use the derivative of the hyperbolic secant: { $formula }.
    .title = Derivative of the hyperbolic secant

diff-csch = We use the derivative of the hyperbolic cosecant: { $formula }.
    .title = Derivative of the hyperbolic cosecant

diff-arsinh = We use the derivative of the inverse hyperbolic sine: { $formula }.
    .title = Derivative of the inverse hyperbolic sine

diff-arcosh = We use the derivative of the inverse hyperbolic cosine: { $formula }.
    .title = Derivative of the inverse hyperbolic cosine

diff-artanh = We use the derivative of the inverse hyperbolic tangent: { $formula }.
    .title = Derivative of the inverse hyperbolic tangent

diff-exp = The exponential function is its own derivative: { $formula }.
    .title = Derivative of the exponential

diff-exp-base = For a constant base, the derivative of the exponential is the same exponential times the natural logarithm of the base: { $formula }.
    .title = Derivative of an exponential

diff-ln = We use the derivative of the natural logarithm: { $formula }.
    .title = Derivative of the natural logarithm

diff-ln-abs = The logarithm of an absolute value has the derivative one over the variable, for negative values as well as positive ones: { $formula }.
    .title = Derivative of ln of an absolute value

diff-log = For a constant base, the derivative of a logarithm is one over the variable times the natural logarithm of the base: { $formula }.
    .title = Derivative of a logarithm

diff-abs = The derivative of the absolute value is the variable divided by its absolute value, where the variable is not 0: { $formula }.
    .title = Derivative of the absolute value

diff-odd-root = We use the derivative of an odd root, which is real for negative values too: { $formula }.
    .title = Derivative of a root

## Special functions (differentiated by the one argument that depends on the variable)

diff-gamma = We use the derivative of the gamma function, which is the gamma function times the digamma function \(\psi = \Gamma'/\Gamma\): { $formula }.
    .title = Derivative of the gamma function

diff-digamma = The derivative of the digamma function is the next polygamma function: { $formula }.
    .title = Derivative of the digamma function

diff-polygamma = The derivative of a polygamma function is the polygamma function of the next order: { $formula }.
    .title = Derivative of a polygamma function

diff-elliptic-f = The elliptic integral of the first kind is an integral up to its amplitude, so its derivative by the amplitude is the integrand there: { $formula }.
    .title = Derivative of the elliptic integral F

diff-elliptic-e = The elliptic integral of the second kind is an integral up to its amplitude, so its derivative by the amplitude is the integrand there: { $formula }.
    .title = Derivative of the elliptic integral E

diff-elliptic-pi = The elliptic integral of the third kind is an integral up to its amplitude, so its derivative by the amplitude is the integrand there: { $formula }.
    .title = Derivative of the elliptic integral Π

diff-elliptic-k = We use the derivative of the complete elliptic integral of the first kind by its parameter: { $formula }.
    .title = Derivative of the elliptic integral K

diff-elliptic-e-complete = We use the derivative of the complete elliptic integral of the second kind by its parameter: { $formula }.
    .title = Derivative of the elliptic integral E

diff-hyp2f1 = Differentiating the hypergeometric series term by term raises each of its three parameters by one: { $formula }.
    .title = Derivative of the hypergeometric function

diff-uppergamma = The upper incomplete gamma function is an integral from its argument to infinity, so its derivative is minus the integrand there: { $formula }.
    .title = Derivative of the incomplete gamma function

diff-besselj = The derivative of the Bessel function of order 0 is minus the one of order 1. For the order n it is half of the difference of the ones of order n − 1 and n + 1: { $formula }.
    .title = Derivative of the Bessel function

diff-expint = The derivative of the exponential integral of order n is minus the one of order n − 1, which for n = 1 is an exponential divided by the variable: { $formula }.
    .title = Derivative of the exponential integral

## The value at a point, tangent and normal lines, implicit differentiation

diff-at-point = We find the derivative first, then evaluate it at { $point }.
    .title = Find the derivative

calc-substitute = We substitute { $point }.
    .title = Substitute { $point }

evaluate = We work out the value.
    .title = Evaluate

line-point = On the curve, { $formula }, so the line goes through the point { $point }.
    .title = Find the point on the curve

line-slope = The slope of the tangent line is the value of the derivative at { $point }.
    .title = Find the slope of the tangent

line-normal-slope = The normal line is perpendicular to the tangent, so its slope is the negative reciprocal of the tangent slope { $slope }.
    .title = Find the slope of the normal

line-vertical-normal = The tangent is horizontal, so the normal line is the vertical line { $formula }.
    .title = The normal line is vertical

line-point-slope = The line through { $point } with slope { $slope } has the point-slope form { $formula }.
    .title = Write the point-slope form

line-solve-for-y = We solve for { $y }.
    .title = Solve for { $y }

line-slope-intercept = We multiply out the bracket and combine the numbers, which gives the slope-intercept form { $form }.
    .title = Write in slope-intercept form

implicit-both-sides = We differentiate both sides with respect to { $x }. Since { $y } depends on { $x }, the chain rule gives a factor { $dy } each time we differentiate { $y }.
    .title = Differentiate both sides

implicit-collect = We move the terms with { $dy } to the left side and all other terms to the right side.
    .title = Collect the terms with { $dy }

implicit-factor = We take { $dy } out as a common factor.
    .title = Factor out { $dy }

implicit-divide = We divide both sides by { $c } to solve for { $dy }.
    .title = Solve for { $dy }
