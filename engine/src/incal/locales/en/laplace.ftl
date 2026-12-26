# Laplace transforms (ADR-0021)
route-pieces-later = Functions in pieces, the unit step function and the unit impulse are supported in transforms (Laplace, Fourier, Mellin and Z), Fourier series (task fourier_series) and differential equations; other problems with them come in a later version.
route-transform-task = Choose the task of the transform (laplace, inverse_laplace, fourier, inverse_fourier, mellin, inverse_mellin, z_transform or inverse_z_transform) or auto.
route-transform-twice = The input is a transform already: choose the task auto, or write only the function to transform.
route-transform-form = Write one transform, for example \mathcal{ "{" }L{ "}" }\{ "{" }t e^{ "{" }2t{ "}" }\{ "}" }, and after it only definitions such as f(t)=t^2, values such as y(0)=1 and conditions such as a>0.
route-transform-period = For a periodic function, write the transform of the function alone, its values on one period, and f(t+T)=f(t).
route-transform-real = Laplace and Mellin transforms with complex numbers are not supported yet.
route-fourier-real = Fourier series of functions with complex values are not supported yet.
route-transform-laplace-only = Values such as y(0)=1 and a period f(t+T)=f(t) are read for Laplace transforms only. For a periodic function there is the task fourier_series.
route-transform-form-fourier = Write one transform, for example \mathcal{ "{" }F{ "}" }\{ "{" }e^{ "{" }-|t|{ "}" }\{ "}" }, and after it only definitions such as f(t)=e^{ "{" }-|t|{ "}" } and conditions such as a>0.
route-transform-form-mellin = Write one transform, for example \mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-x{ "}" }\{ "}" }, and after it only definitions such as f(x)=e^{ "{" }-x{ "}" } and conditions such as a>0. An inverse transform can have its strip after a comma, such as 0<s<1.
route-transform-form-z-transform = Write one transform, for example \mathcal{ "{" }Z{ "}" }\{ "{" }n 2^n\{ "}" }, and after it only definitions such as x_n=2^n and conditions such as a>0.
route-transform-letter = An inverse transform starts from an expression in s, for example \mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }\frac{ "{" }1{ "}" }{ "{" }s^2+1{ "}" }\{ "}" }. Here only the letter t occurs. For the transform of a function of t, write \mathcal{ "{" }L{ "}" } without the exponent.
route-transform-inside = Write one transform at a time.

# -- the table
laplace-table = This is a row of the table: { $rule }.
    .title = Read the transform from the table
laplace-table-with = This is a row of the table: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
laplace-table-one = The transform of 1 is \(\int_0^\infty e^{ "{" }-st{ "}" }\,dt = \frac{ "{" }1{ "}" }{ "{" }s{ "}" }\).
    .title = Transform the constant
laplace-table-step-zero = The transform begins at 0, and from there on the step function is 1.
    .title = Transform the step function
laplace-table-impulse-zero = The unit impulse at 0 has the transform 1. We count the impulse at 0 in full.
    .title = Transform the unit impulse
laplace-table-gamma = For a power that is not a whole number the table has the gamma function: { $rule }.
    .title = Read the transform from the table
laplace-table-gamma-with = For a power that is not a whole number the table has the gamma function: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
laplace-table-power-wave = This is a row of the longer tables, with the gamma function. The power is { $p } and the angular speed { $a }.
    .title = Read the transform from the table
laplace-table-long = This is a row of the longer tables of transforms.
    .title = Read the transform from a longer table

# -- the rules
laplace-linear = The transform of a sum is the sum of the transforms, and a constant factor stays in front.
    .title = Split the sum and take out constants
laplace-common = The parts have no transforms alone, because each of them is too large near 0. So we keep them together: { $f }.
    .title = Write the parts over one denominator
laplace-each = We find every transform on its own.
    .title = Find each transform
laplace-each-table = We read every transform from the table.
    .title = Use the table for each part
laplace-one = The result is { $value }.
    .title = Find one of the transforms
laplace-simplify = We simplify.
    .title = Simplify
laplace-collect = We put the terms with the same transform together.
    .title = Collect the terms
laplace-zero = The function is 0, and so is its transform.
    .title = Transform 0
laplace-shift-s = The factor \(e^{ "{" }at{ "}" }\) moves the transform by \(a\): \(\mathcal{ "{" }L{ "}" }\{ "{" }e^{ "{" }at{ "}" }g(t)\{ "}" } = G(s-a)\). Without this factor we have { $inner }. Now \(a = { $a }\), so we write { $there } in place of { $s }.
    .title = Use the shift for the exponential factor
laplace-shift-t = A function that begins at \(t = a\) has the transform \(\mathcal{ "{" }L{ "}" }\{ "{" }g(t)\,{ $jump }\{ "}" } = e^{ "{" }-as{ "}" }\,\mathcal{ "{" }L{ "}" }\{ "{" }g(t+a)\{ "}" }\). Here \(a = { $a }\) and \(g(t) = { $g }\). With { $later } in place of { $t } this is { $h }.
    .title = Use the shift for the step function
laplace-shift-t-ready = The function is { $h }, moved to the right by { $a }: \(\mathcal{ "{" }L{ "}" }\{ "{" }h(t-a)\,{ $jump }\{ "}" } = e^{ "{" }-as{ "}" }\,\mathcal{ "{" }L{ "}" }\{ "{" }h(t)\{ "}" }\).
    .title = Use the shift for the step function
laplace-step-is-one = For { $t } above 0 the step function { $step } is 1, so we can leave it out.
    .title = Leave out the step function
laplace-divide-t = Division by \(t\) becomes an integral: \(\mathcal{ "{" }L{ "}" }\left\{ "{" }\frac{ "{" }g(t){ "}" }{ "{" }t{ "}" }\right\{ "}" } = \int_s^\infty G(u)\,du\), where \(G\) is the transform of \(g\). Here { $inner }.
    .title = Use the rule for division by t
laplace-integrate = An antiderivative is { $antiderivative }, and it goes to 0 for \({ $u } \to \infty\). So only the value at the lower end is left.
    .title = Work out the integral
laplace-times-t = Multiplication by \(t\) becomes a derivative: \(\mathcal{ "{" }L{ "}" }\{ "{" }t\,g(t)\{ "}" } = -G'(s)\), where \(G\) is the transform of \(g\). Here { $inner }.
    .title = Use the rule for multiplication by t
laplace-times-power = Multiplication by \(t^n\) becomes a derivative: \(\mathcal{ "{" }L{ "}" }\{ "{" }t^n g(t)\{ "}" } = (-1)^n G^{ "{" }(n){ "}" }(s)\), where \(G\) is the transform of \(g\). Here \(n = { $n }\) and { $inner }.
    .title = Use the rule for multiplication by a power of t
laplace-differentiate = We work out the derivative.
    .title = Work out the derivative
laplace-product-rule = We use the product rule for every term and put the terms together.
    .title = Work out the derivative
laplace-slope = The derivative is { $value }.
    .title = Differentiate
laplace-expand = We write the function as a sum: { $f }. Then every part is in the table or next to it.
    .title = Write the function as a sum
laplace-expand-trig = We write the function as a sum with the formula { $formula }.
    .title = Write the waves as a sum
laplace-expand-trig-more = We write the powers and products of sine and cosine as a sum of simple waves: { $f }.
    .title = Write the waves as a sum
laplace-expand-power = A sum in the exponent gives a product: { $formula }. So the function is { $f }.
    .title = Take the constant out of the exponent
laplace-expand-hyperbolic = We write the function with exponential functions: { $formula }.
    .title = Write the function with exponential functions
laplace-pieces = We write the function with step functions. At every place where the rule changes, we add the difference between the new and the old rule: { $f }.
    .title = Write the pieces with step functions
laplace-period = The function has the period \(T = { $a }\). So one period is enough: \(\mathcal{ "{" }L{ "}" }\{ "{" }f(t)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }1-e^{ "{" }-Ts{ "}" }{ "}" }\int_0^T e^{ "{" }-st{ "}" }f(t)\,dt\). The integral is the transform of the first period, with 0 after it.
    .title = Use the period
laplace-period-own = The function { $f } repeats with the period \(T = { $a }\). So one period is enough: \(\mathcal{ "{" }L{ "}" }\{ "{" }f(t)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }1-e^{ "{" }-Ts{ "}" }{ "}" }\int_0^T e^{ "{" }-st{ "}" }f(t)\,dt\). The integral is the transform of the first period, with 0 after it.
    .title = Use the period

# -- impulses
laplace-impulse = The impulse at \(t = { $a }\) picks out one value: \(\int g(t)\,\delta(t-a)\,dt = g(a)\). So the transform is \(g(a)\,e^{ "{" }-as{ "}" }\), and \(g(a) = { $value }\).
    .title = Use the impulse
laplace-impulse-before = The impulse is at { $a }, before the transform begins. So nothing is left.
    .title = Leave out the impulse
laplace-impulse-derivative = A derivative of the impulse picks out a derivative: \(\int g(t)\,\delta^{ "{" }(n){ "}" }(t-a)\,dt = (-1)^n g^{ "{" }(n){ "}" }(a)\). We use it for the product of { $g } and \(e^{ "{" }-st{ "}" }\) with \(n = { $n }\) and \(a = { $a }\).
    .title = Use the derivative of the impulse
laplace-impulse-scaled = The impulse is at \(t = { $a }\). The factor { $k } in front of { $t } makes it weaker: \(\delta(kt) = \frac{ "{" }\delta(t){ "}" }{ "{" }|k|{ "}" }\).
    .title = Use the impulse

# -- functions without a formula
laplace-name = We call the transform of { $f } { $value }.
    .title = Name the transform
laplace-scale = A factor of the variable goes over to the transform: \(\mathcal{ "{" }L{ "}" }\{ "{" }f(kt)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }k{ "}" }F\left(\frac{ "{" }s{ "}" }{ "{" }k{ "}" }\right)\). Here \(k = { $k }\).
    .title = Use the rule for a factor of t
laplace-derivative = A derivative becomes a multiplication by \(s\), and the values at 0 come in: \(\mathcal{ "{" }L{ "}" }\{ "{" }f'(t)\{ "}" } = sF(s) - f(0)\). We use this once for every derivative.
    .title = Use the rule for derivatives
laplace-inner-slope = First we work out the derivative inside: { $f }.
    .title = Work out the derivative
laplace-integral = An integral from 0 to \(t\) becomes a division by \(s\): \(\mathcal{ "{" }L{ "}" }\left\{ "{" }\int_0^t g(v)\,dv\right\{ "}" } = \frac{ "{" }G(s){ "}" }{ "{" }s{ "}" }\). Here { $inner }.
    .title = Use the rule for integrals
laplace-convolution = This integral is the convolution of { $f } and { $g }. The transform of a convolution is the product of the transforms.
    .title = Use the rule for convolutions

# -- inverse transforms: the table
laplace-inverse-table = This is a row of the table, from right to left: { $rule }.
    .title = Read the function from the table
laplace-inverse-table-with = This is a row of the table, from right to left: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the function from the table
laplace-inverse-table-one = The constant 1 has the transform \(\frac{ "{" }1{ "}" }{ "{" }s{ "}" }\).
    .title = Read the function from the table
laplace-inverse-table-gamma = This is a row of the table with the gamma function: { $rule }.
    .title = Read the function from the table
laplace-inverse-table-gamma-with = This is a row of the table with the gamma function: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the function from the table
laplace-inverse-one = The unit impulse at 0 has the transform 1.
    .title = Read the unit impulse from the table
laplace-inverse-power-of-s = The transform of the unit impulse is 1, and every derivative of it brings a factor \(s\).
    .title = Read the derivative of the impulse from the table
laplace-inverse-table-long = This is a row of the longer tables of transforms.
    .title = Read the function from a longer table
laplace-zero-inverse = Only the function 0 has the transform 0.
    .title = Take the inverse transform of 0

# -- inverse transforms: the rules
laplace-linear-inverse = We take the inverse transform of each part, and constant factors stay in front.
    .title = Split the sum and take out constants
laplace-one-inverse = The result is { $value }.
    .title = Find one of the inverse transforms
laplace-split = We write the expression as a sum: { $f }.
    .title = Split the fraction
laplace-normal = We take the numbers out of the fraction, so that it looks like a row of the table: { $f }.
    .title = Take out the numbers
laplace-divide = The numerator has at least the degree of the denominator. So we divide first: { $f }. The part without a fraction gives impulses at \(t = 0\).
    .title = Divide the polynomials
laplace-fractions = We split the fraction into simple fractions of the form { $ansatz }. We multiply by { $below }: { $equation }. Both sides are the same for every \(s\), and this gives { $values }.
    .title = Split into partial fractions
laplace-square = We complete the square in the denominator: { $square }. We write the numerator with the same bracket.
    .title = Complete the square
laplace-square-root = We complete the square under the root: { $square }.
    .title = Complete the square
laplace-shift-s-inverse = Every { $s } stands in the bracket \({ $s } - a\) with \(a = { $a }\). This shift gives the factor \(e^{ "{" }at{ "}" }\): \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }G(s-a)\{ "}" } = e^{ "{" }at{ "}" }g(t)\).
    .title = Use the shift for the exponential factor
laplace-shift-t-inverse = The factor \(e^{ "{" }-as{ "}" }\) with \(a = { $a }\) means that the function begins at \(t = a\): \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }e^{ "{" }-as{ "}" }G(s)\{ "}" } = g(t-a)\,{ $jump }\). Without this factor we have { $inner }. Now we write { $later } in place of { $t }.
    .title = Use the shift for the step function
laplace-power-with-s = We have \(\frac{ "{" }s{ "}" }{ "{" }(s^2+c)^m{ "}" } = -\frac{ "{" }1{ "}" }{ "{" }2(m-1){ "}" }\frac{ "{" }d{ "}" }{ "{" }ds{ "}" }\frac{ "{" }1{ "}" }{ "{" }(s^2+c)^{ "{" }m-1{ "}" }{ "}" }\), and a derivative of the transform means a factor \(-t\). Here \(m = { $m }\) and { $inner }.
    .title = Use the rule for multiplication by t
laplace-power-alone = With \(h(t) = { $h }\), which has the transform \(\frac{ "{" }s{ "}" }{ "{" }(s^2+c)^m{ "}" }\), we use \(\frac{ "{" }1{ "}" }{ "{" }(s^2+c)^m{ "}" } = \frac{ "{" }1{ "}" }{ "{" }c{ "}" }\left(\frac{ "{" }1{ "}" }{ "{" }(s^2+c)^{ "{" }m-1{ "}" }{ "}" } - s\cdot\frac{ "{" }s{ "}" }{ "{" }(s^2+c)^m{ "}" }\right)\). A factor \(s\) means a derivative, because \(h(0) = 0\). Here \(m = { $m }\), \(c = { $gamma }\) and { $inner }.
    .title = Go down one power
laplace-by-derivative = The derivative of the transform is simpler, and it belongs to \(-t f(t)\). So \(f(t) = \frac{ "{" }(-1)^n{ "}" }{ "{" }t^n{ "}" }\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }F^{ "{" }(n){ "}" }(s)\{ "}" }\). Here \(n = { $n }\), and the derivative is { $g }.
    .title = Use the derivative of the transform
laplace-name-inverse = { $f } is the transform of { $value }.
    .title = Name the function
laplace-shift-s-named = The shift by \(a = { $a }\) gives the factor \(e^{ "{" }at{ "}" }\): \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }F(s-a)\{ "}" } = e^{ "{" }at{ "}" }f(t)\).
    .title = Use the shift for the exponential factor
laplace-scale-inverse = A factor of \(s\) goes over to the function: \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }F(ks)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }k{ "}" }f\left(\frac{ "{" }t{ "}" }{ "{" }k{ "}" }\right)\). Here \(k = { $k }\).
    .title = Use the rule for a factor of s
laplace-slope-inverse = A derivative of the transform means a factor \(-t\): \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }F^{ "{" }(n){ "}" }(s)\{ "}" } = (-1)^n t^n f(t)\). Here \(n = { $n }\).
    .title = Use the rule for multiplication by t
laplace-slope-of-unknown = A factor \(s\) means a derivative: \(\mathcal{ "{" }L{ "}" }\{ "{" }f'(t)\{ "}" } = sF(s) - f(0)\), and in the same way for higher derivatives. This gives { $value }.
    .title = Use the rule for derivatives
laplace-integral-inverse = A division by \(s\) means an integral from 0 to \(t\): \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\left\{ "{" }\frac{ "{" }G(s){ "}" }{ "{" }s{ "}" }\right\{ "}" } = \int_0^t g(v)\,dv\). Here { $inner }.
    .title = Use the rule for integrals
laplace-convolution-inverse = A product of transforms belongs to a convolution: \(\mathcal{ "{" }L{ "}" }^{ "{" }-1{ "}" }\{ "{" }F(s)G(s)\{ "}" } = \int_0^t f(v)\,g(t-v)\,dv\). Here { $left } and { $right }.
    .title = Use the rule for convolutions

# -- what the pipeline says
laplace-unknown = We do not find a formula for this transform.
laplace-no-letter = The problem uses too many letters: no letter is left for the solution.
laplace-gap = The function has no value for some \(t \ge 0\). Give a rule for every \(t \ge 0\), or a period, for example \(f(t+2) = f(t)\).
laplace-impulse-jump = The impulse stands at a place where the other factor jumps. Then the product has no meaning.
laplace-unknown-shift = The transform of { $f } cannot be written with the transform of the function alone, because the values before 0 count too. With a step function, as in \(f(t-2)\,u(t-2)\), it can.
laplace-none-zero = There is no transform: near \(t = 0\) the function { $f } is too large, and the integral \(\int_0^\infty e^{ "{" }-st{ "}" }f(t)\,dt\) has no value for any \(s\).
laplace-none-pole = There is no transform: the function { $f } has a pole at \({ $t } = { $a }\), and there the integral \(\int_0^\infty e^{ "{" }-st{ "}" }f(t)\,dt\) has no value for any \(s\).
laplace-none-growth = There is no transform: { $f } grows faster than every \(e^{ "{" }ct{ "}" }\). So \(\int_0^\infty e^{ "{" }-st{ "}" }f(t)\,dt\) has no value for any \(s\).
laplace-factorial = For a whole number { $n } we have \(\Gamma({ $n }+1) = { $n }!\).
laplace-euler = Here \(\gamma = 0.5772\dots\) is Euler's constant.
laplace-every-s = The transform exists for every { $s }.
laplace-unknown-inverse = We do not find a formula for this inverse transform.
laplace-none-advance = There is no function with this transform: for large \(s\) the expression { $f } grows, but \(\int_0^\infty e^{ "{" }-st{ "}" }f(t)\,dt\) goes to 0.
laplace-none-limit = There is no function with this transform: for large \(s\) the expression { $f } does not go to 0, but \(\int_0^\infty e^{ "{" }-st{ "}" }f(t)\,dt\) does.
laplace-in-pieces = The same function in pieces: { $f }.
laplace-after-zero = The result holds for \({ $t } \ge 0\).
laplace-ode-impulse-first = The given values are those just before \({ $t } = 0\); the impulse at \({ $t } = 0\) comes after them.

# -- differential equations
laplace-ode-transform = We take the Laplace transform of both sides. We write { $names }.
    .title = Take the Laplace transform of both sides
laplace-ode-transform-both = We take the Laplace transform of both sides of each equation. We write { $names }.
    .title = Take the Laplace transform of both equations
laplace-ode-values = We put in the given values { $values }.
    .title = Put in the given values
laplace-ode-values-letters = No values at 0 are given. So we use constants: { $letters }.
    .title = Use constants for the values at 0
laplace-ode-values-some = We put in { $values }. The other values at 0 are not given, so we use constants for them: { $letters }.
    .title = Put in the values at 0
laplace-ode-solve = This is a linear equation for { $image }, and we solve it.
    .title = Solve for the transform
laplace-ode-collect = We bring all terms with { $image } to the left side and the others to the right side.
    .title = Collect the terms
laplace-ode-divide = We divide by { $front }.
    .title = Divide
laplace-ode-collect-both = We bring the terms with { $images } to the left side and the others to the right side.
    .title = Collect the terms
laplace-ode-one-image = We solve the two linear equations for { $image }.
    .title = Solve for one of the transforms
laplace-ode-eliminate = We multiply one equation by { $first } and the other one by { $second }, and subtract. Then { $other } is gone.
    .title = Eliminate the other transform
laplace-ode-put-image = We put { $known } into the other equation and solve it for { $image }.
    .title = Put in what we know
laplace-ode-inverse = The solution { $y } is the inverse transform of { $image }.
    .title = Go back with the inverse transform
laplace-ode-constants = The other given values fix the constants: { $constants }.
    .title = Find the constants
laplace-ode-linear = The Laplace transform solves linear equations only: the function and its derivatives may not be multiplied with each other or be inside another function.
laplace-ode-kernel = The Laplace transform needs a convolution under the integral, as in \(\int_0^t y(\tau)\,k(t-\tau)\,d\tau\). Here the function next to the unknown one does not depend on \({ $t } - { $v }\) alone.
laplace-ode-constant = The Laplace transform solves linear equations with constant coefficients. Here a coefficient depends on { $t }.
laplace-ode-no-formula = We do not find a formula for the solution with the Laplace transform.
laplace-ode-move = The values are given at { $place }, not at 0. So we use { $time } and { $functions }. The derivatives stay the same.
    .title = Move the starting place to 0
laplace-ode-move-back = We put in { $time }.
    .title = Go back to the first variable
laplace-ode-value-equation = We put the solution into { $value }.
    .title = Use a given value
laplace-ode-values-count = There are too few or too many given values for this method.
laplace-ode-values-not-one = The given values do not fix exactly one solution.
