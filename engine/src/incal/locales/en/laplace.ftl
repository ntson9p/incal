# Laplace transforms (ADR-0021)
route-pieces-later = Functions in pieces, the unit step function and the unit impulse are supported in Laplace transforms and differential equations; other problems with them come in a later version.
route-transform-task = Choose the task laplace, inverse_laplace or auto for a transform.
route-transform-twice = The input is a transform already: choose the task auto, or write only the function to transform.
route-transform-form = Write one transform, for example \mathcal{ "{" }L{ "}" }\{ "{" }t e^{ "{" }2t{ "}" }\{ "}" }, and after it only definitions such as f(t)=t^2 and conditions such as a>0.
route-transform-period = For a periodic function, write the transform of the function alone, its values on one period, and f(t+T)=f(t).
route-transform-real = Transforms with complex numbers are not supported yet.
route-transform-inside = Write one transform at a time.
ode-laplace-later = Differential equations with a step function, an impulse or a function in pieces come with the next version.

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
laplace-shift-t = A function that begins at \(t = a\) has the transform \(\mathcal{ "{" }L{ "}" }\{ "{" }g(t)\,u(t-a)\{ "}" } = e^{ "{" }-as{ "}" }\,\mathcal{ "{" }L{ "}" }\{ "{" }g(t+a)\{ "}" }\). Here \(a = { $a }\) and \(g(t) = { $g }\). With { $later } in place of { $t } this is { $h }.
    .title = Use the shift for the step function
laplace-shift-t-ready = The function is { $h }, moved to the right by { $a }: \(\mathcal{ "{" }L{ "}" }\{ "{" }h(t-a)\,u(t-a)\{ "}" } = e^{ "{" }-as{ "}" }\,\mathcal{ "{" }L{ "}" }\{ "{" }h(t)\{ "}" }\).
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
laplace-inverse-later = Inverse Laplace transforms come with the next version.
