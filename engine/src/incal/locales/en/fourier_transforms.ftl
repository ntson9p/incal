# Fourier transforms and their inverses (ADR-0022 §5)
assume-fourier-definition = We use the definition \(F(\omega) = \int_{ "{" }-\infty{ "}" }^{ "{" }\infty{ "}" } f(t)\,e^{ "{" }-i\omega t{ "}" }\,dt\), with the factor \(\frac{ "{" }1{ "}" }{ "{" }2\pi{ "}" }\) in the inverse transform. Other books put \(\frac{ "{" }1{ "}" }{ "{" }\sqrt{ "{" }2\pi{ "}" }{ "}" }\) in both (task fourier_unitary) or use \(e^{ "{" }-2\pi i\xi t{ "}" }\) (task fourier_frequency).
assume-fourier-unitary = We use the definition \(F(\omega) = \frac{ "{" }1{ "}" }{ "{" }\sqrt{ "{" }2\pi{ "}" }{ "}" }\int_{ "{" }-\infty{ "}" }^{ "{" }\infty{ "}" } f(x)\,e^{ "{" }-i\omega x{ "}" }\,dx\), with the same factor in the inverse transform.
assume-fourier-frequency = We use the definition \(F(\xi) = \int_{ "{" }-\infty{ "}" }^{ "{" }\infty{ "}" } f(x)\,e^{ "{" }-2\pi i\xi x{ "}" }\,dx\), with the frequency \(\xi\) in place of the angular frequency \(\omega = 2\pi\xi\).
assume-fourier-rect = \(\operatorname{ "{" }rect{ "}" }(t)\) is the rectangular pulse: 1 for \(|t| < \frac{ "{" }1{ "}" }{ "{" }2{ "}" }\) and 0 for \(|t| > \frac{ "{" }1{ "}" }{ "{" }2{ "}" }\).
assume-fourier-tri = \(\operatorname{ "{" }tri{ "}" }(t)\) is the triangular pulse: \(1 - |t|\) for \(|t| < 1\) and 0 for \(|t| > 1\).
assume-fourier-sinc = We use \(\operatorname{ "{" }sinc{ "}" }(t) = \frac{ "{" }\sin \pi t{ "}" }{ "{" }\pi t{ "}" }\), as in signal theory. For the other definition write \(\frac{ "{" }\sin t{ "}" }{ "{" }t{ "}" }\).
assume-z-one-sided = We use the one-sided Z transform \(X(z) = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } x[n]\,z^{ "{" }-n{ "}" }\).
transform-later = Z transforms and Mellin transforms come in a later version.
fourier-unknown = We could not find a formula for this transform.
fourier-no-letter = There is no free letter for the name of the transform.
fourier-none-growth = There is no Fourier transform: { $f } grows exponentially, so the integral has no value, and there is no generalized function for it either.

# -- the definition
fourier-definition = We put the function into the definition of the transform.
    .title = Write down the integral
fourier-definition-zero = We put the function into the definition. Where it is 0 there is nothing to integrate.
    .title = Write down the integral
fourier-definition-inverse = We put the function into the definition of the inverse transform.
    .title = Write down the integral
fourier-definition-inverse-zero = We put the function into the definition of the inverse transform. Where it is 0 there is nothing to integrate.
    .title = Write down the integral
fourier-by-even = The function is even. In \(e^{ "{" }-iu{ "}" } = \cos u - i\sin u\) the sine gives an odd product, and its integral is 0. The product with the cosine is even, so we integrate over the right half and double.
    .title = Use that the function is even
fourier-by-odd = The function is odd. In \(e^{ "{" }-iu{ "}" } = \cos u - i\sin u\) the cosine gives an odd product, and its integral is 0. The product with the sine is even, so we integrate over the right half and double.
    .title = Use that the function is odd
fourier-integral = Here \(i\) is a constant like any other.
    .title = Work out the integral
fourier-integrals = We work out every integral on its own. Here \(i\) is a constant like any other.
    .title = Work out the integrals
fourier-integral-real = We work out the integral.
    .title = Work out the integral
fourier-one-denominator = We write everything over one denominator and use \(i^2 = -1\).
    .title = Put the fractions together
fourier-one-integral = The result is { $value }.
    .title = Work out one integral
fourier-one-exponent = We put the exponents together.
    .title = Write one exponential function
fourier-falling = An antiderivative is { $antiderivative }. Its size is that of { $size }, up to powers of { $x }, so it goes to 0 for \({ $x } \to \infty\). Only the value at the lower end is left.
    .title = Integrate
fourier-falling-left = An antiderivative is { $antiderivative }. Its size is that of { $size }, up to powers of { $x }, so it goes to 0 for \({ $x } \to -\infty\). Only the value at the upper end is left.
    .title = Integrate
fourier-powers-of-i = We use \(i^2 = -1\) and simplify.
    .title = Simplify
fourier-simplify-powers = We use \(i^2 = -1\) and \(e^{ "{" }iu{ "}" } = \cos u + i\sin u\) and simplify.
    .title = Simplify

# -- the table
fourier-table = This is a row of the table: { $rule }.
    .title = Read the transform from the table
fourier-table-with = This is a row of the table: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
fourier-table-with-two = This is a row of the table: { $rule }. Here \({ $a } = { $value }\) and \({ $b } = { $speed }\).
    .title = Read the transform from the table
fourier-table-one = The constant 1 is a wave with the frequency 0. All of its transform sits at this one place, so it is a unit impulse. The transform back shows why: the impulse picks out \(e^0 = 1\).
    .title = Transform the constant
fourier-table-power = The transform of 1 is an impulse, and every factor { $x } gives a derivative of it.
    .title = Transform the power
fourier-table-one-inverse = The unit impulse at 0 has the transform 1, because it picks out \(e^0 = 1\).
    .title = Read the unit impulse from the table
fourier-table-power-inverse = The unit impulse has the transform 1, and every derivative of it brings a factor with { $x }.
    .title = Read the derivative of the impulse from the table
fourier-table-wave-cos-inverse-with = Two impulses, one on each side, have a cosine as their transform: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the impulses from the table
fourier-table-wave-cos-inverse = Two impulses, one on each side, have a cosine as their transform: { $rule }.
    .title = Read the impulses from the table
fourier-table-wave-sin-inverse-with = Two impulses with opposite signs have a sine as their transform: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the impulses from the table
fourier-table-wave-sin-inverse = Two impulses with opposite signs have a sine as their transform: { $rule }.
    .title = Read the impulses from the table
fourier-table-wave-complex-inverse-with = An impulse at another place has such a wave as its transform: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the impulse from the table
fourier-table-wave-complex-inverse = An impulse at another place has such a wave as its transform: { $rule }.
    .title = Read the impulse from the table
fourier-table-wave-cos-with = A cosine has only two frequencies, one on each side, and an impulse for each: { $rule }. Here \({ $a } = { $value }\).
    .title = Transform the cosine
fourier-table-wave-cos = A cosine has only two frequencies, one on each side, and an impulse for each: { $rule }.
    .title = Transform the cosine
fourier-table-wave-sin-with = A sine has only two frequencies, one on each side, and an impulse for each: { $rule }. Here \({ $a } = { $value }\).
    .title = Transform the sine
fourier-table-wave-sin = A sine has only two frequencies, one on each side, and an impulse for each: { $rule }.
    .title = Transform the sine
fourier-table-wave-complex-with = This wave has only one frequency, so its transform is one impulse: { $rule }. Here \({ $a } = { $value }\).
    .title = Transform the wave
fourier-table-wave-complex = This wave has only one frequency, so its transform is one impulse: { $rule }.
    .title = Transform the wave
fourier-table-step = The step function is \(\frac{ "{" }1{ "}" }{ "{" }2{ "}" } + \frac{ "{" }1{ "}" }{ "{" }2{ "}" }\operatorname{ "{" }sgn{ "}" }({ $x })\). The constant gives the impulse, and the sign function gives the fraction.
    .title = Read the transform of the step function from the table
fourier-table-step-left = This step function is \(\frac{ "{" }1{ "}" }{ "{" }2{ "}" } - \frac{ "{" }1{ "}" }{ "{" }2{ "}" }\operatorname{ "{" }sgn{ "}" }({ $x })\). The constant gives the impulse, and the sign function gives the fraction.
    .title = Read the transform of the step function from the table
fourier-table-sign = The sign function does not go to 0, but it is the limit of \(e^{ "{" }-a|{ $x }|{ "}" }\operatorname{ "{" }sgn{ "}" }({ $x })\) for \(a \to 0\). The limit of the transforms is this fraction.
    .title = Read the transform of the sign function from the table
fourier-table-one-over = This function has a pole at 0, and we take the integral from both sides evenly (the principal value). The cosine part is odd, so it gives 0, and the sine part gives \(\int_{ "{" }-\infty{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }\sin u{ "}" }{ "{" }u{ "}" }\,du = \pi\) with the sign of the frequency.
    .title = Read the transform from the table
fourier-table-one-over-power = Up to a factor this is a derivative of \(\frac{ "{" }1{ "}" }{ "{" }{ $x }{ "}" }\), and every derivative brings a factor with the frequency. So the transform of \(\frac{ "{" }1{ "}" }{ "{" }{ $x }{ "}" }\), a sign function, gets a power in front.
    .title = Read the transform from the table
fourier-table-bar = This is a row of the longer tables, for powers of \(|{ $x }|\).
    .title = Read the transform from a longer table
fourier-table-bell-with = The transform of a bell curve is a bell curve again: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform of the bell curve from the table
fourier-table-bell = The transform of a bell curve is a bell curve again: { $rule }.
    .title = Read the transform of the bell curve from the table
fourier-table-long = This is a row of the longer tables: { $rule }.
    .title = Read the transform from a longer table
fourier-table-long-with = This is a row of the longer tables: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from a longer table
fourier-table-sine-over = The transform is a window, 1 or another constant inside and 0 outside: { $rule }.
    .title = Read the transform from the table
fourier-table-sine-over-with = The transform is a window, constant inside and 0 outside: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
fourier-table-sine-over-squared = The transform is a triangle: { $rule }.
    .title = Read the transform from the table
fourier-table-sine-over-squared-with = The transform is a triangle: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
fourier-table-sinc = Here \(\operatorname{ "{" }sinc{ "}" } u = \frac{ "{" }\sin \pi u{ "}" }{ "{" }\pi u{ "}" }\). The transform is a window, constant inside and 0 outside.
    .title = Read the transform from the table
fourier-table-poles = This function has two poles, and we take the integral from both sides evenly (the principal value): { $rule }.
    .title = Read the transform from the table
fourier-table-poles-with = This function has two poles, and we take the integral from both sides evenly (the principal value): { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table

# -- sums
fourier-zero = The function is 0, and so is its transform.
    .title = Transform 0
fourier-linear = The transform of a sum is the sum of the transforms, and a constant factor stays in front.
    .title = Split the sum and take out constants
fourier-each = We find every transform on its own.
    .title = Find each transform
fourier-each-table = We read every transform from the table.
    .title = Use the table for each part
fourier-one = The result is { $value }.
    .title = Find one of the transforms
fourier-simplify = We simplify.
    .title = Simplify
fourier-waves-together = We use \(e^{ "{" }iu{ "}" } + e^{ "{" }-iu{ "}" } = 2\cos u\) and \(e^{ "{" }iu{ "}" } - e^{ "{" }-iu{ "}" } = 2i\sin u\).
    .title = Write the exponentials as waves

# -- impulses
fourier-impulse = The impulse at \({ $x } = { $a }\) picks out one value of everything it is multiplied by: \(\int g({ $x })\,\delta({ $x } - a)\,d{ $x } = g(a)\). Here the function next to it has the value { $value }.
    .title = Use the impulse
fourier-impulse-alone = The impulse at \({ $x } = { $a }\) picks out the value of the exponential function at this place.
    .title = Use the impulse
fourier-impulse-zero = The impulse at \({ $x } = 0\) picks out the value of the exponential function at 0, and \(e^0 = 1\).
    .title = Use the impulse
fourier-impulse-scaled = The impulse is at \({ $x } = { $a }\). The factor { $k } in front of { $x } makes it weaker: \(\delta(k{ $x }) = \frac{ "{" }\delta({ $x }){ "}" }{ "{" }|k|{ "}" }\).
    .title = Use the impulse
fourier-impulse-slope = A derivative of the impulse picks out a derivative: \(\int g({ $x })\,\delta^{ "{" }(n){ "}" }({ $x } - a)\,d{ $x } = (-1)^n g^{ "{" }(n){ "}" }(a)\). Here \(n = { $n }\), \(a = { $a }\), and \(g\) is the exponential function.
    .title = Use the derivative of the impulse
fourier-impulse-slope-times = A derivative of the impulse picks out a derivative: \(\int g({ $x })\,\delta^{ "{" }(n){ "}" }({ $x } - a)\,d{ $x } = (-1)^n g^{ "{" }(n){ "}" }(a)\). Here \(n = { $n }\), \(a = { $a }\), and \(g\) is the product of { $g } and the exponential function.
    .title = Use the derivative of the impulse

# -- the rules
fourier-frequency-shift = A factor of this kind moves the transform: { $rule }. Here \({ $a } = { $value }\), and { $inner }.
    .title = Move the transform
fourier-modulation = A wave as a factor moves the transform to both sides: { $rule }. Here \({ $a } = { $value }\), and { $inner }.
    .title = Move the transform to both sides
fourier-phase-out = We take the constant out of the wave with the formula { $formula }.
    .title = Split the wave
fourier-shift = The function is moved by { $value }. The rule for this is { $rule }. Here \({ $a } = { $value }\) and { $g }, and { $inner }.
    .title = Use the rule for a shift
fourier-reverse = The function is a mirrored one, and its transform is mirrored too: { $rule }. Here { $g }, and { $inner }.
    .title = Use the rule for a mirrored function
fourier-times-power = Multiplication by a power of the variable becomes a derivative: { $rule }. Here { $inner }.
    .title = Use the rule for multiplication by a power
fourier-work-out-slope = We work out the derivative.
    .title = Work out the derivative
fourier-work-out-slopes = We work out the derivatives, one after the other.
    .title = Work out the derivative
fourier-slope = A derivative becomes a multiplication: { $rule }. Here { $inner }.
    .title = Use the rule for derivatives
fourier-area = An integral from \(-\infty\) on becomes a division, and the area under the whole function gives an impulse: { $rule }. Here { $inner }, and its value at 0 is { $zero }.
    .title = Use the rule for integrals
fourier-convolution = This integral is the convolution of { $f } and { $g }. The transform of a convolution is a product: { $rule }.
    .title = Use the rule for convolutions
fourier-product = The transform of a product is a convolution of the transforms: { $rule }. Here { $first } and { $second }.
    .title = Use the rule for products

# -- another form of the function
fourier-with-steps = We write the function with step functions. At every place where the rule changes, we add the difference between the new and the old rule: { $f }.
    .title = Write the pieces with step functions
fourier-bars = The root of a square is never negative, so \(\sqrt{ "{" }x^2{ "}" } = |x|\): { $f }.
    .title = Write the root with bars
fourier-normal = We take the factor of { $x } out: { $f }.
    .title = Take the factor out
fourier-square = We complete the square in the exponent: { $square }. So the function is { $f }.
    .title = Complete the square
fourier-exponents-together = We add the exponents, because \(e^a e^b = e^{ "{" }a+b{ "}" }\): { $f }.
    .title = Write one exponential function
fourier-exponent-apart = A sum in the exponent gives a product: { $f }.
    .title = Split the exponential function
fourier-waves-apart = We write the powers and products of waves as a sum: { $formula }. So the function is { $f }.
    .title = Write the waves as a sum
fourier-hyperbolic = We write the function with exponential functions: { $formula }. So the function is { $f }.
    .title = Write the function with exponential functions
fourier-sinc-written = We use \(\operatorname{ "{" }sinc{ "}" } u = \frac{ "{" }\sin \pi u{ "}" }{ "{" }\pi u{ "}" }\): { $f }.
    .title = Write out the sinc function
fourier-sech-written = We use \(\operatorname{ "{" }sech{ "}" } u = \frac{ "{" }1{ "}" }{ "{" }\cosh u{ "}" }\): { $f }.
    .title = Write out the hyperbolic secant
fourier-euler = We use Euler's formula \(e^{ "{" }iu{ "}" } = \cos u + i\sin u\): { $f }.
    .title = Use Euler's formula
fourier-expand = We write the function as a sum: { $f }.
    .title = Write the function as a sum

# -- rational functions
fourier-fractions = We split the fraction into simple ones. We write it as { $ansatz }, multiply by { $below } and compare: { $equation }. This gives { $values }.
    .title = Split into partial fractions
fourier-fractions-turning = We write { $s }. Then the fraction has only real numbers, and we can split it as usual: we write it as { $ansatz }, multiply by { $below } and compare: { $equation }. This gives { $values }.
    .title = Split into partial fractions
fourier-divide = The numerator has at least the degree of the denominator, so we divide first: { $f }.
    .title = Divide the polynomials
fourier-normal-fraction = We write the fraction in the form that the table has: { $f }.
    .title = Write the fraction as in the table
fourier-square-below = We complete the square in the denominator: { $square }. So the function is { $f }.
    .title = Complete the square
fourier-factor-i = We want \(i\) next to every variable, so we write the function as { $f }.
    .title = Take out a factor i

# -- functions without a formula
fourier-name = We call the transform of { $f } { $value }.
    .title = Name the transform
fourier-name-shift = We write { $name }. A shift of the variable becomes a factor: { $rule }.
    .title = Use the rule for a shift
fourier-name-reverse = We write { $name }. The transform of a mirrored function is mirrored too: { $rule }.
    .title = Use the rule for a mirrored function
fourier-name-scale = We write { $name }. A factor of the variable goes over to the transform: { $rule }.
    .title = Use the rule for a factor of the variable
fourier-name-scale-shift = We write { $name }. The rules for a factor and for a shift together are { $rule }.
    .title = Use the rules for a factor and a shift

# -- notes
fourier-note-general = The function does not fall to 0 for \({ $x } \to \pm\infty\), so the integral in the definition has no value. This is the transform in the sense of generalized functions, as the tables give it.
fourier-note-principal = The integral in the definition has no value as it stands. This is the transform in the sense of generalized functions: at a pole the integral is taken from both sides evenly (the principal value).
fourier-note-hole = At \({ $place }\) this formula has no value. The transform is { $value } there.
fourier-in-pieces = In pieces this is { $f }.
