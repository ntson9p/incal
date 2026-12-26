# Fourier series (ADR-0022)
route-fourier-form = Write a function with its interval, for example f(x)=x, -\pi<x<\pi, and after it only its period and conditions such as a>0.
route-fourier-interval = The interval of the function has no length.
route-fourier-half = A sine series or a cosine series starts from the function on 0<x<L, half of a period. Write such an interval, or choose the task fourier_series.
route-fourier-period = The interval has to be one period of the function long. Write the values of the function on a whole period.
route-fourier-order = The order of the ends of the pieces is not clear. Write the ranges from left to right, for example 0<x<a and a<x<b.
route-fourier-pieces = Write every piece with its range, for example 0<x<\pi.
route-fourier-overlap = Two pieces give the function different values at the same places. Write ranges that do not overlap.
route-fourier-infinite = The interval has to have two ends: a Fourier series is for a function that repeats with a period.
route-fourier-impulse = Fourier series of impulses are not supported yet.
route-fourier-gap = The pieces do not give the function on the whole interval.
assume-fourier-series = A function on one interval that repeats with a period: we find its Fourier series.
assume-fourier-interval = No interval is given, so we take \(-\pi < x < \pi\) with the period \(2\pi\).
assume-fourier-own-period = No interval is given, so we take one period of the function.
assume-fourier-half = No interval is given, so we take \(0 < x < \pi\).
assume-fourier-from-zero = This series only uses the function on the right half of the interval, from 0 on.
fourier-series-unknown = We could not find a formula for the Fourier coefficients of this function.

# -- the form
fourier-series-form = We continue the function with the period { $period }, so \(L = { $half }\) is half of the period. The Fourier series is { $series }, with the coefficients { $a } (with \(n = 0\) for \(a_0\)) and { $b }.
    .title = Write down the Fourier series
fourier-series-form-sine = A sine series needs an odd function. We continue the function from \(0\) to \(L = { $half }\) as an odd function with the period { $period }. Then all cosine terms are 0, and the series is { $series } with { $b }.
    .title = Write down the sine series
fourier-series-form-cosine = A cosine series needs an even function. We continue the function from \(0\) to \(L = { $half }\) as an even function with the period { $period }. Then all sine terms are 0, and the series is { $series } with { $a } (with \(n = 0\) for \(a_0\)).
    .title = Write down the cosine series
fourier-series-form-complex = We continue the function with the period { $period }, so \(L = { $half }\) is half of the period. The complex Fourier series is { $series } with the coefficients { $c }.
    .title = Write down the complex Fourier series
fourier-series-letter = We write { $s }. Then this is an integral like any other.
    .title = Use one letter in the exponent
fourier-series-letter-back = We put { $s } back in.
    .title = Put the value of the letter in
fourier-series-whole-complex = Here { $n } is a whole number, so \(e^{ "{" }i{ $n }\pi{ "}" } = \cos { $n }\pi + i\sin { $n }\pi = (-1)^{ $n }\). With this and \(i^2 = -1\) we simplify.
    .title = Use that { $n } is a whole number
fourier-series-even-complex = The function is even: \(f(-{ $x }) = f({ $x })\). In \(e^{ "{" }-iu{ "}" } = \cos u - i\sin u\) the sine gives an odd product, and its integral is 0. The product with the cosine is even, so we integrate over the right half and double.
    .title = Use that the function is even
fourier-series-odd-complex = The function is odd: \(f(-{ $x }) = -f({ $x })\). In \(e^{ "{" }-iu{ "}" } = \cos u - i\sin u\) the cosine gives an odd product, and its integral is 0. The product with the sine is even, so we integrate over the right half and double.
    .title = Use that the function is odd
fourier-series-one-integral = We work out this real integral.
    .title = Find the integral
fourier-series-conjugate = The function has real values, so { $n } is the complex conjugate of { $a }.
    .title = Find { $n }
fourier-series-real-and-imaginary = There are sines and cosines in the function, so we write \(e^{ "{" }-iu{ "}" } = \cos u - i\sin u\) and get two real integrals.
    .title = Split into two real integrals
fourier-series-real-part = We work out the part with the cosine.
    .title = Find the part with the cosine
fourier-series-imaginary-part = We work out the part with the sine.
    .title = Find the part with the sine
fourier-series-both-parts = We put both parts together: the first one minus \(i\) times the second one.
    .title = Put the parts together
fourier-series-euler = With Euler's formulas \(\cos u = \frac{ "{" }e^{ "{" }iu{ "}" } + e^{ "{" }-iu{ "}" }{ "}" }{ "{" }2{ "}" }\) and \(\sin u = \frac{ "{" }e^{ "{" }iu{ "}" } - e^{ "{" }-iu{ "}" }{ "}" }{ "{" }2i{ "}" }\) every wave gives two exponentials. A function has only one Fourier series, so this is the series of { $f }.
    .title = Use Euler's formulas
fourier-series-together-all = The formula also holds for \({ $n } = 0\), so we have one formula for all coefficients.
    .title = Write down the series
fourier-series-together-complex = These are all coefficients of the series of { $f }.
    .title = Write down the series
fourier-series-exponentials = We write the hyperbolic functions with exponentials, because their integrals are easier: \(\cosh u = \frac{ "{" }e^u + e^{ "{" }-u{ "}" }{ "}" }{ "{" }2{ "}" }\) and \(\sinh u = \frac{ "{" }e^u - e^{ "{" }-u{ "}" }{ "}" }{ "{" }2{ "}" }\).
    .title = Write the function with exponentials
fourier-series-even = The function is even: \(f(-{ $x }) = f({ $x })\). So its products with sines are odd, their integrals are 0, and there are only cosine terms. The products with cosines are even, so we integrate over the right half and double: { $coefficient }.
    .title = Use that the function is even
fourier-series-odd = The function is odd: \(f(-{ $x }) = -f({ $x })\). So its products with cosines are odd, their integrals are 0, and there are only sine terms. The products with sines are even, so we integrate over the right half and double: { $coefficient }.
    .title = Use that the function is odd

# -- a sum of waves
fourier-series-waves = With the formulas for products and powers of sines and cosines we write the function as a sum of single waves. No integral is needed.
    .title = Write the function as a sum of waves
fourier-series-own = Every wave in this sum repeats after the period { $period }, so the sum has the form of a Fourier series. A function has only one Fourier series, so this is the series of { $f }.
    .title = Read off the series
fourier-series-own-constant = A constant is its own Fourier series: only \(\frac{ "{" }a_0{ "}" }{ "{" }2{ "}" }\) is not 0.
    .title = Read off the series

# -- the coefficients
fourier-series-mean = For { $a } the cosine is 1, so we integrate the function itself.
    .title = Find { $a }
fourier-series-mean-complex = For { $a } the exponential is 1, so we integrate the function itself.
    .title = Find { $a }
fourier-series-coefficient = We put the function into the formula for { $a } and integrate.
    .title = Find { $a }
fourier-series-special = For { $n } the formula above would divide by 0, so we work out this coefficient by itself.
    .title = Find { $a }
fourier-series-integral = We work out { $integral }.
    .title = Work out one integral
fourier-series-products = We multiply out and write the products of sines and cosines as sums, for example \(\sin A\cos B = \frac{ "{" }\sin(A + B) + \sin(A - B){ "}" }{ "{" }2{ "}" }\).
    .title = Write the products as sums
fourier-series-whole = Here { $n } is a whole number, so \(\sin { $n }\pi = 0\) and \(\cos { $n }\pi = (-1)^{ $n }\). We put these values in and simplify.
    .title = Use that { $n } is a whole number
fourier-series-tidy = We put the values in and simplify.
    .title = Simplify
fourier-series-only-odd = For even { $n } the coefficient { $a } is 0. For odd { $n } we write { $index } with { $k } from { $first } on.
    .title = Keep only the odd numbers
fourier-series-only-odd-complex = For even { $n } the coefficient { $a } is 0. For odd { $n } we write { $index }, where { $k } runs through all whole numbers, the negative ones too.
    .title = Keep only the odd numbers
fourier-series-only-even-complex = For odd { $n } the coefficient { $a } is 0, apart from the values we worked out one by one. For even { $n } we write { $index }, where { $k } runs through all whole numbers, the negative ones too.
    .title = Keep only the even numbers
fourier-series-only-complex = The coefficient { $a } is 0 for all other numbers, so we only keep { $index }, where { $k } runs through all whole numbers.
    .title = Keep only the terms that are not 0
fourier-series-only-even = For odd { $n } the coefficient { $a } is 0. For even { $n } we write { $index } with { $k } from { $first } on.
    .title = Keep only the even numbers
fourier-series-only = The coefficient { $a } is 0 for all other numbers, so we only keep { $index } with { $k } from { $first } on.
    .title = Keep only the terms that are not 0

# -- the series
fourier-series-together = We put the coefficients into the series.
    .title = Write down the series
fourier-series-jumps = On each part the function is smooth. Where { $f } is continuous, its Fourier series has the value of the function. It jumps at { $places }, and again in every other period. There the series has the mean of the two one-sided limits.
    .title = See where the series equals the function
fourier-series-continuous = The function is smooth on each part and has no jumps, also not from one period to the next. So its Fourier series has the value of the function everywhere.
    .title = See where the series equals the function

# -- notes
fourier-series-note-first = The first terms are { $terms }.
fourier-series-note-jump = At { $place } the series has the value { $value }, the mean of the two one-sided limits.
