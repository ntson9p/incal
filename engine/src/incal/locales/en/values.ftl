# Values of infinite sums and products (incal.solvers.series.values, P5.3).
# Every message says why the series converges, or names a series that does.

## Geometric series and polynomials times powers

value-geometric = Each term is { $ratio } times the one before, so this is a geometric series with the first term \(A = { $first }\) and the ratio \(q = { $ratio }\). The size of the ratio is { $size }, which is less than 1. So the series converges, and its value is \(\frac{ "{" }A{ "}" }{ "{" }1 - q{ "}" }\).
    .title = Geometric series
value-zero-powers = Powers of 0 are 0, except \(0^0 = 1\). So all terms are 0 except the one for \({ $at }\).
    .title = Only one term is not 0
value-shift-and-subtract = We call the series \(S\). The quotient of neighbouring terms tends to { $ratio }, whose size is less than 1, so the series converges by the ratio test. We multiply by the ratio: \({ $times } = { $moved }\). Every power moves one place on. In \({ $difference }\) the terms with the same power combine, and only a simpler series stays. Then we divide by { $below }.
    .title = Multiply by the ratio and subtract

## Several series

value-split = Each of these series converges, so we may add them one by one. Constant factors go in front.
    .title = Split the series
value-partial-fractions = We split the fraction into simpler ones: \({ $identity }\).
    .title = Partial fractions
value-binomial-parts = We know the series with the coefficients \(\binom{ "{" }2n{ "}" }{ "{" }n{ "}" }\), also divided by a number such as \(n + 1\). So we write the term with them: \({ $identity }\).
    .title = Use the numbers in the middle of Pascal's triangle

## Partial sums

value-sum-definition = The value of a series is the limit of its partial sums. So we first add the terms up to \({ $N }\).
    .title = Write the series as a limit
value-sum-partial = The partial sums have a formula: \({ $identity }\).
    .title = Find the partial sums
value-product-definition = The value of an infinite product is the limit of its partial products. So we first multiply the factors up to \({ $N }\).
    .title = Write the product as a limit
value-product-partial = The partial products have a formula: \({ $identity }\).
    .title = Find the partial products

## Writing a series like a known one

value-standard-form = We write the term in the form of a series that we know.
    .title = Write the series in a known form
value-shifted-form = We write { $index } in place of \({ $old }\), so the series starts at \({ $index } = { $start }\). Then its terms have the form of a series that we know.
    .title = Shift the index
value-first-terms-less = The known series starts at \({ $index } = { $first }\). So we take it from there on, and subtract the terms that we do not want.
    .title = Complete the series
value-first-terms-more = The known series starts at \({ $index } = { $first }\). So we write the terms before it apart.
    .title = Write the first terms apart

## Known series

value-exponential = We know the series \({ $formula }\). It converges for every \(x\). Here \(x = { $x }\).
    .title = Use a known series
value-every-third = We add the exponential series \(e^z = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }z^n{ "}" }{ "{" }n!{ "}" }\) for the three complex cube roots of 1. The powers of the roots cancel, except in every third term: \({ $formula }\).
    .title = Add the exponential series at the cube roots of 1
value-every-fourth = We add the series \({ $one }\) and \({ $two }\). Every second term cancels, and the others are there twice.
    .title = Add two known series
value-every-fourth-less = We take the series \({ $one }\) and subtract \({ $two }\). Every second term cancels, and the others are there twice.
    .title = Subtract two known series
value-falling-factors = We write the numerator with factors that cancel with { $factorial }: \({ $identity }\). Terms with the factor 0 are left out. Each of the new series converges.
    .title = Cancel with the factorial
value-logarithm-minus = We know the series \({ $formula }\). It converges for \(-1 \le x < 1\). Here \(x = { $x }\).
    .title = Use the series of the logarithm
value-logarithm-plus = We know the series \({ $formula }\). It converges for \(-1 < x \le 1\). Here \(x = { $x }\).
    .title = Use the series of the logarithm
value-arctangent = We know the series \({ $formula }\). It converges for \(-1 \le x \le 1\). Here \(x = { $x }\).
    .title = Use the series of the arctangent
value-artanh = We know the series \({ $formula }\). It converges for \(-1 < x < 1\). Here \(x = { $x }\).
    .title = Use the series of a logarithm
value-basel = This is the p-series with \(p = 2\). It converges because \(p > 1\), and its value is well known (Euler): \({ $formula }\).
    .title = Use Euler's value
value-even-zeta = This is the p-series with \(p = { $p }\). It converges because \(p > 1\). For even \(p\) Euler found the value: \({ $formula }\).
    .title = Use Euler's value
value-odd-powers = The p-series with \(p = { $p }\) converges, so we may split it. Its terms with even numbers add up to \({ $evens }\). The odd numbers give the rest.
    .title = Take away the even numbers
value-alternating-powers = The p-series with \(p = { $p }\) converges, also with other signs. Its terms with even numbers add up to \({ $evens }\). Here they have a minus sign, so we take them away twice.
    .title = Take away the even numbers twice
value-euler-numbers = This alternating series over the odd numbers has a known value: \({ $formula }\).
    .title = Use a known value
value-dilogarithm = The series converges by the ratio test, and its value is known (Euler): \({ $formula }\).
    .title = Use Euler's value
value-partial-fractions-of-cotangent = We compare with the p-series for \(p = 2\): the series converges. Its value is known from the partial fractions of the cotangent: \({ $formula }\). Here \(a = { $a }\).
    .title = Use a known series
value-partial-fractions-of-tangent = We compare with the p-series for \(p = 2\): the series converges. Its value is known from the partial fractions of the tangent: \({ $formula }\). Here \(b = { $a }\).
    .title = Use a known series
value-binomial = This is the binomial series \({ $formula }\). It holds for \(|x| < 1\), for \(x = 1\) when \(\alpha > -1\), and for \(x = -1\) when \(\alpha > 0\). Here \(\alpha = { $a }\) and \(x = { $x }\).
    .title = Use the binomial series
value-central-binomial = The binomial series for \((1-4x)^{ "{" }-1/2{ "}" }\) has the coefficients \(\binom{ "{" }2n{ "}" }{ "{" }n{ "}" }\). It gives \({ $formula }\), and converges for \(|x| < \frac{ "{" }1{ "}" }{ "{" }4{ "}" }\). Here \(x = { $x }\).
    .title = Use the binomial series
value-reciprocal-binomial = The quotient of neighbouring terms tends to a number below 1, so the series converges by the ratio test. We know \(2\arcsin^2 x = \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }(2x)^{ "{" }2n{ "}" }{ "}" }{ "{" }n^2 \binom{ "{" }2n{ "}" }{ "{" }n{ "}" }{ "}" }\) for \(|x| < 1\); this series and its derivatives give \({ $formula }\). Here \(x = { $x }\).
    .title = Use the series of the squared arcsine
value-reciprocal-binomial-alternating = The quotient of neighbouring terms tends to a number below 1 in size, so the series converges by the ratio test. We know \(2\operatorname{ "{" }arsinh{ "}" }^2 x = -\sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }(-1)^n (2x)^{ "{" }2n{ "}" }{ "}" }{ "{" }n^2 \binom{ "{" }2n{ "}" }{ "{" }n{ "}" }{ "}" }\) for \(|x| < 1\); this series and its derivatives give \({ $formula }\). Here \(x = { $x }\).
    .title = Use the series of the squared inverse hyperbolic sine
value-derivative-of-cotangent = We compare with the p-series for \(p = 4\): the series converges. The series of \(\frac{ "{" }1{ "}" }{ "{" }n^2 + a^2{ "}" }\) has a known value, and its derivative with respect to \(a\) gives \({ $formula }\). Here \(a = { $a }\).
    .title = Use the derivative of a known series
value-fourier = This is a Fourier series: \({ $formula }\) for \(0 < x < 2\pi\). Here \(x = { $x }\).
    .title = Use a Fourier series
value-fourier-turned = This is a Fourier series: \({ $formula }\) for \(0 < x < 2\pi\). The angle { $angle } is not in this interval, but whole turns do not change the terms. So \(x = { $x }\).
    .title = Use a Fourier series
value-fourier-alternating = The sign \((-1)^n\) turns the angle by \(\pi\), up to whole turns: \(x = { $x }\). Then this is a Fourier series: \({ $formula }\) for \(0 < x < 2\pi\).
    .title = Use a Fourier series
value-wave-logarithm-cos = With \(i^2 = -1\), this is the real part of \(-\ln(1-z) = \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }z^n{ "}" }{ "{" }n{ "}" }\) for \(z = re^{ "{" }i\theta{ "}" }\), \(r = { $r }\), \(\theta = { $angle }\). The series converges because \(|z| < 1\).
    .title = Use the series of the logarithm
value-wave-logarithm-sin = With \(i^2 = -1\), this is the imaginary part of \(-\ln(1-z) = \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }z^n{ "}" }{ "{" }n{ "}" }\) for \(z = re^{ "{" }i\theta{ "}" }\), \(r = { $r }\), \(\theta = { $angle }\). The series converges because \(|z| < 1\).
    .title = Use the series of the logarithm
value-wave-exponential-cos = With \(i^2 = -1\), this is the real part of \(e^z = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }z^n{ "}" }{ "{" }n!{ "}" }\) for \(z = re^{ "{" }i\theta{ "}" }\), \(r = { $r }\), \(\theta = { $angle }\). The series converges for every \(z\).
    .title = Use the exponential series
value-wave-exponential-sin = With \(i^2 = -1\), this is the imaginary part of \(e^z = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }z^n{ "}" }{ "{" }n!{ "}" }\) for \(z = re^{ "{" }i\theta{ "}" }\), \(r = { $r }\), \(\theta = { $angle }\). The series converges for every \(z\).
    .title = Use the exponential series
value-as-integral = We write each fraction as an integral, for example \({ $identity }\), and exchange the sum and the integral. Under the integral sign we then have a geometric series with the ratio { $ratio }, and we know its value.
    .title = Write the series as an integral

## The value

value-roots = We write the value without a root in a denominator.
    .title = Simplify the roots
value-one-logarithm = We put the logarithms together, with \(\ln a - \ln b = \ln\frac{ "{" }a{ "}" }{ "{" }b{ "}" }\) and \(\ln a + \ln b = \ln(ab)\), and simplify the number inside.
    .title = Write one logarithm
value-one-angle = We put the angles together, with \(\arctan a + \arctan b = \arctan\frac{ "{" }a + b{ "}" }{ "{" }1 - ab{ "}" }\); for \(ab = 1\) and positive \(a\) the sum is \(\frac{ "{" }\pi{ "}" }{ "{" }2{ "}" }\).
    .title = Write one angle
value-one-exponential = By definition \(\cosh x + \sinh x = e^x\) and \(\cosh x - \sinh x = e^{ "{" }-x{ "}" }\).
    .title = Write an exponential

## Infinite products

value-product-zero = The factor for \({ $index } = { $value }\) is 0, so every partial product from there on is 0.
    .title = One factor is 0
value-product-exponents = To multiply powers of { $base } we add their exponents. So the product is a power with a series in the exponent.
    .title = Add the exponents
value-first-factors = We write the first factors apart.
    .title = Write the first factors apart
value-first-factors-less = The known product starts at \({ $n } = { $first }\). So we take it from there on, and divide by the factors that we do not want.
    .title = Complete the product
value-product-split = We write the factor with factors of known products: \({ $identity }\). Each of the new products converges, so we may multiply them one by one.
    .title = Split the product
value-euler-product = We know Euler's product \({ $formula }\). Here \(x = { $x }\).
    .title = Use Euler's product
value-fourth-product = We know the product \({ $formula }\). It follows from Euler's product for the sine with complex numbers. Here \(x = { $x }\).
    .title = Use a known product

value-product-tends-to-zero = The logarithm of a product is the sum of the logarithms. The terms of { $series } are negative from some term on, and this series diverges, so its partial sums tend to \(-\infty\). Then the partial products tend to 0. (One also says that the product diverges to 0.)
    .title = The partial products tend to 0
value-product-small-factors = The factors { $factor } tend to { $L } as \({ $n }\) grows. So from some factor on their sizes stay below a number that is less than 1, and the partial products tend to 0. (One also says that the product diverges to 0.)
    .title = The partial products tend to 0
conv-product-factors = Each factor is the quotient of two partial products that follow each other. So if a product converges to a number that is not 0, its factors tend to 1. Here { $factor } tends to { $L } as \({ $n }\) grows, so the product diverges.
    .title = The factors do not tend to 1
conv-product-converges-late = The first factors do not change whether a product converges, so we start at \({ $n } = { $first }\), where the factors are positive. The logarithm of a product is the sum of the logarithms. The series { $series } converges, so the partial products tend to a number that is not 0. The product converges.
    .title = Look at the series of the logarithms
conv-product-diverges-late = The first factors do not change whether a product converges, so we start at \({ $n } = { $first }\), where the factors are positive. The logarithm of a product is the sum of the logarithms. The series { $series } diverges, so the product diverges.
    .title = Look at the series of the logarithms
conv-product-converges = The logarithm of a product is the sum of the logarithms. The series { $series } converges, so the partial products tend to \(e\) to the power of its value. The product converges.
    .title = Look at the series of the logarithms
conv-product-diverges = The logarithm of a product is the sum of the logarithms. The series { $series } diverges, so the product diverges.
    .title = Look at the series of the logarithms
conv-partial-products-infinite = The partial products have a formula: \({ $partial }\). They grow without bound in size as \({ $N }\) grows, so the product diverges.
    .title = The partial products have no finite limit
conv-partial-products-none = The partial products have a formula: \({ $partial }\). They have no limit as \({ $N }\) grows, so the product diverges.
    .title = The partial products have no limit
