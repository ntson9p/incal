# Sums, products and series (ADR-0019). Routing messages first; the steps of
# each package follow.

route-sum-task = A sum or a product takes the task "auto", which gives its value, or "convergence", which tells whether an infinite sum or product converges.
route-sum-form = Write the sum or the product alone, without an equation, a list or a condition, for example \sum_{ "{" }k=1{ "}" }^{ "{" }n{ "}" } k^2.
route-sum-calculus = A sum or a product together with a derivative, an integral or a limit is not supported yet.
route-sum-bounds = The bounds of a sum or a product are whole numbers or letters for whole numbers; the upper bound can also be \infty.
route-sum-order = The upper bound is below the lower bound, so the sum or the product has no terms.
route-convergence-form = Write one infinite sum or product with its general term, for example \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }1{ "}" }{ "{" }n^2{ "}" }.
route-series-whole = A factorial or a binomial coefficient with a letter is expanded for large whole numbers. Write for example n!,\ n=\infty.
route-taylor-form = Write a function, then the centre and the degree if you need them, for example \cos x,\ x=0,\ n=4.
route-taylor-variables = A series takes a function of one variable, without other letters, for example e^x.
route-taylor-centre = The centre is a number, for example x=1. Only the task "series" also takes x=\infty.
route-taylor-side = One side of a number, such as x=0^+, needs the task "series". A Taylor series holds on both sides.
route-taylor-degree = The degree is a whole number from 0 to 20, for example n=4.
route-whole-number = A letter in a factorial or a binomial coefficient is a whole number, but this task needs a variable that takes every real value.
route-sequence-limit = A letter in a factorial or a binomial coefficient is a whole number, so only its limit for n \to \infty makes sense.

series-not-yet = Series with letters besides the index are not computed yet.

## Convergence of series of numbers (ADR-0019 §6 and §8). The general term is
## called a_n; {$n} is the index of the problem.

series-convergence-unknown = We found no convergence test that decides this series.
series-zero-power = The term for \({ $index } = { $value }\) contains \(0^0\). We read it as 1, as usual in series. A single term does not change whether a series converges.
series-center-power = We read { $power } as 1 also where \({ $zero }\), as usual for power series.
product-convergence-unknown = We found no convergence test that decides this product.
series-value-unknown = We found no value for this expression.
series-part-diverges = { $part } diverges, so this expression has no value.
series-decimal = We found no formula for this value. We add the first terms, put a proven bound on the rest, and round the result.
    .title = Find the value numerically
series-product-undefined-factor = The factor for \({ $index } = { $value }\) has no real value, so this product has no value.
series-undefined-term = The term for \({ $index } = { $value }\) has no real value, so this series has no value.

conv-signs = At whole numbers \({ $n }\) this sine or cosine is only 1 or -1, so we write it as a power of -1.
    .title = Write the signs as a power of -1

conv-sizes = The absolute value removes the signs: \({ $before } = { $after }\).
    .title = Leave out the signs

conv-zero = Every term is 0, so every partial sum is 0 and the series converges.
    .title = All terms are 0

conv-as-geometric = We put the powers with \({ $n }\) in the exponent together. The term is then a number times \(r^{ "{" }{ $n }{ "}" }\).
    .title = Write the term as c·rⁿ
conv-geometric-converges = Each term is { $r } times the one before, so this is a geometric series. Its ratio has the size { $size }, which is less than 1, so the series converges, also with absolute values.
    .title = Geometric series with |r| < 1
conv-geometric-diverges = Each term is { $r } times the one before, so this is a geometric series. Its ratio has the size { $size }, which is not less than 1. The terms do not tend to 0, so the series diverges.
    .title = Geometric series with |r| ≥ 1

conv-as-power = We put the powers of \({ $n }\) together to see which power it is.
    .title = Write the term with one power of { $n }
conv-p-converges = This is a p-series: \({ $n }\) stands below the fraction bar with the power { $p }. A p-series converges when p is greater than 1, and { $p } is greater than 1.
    .title = p-series with p > 1
conv-p-diverges = This is a p-series: \({ $n }\) stands below the fraction bar with the power { $p }. A p-series converges only when p is greater than 1, and { $p } is not greater than 1.
    .title = p-series with p ≤ 1
conv-harmonic = This is the harmonic series, the p-series with p = 1, or a multiple of it. Its terms tend to 0, but too slowly: the series diverges.
    .title = Harmonic series

conv-split-term = We write the term as a sum of simpler terms and look at the series of each.
    .title = Split the term
conv-split-converges = Each of these series converges. The sum of convergent series converges, and its value is the sum of their values.
    .title = Add the convergent series
conv-split-diverges = One of these series diverges and the others converge. If the whole series converged, we could subtract the convergent ones, and the divergent one would converge too. So the whole series diverges.
    .title = One part diverges

conv-partial-sums = We add the terms up to \({ $N }\). Neighbouring terms cancel, and only the ends stay.
    .title = Find the partial sums
conv-telescoping-converges = The partial sums tend to { $L }. A series converges when its partial sums have a limit, so this one converges, and { $L } is its value.
    .title = The partial sums have a limit
conv-telescoping-diverges = The partial sums grow without bound in size, so they have no finite limit, and the series diverges.
    .title = The partial sums have no finite limit

conv-term-test = The terms tend to { $L }, not to 0. The terms of a convergent series always tend to 0, so this series diverges.
    .title = Term test
conv-term-size = The sizes of the terms tend to { $L }, not to 0, so the terms do not tend to 0 either. The terms of a convergent series always tend to 0, so this series diverges.
    .title = Term test
conv-term-none = The terms do not tend to 0. The terms of a convergent series always do, so this series diverges.
    .title = Term test
conv-no-limit = A sine or a cosine of growing whole numbers comes back near 1 and near -1 again and again, so these terms have no limit.
    .title = The terms have no limit

conv-size = The terms change their sign, so we first look at their absolute values.
    .title = Take absolute values
conv-size-late = The terms change their sign, so we first look at their absolute values. This formula holds for \({ $n } \ge { $N }\); the first terms do not matter for the convergence.
    .title = Take absolute values
conv-absolute = The series of the absolute values converges. Then the series itself converges too; we say that it converges absolutely.
    .title = Absolute convergence
conv-multiple = All terms are negative from some \({ $n }\) on. A factor -1 changes neither convergence nor divergence, so this series behaves like the one with positive terms.
    .title = Take the minus sign out
conv-alternating = The signs alternate, the sizes { $b_n } decrease and they tend to 0. By the alternating series test the series converges.
    .title = Alternating series test
conv-conditional = The series converges, but the series of its absolute values diverges. We say that it converges conditionally.
    .title = Conditional convergence

conv-falls = The numerator stays the same and the denominator grows with \({ $n }\), so the terms decrease for \({ $n } \ge { $N }\).
    .title = The terms decrease
conv-falls-slope = We look at the function { $f } with the derivative { $slope }. The derivative is not positive from { $N } on, so the terms decrease for \({ $n } \ge { $N }\).
    .title = The terms decrease
conv-falls-plain = Each term is at most as large as the one before, for \({ $n } \ge { $N }\).
    .title = The terms decrease

conv-ratio = There are powers or factorials in the term, so we try the ratio test. We divide the size of each term by the size of the one before; most factors cancel.
    .title = Quotient of neighbouring terms
conv-ratio-converges = The quotients of neighbouring terms tend to { $L }, which is less than 1. By the ratio test the series converges, also with absolute values.
    .title = Ratio test with L < 1
conv-ratio-diverges = The quotients of neighbouring terms tend to { $L }, which is greater than 1. The terms grow, so by the ratio test the series diverges.
    .title = Ratio test with L > 1

conv-root = The term is a power with \({ $n }\) in the exponent, so we try the root test and take the \({ $n }\)-th root of its size.
    .title = Take the n-th root
conv-root-converges = The roots tend to { $L }, which is less than 1. By the root test the series converges, also with absolute values.
    .title = Root test with L < 1
conv-root-diverges = The roots tend to { $L }, which is greater than 1. By the root test the series diverges.
    .title = Root test with L > 1

conv-bound-above = We compare with { $b }, which is simpler and at least as large for \({ $n } \ge { $N }\).
    .title = Find a larger series
conv-bound-below = We compare with { $b }, which is simpler and at most as large for \({ $n } \ge { $N }\).
    .title = Find a smaller series
conv-bound-above-late = We compare with { $b }, which is simpler. For large \({ $n }\) it is at least as large: one can check that this holds for \({ $n } \ge { $N }\). The terms before do not matter for the question whether the series converges.
    .title = Find a series that is larger for large \({ $n }\)
conv-bound-below-late = We compare with { $b }, which is simpler. For large \({ $n }\) it is at most as large: one can check that this holds for \({ $n } \ge { $N }\). The terms before do not matter for the question whether the series converges.
    .title = Find a series that is smaller for large \({ $n }\)
conv-natural-logs = Logarithms with different bases differ only by a constant factor, \(\log_b x = \frac{ "{" }\ln x{ "}{" }\ln b{ "}" }\). So we can work with the natural logarithm.
    .title = Write the logarithm as a natural logarithm
conv-log-powers = For positive numbers \(a^{ "{" }\ln b{ "}" } = b^{ "{" }\ln a{ "}" }\), because both are \(e^{ "{" }\ln a\,\ln b{ "}" }\). So we can write a power of \({ $n }\) with a constant exponent.
    .title = Write a power of { $n }
conv-conjugate = Both parts of { $u } are about equally large. We multiply and divide by { $c }: in the numerator the roots disappear, by \((a-b)(a+b) = a^2-b^2\).
    .title = Multiply by the conjugate
conv-exp-log = A power with \({ $n }\) in the base and in the exponent is \(f^g = e^{ "{" }g \ln f{ "}" }\). In this form we can compare it with its exponent.
    .title = Write the power with base e
conv-binomials = We write the binomial coefficient with factorials: \(\binom{ "{" }m{ "}" }{ "{" }k{ "}" } = \frac{ "{" }m!{ "}" }{ "{" }k!\,(m-k)!{ "}" }\).
    .title = Write the binomial coefficient with factorials
conv-bound-signs = A power of a negative number is once positive and once negative, but its size is known: \((-1)^{ "{" }{ $n }{ "}" }\) always lies between -1 and 1. This gives a bound without the changing sign: { $b }.
    .title = Leave out the changing sign
conv-bound-waves = A sine or a cosine always lies between -1 and 1. This gives a bound without it: { $b }.
    .title = Use that sines and cosines lie between -1 and 1
conv-comparison = From some \({ $n }\) on the terms are not negative and at most as large as those of a convergent series. By the comparison test the series converges.
    .title = Comparison test
conv-comparison-larger = From some \({ $n }\) on the terms are at least as large as those of a divergent series with positive terms. By the comparison test the series diverges.
    .title = Comparison test

conv-quotient = For large \({ $n }\) the term behaves like { $b }. To make this exact, we look at the limit of their quotient.
    .title = Compare with a simpler term
conv-limit-comparison-converges = The quotient of the terms tends to { $L }, which is finite and greater than 0, so both series behave in the same way. The simpler one converges, so this one does too.
    .title = Limit comparison test
conv-limit-comparison-diverges = The quotient of the terms tends to { $L }, which is finite and greater than 0, so both series behave in the same way. The simpler one diverges, so this one does too.
    .title = Limit comparison test

conv-integral = The function { $f } is positive, continuous and decreasing there, so we can use the integral test: the series converges exactly when this integral does.
    .title = Integral test: work out the integral
conv-integral-converges = The integral has the finite value { $I }, so by the integral test the series converges. (This value is not the sum of the series.)
    .title = The integral converges
conv-integral-diverges = The integral is infinite, so by the integral test the series diverges.
    .title = The integral diverges

conv-limit-growth = We compare how fast the parts of { $a } grow. For large \({ $n }\) the parts that grow fastest decide, and the limit is { $L }.
    .title = Find the limit
conv-limit = We work out the limit.
    .title = Find the limit

conv-growth-converges = For large \({ $n }\) the size of the terms is about a constant times { $size }: Stirling's formula says how fast factorials and such products grow. The exponent of { $n } in \(\frac{ "{" }1{ "}" }{ "{" }{ $n }^p{ "}" }\) is greater than 1, so by comparison with a p-series the series converges, also with absolute values.
    .title = Compare the growth of the terms with a p-series
conv-growth-diverges = For large \({ $n }\) the size of the terms is about a constant times { $size }: Stirling's formula says how fast factorials and such products grow. The terms keep their sign, and the p-series with these terms diverges, so this series diverges too.
    .title = Compare the growth of the terms with a p-series
conv-growth-conditional = For large \({ $n }\) the size of the terms is about a constant times { $size }: Stirling's formula says how fast factorials and such products grow. So the series of the sizes diverges. But the signs alternate and the sizes fall to 0, so the series itself converges.
    .title = Compare the growth of the terms with a p-series
conv-growth-term = For large \({ $n }\) the size of the terms is about a constant times { $size }: Stirling's formula says how fast factorials and such products grow. So the terms do not tend to 0, and the series diverges.
    .title = The terms do not tend to 0

conv-tail = The first terms do not decide whether a series converges: they only add a finite number. So this series behaves like the one that starts at \({ $n } = { $N }\).
    .title = Put the first terms back

conv-exponentials = We write the hyperbolic functions with exponentials.
    .title = Use exponentials
conv-sums-bounded = The sums of { $w } stay bounded: with the formula for the sum of sines or cosines of equally spaced angles, no partial sum is larger in size than { $cap }.
    .title = The partial sums of { $w } are bounded
conv-sums-signs = The signs of { $w } repeat: { $pattern }, and so on. In each such block the signs cancel, so no partial sum is larger in size than { $cap }.
    .title = The sums of the signs are bounded
conv-dirichlet = The partial sums of { $w_n } are bounded, and { $b_n } decreases to 0. By Dirichlet's test the series of the products converges.
    .title = Dirichlet's test
conv-bound-square = The size of a sine or a cosine is at most 1, so its square is at most its size. This gives a smaller series: { $b }.
    .title = Compare with the square
conv-power-reduction = We use the double-angle formula, \(\sin^2 x = \frac{ "{" }1-\cos 2x{ "}{" }2{ "}" }\) or \(\cos^2 x = \frac{ "{" }1+\cos 2x{ "}{" }2{ "}" }\), to get rid of the square.
    .title = Use the double-angle formula
conv-turned-wave = Adding { $n } half turns to an angle multiplies its sine and its cosine by \((-1)^{ "{" }{ $n }{ "}" }\). So we can take the sign into the angle, and get one wave.
    .title = Take the sign into the angle
conv-log-of-signs = For a small number \(v\) the logarithm \(\ln(1+v)\) is about \(v\), and \(v-\ln(1+v)\) is positive and about \(\frac{ "{" }v^2{ "}" }{ "{" }2{ "}" }\). Here \(v\) is { $v }. The first part has signs that alternate; the second part keeps its sign, so we look at both on their own.
    .title = Split off the part that alternates
conv-half-turns = The root is close to a whole number for large \({ $n }\). We take this number of half turns out of the angle, which gives the sign in front, and write the small rest with the difference of two squares.
    .title = Take whole half turns out of the angle
conv-split-both = Both series converge, so their sum converges.
    .title = Add the convergent series
conv-sign-conjugate = The denominator has a sign that alternates. We multiply the numerator and the denominator by { $c }, and use that the square of the sign is 1. The term becomes a sum of two simpler ones.
    .title = Take the sign out of the denominator
conv-split-conditional = One of these series converges only conditionally, the others converge absolutely. The sum of convergent series converges. If it converged absolutely, we could subtract the absolutely convergent ones, and the conditional one would converge absolutely too. So the whole series converges conditionally.
    .title = Add the convergent series
