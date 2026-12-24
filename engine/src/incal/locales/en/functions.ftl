# The sum of a power series as a function (ADR-0019 §5, P5.4).

## where the formula holds

function-where = A power series is a function of { $x } where it converges. So we first find these numbers. The formula for the sum holds for them.
    .title = Where does the series converge?
function-single = The formula has no value for \({ $at }\), but the series has one. We put in \({ $at }\) and add up the numbers.
    .title = Look at a single number

answer-single-value = For \({ $at }\) the sum of the series is \({ $value }\).

answer-other-case = For \({ $at }\) the sum of the series is \({ $value }\).
function-case = The formula contains a root of \({ $base }\), so it depends on its sign. First we take \({ $case }\).
    .title = The case \({ $case }\)
function-case-base = The formula contains a root, so it depends on the sign of \({ $base }\). First we take \({ $case }\), where \({ $base }\) is not negative.
    .title = The case \({ $case }\)
function-case-other = Now we take \({ $case }\). Then \({ $minus }\) is positive, and we can take its root.
    .title = The case \({ $case }\)
function-case-other-base = Now we take \({ $case }\), where \({ $base }\) is negative. Then \({ $minus }\) is positive, and we can take its root.
    .title = The case \({ $case }\)

## geometric series and its derivatives

function-geometric = Each term is { $ratio } times the one before, so this is a geometric series with the first term \(A = { $first }\) and the ratio \(q = { $ratio }\). Where it converges, its value is \(\frac{ "{" }A{ "}" }{ "{" }1 - q{ "}" }\).
    .title = Geometric series
function-split = Where the series converges, each of these series converges too. So we may add them one by one. Constant factors go in front.
    .title = Split the series
function-derivative = The factors with { $n } are the ones that a power gets when we differentiate it. We take the rest out of the sum.
    .title = Write the terms as derivatives of powers
function-derivative-moved = We write { $n } in place of \({ $old }\), so the series starts at \({ $n } = { $start }\). Then the factors with { $n } are the ones that a power gets when we differentiate it. We take the rest out of the sum.
    .title = Write the terms as derivatives of powers
function-derivatives = We write \({ $identity }\). These are the factors that a power gets when we differentiate it. So we split the series into derivatives of powers.
    .title = Write the terms as derivatives of powers
function-derivatives-moved = We write { $n } in place of \({ $old }\), so the series starts at \({ $n } = { $start }\). Then \({ $identity }\) has the factors that a power gets when we differentiate it. So we split the series into derivatives of powers.
    .title = Write the terms as derivatives of powers
function-binomial-polynomial = A binomial coefficient with a fixed number below is a polynomial in \({ $n }\): \(\binom{ "{" }u{ "}" }{ "{" }2{ "}" } = \frac{ "{" }u(u-1){ "}" }{ "{" }2{ "}" }\), and so on. And \(\binom{ "{" }u{ "}" }{ "{" }v{ "}" } = \binom{ "{" }u{ "}" }{ "{" }u-v{ "}" }\).
    .title = Write the binomial coefficient as a polynomial
function-derivative-known = We may differentiate a power series term by term inside its interval of convergence. From the geometric series \(\frac{ "{" }1{ "}" }{ "{" }1 - { $t }{ "}" } = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } { $t }^n\) we get \({ $formula }\). Here \({ $t } = { $x }\).
    .title = Differentiate the geometric series
function-derivatives-known = We may differentiate a power series term by term inside its interval of convergence. From the geometric series \(\frac{ "{" }1{ "}" }{ "{" }1 - { $t }{ "}" } = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } { $t }^n\) we get \({ $others }\) and \({ $formula }\). Here \({ $t } = { $x }\).
    .title = Differentiate the geometric series

## known series

function-exponential = We know the series \({ $formula }\). It converges for every number \({ $t }\). Here \({ $t } = { $x }\).
    .title = Use a known series
function-logarithm-minus = We know the series \({ $formula }\) for \(-1 \le { $t } < 1\). (It is the integral of the geometric series.) Here \({ $t } = { $x }\).
    .title = Use the series of the logarithm
function-logarithm-plus = We know the series \({ $formula }\) for \(-1 < { $t } \le 1\). (It is the integral of a geometric series.) Here \({ $t } = { $x }\).
    .title = Use the series of the logarithm
function-arctangent = We know the series \({ $formula }\) for \(-1 \le { $t } \le 1\). (It is the integral of a geometric series.) Here \({ $t } = { $x }\).
    .title = Use the series of the arctangent
function-artanh = We know the series \({ $formula }\) for \(-1 < { $t } < 1\). Here \({ $t } = { $x }\).
    .title = Use the series of a logarithm
function-central-binomial = The binomial series for \((1-4{ $t })^{ "{" }-1/2{ "}" }\) has the coefficients \(\binom{ "{" }2n{ "}" }{ "{" }n{ "}" }\). It gives \({ $formula }\) for \(|{ $t }| < \frac{ "{" }1{ "}" }{ "{" }4{ "}" }\). Here \({ $t } = { $x }\).
    .title = Use the binomial series
function-binomial = This is the binomial series \({ $formula }\). It holds for \(|{ $t }| < 1\), for \({ $t } = 1\) when \(\alpha > -1\), and for \({ $t } = -1\) when \(\alpha > 0\). Here \(\alpha = { $a }\) and \({ $t } = { $x }\).
    .title = Use the binomial series
function-reciprocal-binomial = We know \(2\arcsin^2 { $t } = \sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }(2{ $t })^{ "{" }2n{ "}" }{ "}" }{ "{" }n^2 \binom{ "{" }2n{ "}" }{ "{" }n{ "}" }{ "}" }\) for \(|{ $t }| < 1\). This series and its derivatives give \({ $formula }\). Here \({ $t } = { $x }\).
    .title = Use the series of the squared arcsine
function-reciprocal-binomial-alternating = We know \(2\operatorname{ "{" }arsinh{ "}" }^2 { $t } = -\sum_{ "{" }n=1{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }(-1)^n (2{ $t })^{ "{" }2n{ "}" }{ "}" }{ "{" }n^2 \binom{ "{" }2n{ "}" }{ "{" }n{ "}" }{ "}" }\) for \(|{ $t }| < 1\). This series and its derivatives give \({ $formula }\). Here \({ $t } = { $x }\).
    .title = Use the series of the squared inverse hyperbolic sine
