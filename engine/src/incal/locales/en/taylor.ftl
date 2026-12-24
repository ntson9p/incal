# Taylor polynomials and Taylor series (incal.solvers.taylor, P5.5).

## From the derivatives

taylor-formula = The Taylor polynomial of degree { $n } about { $at } has the same value and the same first { $n } derivatives there as { $f }. This formula gives it, so we need the values \({ $name }^{ "{" }(k){ "}" }({ $a })\).
    .title = Write down the formula
taylor-derivatives = We differentiate again and again, and put in { $at } each time.
    .title = Find the derivatives and their values at { $at }
taylor-next-derivative = We differentiate { $from }.
    .title = Find { $call }
taylor-one-fraction = We write the derivative as one fraction, because the next derivative is easier then.
    .title = Write as one fraction
taylor-put-in = We put the values into the formula. Terms with the value 0 are left out.
    .title = Put in the values
taylor-coefficients = We work out the factorials and simplify each coefficient.
    .title = Simplify the coefficients

## The pattern of the derivatives

taylor-pattern-exponential = Every derivative is { $f } again, so \({ $name }^{ "{" }(n){ "}" }({ $a }) = { $value }\) for every \(n\). We put this into \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }{ $name }^{ "{" }(n){ "}" }({ $a }){ "}" }{ "{" }n!{ "}" } { $power }\).
    .title = Find the pattern and write the series
taylor-pattern-sine = After four derivatives everything repeats, so the values at 0 are \(0, 1, 0, -1, 0, 1, 0, -1, \ldots\) Only the odd powers are left, and their signs alternate. We put this into \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }{ $name }^{ "{" }(n){ "}" }(0){ "}" }{ "{" }n!{ "}" } { $x }^n\) and write the odd numbers as \(2n + 1\).
    .title = Find the pattern and write the series
taylor-pattern-cosine = After four derivatives everything repeats, so the values at 0 are \(1, 0, -1, 0, 1, 0, -1, 0, \ldots\) Only the even powers are left, and their signs alternate. We put this into \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }{ $name }^{ "{" }(n){ "}" }(0){ "}" }{ "{" }n!{ "}" } { $x }^n\) and write the even numbers as \(2n\).
    .title = Find the pattern and write the series
taylor-pattern-sinh = After two derivatives everything repeats, so the values at 0 are \(0, 1, 0, 1, \ldots\) Only the odd powers are left. We put this into \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }{ $name }^{ "{" }(n){ "}" }(0){ "}" }{ "{" }n!{ "}" } { $x }^n\) and write the odd numbers as \(2n + 1\).
    .title = Find the pattern and write the series
taylor-pattern-cosh = After two derivatives everything repeats, so the values at 0 are \(1, 0, 1, 0, \ldots\) Only the even powers are left. We put this into \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }{ $name }^{ "{" }(n){ "}" }(0){ "}" }{ "{" }n!{ "}" } { $x }^n\) and write the even numbers as \(2n\).
    .title = Find the pattern and write the series
taylor-remainder = The ratio test shows that the series converges for every \({ $x }\). Its sum is really { $f }: between { $a } and \({ $x }\) all the derivatives stay below one number \(M\), so the error after the power \(n\) is at most \(\frac{ "{" }M{ "}" }{ "{" }(n+1)!{ "}" } { $power }\), and this goes to 0.
    .title = For which { $x } does it hold?

## Another centre

taylor-center = We want powers of { $power }, so we write \({ $whole }\) everywhere.
    .title = Write the function with { $power }

## Rewriting the function

taylor-names = We write the function with functions whose series we know: \({ $identity }\).
    .title = Use known functions
taylor-logarithm = We split the logarithm: \({ $identity }\). Then each part has the form \(\ln(1 + u)\).
    .title = Split the logarithm
taylor-partial-fractions = We split the fraction into partial fractions, because each of them gives a geometric series: \({ $identity }\).
    .title = Split into partial fractions
taylor-multiply-up = We multiply the numerator and the denominator by { $factor }. Then the denominator has only two terms: \({ $identity }\).
    .title = Get a denominator with two terms
taylor-split = We take the numerator apart, so that only powers of the denominator are left: \({ $identity }\).
    .title = Split the numerator
taylor-divide = We divide the numerator by the denominator: \({ $identity }\).
    .title = Divide the polynomials
taylor-cancel = We cancel the common factor: \({ $identity }\).
    .title = Cancel
taylor-one-denominator = We write this as one fraction and cancel: \({ $identity }\).
    .title = Put everything over one denominator
taylor-expand = We multiply out. Then every term is a power of { $x } times one function.
    .title = Multiply out
taylor-expand-polynomial = We multiply out and sort by powers of { $x }.
    .title = Multiply out
taylor-powers = We combine the powers of { $x } and the numbers.
    .title = Combine the powers
taylor-product-to-sum = We turn the product into a sum, because we know the series of each part: \({ $identity }\).
    .title = Turn the product into a sum
taylor-angle-sum = We use the addition formula: \({ $identity }\).
    .title = Take the angle apart
taylor-form = We take factors out, so that every function has the form of a known series.
    .title = Bring it into the form of a known series
taylor-sort = We sort by powers of { $x }.
    .title = Sort by powers

## Known series

taylor-known = We know the series \({ $formula }\) for \({ $where }\), and put it in.
    .title = Put in a known series
taylor-known-at = We know the series \({ $formula }\) for \({ $where }\). Here \({ $values }\).
    .title = Put in a known series
taylor-known-everywhere = We know the series \({ $formula }\), which holds for every { $x }, and put it in.
    .title = Put in a known series
taylor-known-everywhere-at = We know the series \({ $formula }\), which holds for every { $u }. Here \({ $values }\).
    .title = Put in a known series
taylor-multiply-in = We take the factors into the sum and combine the powers of { $x }.
    .title = Simplify the terms
taylor-index = We change the index, so that the sum looks simpler. The terms stay the same.
    .title = Shift the index
taylor-add = Now the series have the same powers of { $x }, and we add them term by term.
    .title = Add the series
taylor-add-cancel = Now the series have the same powers of { $x }, and we add them term by term. We put the first terms together with the terms outside the sum.
    .title = Add the series
taylor-first-terms = We put the first terms of the series together with the terms outside the sum.
    .title = Put the first terms together

## Integration

taylor-integrate = The derivative is easier: we know a series for { $derivative }. We integrate it term by term from { $a } to { $x }, and get { $f } without its value \({ $value }\) at { $a }.
    .title = Integrate the series of the derivative
taylor-integrate-zero = The derivative is easier: we know a series for { $derivative }. We integrate it term by term from { $a } to { $x }. This gives { $f }, because its value at { $a } is 0.
    .title = Integrate the series of the derivative
taylor-derivative = We differentiate { $f }.
    .title = Find the derivative
taylor-derivative-defined = { $f } is defined as an integral, and this is the function inside it.
    .title = Find the derivative
taylor-value = We work out the value at the centre: \({ $value }\).
    .title = Find the first term

## Where it holds

taylor-where = The known series holds for \({ $conditions }\). We solve this for { $x }.
    .title = For which { $x } does it hold?
taylor-where-several = Each known series has to hold: \({ $conditions }\). We solve this for { $x }, and take the numbers that satisfy everything.
    .title = For which { $x } does it hold?
taylor-where-integrated = The series of the derivative holds for \({ $conditions }\). Integrating term by term does not change the radius of convergence.
    .title = For which { $x } does it hold?
taylor-where-several-integrated = The series of the derivative holds where \({ $conditions }\). Integrating term by term does not change the radius of convergence.
    .title = For which { $x } does it hold?
taylor-ends = At \({ $ends }\) the series still converges, and the function is continuous there. So the series gives the value of the function there too (Abel's theorem).
    .title = Check the ends
taylor-both-ends = At both ends, \({ $ends }\), the series still converges, and the function is continuous there. So the series gives the value of the function there too (Abel's theorem).
    .title = Check the ends
taylor-result = We write out the first terms.
    .title = Write out the first terms

## A function that is a polynomial

taylor-own-series = { $f } is a polynomial, so it is its own Taylor series about 0. We multiply out and sort by powers.
    .title = A polynomial is its own Taylor series
taylor-own-series-at = { $f } is already written with powers of { $power }, so it is its own Taylor series about { $at }.
    .title = A polynomial is its own Taylor series
taylor-ends-here = Only finitely many powers are left, so the series ends, and it is equal to the function.
    .title = The series ends
taylor-ends-here-derivatives = { $f } is a polynomial of degree { $n }, so all higher derivatives are 0. The Taylor series ends here, and { $call } is equal to the function.
    .title = The series ends

## Polynomials from known series

taylor-cut = { $call } consists of the terms of the series up to the power { $n }.
    .title = Take the terms up to the power { $n }
taylor-quotient = We write this as a quotient, because we know both series: \({ $identity }\).
    .title = Write as a quotient
taylor-exponential = We write the power with base \(e\), because we know the series of \(e^u\): \({ $identity }\).
    .title = Write with base e
taylor-constant = We take a constant factor out, so that the exponent begins with 0 and the series of \(e^u\) can be used: \({ $identity }\).
    .title = Take a constant factor out
taylor-expansions = We write down the known series of the parts, with as many terms as we need. \(O(\ldots)\) stands for all higher powers.
    .title = Expand the parts
taylor-combine = We put these into the function, multiply and divide, and keep only the powers up to { $n }.
    .title = Put the expansions together
taylor-rational = We write the numerator and the denominator with powers of { $power }, the lowest power first.
    .title = Sort by powers of { $power }
taylor-division = We divide, beginning with the lowest power. Every line takes a term times \({ $below }\) away from what is left, so that the lowest power disappears. We stop when no power up to { $n } is left.
    .title = Divide the polynomials
taylor-division-result = The terms that we multiplied with make up { $call }: what is left has only powers above { $n }, and they do not change the first terms.
    .title = Read off the polynomial
taylor-parts = The derivatives of the whole function get long. So we find the polynomial of each part first. \(O(\ldots)\) stands for all higher powers.
    .title = Expand the parts
taylor-part = We find the Taylor polynomial of { $part } at { $at }.
    .title = Expand \({ $call } = { $part }\)
taylor-combine-sum = We add the polynomials of the parts.
    .title = Add the polynomials
taylor-combine-product = We multiply the polynomials of the parts, and keep only the powers up to { $n }.
    .title = Multiply the polynomials

## Notes and refusals

taylor-no-general-term = There is no simple formula for the general term, so this is the Taylor polynomial of degree { $n }. Write \(n = \ldots\) after the function for another degree.
taylor-absolute = Because of the absolute value, no single series holds for all numbers near the centre and far from it, so this is the Taylor polynomial of degree { $n }. Write \(n = \ldots\) after the function for another degree.
taylor-too-long = The function is a polynomial with many terms, so this is only its Taylor polynomial of degree { $n }. Write \(n = \ldots\) after the function for another degree.
taylor-only-polynomial = This is only the Taylor polynomial of degree { $n }. Write \(n = \ldots\) after the function for another degree.
taylor-hole = The function has no value at \({ $at }\), but it has a limit there. The polynomial uses this limit as its value.
taylor-undefined = The function has no value at \({ $at }\), so it has no Taylor series there.
taylor-not-smooth = At \({ $at }\) the function cannot be differentiated as often as needed, so it has no Taylor series there.
taylor-unknown = No Taylor series was found for this function.
