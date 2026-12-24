# Laurent, Puiseux and asymptotic expansions (incal.solvers.expansions, P5.6).

## Rewriting the function

series-binomial = We write out the binomial coefficient: \({ $identity }\).
    .title = Write out the binomial coefficient
series-one-fraction = We write the quotient as one fraction: \({ $identity }\).
    .title = Write it as one fraction
series-reduce = We cancel the common factors of the numerator and the denominator: \({ $identity }\).
    .title = Cancel common factors
series-cancel = Two factorials cancel up to a few factors when their arguments differ by a whole number, because \((u + 1)! = (u + 1) \cdot u!\) and \(\Gamma(u + 1) = u\,\Gamma(u)\). So \({ $identity }\).
    .title = Cancel the factorials
series-base-e = We write powers with a variable exponent with the base \(e\), and logarithms as natural ones, because we know the expansion of \(e^u\): \({ $identity }\).
    .title = Write with base e
series-square = The number under the root is a square: \({ $identity }\).
    .title = Write it as a square
series-absolute = We look at \({ $side }\), close to the point. There we know the sign, so we can write it without an absolute value: \({ $identity }\).
    .title = Remove the absolute value
series-absolute-around = Close to this point the number in the absolute value is not 0, so it keeps its sign. We can write it without an absolute value: \({ $identity }\).
    .title = Remove the absolute value
series-other-names = We write this with the inverse functions whose expansions we know: \({ $identity }\).
    .title = Use known functions
series-large = The argument grows without bound, but the series that we know need something small. So we write the function in a form for large arguments: \({ $identity }\).
    .title = Rewrite it for a large argument
series-near-one = The argument comes close to 1 or -1, where this function has no Taylor series. So we write it with an argument that tends to 0: \({ $identity }\).
    .title = Get a small argument
series-quotients = We write this as a quotient, because we know both parts: \({ $identity }\).
    .title = Write as a quotient
series-no-fraction = We write the exponential function without a fraction: \({ $identity }\).
    .title = Bring the exponential function up
series-logarithm = We take the largest term out of the logarithm. Then \(\ln(1 + u)\) is left, with a \(u\) that tends to 0: \({ $identity }\).
    .title = Split the logarithm

## Known expansions

series-known = We write down the known expansions of the parts, with as many terms as we need. \(O(\ldots)\) stands for terms of this size and smaller ones.
    .title = Write down known expansions
series-known-one = We know this expansion. \(O(\ldots)\) stands for terms of this size and smaller ones.
    .title = Write down the known expansion
series-known-far = For a large argument this function has a known asymptotic expansion. It does not converge, but its error has the size of the first term that is left out, and \(O(\ldots)\) stands for this error.
    .title = Write down the asymptotic expansion
series-known-both = We write down the known expansions of the parts, with as many terms as we need. Those for a large argument are asymptotic: they do not converge, but the error has the size of the first term that is left out, and \(O(\ldots)\) stands for it.
    .title = Write down known expansions

## A function of a part that tends to a number

series-put-in = We put the expansion of the inner part into \({ $part }\).
    .title = Put in the inner expansion
series-take-out-power = Inside, \({ $largest }\) is the largest term. We take it out, and it becomes the factor \({ $front }\). Then a power of \(1 + u\) is left, with a \(u\) that tends to 0.
    .title = Take out the largest term
series-take-out-log = Inside the logarithm, \({ $largest }\) is the largest term. We take it out: the logarithm of a product is the sum of the logarithms. Then \(\ln(1 + u)\) is left, with a \(u\) that tends to 0.
    .title = Take out the largest term
series-take-out-exp = In the exponent, \({ $largest }\) does not tend to 0. We take it out as the factor \({ $front }\). Then \(e^u\) is left, with a \(u\) that tends to 0.
    .title = Take out what does not tend to 0
series-formula = Now we use the known expansion \({ $formula }\) with \({ $value }\), and sort the terms by size.
    .title = Use the expansion of { $part }
series-formula-power = Now we use the binomial series \({ $formula }\) with \({ $value }\), multiply by the factor in front, and sort the terms by size.
    .title = Use the binomial series
series-formula-log = Now we use the known expansion \({ $formula }\) with \({ $value }\), and sort the terms by size.
    .title = Use the expansion of the logarithm
series-formula-exp = Now we use the known expansion \({ $formula }\) with \({ $value }\), multiply by the factor in front, and sort the terms by size.
    .title = Use the expansion of the exponential function

## Putting the parts together

series-combine = We put these into the function and add. Terms that are smaller than the largest \(O(\ldots)\) disappear in it.
    .title = Put the parts together
series-multiply = We put these into the function and multiply. Terms that are smaller than the largest \(O(\ldots)\) disappear in it.
    .title = Put the parts together
series-sign = We change the sign of every term.
    .title = Change the signs
series-order = { $call } has the terms of the series up to its degree. The next term that is not 0 has the power \({ $order }\), so the error is \(O\left({ $order }\right)\).
    .title = Add the order of the error

## Series in another letter

series-letter = We put \({ $letter }\). Then \({ $t }\) is small where we look at the function, and we can use a power series in { $t }.
    .title = Put \({ $letter }\)
series-letter-part = We put \({ $letter }\) in the part \({ $part }\), and expand only this part as a power series in { $t }. The rest stays as it is.
    .title = Put \({ $letter }\)
series-back = We write { $value } for { $t } again, also in the condition for { $t }, and put the series into { $f }.
    .title = Go back to { $x }
series-back-same = Only this part of { $f } needed a series. We put it into the function.
    .title = Put the parts together
series-cancels = All terms cancel, so the function is 0 here.
    .title = Everything cancels
series-ends = We divide each term, or multiply out. Only finitely many terms come out, so this is an equality, without an error.
    .title = Write as a sum of single terms
series-own = { $f } is already a sum of powers, logarithms and exponential functions of { $x }, so it is its own expansion.
    .title = Nothing to expand

## Notes and refusals

expansion-first-terms = These are the first terms. Write \(n = \ldots\) after the function to get all terms up to that power.
expansion-degree = Every term of this expansion is larger than { $power }, so it cannot be written up to that power. These are its first terms.
expansion-other-side = For \({ $side }\): \({ $answer }\).
expansion-other-side-unknown = No expansion was found for \({ $side }\).
expansion-one-side = The function has no real values for \({ $side }\) close to this point.
expansion-undefined = { $part } has no real value for \({ $to }\), so the function has no expansion there.
expansion-zero = The function has no value for \({ $to }\) because of a division by 0, so it has no expansion there.
expansion-oscillates = { $part } oscillates for \({ $to }\), so the function has no expansion in powers there.
expansion-unknown = No expansion was found for \({ $to }\).
