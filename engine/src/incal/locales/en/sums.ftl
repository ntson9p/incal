# Finite sums and products (incal.solvers.sums, ADR-0019).

## Written out

sum-empty = The upper bound is one below the lower bound, so there is no term to add: the sum is 0.
    .title = An empty sum
sum-zero-terms = Every term is 0, because \({ $term } = 0\). So the sum is 0.
    .title = All terms are zero
sum-write-out = There are only { $count } terms, so we write them all out.
    .title = Write out the terms
sum-terms = We work out each term.
    .title = Work out the terms
sum-number = We work out the value.
    .title = Calculate

## Rules for sums

sum-constant = The term { $term } does not contain the index, so we add the same number again and again. From the lower to the upper bound there are \({ $written } = { $count }\) terms.
    .title = Add equal terms
sum-expand-term = We write the term as a sum of simple terms, because we know how to add each of those: \({ $term } = { $expanded }\).
    .title = Expand the term
sum-constant-factor = A factor that does not contain the index is in every term, so we take it out in front of the sum.
    .title = Take out the constant factor
sum-split = We may add in any order, so we split the sum into one sum for each term and take the constant factors out in front.
    .title = Split the sum
sum-start-at-one = The formulas are for sums that start at 1. So we take the sum from \({ $index } = 1\) on, and subtract the terms that we do not want, those from \({ $index } = 1\) to \({ $index } = { $before }\).
    .title = Start the sum at 1
sum-skip-zero = The term for \({ $index } = 0\) is 0, so the sum can start at 1.
    .title = Leave out the zero
sum-first-terms = The formulas are for sums that start at 1, so we write out the terms from { $first } to 0 first.
    .title = Write out the first terms
sum-known-signs = The number inside the absolute value keeps its sign for every { $index } in the sum: \({ $identity }\).
    .title = Leave out the absolute value
sum-cut = The number inside the absolute value is 0 at \({ $index } = { $zero }\) and changes its sign there. So we cut the sum behind \({ $index } = { $zero }\).
    .title = Cut the sum where the sign changes
sum-both-signs = In the first sum \({ $first }\), and in the second one \({ $second }\).
    .title = Leave out the absolute values
sum-exchange = Both orders go through the same pairs of indices, so we may exchange the two sums. For a fixed { $outer }, the index { $inner } goes from { $first } to { $last }. In this order we know the inner sum.
    .title = Exchange the two sums

## Sums of powers

sum-first-numbers = The sum of the first whole numbers has a well-known formula: { $formula }.
    .title = Sum of the first whole numbers
sum-first-numbers-at = We use the formula for the sum of the first whole numbers, { $formula }, with { $upper } in place of \(n\).
    .title = Sum of the first whole numbers
sum-first-squares = The sum of the first squares has a well-known formula: { $formula }.
    .title = Sum of the first squares
sum-first-squares-at = We use the formula for the sum of the first squares, { $formula }, with { $upper } in place of \(n\).
    .title = Sum of the first squares
sum-first-cubes = The sum of the first cubes has a well-known formula: { $formula }.
    .title = Sum of the first cubes
sum-first-cubes-at = We use the formula for the sum of the first cubes, { $formula }, with { $upper } in place of \(n\).
    .title = Sum of the first cubes
sum-first-powers = Faulhaber's formula gives the sum of the first powers with exponent { $power }: { $formula }.
    .title = Sum of powers
sum-first-powers-at = Faulhaber's formula gives the sum of the first powers with exponent { $power }: { $formula }. We use it with { $upper } in place of \(n\).
    .title = Sum of powers

## Geometric sums

sum-geometric = Each term is { $ratio } times the one before, so this is a geometric sum. With the first term \(A = { $first }\), the ratio \(q = { $ratio }\) and \(N = { $count }\) terms, its value is { $formula }.
    .title = Geometric sum
sum-geometric-symbol = Each term is { $ratio } times the one before, so this is a geometric sum. With the first term \(A = { $first }\), the ratio \(q = { $ratio }\) and \(N = { $count }\) terms, its value is { $formula }. The formula divides by \(1 - q\), so it needs \(q \neq 1\); for \(q = 1\) all terms are equal and the sum is { $each }.
    .title = Geometric sum

sum-shift-and-subtract = We call the sum \(S\) and multiply it by the ratio { $ratio }: \({ $times } = { $moved }\). Every power moves one place on. In \({ $difference }\) the terms with the same power combine, and only a simpler sum stays. Then we divide by { $below }.
    .title = Multiply by the ratio and subtract
sum-shift-and-subtract-one = We call the sum \(S\) and multiply it by the ratio { $ratio }: \({ $times } = { $moved }\). Every power moves one place on. In \({ $difference } = S\) the terms with the same power combine, and only a simpler sum stays.
    .title = Multiply by the ratio and subtract
sum-join-logs = We join the logarithms: a sum of logarithms is the logarithm of a product, and a difference is the logarithm of a quotient.
    .title = Join the logarithms
sum-one-fraction = We write the result over one denominator.
    .title = Write as one fraction

## Telescoping sums

sum-telescope = Written out, the sum is \({ $one } + { $two } + \dots + { $last }\). What one term takes away, a later term adds again, so everything in the middle cancels. Only the parts at the two ends stay.
    .title = Everything in the middle cancels
sum-partial-fractions = We split the fraction into simpler fractions: \({ $identity }\). These will cancel each other when we add.
    .title = Partial fractions
sum-log-rules = The logarithm of a quotient is a difference and that of a product is a sum: \({ $identity }\).
    .title = Split the logarithm
sum-conjugate = We multiply above and below by { $conjugate }, so the roots leave the denominator: \({ $identity }\).
    .title = Clear the roots from the denominator
sum-difference = We can write each term as the difference of two neighbours: \({ $identity }\). Working out the right side shows that this is true.
    .title = Write the term as a difference
sum-pascal = By Pascal's rule each term is the difference of two neighbours: \({ $identity }\).
    .title = Pascal's rule
sum-product-to-sum = We multiply each term by \(2{ $half }\) and divide by it again, because the product is a difference of two neighbours: \({ $identity }\).
    .title = Multiply by a sine
sum-product-to-sum-hyperbolic = We multiply each term by \(2{ $half }\) and divide by it again, because the product is a difference of two neighbours: \({ $identity }\).
    .title = Multiply by a hyperbolic sine
sum-product-to-sum-signs = The signs alternate, so we multiply each term by \(2{ $half }\) and divide by it again: \({ $identity }\). The two parts are neighbours with opposite signs.
    .title = Multiply by a cosine
sum-product-to-sum-parts = We multiply each term by \(2{ $half }\) and divide by it again: \({ $identity }\). The first two parts are neighbours, and the last one is a simpler sum.
    .title = Multiply by a sine
sum-product-to-sum-hyperbolic-parts = We multiply each term by \(2{ $half }\) and divide by it again: \({ $identity }\). The first two parts are neighbours, and the last one is a simpler sum.
    .title = Multiply by a hyperbolic sine
sum-damped-wave = We multiply each term by { $by } and divide by it again, because then almost everything cancels: \({ $identity }\).
    .title = Multiply so that neighbours cancel
sum-trig-powers = We write the product as a sum of single functions, with the product-to-sum formulas: \({ $identity }\).
    .title = Write the product as a sum
sum-neighbouring-angles = The two angles always differ by { $turn }. So we multiply each term by { $by } and divide by it again, because the subtraction formula gives a difference of two neighbours: \({ $identity }\).
    .title = Use the subtraction formula
sum-doubled-sine = The angle doubles from term to term, so we use \(\frac{ "{" }1{ "}" }{ "{" }\sin 2u{ "}" } = \cot u - \cot 2u\): \({ $identity }\).
    .title = Use the double-angle formula
sum-doubled-tangent = The angle changes by the factor 2 from term to term, so we use \(\tan u = \cot u - 2\cot 2u\): \({ $identity }\).
    .title = Use the double-angle formula
sum-arctangents = We use \(\arctan a - \arctan b = \arctan\frac{ "{" }a - b{ "}" }{ "{" }1 + ab{ "}" }\), which is true for \(ab > -1\): \({ $identity }\).
    .title = Write the term as a difference
sum-half-row = A row of Pascal's triangle reads the same from both ends: \(\binom{ "{" }m{ "}" }{ "{" }j{ "}" } = \binom{ "{" }m{ "}" }{ "{" }m - j{ "}" }\). The row for \({ $top }\) has an even number of terms, so ours are exactly half of its sum.
    .title = Take half of the row
sum-half-row-with = A row of Pascal's triangle reads the same from both ends: \(\binom{ "{" }m{ "}" }{ "{" }j{ "}" } = \binom{ "{" }m{ "}" }{ "{" }m - j{ "}" }\). So half of the whole row for \({ $top }\) has our terms, but only half of the middle term { $middle }. We add the other half.
    .title = Take half of the row
sum-half-row-without = A row of Pascal's triangle reads the same from both ends: \(\binom{ "{" }m{ "}" }{ "{" }j{ "}" } = \binom{ "{" }m{ "}" }{ "{" }m - j{ "}" }\). So half of the whole row for \({ $top }\) has our terms and half of the middle term { $middle }. We subtract that half.
    .title = Take half of the row
sum-every-other-even = We add the binomial theorem for \((1 + 1)^m\) and for \((1 - 1)^m\). The terms with an odd index cancel, and the others appear twice: \({ $identity }\). Here \(m = { $top } \ge 1\), so the power of 0 is 0.
    .title = Keep the even places of the row
sum-every-other-odd = We subtract the binomial theorem for \((1 - 1)^m\) from the one for \((1 + 1)^m\). The terms with an even index cancel, and the others appear twice: \({ $identity }\). Here \(m = { $top } \ge 1\), so the power of 0 is 0.
    .title = Keep the odd places of the row
sum-pascal-signs = By Pascal's rule each term is a difference of two neighbours: \({ $identity }\). When we add them, everything cancels except the ends.
    .title = Use Pascal's rule
sum-chosen-twice = To choose from a choice, we can take the smaller group first: \({ $identity }\). The terms with \({ $index } < { $first }\) are 0, so we count with { $new } in place of { $index }.
    .title = Take a constant factor out
sum-absorb-index = We use \({ $identity }\), so the index in front disappears.
    .title = Take the index into the binomial coefficient
sum-binomial-cosine = With \(i^2 = -1\), the term is the real part of a term of \({ $theorem }\), and \({ $identity }\). We take the real part for \(u = { $u }\).
    .title = Use the binomial theorem with complex numbers
sum-binomial-sine = With \(i^2 = -1\), the term is the imaginary part of a term of \({ $theorem }\), and \({ $identity }\). We take the imaginary part for \(u = { $u }\).
    .title = Use the binomial theorem with complex numbers
sum-odd-term = The terms for { $index } and { $minus } are opposite numbers, so they cancel in pairs, and the term for 0 is 0.
    .title = Opposite terms cancel
sum-even-term = The terms for { $index } and { $minus } are equal, so we take each pair together. The term for 0 is { $zero }.
    .title = Equal terms in pairs
sum-pairs = We take the terms for { $index } and { $minus } together. The term for 0 is { $zero }.
    .title = Pairs of terms
sum-sign-change = After \({ $index } = { $last }\) the expression between the bars does not change its sign any more, so we add up the terms until there apart.
    .title = Split where the sign changes
sum-change-of-base = We change the base of the logarithm: \({ $identity }\).
    .title = Change of base
sum-absolute-value = From { $index } = { $first } on, the expression between the bars does not change its sign: \({ $identity }\).
    .title = Remove the absolute value
sum-root-of-square = Under the root is a square: \({ $identity }\).
    .title = Take the root of the square
sum-fraction-apart = We divide each part of the numerator by the product below: \({ $identity }\).
    .title = Split the fraction
sum-powers-apart = We split the fraction into simpler fractions, with the power as the unknown: \({ $identity }\). These will cancel each other when we add.
    .title = Partial fractions
sum-doubling-exponents = The exponent doubles from term to term. With \((u - 1)(u + 1) = u^2 - 1\) each term is a difference of two neighbours: \({ $identity }\).
    .title = Write the term as a difference
sum-add-up = There is no simple formula for this sum, so we add its { $count } terms exactly.
    .title = Add the terms

## Other first terms and signs

sum-whole-turns = { $index } is a whole number, so the angle is a whole multiple of \(\pi\): \({ $identity }\).
    .title = Angles that are whole multiples of π
sum-mirror = Every index is negative, so we count with { $minus } in place of { $index }.
    .title = Count with positive numbers
sum-negative-terms = The formulas are for sums that start at 1. We add the terms from { $first } to \(-1\) with { $minus } in place of { $index }, then the term for 0, which is { $zero }, then the rest.
    .title = Split off the negative numbers
sum-known-binomial = We use \(\binom{ "{" }m{ "}" }{ "{" }0{ "}" } = \binom{ "{" }m{ "}" }{ "{" }m{ "}" } = 1\), \(\binom{ "{" }m{ "}" }{ "{" }1{ "}" } = m\), and \(\binom{ "{" }m{ "}" }{ "{" }j{ "}" } = 0\) for \(j > m\): we cannot choose more than there are.
    .title = Simple binomial coefficients

## The value

sum-collect = We put the parts together and write the result as simply as we can.
    .title = Simplify
sum-expand = We multiply out and add the terms with the same power.
    .title = Multiply out and collect
sum-factor = We take out the common factors.
    .title = Factor the result
sum-decimal = There is no simple formula for this sum, so we add its terms with many digits and round the result.
    .title = Add the terms numerically
factorial-simple = These factorials and binomial coefficients cannot be simplified further.
sum-undefined-term = The term for \({ $index } = { $value }\) has no real value, so a sum with this term has no value.
sum-too-long = We found no formula without a sum for this, and the numbers are too many or too large to add them one by one.
sum-no-formula = We found no formula without a sum for this. Many sums have none, such as 1 + 1/2 + ... + 1/n.

## Products

prod-empty = The upper bound is one below the lower bound, so there is no factor to multiply: the product is 1.
    .title = An empty product
prod-write-out = There are only { $count } factors, so we write them all out.
    .title = Write out the factors
prod-zero-factor = The factor for \({ $index } = { $value }\) is 0, and a product with a factor 0 is 0.
    .title = One factor is zero
prod-factor = We write the factor as a product or quotient of simple parts: \({ $identity }\).
    .title = Factor
prod-split = We may multiply in any order, so we split this into one product for each part.
    .title = Split the product
prod-constant = The factor { $factor } does not contain the index, so we multiply by the same number again and again. From the lower to the upper bound there are \({ $written } = { $count }\) factors.
    .title = Multiply equal factors
prod-power = When we multiply powers of { $base }, we add the exponents.
    .title = Add the exponents
prod-factorial = The whole numbers up to \({ $last }\) multiply to the factorial { $top }.
    .title = A factorial
prod-factorial-part = Here we multiply whole numbers that follow each other. The factorial { $top } has all of them, and also the smaller numbers, whose product is { $missing }. So the product is { $top } divided by { $missing }.
    .title = A quotient of factorials
prod-odd = Here we multiply the odd numbers up to \({ $last }\). We fill in the even numbers between them: all together that is { $double }, and the even numbers alone are \({ $even }\). So we divide by that.
    .title = Fill in the even numbers
prod-odd-part = Here we multiply the odd numbers from \({ $first }\) to \({ $last }\). We fill in the even numbers and the smaller odd numbers: all together that is { $double }. The even numbers alone are \({ $even }\), and the smaller odd numbers give { $left }. So we divide by both.
    .title = Fill in the missing numbers
answer-only-a-recurrence = Here { $sum } is the sum. We found no formula for it, and many sums like this have none. The recurrence gives every value from the first ones.
answer-only-a-recurrence-letters = Here { $sum } is the sum. We found no formula for it, and many sums like this have none. The recurrence gives each value from the ones before, except where { $front } is 0.
answer-even-and-odd = Here { $sum } is the sum. It has one formula for even { $n } and one for odd { $n }.
answer-simpler-sum = The sum in the answer has no formula that we know, but its terms do not change when the last index does.
sum-recurrence = The terms change with { $n } as well, so no term cancels a neighbour. We look at the sum as a sequence { $sum }, find a recurrence for it, and solve that.
    .title = Find a recurrence for the sum
zeil-name = We write { $sum } for the sum and { $term } for its terms, because both change with { $n }.
    .title = Give the sum a name
zeil-certificate = We look for a combination of terms for neighbouring { $n } that is a difference, because differences cancel when we add them up. Zeilberger's algorithm finds this one, with { $definition }.
    .title = Write a combination of the terms as a difference
zeil-certificate-terms = Each term is a difference of neighbours, with { $definition }. Differences cancel when we add them up.
    .title = Write the terms as differences
zeil-certificate-multiple = We compare terms for neighbouring { $n }: they are multiples of each other, always with the same factor.
    .title = Compare the terms
zeil-divide = We check this: divided by { $term }, all factorials cancel, and both sides are the same.
    .title = Check the identity
zeil-add-up = We add this up over { $index }. On the left we get the sums for neighbouring { $n }. On the right everything cancels except for the ends.
    .title = Add up over all terms
zeil-add-up-multiple = We add this up over { $index }. The sum for the next { $n } has more terms at the end, and we add them on the right.
    .title = Add up over all terms
zeil-value = The recurrence needs a first value. We add it up directly.
    .title = Find the first value
zeil-values = The recurrence needs the first values. We add them up directly.
    .title = Find the first values
zeil-solve = We solve this recurrence to get a formula for { $sum }.
    .title = Solve the recurrence
zeil-divide-out = We divide by the factor in front of { $sum }.
    .title = Divide by the factor
zeil-guess = The first values are { $values }, and so on. They fit the simpler rule { $simple }. We solve that one, and then show that its formula is right.
    .title = Guess a simpler rule from the first values
zeil-simple = We solve the simpler recurrence.
    .title = Solve the simpler recurrence
zeil-proof = We put the formula into the recurrence that holds for the sum. Both sides are equal for every { $n }, and the first values are the same. So the formula is the sum.
    .title = Check the formula
zeil-apart = The recurrence connects only values of { $sum } that are two places apart. So the values for even { $n } and those for odd { $n } do not depend on each other, and we find a formula for each.
    .title = Take even and odd numbers apart
zeil-part = For { $place } we give the values their own name, { $new }. We put { $place } into the recurrence and simplify.
    .title = Every second value
zeil-part-solve = We solve this recurrence.
    .title = Solve the recurrence
zeil-part-zero = We know that { $first }. Every second value after it is a multiple of the one before, so all of them are 0.
    .title = The values that are 0
zeil-write = We write the result in a shorter way.
    .title = Simplify
zeil-write-binomial = We write the factorials as a binomial coefficient.
    .title = Use a binomial coefficient
prod-run = Here we multiply all whole numbers up to { $last } that are not multiples of { $step }. We fill in the multiples: all together that is { $all }, and the multiples of { $step } alone are { $multiples }. So we divide by that.
    .title = Fill in the missing numbers
prod-run-part = Here we multiply whole numbers up to { $last } that are not multiples of { $step }. We fill in the multiples and the smaller numbers: all together that is { $all }. The multiples of { $step } alone are { $multiples }, and the smaller numbers give { $left }. So we divide by both.
    .title = Fill in the missing numbers
prod-telescope = Written out, the product is \({ $one } \cdot { $two } \cdots { $last }\). The numerator of one factor is the denominator of another, so everything in the middle cancels. Only the parts at the two ends stay.
    .title = Everything in the middle cancels
prod-doubling = We use \((1 - y)(1 + y) = 1 - y^2\), so each factor is a quotient of two neighbours: \({ $identity }\).
    .title = Write the factor as a quotient
prod-doubling-cosines = We use \((2\cos u - 1)(2\cos u + 1) = 4\cos^2 u - 1 = 2\cos 2u + 1\), so each factor is a quotient of two neighbours: \({ $identity }\).
    .title = Write each factor as a quotient
prod-sines = We use the complex roots of 1. For \(m = { $top } + 1\) the polynomial \(1 + z + \dots + z^{ "{" }m - 1{ "}" }\) is the product of \(z - e^{ "{" }2\pi ik/m{ "}" }\) for \(k = 1\) to \(m - 1\). At \(z = 1\) its value is \(m\), and the factors have the absolute values \(2\sin\frac{ "{" }k\pi{ "}" }{ "{" }m{ "}" }\).
    .title = Use the roots of 1
prod-doubling-cos = We use \(\sin 2u = 2\sin u\cos u\), so each factor is a quotient of two neighbours: \({ $identity }\).
    .title = Write the factor as a quotient
prod-multiply-up = There is no simple formula for this product, so we multiply its { $count } factors exactly.
    .title = Multiply the factors
prod-decimal = There is no simple formula for this product, so we multiply its factors with many digits and round the result.
    .title = Multiply the factors numerically
product-undefined-factor = The factor for \({ $index } = { $value }\) has no real value, so a product with this factor has no value.
product-too-long = We found no formula without a product for this, and the numbers are too many or too large to multiply them one by one.
product-no-formula = We found no formula without a product for this. Many products have none.

## Binomial coefficients

sum-shift-index = We count with { $new } in place of { $index }: every index moves by the same number, and so do the bounds.
    .title = Shift the index
sum-binomial-theorem = This is the binomial theorem \({ $theorem }\) for \(m = { $top }\), with \(a = { $a }\) and \(b = { $b }\).
    .title = Binomial theorem
sum-from-zero = From { $index } = 0 on the sum is simpler. So we add the terms before { $index } = { $first }, and subtract them again.
    .title = Start the sum at 0
sum-whole-row = We take the whole row of Pascal's triangle, from 0 to { $top }, and subtract the terms that we do not want.
    .title = Complete the sum
sum-row-difference = We start with the powers and take the differences of neighbours, then the differences of these, and so on. After { $top } times this gives our sum, apart from the sign. Each time the degree in { $index } gets smaller by one, so at the end only the highest power counts: its coefficient { $leading } times \({ $top }!\).
    .title = Take differences again and again
sum-row-difference-lower = We start with the powers and take the differences of neighbours, then the differences of these, and so on. After { $top } times this gives our sum, apart from the sign. Each time the degree in { $index } gets smaller by one. The degree is less than { $top }, so nothing is left.
    .title = Take differences again and again
sum-falling-powers = We write the polynomial in a form that fits binomial coefficients: \({ $identity }\).
    .title = Rewrite the polynomial
sum-binomial-absorb = We use \({ $identity }\), so the index leaves the factor in front. The terms where the right side has no meaning are 0. What stays is the binomial theorem for a shorter row, whose sum is a power of { $total }.
    .title = Take the index into the binomial coefficient
sum-as-binomial = The factorials are a binomial coefficient: \({ $identity }\).
    .title = Write as a binomial coefficient
sum-binomial-reciprocal = We use \({ $identity }\), so the fraction with the index disappears.
    .title = Take the fraction into the binomial coefficient
sum-vandermonde = We count in two ways how many choices of { $r } things there are from \({ $m } + { $n }\) things. If the first group has { $m } and the second { $n } things, each term is the number of choices with { $index } things from the first group. Together they are all choices: { $value }.
    .title = Vandermonde's identity
sum-vandermonde-turned = Choosing is the same as leaving out the others: \({ $symmetry }\). Then each term is the number of choices of { $r } things from \({ $m } + { $n }\) things with { $index } from the first group of { $m }. Together they are all choices: { $value }.
    .title = Vandermonde's identity
sum-log-of-product = A sum of logarithms is the logarithm of the product.
    .title = Logarithm of a product
