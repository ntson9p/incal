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
sum-add-up = There is no simple formula for this sum, so we add its { $count } terms exactly.
    .title = Add the terms

## Other first terms and signs

sum-whole-turns = { $index } is a whole number, so the angle is a whole multiple of \(\pi\): \({ $identity }\).
    .title = Angles that are whole multiples of π
sum-mirror = Every index is negative, so we count with { $minus } in place of { $index }.
    .title = Count with positive numbers
sum-negative-terms = The formulas are for sums that start at 1. We add the terms from { $first } to \(-1\) with { $minus } in place of { $index }, then the term for 0, which is { $zero }, then the rest.
    .title = Split off the negative numbers
sum-known-binomial = We use \(\binom{ "{" }m{ "}" }{ "{" }0{ "}" } = \binom{ "{" }m{ "}" }{ "{" }m{ "}" } = 1\), and \(\binom{ "{" }m{ "}" }{ "{" }j{ "}" } = 0\) for \(j > m\): we cannot choose more than there are.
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
prod-telescope = Written out, the product is \({ $one } \cdot { $two } \cdots { $last }\). The numerator of one factor is the denominator of another, so everything in the middle cancels. Only the parts at the two ends stay.
    .title = Everything in the middle cancels
prod-doubling = We use \((1 - y)(1 + y) = 1 - y^2\), so each factor is a quotient of two neighbours: \({ $identity }\).
    .title = Write the factor as a quotient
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
sum-whole-row = We take the whole row of Pascal's triangle, from 0 to { $top }, and subtract the terms that we do not want.
    .title = Complete the sum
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
sum-log-of-product = A sum of logarithms is the logarithm of the product.
    .title = Logarithm of a product
