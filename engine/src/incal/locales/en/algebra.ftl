# Clean-up rules (incal.algebra).

alg-fold-numeric = We work out { $before }.
    .title = Calculate

alg-flatten-add = We drop the brackets around the inner sum.
    .title = Remove brackets

alg-flatten-mul = A product of products is one product, so we drop the inner brackets.
    .title = Remove brackets

alg-mul-numbers = We multiply the numbers.
    .title = Multiply the numbers

alg-mul-neg = We collect the minus signs in front of the product.
    .title = Collect minus signs

alg-mul-zero = A product with a factor 0 is 0.
    .title = Multiply by zero

alg-mul-one = Multiplying by 1 changes nothing.
    .title = Multiply by one

alg-add-zero = Adding or subtracting 0 changes nothing.
    .title = Drop the zero

alg-neg-zero = The negative of 0 is 0.
    .title = Negative of zero

alg-neg-neg = Two minus signs cancel.
    .title = Cancel the minus signs

alg-pow-one = A power with exponent 1 is just its base.
    .title = Exponent one

alg-pow-zero = A non-zero base to the power 0 is 1, so we need \({ $base } \neq 0\).
    .title = Exponent zero

alg-reduce-fraction = We cancel common factors of the numerator and the denominator.
    .title = Reduce the fraction

alg-number-first = We write the number in front of the product, as usual.
    .title = Number first

## Simplification stages (incal.algebra.simplify)

alg-simplify-terms = In each term we multiply the numbers and combine powers of the same base, { $formula }; negative powers become fractions.
    .title = Simplify each term

alg-factor-common = Every term shares a factor, so we take it out: { $formula }. This also clears fractions inside a fraction.
    .title = Take out the common factor

alg-expand = We multiply out the brackets: { $formula }.
    .title = Expand

alg-combine-like-terms = We add terms with the same variable part, { $formula }, and write the terms in order of degree.
    .title = Combine like terms

alg-cancel = We cancel the factors the numerator and the denominator have in common: { $formula } (where the cancelled factor is not zero).
    .title = Cancel common factors

alg-binomial-product = A binomial coefficient with a small lower number is a quotient of two short products.
    .title = Write the binomial coefficient as a product
alg-cancel-factorials = A factorial contains every smaller factorial as a factor, for example { $formula }, so the common part cancels.
    .title = Cancel the factorials

## Exact values

val-trig = We use the exact value { $formula }.
    .title = Exact value of a trigonometric function

val-inverse-trig = We use the exact value { $formula }.
    .title = Exact value of an inverse trigonometric function

val-log = A logarithm of a power of its base is the exponent: { $formula }.
    .title = Evaluate the logarithm
val-surd = We take the whole powers out of the root: { $formula }.
    .title = Simplify the root
val-surd-power = We multiply out the power: { $formula }.
    .title = Multiply out
val-negated-sum = We take the minus sign into the brackets: { $formula }.
    .title = Remove the brackets
val-like-surds = We collect the like roots: { $formula }.
    .title = Collect like roots
val-rationalize = We clear the square root from the denominator, multiplying the numerator and the denominator by its conjugate: { $formula }.
    .title = Rationalize the denominator
val-surd-product = We multiply the square roots and take the square factors out of the root: { $formula }.
    .title = Simplify the roots
tidy-surds = We write the value in its simplest form: powers multiplied out, minus signs inside the brackets, roots simplified.
    .title = Tidy the value

val-log-number = We write the number as a power and use \(\ln a^k = k\ln a\): { $formula }.
    .title = Simplify the logarithm

val-exp-log = The exponential and the natural logarithm undo each other: { $formula }.
    .title = Evaluate the exponential

val-hyperbolic = We use the exact value { $formula }.
    .title = Exact value of a hyperbolic function

val-abs = The absolute value of a number is its distance from zero: { $formula }.
    .title = Evaluate the absolute value
val-abs-positive = The number inside is positive, so the absolute value leaves it as it is: { $formula }.
    .title = Evaluate the absolute value
val-abs-negative = The number inside is negative, so the absolute value changes its sign: { $formula }.
    .title = Evaluate the absolute value
val-abs-given-positive = Here the inside is positive, so the absolute value leaves it as it is: { $formula }.
    .title = Use the given condition
val-abs-given-negative = Here the inside is negative, so the absolute value changes its sign: { $formula }.
    .title = Use the given condition

val-factorial = A factorial is the product of all whole numbers from 1 up to it: { $formula }.
    .title = Work out { $of }
val-binomial = A binomial coefficient counts how many ways there are to choose: { $formula }.
    .title = Work out { $of }

val-special = This function is an integral from 0 to its argument, so it is 0 at 0: { $formula }.
    .title = Value of a special function at 0
val-elliptic = An incomplete elliptic integral runs from 0 to its amplitude, so it is 0 when the amplitude is 0: { $formula }.
    .title = Elliptic integral with amplitude 0

trig-identities = We simplify with the Pythagorean identities, such as { $formula }, and the quotient identities, such as { $quotient }.
    .title = Use trigonometric identities
