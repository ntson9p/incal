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
