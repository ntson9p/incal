## Identity proofs (ADR-0018 §7)

## P4.9f: the rewriting steps (each also read backwards, -back)

id-values = We use the exact values { $values }.
    .title = Use exact values
id-values-back = We write the numbers as values of trigonometric functions: { $values }.
    .title = Use exact values
id-reduction = Shifting an angle by a quarter turn, or changing its sign, swaps sine and cosine or changes a sign: { $identities }.
    .title = Use the reduction formulas
id-reduction-back = We write the functions with a shifted angle: { $identities }.
    .title = Use the reduction formulas
id-shift = We use the sum formulas with the exact values of the shift: { $identities }.
    .title = Use the sum formulas
id-shift-back = We recognize the sum formulas with the exact values of the shift: { $identities }.
    .title = Use the sum formulas
id-pythagorean = We use the Pythagorean identity: { $identities }.
    .title = Use the Pythagorean identity
id-pythagorean-back = We use the Pythagorean identity from right to left: { $identities }.
    .title = Use the Pythagorean identity
id-sin-cos = We write the functions with sines and cosines: { $identities }.
    .title = Write in sines and cosines
id-sin-cos-back = We recognize the quotient and reciprocal identities: { $identities }.
    .title = Use the quotient and reciprocal identities
id-double-angle = We use the double-angle formulas: { $identities }.
    .title = Use the double-angle formulas
id-double-angle-back = We recognize the double-angle formulas: { $identities }.
    .title = Use the double-angle formulas
id-sum-angle = We write the angle as a sum and use the sum formulas: { $identities }.
    .title = Use the sum formulas
id-sum-angle-back = We recognize the sum formulas: { $identities }.
    .title = Use the sum formulas
id-clear = We multiply the numerator and the denominator by { $factor }, which clears the fractions inside them.
    .title = Clear the fractions inside
id-clear-back = We divide the numerator and the denominator by { $factor }.
    .title = Divide above and below
id-one-fraction = We write the sum as one fraction, over the common denominator { $denominator }.
    .title = Write as one fraction
id-one-fraction-back = We split the fraction into a sum of fractions.
    .title = Split the fraction
id-expand = We multiply out.
    .title = Multiply out
id-expand-back = We factor.
    .title = Factor
id-factor = We factor: { $factored }.
    .title = Factor
id-factor-back = We multiply out the factors: { $factored }.
    .title = Multiply out
id-cancel = We cancel the common factor { $factor } of the numerator and the denominator; it is not 0 where the expression is defined.
    .title = Cancel the common factor
id-cancel-back = We multiply the numerator and the denominator by { $factor }.
    .title = Multiply above and below
id-simplify = We simplify.
    .title = Simplify
id-simplify-back = We write it another way.
    .title = Rewrite
id-conjugate = We multiply the numerator and the denominator by { $factor }, so that a product becomes a difference of squares: { $product }.
    .title = Multiply by the conjugate
id-conjugate-back = We divide the numerator and the denominator by { $factor }, using { $product }.
    .title = Divide by the conjugate
id-substitute = We use the Pythagorean identity to keep only one function: { $identities }.
    .title = Use the Pythagorean identity
id-substitute-back = We use the Pythagorean identity from right to left: { $identities }.
    .title = Use the Pythagorean identity

## How the proof is laid out

id-left-side = We rewrite the left side.
    .title = The left side
id-right-side = We rewrite the right side.
    .title = The right side
id-difference = We show that the left side minus the right side is 0: we write it with sines and cosines of one angle, as one fraction, and use the Pythagorean identity until nothing is left.
    .title = The difference of the two sides
id-substitute-all = In the numerator we replace every square of the sine by the Pythagorean identity, { $identity }.
    .title = Use the Pythagorean identity
id-expand-zero = We multiply out: every term cancels, so the numerator is 0 and so is the difference.
    .title = Multiply out
id-proved = The chain leads from one side to the other, so the identity holds wherever both sides are defined.
    .title = The identity holds
id-proved-common = Both sides equal { $form }, so the identity holds wherever both sides are defined.
    .title = The identity holds
id-proved-difference = The difference of the two sides is 0, so the identity holds wherever both sides are defined.
    .title = The identity holds

## A false identity

id-counterexample = At { $point } both sides are defined, but the left side is { $left } and the right side is { $right }: they differ, so this is not an identity.
    .title = A counterexample
id-value-left = The left side at { $point }.
    .title = The left side at { $point }
id-value-right = The right side at { $point }.
    .title = The right side at { $point }

## Refusals

id-not-proved = We could not prove or disprove this identity with the methods we have.
