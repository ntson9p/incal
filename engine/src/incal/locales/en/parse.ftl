# Readings the parser chose for ambiguous input (docs/04 §2–3).
# Parameters are plain words (function names) or short excerpts of the
# input, not math. An attribute (.variable, .product, …) is the message for
# a reading the client chose with an override.

assume-const-e = We read e as Euler's number (about 2.718), not as a variable.
    .variable = We read e as a variable, as you chose.
assume-const-i = We read i as the imaginary unit (i² = −1), not as a variable.
    .variable = We read i as a variable, as you chose.
assume-const-j = We read j as the imaginary unit (j² = −1), as engineers write it, not as a variable.
    .variable = We read j as a variable, as you chose.
assume-log-base-10 = We read log without a base as the base-10 logarithm.
    .natural = We read log without a base as the natural logarithm, as you chose.
assume-fn-arg-product = We read the whole product after { $fn } as its argument, not only its first factor.
    .factor = We read only the first factor after { $fn } as its argument, as you chose.
assume-inverse-trig-notation = We read { $fn } to the power −1 as the inverse function { $inverse }, not as 1 divided by { $fn }.
    .reciprocal = We read { $fn } to the power −1 as 1 divided by { $fn }, as you chose.
assume-fn-call = We read { $fn }(…) as the function { $fn } applied to what is in the brackets, not as a product.
    .product = We read { $fn }(…) as { $fn } times the brackets, as you chose.
assume-fn-power = We read a power of { $fn } as the power of its value: (f(x))², not f applied twice.
assume-slash-scope = In { $written } we divide only by the factor right after the slash, not by the whole product after it.
    .product = In { $written } we divide by the whole product after the slash, as you chose.
assume-mixed-number = We read { $whole } next to { $numerator }/{ $denominator } as a product, not as a mixed number.
    .mixed = We read { $whole } { $numerator }/{ $denominator } as a mixed number, as you chose.
assume-prime-variable = We take the prime as the derivative with respect to { $var }.
assume-comma-list = We read { $list } as a list of two numbers, not as the decimal number { $decimal }.
    .decimal = We read { $list } as the decimal number { $decimal }, as you chose.
assume-abs-bars = We match the bars as separate absolute values, not nested ones.
    .nested = We match the bars as nested absolute values, as you chose.
assume-sequence = We read { $var } as a whole number, because { $var } running to infinity usually means the limit of a sequence.
    .real = We read { $var } as a real number, as you chose.
assume-sequence-call = We read { $fn }(…) as an element of the sequence { $fn }, not as a product.
    .product = We read { $fn }(…) as { $fn } times the brackets, as you chose.
assume-sequence-call-square = We read { $fn }[…] as an element of the sequence { $fn }, not as a product.
    .product = We read { $fn }[…] as { $fn } times the brackets, as you chose.
assume-differential-form = We read dx and dy as differentials, so this is a differential equation, not a product of letters.
    .product = We read d as a letter and dx as a product, as you chose.
assume-derivative-order = We read { $fn } with a number in brackets above it as a derivative of that order, not as a power.
    .power = We read { $fn } with a number in brackets above it as a power, as you chose.
assume-value-product = We read { $fn }({ $argument }) as { $fn } times the brackets, not as a value of the function { $fn }.
    .call = We read { $fn }({ $argument }) as a value of the function { $fn }, as you chose.
assume-unit-step = We read { $fn } with t in the brackets after it as the unit step function: 0 when the brackets are negative, and 1 from 0 on.
    .product = We read { $fn } before brackets as a factor, as you chose.
assume-unit-step-number = We read { $fn } with brackets after it as the unit step: 0 when the number in the brackets is negative, and 1 from 0 on.
    .product = We read { $fn } before brackets as a factor, as you chose.
assume-unit-impulse-number = We read { $fn } with brackets after it as the unit impulse of sequences: 1 when the number in the brackets is 0, and 0 otherwise.
    .product = We read { $fn } before brackets as a factor, as you chose.
assume-unit-impulse = We read { $fn } with t in the brackets after it as the unit impulse (Dirac delta).
    .product = We read { $fn } before brackets as a factor, as you chose.
assume-transform-function = We read { $fn } before brackets in the transform as a function.
    .product = We read { $fn } before brackets in the transform as a factor, as you chose.
assume-bessel = We read { $fn }(…) as the Bessel function of the first kind, not as a product.
    .product = We read { $fn }(…) as { $fn } times the brackets, as you chose.
assume-differential = We read d{ $var } at the end of the integral as the differential, although d is also used as a variable.
