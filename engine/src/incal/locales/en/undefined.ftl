# Problems with a part that has no real value (incal.verify.real_values):
# what is refused, and why. Each reason has a second message for a part with
# letters in it (-everywhere).
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.

undefined-division = { $part } has no value: we cannot divide by 0.

undefined-division-zero = { $part } has no value: we would divide by \({ $inside }\), which is 0, and we cannot divide by 0.

undefined-division-everywhere = { $part } has no value: we would divide by \({ $inside }\), which is always 0, and we cannot divide by 0.

undefined-zero-power = { $part } has no value: 0 to the power 0 is not defined.

undefined-zero-power-everywhere = { $part } has no value: \({ $inside }\) is always 0, and 0 to the power 0 is not defined.

undefined-log = { $part } has no real value: a logarithm needs a positive number.

undefined-log-everywhere = { $part } has no real value for any real { $letters }: a logarithm needs a positive number, and \({ $inside }\) is never positive.

undefined-log-base = { $part } has no real value: the base of a logarithm is a positive number other than 1.

undefined-log-base-everywhere = { $part } has no real value for any real { $letters }: the base of a logarithm is a positive number other than 1.

undefined-root = { $part } has no real value: an even root needs a number that is not negative.

undefined-root-everywhere = { $part } has no real value on any interval of { $letters }: an even root needs a number that is not negative, and \({ $inside }\) is never positive.

undefined-power = { $part } has no real value: we read a power with a fractional exponent, such as x^(1/3), as the principal power, which needs a base that is not negative. For the real cube root of a negative number, write \sqrt[3]{ "{" }x{ "}" }.

undefined-power-everywhere = { $part } has no real value on any interval of { $letters }: we read a power with a fractional exponent, such as x^(1/3), as the principal power, which needs a base that is not negative. For the real cube root of a negative number, write \sqrt[3]{ "{" }x{ "}" }.

undefined-real-power = { $part } has no real value: with this exponent, the base of a power cannot be negative, and it can be 0 only when the exponent is positive.

undefined-real-power-everywhere = { $part } has no real value on any interval of { $letters }: with this exponent, the base of a power cannot be negative.

undefined-arcsine = { $part } has no real value: the sine and the cosine of an angle are numbers from -1 to 1.

undefined-arcsine-everywhere = { $part } has no real value on any interval of { $letters }: the sine and the cosine of an angle are numbers from -1 to 1.

undefined-factorial = { $part } has no value: a factorial needs a whole number that is not negative.

undefined-function = { $part } has no real value.

undefined-function-everywhere = { $part } has no real value for any real { $letters }.

undefined-together = There is no interval of { $letters } where { $parts } all have real values, so there is no function to work with.

## A limit where the function has no value near the point

undefined-near = { $part } has no real value for { $t } close to { $p }, so this limit does not exist.

undefined-near-sides = { $part } has no real value for { $t } just above { $p }, and { $below } has none just below it, so this limit does not exist.

undefined-near-above = { $part } has no real value for { $t } just above { $p }, so this limit does not exist.

undefined-near-below = { $part } has no real value for { $t } just below { $p }, so this limit does not exist.

undefined-far-above = { $part } has no real value for large { $t }, so this limit does not exist.

undefined-far-below = { $part } has no real value for { $t } far below 0, so this limit does not exist.

## A definite integral of a function without values on a part of the interval

undefined-between = { $part } has no real value for some { $t } between { $a } and { $b }, so this integral has no real value.

## A fractional power, for each of these places

undefined-power-negative = { $part } has no real value where \({ $inside }\) is negative: we read a power with a fractional exponent, such as x^(1/3), as the principal power. For the real cube root of a negative number, write \sqrt[3]{ "{" }x{ "}" }.

## A derivative at a point where the function or the formula has no value

undefined-at-point = At \({ $t } = { $p }\) the function has no real value ({ $part }), so it has no derivative there.

undefined-derivative-at-point = At \({ $t } = { $p }\) the formula of the derivative has no value ({ $part }). So the rules cannot find the derivative there: that needs its definition as a limit.

## Any other answer

undefined-answer = The answer found has a part without a real value ({ $part }), so we do not show it.

undefined-complex-answer = The value found is not a real number. A problem written without \(i\) is about real numbers, so it has no answer.
