# Limit rules (incal.solvers.limit).

lim-substitute = The expression { $f } is continuous at \({ $t } = { $p }\), so its limit there is its value: we put in \({ $t } = { $p }\).
    .title = Put in the limit point

lim-substitute-condition = The expression { $f } is continuous at \({ $t } = { $p }\) as long as { $condition }: a parameter could make a denominator 0 there. So its limit there is its value: we put in \({ $t } = { $p }\).
    .title = Put in the limit point

lim-combine = Each part has a limit, and together they do not form an indeterminate expression, so we take the limit of each part on its own (limit laws).
    .title = Take the limits of the parts

lim-combine-condition = Each part has a limit, and together they do not form an indeterminate expression, so we take the limit of each part on its own (limit laws). We divide by a limit that holds a parameter, so this needs { $condition }.
    .title = Take the limits of the parts

lim-constant = { $f } does not change with { $t }, so it is its own limit.
    .title = Limit of a constant

lim-variable = The variable { $t } itself tends to { $value }.
    .title = Limit of the variable

lim-rational-infinity = For large { $t } only the leading terms matter: { $f } behaves like { $lead }, which tends to { $value }.
    .title = Compare the leading terms

lim-rational-cancel = We cancel the common factor { $factor } of the numerator and the denominator; what is left tends to { $value }.
    .title = Cancel the common factor

lim-rational-pole = The denominator { $denominator } tends to 0 while the numerator does not, and the quotient keeps one sign near \({ $t } = { $p }\), so it tends to { $value }.
    .title = Limit at a pole

lim-negation = { $u } tends to { $value }, so its negative tends to { $result }.
    .title = Limit of the negative

lim-sum-infinite = { $u } tends to { $value } and every other term has a finite limit or tends to { $value } too, so the sum tends to { $value }.
    .title = A sum with a term that grows without bound

lim-product-zero = One factor tends to 0 and the others have finite limits, so { $f } tends to 0.
    .title = Limit of a product

lim-quotient-zero = The denominator grows without bound while the numerator has a finite limit, so { $f } tends to 0.
    .title = Limit of a quotient

lim-pole = The denominator tends to 0 from one side while the numerator has a nonzero limit, so { $f } tends to { $value }.
    .title = Division by a quantity that tends to 0

lim-product-infinite = One factor grows without bound and the others have nonzero limits or grow too, so { $f } tends to { $value }.
    .title = Limit of a product

lim-squeeze = { $u } has no limit but stays between \(-{ $bound }\) and { $bound }, while { $v } tends to 0. A bounded factor times one that tends to 0 tends to 0 (squeeze theorem).
    .title = Squeeze a bounded factor

lim-growth-exp = { $u } tends to 0 while { $v } grows without bound. An exponential grows faster than any power of { $t } (and any logarithm), so the exponential decides: { $f } tends to { $value }.
    .title = Exponentials beat powers
lim-growth-exp-large = These parts all grow without bound: { $v }. An exponential grows faster than any power of { $t } (and any logarithm), so the exponential decides: { $f } tends to { $value }.
    .title = Exponentials beat powers
lim-growth-exp-small = These parts all tend to 0: { $u }. An exponential changes faster than any power of { $t } (and any logarithm), so the exponential decides: { $f } tends to { $value }.
    .title = Exponentials beat powers

lim-growth-log = { $u } tends to 0 while { $v } grows without bound. A power of { $t } beats any power of a logarithm, so the power decides: { $f } tends to { $value }.
    .title = Powers beat logarithms
lim-growth-log-large = These parts all grow without bound: { $v }. A power of { $t } beats any power of a logarithm, so the power decides: { $f } tends to { $value }.
    .title = Powers beat logarithms
lim-growth-log-small = These parts all tend to 0: { $u }. A power of { $t } beats any power of a logarithm, so the power decides: { $f } tends to { $value }.
    .title = Powers beat logarithms

lim-growth-power = { $u } tends to 0 while { $v } grows without bound. We compare the powers of { $t }: the larger one decides, so { $f } tends to { $value }.
    .title = Compare the powers
lim-growth-power-large = These parts all grow without bound: { $v }. We compare the powers of { $t }: the larger one decides, so { $f } tends to { $value }.
    .title = Compare the powers
lim-growth-power-small = These parts all tend to 0: { $u }. We compare the powers of { $t }: the larger one decides, so { $f } tends to { $value }.
    .title = Compare the powers

lim-power-infinity = The base { $u } tends to { $inner }, so the power { $f } tends to { $value }.
    .title = Limit of a power

lim-power-pole = The base { $u } tends to 0 and the exponent is negative, so { $f } tends to { $value }.
    .title = A negative power of a quantity that tends to 0

lim-exp-infinity = The exponent { $u } tends to { $inner }, so { $f } tends to { $value }.
    .title = Limit of the exponential

lim-exp-minus-infinity = The exponent { $u } tends to { $inner }, so { $f } tends to { $value }.
    .title = Limit of the exponential

lim-exp-above-one = The base { $a } is greater than 1, and the exponent { $u } tends to { $inner }, so { $f } tends to { $value }.
    .title = Limit of the exponential

lim-exp-below-one = The base { $a } is between 0 and 1, and the exponent { $u } tends to { $inner }, so { $f } tends to { $value }.
    .title = Limit of the exponential

lim-ln-infinity = { $u } tends to { $inner }, and the logarithm grows without bound (slowly), so { $f } tends to { $value }.
    .title = Limit of the logarithm

lim-ln-zero = { $u } tends to 0 from above, and the logarithm of a small positive number is a large negative number, so { $f } tends to { $value }.
    .title = Limit of the logarithm at 0

lim-abs-infinity = { $u } tends to { $inner }, so its absolute value { $f } tends to { $value }.
    .title = Limit of the absolute value

lim-arctan-infinity = { $u } tends to { $inner }, and the arctangent approaches its horizontal asymptote: { $f } tends to { $value }.
    .title = Limit of the arctangent

lim-erf-infinity = { $u } tends to { $inner }, and the error function approaches its horizontal asymptote: { $f } tends to { $value }.
    .title = Limit of the error function

lim-tanh-infinity = { $u } tends to { $inner }, and the hyperbolic tangent approaches its horizontal asymptote: { $f } tends to { $value }.
    .title = Limit of the hyperbolic tangent

lim-si-infinity = { $u } tends to { $inner }, and the sine integral approaches { $value } (the Dirichlet integral): { $f } tends to { $value }.
    .title = Limit of the sine integral

lim-function-infinity = { $u } tends to { $inner }, so { $f } tends to { $value }.
    .title = Limit of a function at infinity

lim-log-pole = { $u } tends to { $inner }, where { $f } has a logarithmic singularity: { $f } tends to { $value }.
    .title = Limit at a logarithmic singularity

lim-factor = Putting in \({ $t } = { $p }\) gives 0/0: the numerator and the denominator are both 0 there, so both have the factor { $factor }. We factor it out of each.
    .title = Factor out { $factor }

lim-cancel = While \({ $t } \to { $p }\), \({ $t } \ne { $p }\), so { $factor } is not 0 and we can cancel it.
    .title = Cancel { $factor }

lim-conjugate = A difference with a square root tends to 0 here (or to ∞ − ∞). We multiply the numerator and the denominator by its conjugate { $conjugate }, which does not change the value of the fraction.
    .title = Multiply by the conjugate

lim-difference-of-squares = The product of a difference and its conjugate is a difference of squares, \((A - B)(A + B) = A^2 - B^2\), so the square root goes away.
    .title = Use the difference of squares

lim-highest-power = Both the numerator and the denominator grow without bound. We divide both by { $power }, the highest power of { $t } in the denominator, which does not change the value of the fraction.
    .title = Divide by { $power }

lim-divide-terms = We divide each term by { $power }; every term with a power of { $t } left in its denominator tends to 0.
    .title = Divide each term

lim-divide-terms-root = We divide each term by { $power }. To divide a square root, we write { $power } as the square root of its square, which holds for \({ $t } > 0\) (for \({ $t } < 0\) and an odd power, it is minus that root); every term with a power of { $t } left in its denominator tends to 0.
    .title = Divide each term

lim-common-denominator = We put the fractions over the common denominator { $denominator }.
    .title = Use a common denominator


lim-standard = Since \({ $u } \to 0\), this is the standard limit { $law } with \(u = { $u }\).
    .title = Use a standard limit

lim-standard-negative = Since \({ $u } \to 0\), this is minus the quotient in the standard limit { $law } with \(u = { $u }\), so it tends to { $value }.
    .title = Use a standard limit

lim-standard-reciprocal = Since \({ $u } \to 0\), its reciprocal tends to { $inverse } by the standard limit { $law } with \(u = { $u }\), so it tends to { $value }.
    .title = Use a standard limit

lim-standard-form = { $u } all tend to 0. We multiply and divide by each of { $power }, so that every such factor appears as the quotient of a standard limit, which we know.
    .title = Make standard limits appear

lim-standard-form-one = { $u } tends to 0. We multiply and divide by { $power }, so that the factor appears as the quotient of a standard limit, which we know.
    .title = Make a standard limit appear

lim-simplify-rest = We simplify what is left: { $before } is { $after } while \({ $t } \ne { $p }\).
    .title = Simplify the rest

lim-simplify-rest-infinity = We simplify what is left: { $before } is { $after } (\({ $t } \ne 0\) for large \(|{ $t }|\)).
    .title = Simplify the rest

lim-simplify-quotient = We simplify the new quotient: { $before } is { $after } while \({ $t } \ne { $p }\).
    .title = Simplify the quotient

lim-simplify-quotient-infinity = We simplify the new quotient: { $before } is { $after } (\({ $t } \ne 0\) for large \(|{ $t }|\)).
    .title = Simplify the quotient

lim-split-fraction = We split the fraction into one fraction per term of the numerator; each has a limit we can find.
    .title = Split the fraction

lim-exp-log = Both the base and the exponent depend on { $t }. Since \({ $f } > 0\) near { $p }, we write the power with base e: \({ $power } = { $exponential }\).
    .title = Write the power as an exponential

lim-continuous = { $g } tends to { $L }, and { $f } depends continuously on it there. So we may take the limit inside the function.
    .title = Take the limit inside
lim-exp-continuous = The exponential function is continuous, so we can take the limit in the exponent.
    .title = Take the limit in the exponent

lim-exp-of-infinity = The exponent tends to { $inner }, so the exponential tends to { $value }.
    .title = Limit of the exponential

lim-lhopital = Putting in the limit gives { $form }, so we may use L'Hôpital's rule: the limit of the quotient is the limit of the quotient of the derivatives, if that one exists (the derivative of the denominator is not 0 near { $p }).
    .title = Use L'Hôpital's rule

lim-lhopital-condition = Putting in the limit gives { $form }, so we may use L'Hôpital's rule: the limit of the quotient is the limit of the quotient of the derivatives, if that one exists. The rule needs the derivative of the denominator not to be 0 near { $p }, which holds when { $condition }.
    .title = Use L'Hôpital's rule

lim-as-quotient = We write the product as one quotient: its limit has the form { $form }, which L'Hôpital's rule or a standard limit can decide.
    .title = Write the product as a quotient

lim-as-quotient-reciprocal = We write { $factor } as the reciprocal of its reciprocal, so the product becomes one quotient; its limit has the form { $form }, which L'Hôpital's rule or a standard limit can decide.
    .title = Write the product as a quotient

lim-sin-cos = We write the trigonometric functions with sines and cosines: { $identities }.
    .title = Write with sines and cosines

lim-log-combine = We combine the logarithms, using { $laws }; these hold because { $args } are positive as \({ $t } \to { $p }\).
    .title = Combine the logarithms

lim-factor-dominant = { $term } grows faster than every other term, so we factor it out; each other term divided by { $term } tends to 0.
    .title = Factor out { $term }

lim-root-as-power = We write the root as a power: { $law } for \(a > 0\).
    .title = Write the root as a power

lim-abs-sign = Near \({ $p }\), on the side of the approach, the sign inside each absolute value is known: { $facts }.
    .title = Remove the absolute values

lim-abs-sign-infinity = For large \(|{ $t }|\), on the side of the approach, the sign inside each absolute value is known: { $facts }.
    .title = Remove the absolute values

lim-sqrt-square = We use { $law }.
    .title = Write the root of a square as an absolute value

lim-sides-differ = The limit from the right is { $right } and the limit from the left is { $left }. They are different, so the limit as \({ $t } \to { $p }\) does not exist.
    .title = Compare the one-sided limits

lim-sides-agree = The limit from the right and the limit from the left are both { $right }, so the limit as \({ $t } \to { $p }\) is { $right }.
    .title = Compare the one-sided limits

lim-oscillates = As \({ $t } \to { $p }\), { $u } tends to { $u_limit }, so { $g } keeps taking every value from \(-1\) to \(1\). At the points { $first } (\({ $k } = 1, 2, 3, \dots\)) it is { $a }, and at the points { $second } it is { $b }; both sequences of points tend to { $p }. Two sequences that tend to { $p } give different limits, so the limit does not exist.
    .title = The function oscillates

lim-oscillates-product = As \({ $t } \to { $p }\), { $u } tends to { $u_limit }, so { $g } keeps taking every value from \(-1\) to \(1\), while { $h } does not tend to 0. Along the points { $first } (\({ $k } = 1, 2, 3, \dots\)) the function tends to { $a }, and along { $second } to { $b }; both sequences of points tend to { $p }. Two sequences that tend to { $p } give different limits, so the limit does not exist.
    .title = The function oscillates

lim-divide-dominant = Both the numerator and the denominator grow without bound, and in the denominator { $term } grows faster than every other term. We divide both by { $term }, which does not change the value of the fraction.
    .title = Divide by { $term }

lim-divide-terms-exp = We divide each term by { $term } and write each quotient of exponentials as one power, as in { $law }.
    .title = Divide each term by { $term }

lim-series = Near { $p } we use the Taylor series { $known }. Then the numerator is { $top } and the denominator is { $bottom }: their leading terms decide, and the quotient tends to { $value }.
    .title = Use Taylor series
lim-series-sum = Near { $p } we use the Taylor series { $known }. Then { $expansion }, which tends to { $value }.
    .title = Use Taylor series
lim-series-infinity = For large \(|{ $t }|\) we write each part in powers of the small number { $small }: { $known }. Then the numerator is { $top } and the denominator is { $bottom }: their leading terms decide, and the quotient tends to { $value }.
    .title = Use series in powers of { $small }
lim-series-sum-infinity = For large \(|{ $t }|\) we write each part in powers of the small number { $small }: { $known }. Then { $expansion }, which tends to { $value }.
    .title = Use series in powers of { $small }

## Limits of sequences (incal.solvers.limit.sequences)

lim-growth-order = We compare how fast the parts grow: logarithms, powers of { $t }, exponentials, \({ $t }!\) and \({ $t }^{ "{" }{ $t }{ "}" }\), each faster than the ones before it. The fastest one decides, so { $f } tends to { $value }.
    .title = Compare the growth: powers, exponentials, factorials

lim-growth-stirling = The factorials and powers grow almost equally fast, so we use Stirling's formula: for large \({ $t }\), \({ $t }!\) behaves like \(\sqrt{ "{" }2\pi { $t }{ "}" }\left(\frac{ "{" }{ $t }{ "}{" }e{ "}" }\right)^{ "{" }{ $t }{ "}" }\). With it, { $f } tends to { $value }.
    .title = Use Stirling's formula

lim-factorial-infinity = { $u } grows without bound, and a factorial grows with it, so { $f } tends to { $value }.
    .title = Limit of a factorial

lim-tower-infinity = The base { $u } and the exponent { $v } both grow without bound, so { $f } tends to { $value }.
    .title = Base and exponent grow

lim-tower-zero = The base { $u } grows without bound and the exponent { $v } tends to minus infinity, so { $f } tends to 0.
    .title = A large base with a negative exponent

lim-write-signs = At whole numbers \({ $t }\) this sine or cosine is only 0, 1 or -1, so we can write the terms without it.
    .title = Use that { $t } is a whole number

lim-alternating-zero = The sign changes from term to term, but the size { $b } tends to 0. The terms lie between minus the size and the size, so they tend to 0 too (squeeze theorem).
    .title = The sizes tend to 0

lim-alternating-none = The sign changes from term to term while the size { $b } tends to { $c }. So every second term tends to { $c } and the others tend to { $minus }: there is no single limit.
    .title = The signs alternate

lim-subsequences = Two parts of the sequence have different limits: for \({ $t } = { $first }\) the terms tend to { $a }, and for \({ $t } = { $second }\) they tend to { $b }. So the sequence has no limit.
    .title = Two subsequences with different limits

lim-dense-values = At whole numbers \({ $t }\) the values of { $g } come close to every number between -1 and 1, again and again. So the terms do not settle at one value: there is no limit.
    .title = The values never settle

lim-take-powers = In each sum we take out the highest power of { $t }. These powers cancel, and in what is left only the leading numbers do not tend to 0.
    .title = Take out the highest powers

lim-take-exponentials = In each sum we take out the power that grows fastest. These powers cancel, and in what is left every other term tends to 0.
    .title = Take out the powers that grow fastest

lim-small-power = Without its sign, the number below the exponent is { $r }, which is less than 1. So the powers { $f } get smaller and smaller in size and tend to 0.
    .title = Powers of a number between -1 and 1

lim-sum-of-limits = Each term has a finite limit, so the limit of the sum is the sum of the limits: { $value }.
    .title = Take the limits of the terms

lim-one-factor = { $u } tends to { $a }, and nothing else depends on \({ $t }\). So the whole tends to { $value }.
    .title = Take the limit of the part with \({ $t }\)

lim-factor-limits = We take the limits of two factors on their own: { $u } tends to { $a }, and { $v } tends to { $b }. Together they do not form an indeterminate expression, so the whole tends to { $value }.
    .title = Take the limits of the factors

lim-root-ratio = This is the \({ $t }\)-th root of { $a }. For positive terms, the \({ $t }\)-th root has the same limit as the quotient of neighbouring terms, when that quotient has a limit. The quotient is { $q }, which tends to { $value }.
    .title = Use the quotient of neighbouring terms
