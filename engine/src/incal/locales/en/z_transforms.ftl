# Z transforms and their inverses (ADR-0022 §6)
assume-z-one-sided = We use the one-sided Z transform \(X(z) = \sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } x[n]\,z^{ "{" }-n{ "}" }\).
assume-z-two-sided = We use the two-sided Z transform \(X(z) = \sum_{ "{" }n=-\infty{ "}" }^{ "{" }\infty{ "}" } x[n]\,z^{ "{" }-n{ "}" }\).
z-unknown = We do not find a formula for this transform.
z-unknown-inverse = We do not find a formula for this inverse transform.
z-no-letter = The problem uses too many letters: no letter is left for the solution.
z-none-growth = There is no Z transform: { $f } grows faster than every power \(r^n\), so the sum of \(x[n]\,z^{ "{" }-n{ "}" }\) has no value for any \(z\).
z-none-ring = There is no Z transform. The part for \(n \ge 0\) needs \(|z| > { $low }\), and the part for \(n < 0\) needs \(|z| < { $high }\). No \(z\) satisfies both.
z-none-grows = There is no sequence \(x[0], x[1], \dots\) with this transform: for large \(z\) the function { $f } grows, but \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } x[n]\,z^{ "{" }-n{ "}" }\) goes to \(x[0]\).
z-region-form = We can read a region like \(|z| > 2\), \(|z| < 2\) or \(1 < |z| < 2\).
z-region-pole = The function has no value at a place with \(|z| = { $r }\), and this circle lies inside the given region. So there is no sequence with this transform on this region. A region goes from one such circle to the next.
z-note-causal = Here \(x[n] = 0\) for \(n < 0\).

# -- steps of the transform
z-linear = The transform of a sum is the sum of the transforms, and a constant factor stays in front.
    .title = Split the sum and take out constants
z-each = We find every transform on its own.
    .title = Find each transform
z-each-table = We read every transform from the table.
    .title = Use the table for each part
z-one = The result is { $value }.
    .title = Find one of the transforms
z-simplify = We put the parts together and simplify.
    .title = Simplify
z-zero = Every value that counts here is 0, so the transform is 0.
    .title = See that nothing is left
z-powers = We write the sequence with a power \(a^{ "{" }{ $n }{ "}" }\), because the table has a row for it.
    .title = Rewrite the power
z-turn-impulse = The unit impulse is 1 only where its argument is 0, so we can write it with { $n } first.
    .title = Turn the impulse round
z-sift = The impulse is 0 everywhere except at \({ $n } = { $k }\). There the other factor is { $value }, and only this number counts.
    .title = Use where the impulse is 1
z-step-is-one = For \({ $n } \ge 0\) the unit step is 1. The one-sided transform only uses these places.
    .title = Leave out the unit step
z-step-not-needed = For \(0 \le { $n } < { $k }\) the other factor is 0 already. So it makes no difference where the step begins.
    .title = See that the other factor is 0 there
z-delay = The step begins at \({ $n } = { $k }\), so we write the sequence as a delayed one: { $whole } with { $later }. A delay of { $k } puts the factor { $delay } in front: \(\mathcal{ "{" }Z{ "}" }\{ "{" }g[{ $n }-{ $k }]\,u[{ $n }-{ $k }]\{ "}" } = { $delay }\,G(z)\).
    .title = Use the rule for a delay
z-delay-one = The step begins at \({ $n } = { $k }\). A delay of { $k } puts the factor { $delay } in front of the transform.
    .title = Use the rule for a delay
z-end-as-steps = The factor { $jump } is 1 up to the last place and 0 after it. So we take the whole sequence and subtract what comes after the last place.
    .title = Write the end with a unit step
z-written-out = Only a few numbers of the sequence are not 0. So we write the sum out: the value at the place { $n } is multiplied by \(z^{ "{" }-{ $n }{ "}" }\).
    .title = Write out the sum
z-bars = For \({ $n } \ge 0\) we have \(|{ $n }| = { $n }\).
    .title = Remove the bars
z-half-turns = For whole numbers { $n } we have { $rule }.
    .title = Use that n is a whole number
z-waves-apart = We write the product as a sum, because the table has rows for a single sine and a single cosine.
    .title = Turn the product into a sum
z-angle-apart = We use the formula for the angle of a sum: { $wave }.
    .title = Split the angle
z-scale = A factor \({ $a }^{ "{" }{ $n }{ "}" }\) puts \({ $place }\) in the place of { $z }: \(\mathcal{ "{" }Z{ "}" }\{ "{" }a^n g[n]\{ "}" } = G\left(\frac{ "{" }z{ "}" }{ "{" }a{ "}" }\right)\). We need the transform without this factor: { $inner }.
    .title = Use the rule for a power as a factor
z-times-n = A factor { $n } means a derivative: \(\mathcal{ "{" }Z{ "}" }\{ "{" }n\,g[n]\{ "}" } = -z\,G'(z)\). We need the transform without this factor: { $inner }.
    .title = Use the rule for the factor n
z-product-rule = We use the product rule for every term and put the terms together.
    .title = Work out the derivative
z-exponentials-inverse = We write the function with exponentials: \(\cosh u = \frac{ "{" }e^u + e^{ "{" }-u{ "}" }{ "}" }{ "{" }2{ "}" }\) and \(\sinh u = \frac{ "{" }e^u - e^{ "{" }-u{ "}" }{ "}" }{ "{" }2{ "}" }\). They have a row in the table.
    .title = Write with exponentials
z-work-out-slope = We work out the derivative and simplify.
    .title = Differentiate
z-name = We give the transform of the unknown sequence a name: { $rule }.
    .title = Name the transform
z-late = A delay of { $k } puts the factor { $delay } in front of the transform. Here { $rule }. This needs \({ $x } = 0\) for \(n < 0\).
    .title = Use the rule for a delay
z-early = The sequence is moved to the left by { $k }. The factor is { $delay }, and the first values fall out of the sum, so we subtract them. Here { $rule }.
    .title = Use the rule for a shift to the left
z-running-sum = This is the sum of { $f } over all places up to the present one. Such a running sum puts the factor { $front } in front of the transform.
    .title = Use the rule for a running sum
z-convolution = This sum is the convolution of { $f } and { $g }. The transform of a convolution is the product of the transforms.
    .title = Use the rule for convolutions
z-bring-forward = We know the transform of { $g }. The sequence here is the same one, moved to the left by { $k }. So the factor is { $delay }, and we subtract the first values, which fall out of the sum.
    .title = Move a known sequence to the left
z-fractions = We split the fraction into simple fractions.
    .title = Split into partial fractions
z-expand = We multiply out, so that every part is a row of the table.
    .title = Multiply out
z-pieces-as-steps = We write the sequence in one line with unit steps. A unit step switches a piece on, and a second one switches it off.
    .title = Write the pieces with unit steps

# -- the table
z-table = This is a row of the table: { $rule }.
    .title = Read the transform from the table
z-table-with = This is a row of the table: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
z-table-with-two = This is a row of the table: { $rule }. Here \({ $a } = { $value }\) and \({ $b } = { $other }\).
    .title = Read the transform from the table
z-table-one = The sum is a geometric series: \(\sum_{ "{" }n=0{ "}" }^{ "{" }\infty{ "}" } z^{ "{" }-n{ "}" } = \frac{ "{" }1{ "}" }{ "{" }1 - z^{ "{" }-1{ "}" }{ "}" } = \frac{ "{" }z{ "}" }{ "{" }z-1{ "}" }\) for \(|z| > 1\).
    .title = Read the transform from the table
z-table-impulse-zero = The unit impulse is 1 at \({ $n } = 0\) and 0 at all other places. So the sum has only one term, \(1 \cdot z^0 = 1\).
    .title = Transform the impulse

# -- both sides
z-two-parts = The sequence has values on both sides. We write it as a part for \({ $n } \ge 0\) and a part for \({ $n } < 0\). The first one gives powers of \(\frac{ "{" }1{ "}" }{ "{" }z{ "}" }\) and the second one powers of \(z\).
    .title = Split into a right and a left part
z-table-left = This is a row of the table for sequences that are 0 for \({ $n } \ge 0\): { $rule }.
    .title = Read the transform from the table
z-table-left-with = This is a row of the table for sequences that are 0 for \({ $n } \ge 0\): { $rule }. Here \({ $a } = { $value }\).
    .title = Read the transform from the table
z-delay-left = The step ends at another place than \({ $n } = -1\), so we write the sequence as a shifted one: { $whole } with { $later }. A shift by { $k } gives the factor { $delay }.
    .title = Use the rule for a shift
z-other-side = We know { $rule }, where the sum goes over \({ $n } \ge 0\). The same formula with the opposite sign belongs to the part with \({ $n } < 0\).
    .title = Use the transform of the other side

# -- the inverse transform
z-zero-inverse = Only the sequence with every value 0 has the transform 0.
    .title = Read off the sequence
z-linear-inverse = We take the inverse transform of each part, and constant factors stay in front.
    .title = Split the sum and take out constants
z-each-inverse = We find every inverse transform on its own.
    .title = Find each inverse transform
z-each-table-inverse = We read every inverse transform from the table.
    .title = Use the table for each part
z-one-inverse = The result is { $value }.
    .title = Find one of the inverse transforms
z-table-inverse = This is a row of the table, read from right to left: { $rule }.
    .title = Read the sequence from the table
z-table-inverse-with = This is a row of the table, read from right to left: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the sequence from the table
z-positive-powers = We multiply the numerator and the denominator by a power of { $z }, so that only positive powers are left: { $f }.
    .title = Write with positive powers of z
z-delay-inverse = The factor { $delay } means a delay of { $k }. We need the sequence of the rest: { $inner }. Then we put \({ $n }-{ $k }\) in the place of { $n }, and before \({ $n } = { $k }\) the sequence is 0.
    .title = Use the rule for a delay
z-shift-inverse = The factor { $delay } moves the sequence to the right by { $k }. We need the sequence of the rest: { $inner }. Then we put \({ $n }-{ $k }\) in the place of { $n }.
    .title = Use the rule for a shift
z-shift-inverse-early = The factor { $delay } moves the sequence to the left by { $k }. We need the sequence of the rest: { $inner }. Then we put \({ $n }+{ $k }\) in the place of { $n }.
    .title = Use the rule for a shift
z-fractions-over-z = The rows of the table have { $z } in the numerator. So we split { $quotient }, the function divided by { $z }, and multiply by { $z } again at the end. The simple fractions have the form { $ansatz }. We multiply by { $below }: { $equation }. Both sides are the same for every { $z }, and this gives { $values }.
    .title = Split into partial fractions
z-fractions-inverse = We split the fraction into simple fractions of the form { $ansatz }. We multiply by { $below }: { $equation }. Both sides are the same for every { $z }, and this gives { $values }.
    .title = Split into partial fractions
z-powers-apart = We divide every term of the numerator by the denominator: { $f }.
    .title = Split into powers of z
z-normal-form = We write the function so that it looks like a row of the table: { $f }.
    .title = Rewrite for the table
z-as-waves = The denominator has no real zeros. So we compare it with \(z^2 - 2az\cos b + a^2\), the denominator of \(a^n\cos bn\) and \(a^n\sin bn\). This gives { $size }, { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with a sine and a cosine
z-as-waves-one = The denominator has no real zeros. So we compare it with \(z^2 - 2z\cos b + 1\), the denominator of \(\cos bn\) and \(\sin bn\). This gives { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with a sine and a cosine
z-as-waves-letter = The denominator is that of \({ $a }^n\cos bn\) and \({ $a }^n\sin bn\), \(z^2 - 2{ $a }z\cos b + { $square }\), with { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with a sine and a cosine
z-as-hyperbolic = We compare the denominator with \(z^2 - 2az\cosh b + a^2\), the denominator of \(a^n\cosh bn\) and \(a^n\sinh bn\). This gives { $size }, { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with sinh and cosh
z-as-hyperbolic-one = We compare the denominator with \(z^2 - 2z\cosh b + 1\), the denominator of \(\cosh bn\) and \(\sinh bn\). This gives { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with sinh and cosh
z-as-hyperbolic-letter = The denominator is that of \({ $a }^n\cosh bn\) and \({ $a }^n\sinh bn\), \(z^2 - 2{ $a }z\cosh b + { $square }\), with { $cosine } and { $angle }. We write the numerator with the two rows of the table.
    .title = Write with sinh and cosh
z-as-waves-plain = This is the denominator of the rows with a sine and a cosine. We write the numerator with these two rows.
    .title = Write with a sine and a cosine
z-as-hyperbolic-plain = This is the denominator of the rows with sinh and cosh. We write the numerator with these two rows.
    .title = Write with sinh and cosh
z-table-waves = We read from the table: { $rule }.
    .title = Read the sequence from the table
z-table-waves-with = We read from the table: { $rule }. Here \({ $x0 } = { $v0 }\).
    .title = Read the sequence from the table
z-table-waves-with-two = We read from the table: { $rule }. Here \({ $x0 } = { $v0 }\) and \({ $x1 } = { $v1 }\).
    .title = Read the sequence from the table
z-table-long-inverse = The denominator is a square, and its zeros are not real. Such a denominator gives the sequences { $first } and { $second }, each with a factor of the form \(c_1 + c_2{ $n }\). The first values of the sequence give these numbers.
    .title = Read the sequence from a longer table
z-series-in-one-over-z = We write { $f } as a series in powers of \(\frac{ "{" }1{ "}" }{ "{" }z{ "}" }\). The number in front of \(z^{ "{" }-{ $n }{ "}" }\) is the value of the sequence at the place { $n }.
    .title = Read the sequence from a known series
z-expand-inverse = We multiply out: { $f }.
    .title = Multiply out
z-earlier-inverse = The factor { $delay } moves a sequence to the left by { $k }. We need the sequence of the rest: { $inner }. Its first values are 0, so nothing falls out of the sum, and we put \({ $n }+{ $k }\) in the place of { $n }.
    .title = Use the rule for a shift to the left
z-logarithm = We write the logarithm as a series in powers of \(\frac{ "{" }1{ "}" }{ "{" }z{ "}" }\). This is a row of the table: { $rule }. Here \({ $a } = { $value }\).
    .title = Read the sequence from the table
z-logarithms-apart = We write the logarithm as a sum of logarithms of the form \(\ln\frac{ "{" }z{ "}" }{ "{" }z-a{ "}" }\): { $f }.
    .title = Split the logarithm
z-name-inverse = { $f } is the transform of { $value }.
    .title = Name the sequence
z-scale-inverse = In the place of { $z } stands { $z } divided by { $a }. This gives a factor \(a^n\): \(\mathcal{ "{" }Z{ "}" }^{ "{" }-1{ "}" }\left\{ "{" }X\left(\frac{ "{" }z{ "}" }{ "{" }a{ "}" }\right)\right\{ "}" } = a^n x[n]\). Here \(a = { $a }\) and { $rule }.
    .title = Use the rule for a power as a factor
z-slopes-inverse = Every derivative gives a factor: \(\mathcal{ "{" }Z{ "}" }^{ "{" }-1{ "}" }\{ "{" }(-1)^k z^k X^{ "{" }(k){ "}" }(z)\{ "}" } = n(n+1)\cdots(n+k-1)\,x[n]\). Here \(k = { $k }\) and { $inner }.
    .title = Use the rule for the derivative
z-slope-inverse = A derivative gives a factor { $n }: \(\mathcal{ "{" }Z{ "}" }^{ "{" }-1{ "}" }\{ "{" }-z\,X'(z)\{ "}" } = n\,x[n]\). Here { $inner }.
    .title = Use the rule for the derivative
z-early-inverse = We know the rule for a shift to the left by { $k }. The function { $f } is just the transform of { $value }.
    .title = Recognize a shift to the left
z-running-sum-inverse = The factor { $front } belongs to a running sum. We need the sequence of the rest: { $inner }. Then we add its values from the place 0 up to { $n }.
    .title = Use the rule for a running sum
z-convolution-inverse = A product of transforms belongs to a convolution: \(\mathcal{ "{" }Z{ "}" }^{ "{" }-1{ "}" }\{ "{" }F(z)G(z)\{ "}" } = \sum_{ "{" }k=0{ "}" }^{ "{" }n{ "}" } f[k]\,g[n-k]\). Here { $left } and { $right }.
    .title = Use the rule for convolutions

z-impulse-in-sum = The impulse \(\delta[n-k]\) is 0 except at \(k = n\). So it picks one number out of the sum.
    .title = Use the impulse in the sum

# recurrences
z-late-values = A delay of { $k } puts the factor { $delay } in front of the transform. The values before \(n = 0\) come into the sum, so we add them. Here { $rule }.
    .title = Use the rule for a delay
z-rec-shift = The given values begin at \(n = 0\). So we write { $later } for { $n }. Then the equation has no values before \(n = 0\).
    .title = Move the index
z-rec-shift-letters = No first values are given. We write { $later } for { $n }, so that the equation begins with { $values }.
    .title = Move the index
z-rec-transform = We take the Z transform of both sides. We write { $name }.
    .title = Take the Z transform of both sides
z-rec-delay = We take the factor { $delay } out. It belongs to the delay of { $k }, and we need it at the end.
    .title = Show the delay as a factor
z-rec-values = We put in the given values { $values }.
    .title = Put in the given values
z-rec-values-letters = These values are not given. So we use constants: { $letters }.
    .title = Use constants for the first values
z-rec-values-some = We put in { $values }. The other values are not given, so we use constants for them: { $letters }.
    .title = Put in the first values
z-rec-solve = This is a linear equation for { $image }, and we solve it.
    .title = Solve for the transform
z-rec-collect = We bring all terms with { $image } to the left side and the others to the right side.
    .title = Collect the terms
z-rec-divide = We divide by { $front }.
    .title = Divide
z-rec-inverse = The solution { $y } is the inverse transform of { $image }.
    .title = Go back with the inverse transform
z-rec-value-equation = We put the solution into { $value }.
    .title = Use a given value
z-rec-constants = The other given values fix the constants: { $constants }.
    .title = Find the constants
z-rec-note-rest = No first values are given. So we take \({ $y } = 0\) for \({ $n } < 0\): the system is at rest before it starts.
z-rec-note-rest-input = No first values are given. So we take \({ $x } = 0\) and \({ $y } = 0\) for \({ $n } < 0\): the system is at rest before it starts.
z-rec-note-input = Here \({ $x } = 0\) for \({ $n } < 0\).
z-rec-one = The Z transform is used here for one equation with one unknown sequence.
z-rec-linear = The Z transform solves linear equations only: the elements of the sequence may not be multiplied with each other or be inside another function.
z-rec-constant = The Z transform solves linear equations with constant coefficients. Here a coefficient depends on { $n }.
z-rec-places = This equation needs the values { $values }, or the first values from \(n = 0\) on.
z-rec-no-formula = We do not find a formula for the solution with the Z transform.
z-rec-count = There are too few or too many given values for this method.
z-rec-not-one = The given values do not fix exactly one solution.
