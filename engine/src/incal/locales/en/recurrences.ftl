# Recurrences, generating functions and Zeilberger's algorithm (ADR-0019, P5.7).

# -- what the input can be
route-recurrence-task = A sequence takes the task "auto" or "solve" for its formula, or "generating_function".
route-recurrence-calculus = A sequence inside a sum, a limit, a derivative or an integral is not supported yet. Write a recurrence, for example a_{ "{" }n+1{ "}" }=2a_n+1,\ a_0=0.
route-recurrence-form = Write a recurrence and its first values, for example a_{ "{" }n+1{ "}" }=2a_n+1,\ a_0=0.
route-recurrence-index = All indices of a recurrence have one letter in them, for example a_{ "{" }n+2{ "}" }=a_{ "{" }n+1{ "}" }+a_n.
route-recurrence-explicit = This is not a recurrence: every element has the same index. Write how an element follows from the ones before it, for example a_{ "{" }n+1{ "}" }=2a_n.
route-recurrence-place = The index of a first value is a whole number from -60 to 60.
route-recurrence-twice = A first value is given twice.
route-recurrence-order = The indices of a recurrence differ by 12 at most.
route-recurrence-shift = The indices are n plus a whole number, as in a_{ "{" }n+1{ "}" }=2a_n, or n and a part of it, as in T(n)=2T(n/2)+n.
route-recurrence-power = A recurrence with n and a part of n takes one first value, for example T(1)=1.
route-recurrence-range = A first value stands before the first element of the recurrence, so it says nothing about the others.
route-recurrence-letter = The sequence and a number are written with the same letter. Use another letter for one of them.
route-recurrence-count = Each sequence needs one recurrence of its own: one for a_n, two for a_n and b_n.
route-recurrence-real = Recurrences with complex numbers are not supported yet.
route-generating-form = A generating function belongs to one sequence, for example a_{ "{" }n+1{ "}" }=2a_n+1,\ a_0=0.

# -- what the pipeline says
recurrence-no-formula = We do not find a formula for the elements of this sequence. Many recurrences do not have one.
recurrence-no-formula-elements = We do not find a formula for the elements of this sequence. Many recurrences do not have one. The first elements are { $elements }.
recurrence-contradiction = The given first values do not fit the recurrence: from the values before it, { $element } is { $value }.
recurrence-does-not-fit = The given first values do not fit the recurrence: { $element } = { $value } does not follow from the values before it.
recurrence-stops = The recurrence has no value for { $element }, so the sequence ends there.
recurrence-power-start = The first value stands at an index that is not a power of { $base }. A recurrence of this kind is solved for the powers of { $base }, so give the value at 1 or at { $base }.
recurrence-sign = The recurrence gives only the square of the next element, so its sign can be chosen in every step. Add a condition, for example \(a_n > 0\).
recurrence-one-constant = { $constant } is any number. A first value would fix it.
recurrence-constants = { $constants } are any numbers. First values would fix them.
recurrence-powers-only = The formula holds when { $n } is a power of { $base }: { $places }
recurrence-repeats = The elements repeat after { $period } steps, so these values say everything.

# -- the form of the recurrence
rec-standard = We bring the elements of the sequence to the left side. Only the part without them stays on the right.
    .title = Write the recurrence in standard form
rec-solved = We solve the equation for the next element, so that we see how it follows from the one before.
    .title = Solve for the next element
rec-solved-system = We solve each equation for the next element of its sequence.
    .title = Solve for the next elements
rec-name-first = The first element is not given. We call it { $constant }; it can be any number.
    .title = Give the first element a name

# -- linear with constant coefficients
rec-split = The right side is not 0. Every solution { $whole } is the sum of two parts: a solution { $plain } of the recurrence with 0 on the right side, and one solution { $one } of the whole recurrence. We start with { $plain }.
    .title = Split the problem in two
rec-characteristic = In a geometric sequence each element is \({ $r }\) times the one before, so we try { $try }. We put this in and divide by { $factor }.
    .title = Write the characteristic equation
rec-roots = We solve the characteristic equation.
    .title = Find the roots
rec-roots-double = We solve the characteristic equation. It has only one root, and this root counts twice.
    .title = Find the roots
rec-roots-repeated = We solve the characteristic equation. The root { $root } counts { $times } times.
    .title = Find the roots
rec-roots-complex = We solve the characteristic equation. We need all of its roots, so the complex ones as well.
    .title = Find the roots
rec-roots-complex-pair = We solve the characteristic equation. It has no real roots, but two complex ones.
    .title = Find the roots
rec-polar = The absolute value of this root is { $size } and its angle is { $angle }. We write it in polar form, because powers are easy there: \({ $r }^{ $n }\) has the angle times \({ $n }\).
    .title = Write the complex root in polar form
rec-general = Each root \({ $r }\) gives a solution \({ $r }^{ $n }\). Every solution is a sum of these, each times a constant.
    .title = Write the general solution
rec-general-one = The root \({ $r }\) gives the solution \({ $r }^{ $n }\). Every solution is a constant times this one.
    .title = Write the general solution
rec-general-repeated = A root \({ $r }\) gives a solution \({ $r }^{ $n }\). When it counts twice, \({ $n }{ $r }^{ $n }\) is a solution too, and so on with higher powers of \({ $n }\). Every solution is a sum of these, each times a constant.
    .title = Write the general solution
rec-general-complex = Two complex roots with the absolute value \(\rho\) and the angles \(\theta\) and \(-\theta\) give the real solutions \(\rho^{ $n } \cos({ $n }\theta)\) and \(\rho^{ $n } \sin({ $n }\theta)\). A real root \({ $r }\) gives \({ $r }^{ $n }\). For a root that counts more than once we multiply by \({ $n }\) as well. Every solution is a sum of these, each times a constant.
    .title = Write the general solution
rec-particular = We need only one solution of the whole recurrence. We try an expression of the same kind as the right side and find the numbers in it.
    .title = Find one solution of the whole recurrence
rec-guess = The right side is { $right }, so we try an expression of the same kind with unknown numbers.
    .title = Choose the form
rec-guess-raised = The right side is { $right }. An expression of the same kind already solves the recurrence with 0 on the right side, so we multiply it by { $power }.
    .title = Choose the form
rec-put-in = We put { $form } into the recurrence.
    .title = Put it into the recurrence
rec-compare = This has to hold for every \({ $n }\). So the numbers in front of the same expressions in \({ $n }\) are equal on both sides.
    .title = Compare the coefficients
rec-solve = We solve for the unknown numbers.
    .title = Solve for the unknown numbers
rec-sum = We add the two parts. This gives every solution of the whole recurrence.
    .title = Add the two parts
rec-values = We put the indices of the first values into { $formula }.
    .title = Put in the first values
rec-write = We write the numbers in a shorter form.
    .title = Write the numbers in a shorter form
rec-constants = The first values tell us the constants.
    .title = Find the constants
rec-constant = The first value tells us the constant.
    .title = Find the constant
rec-put-constants = We put this into the general solution.
    .title = Write the formula

# -- first order
rec-geometric = Each element is { $factor } times the one before. From { $first } to the element with the index \({ $n }\) we multiply { $times } times.
    .title = Use the formula of a geometric sequence
rec-geometric-general = Each element is { $factor } times the one before, so this is a geometric sequence. No first value is given, so there is a constant { $constant } in the formula.
    .title = Use the formula of a geometric sequence
rec-arithmetic = We add { $difference } in each step. From { $first } to the element with the index \({ $n }\) there are { $times } steps.
    .title = Use the formula of an arithmetic sequence
rec-arithmetic-general = We add { $difference } in each step, so this is an arithmetic sequence. No first value is given, so there is a constant { $constant } in the formula.
    .title = Use the formula of an arithmetic sequence
rec-telescope = In each step we add { $difference }. So we start with { $first } and add what comes in all the steps up to the index \({ $n }\).
    .title = Add up all the steps
rec-telescope-general = In each step we add { $difference }. So we add what comes in all the steps up to the index \({ $n }\). No first value is given, so there is a constant for { $first }.
    .title = Add up all the steps
rec-product = In each step we multiply by { $factor }. So we start with { $first } and multiply by the factors of all the steps up to the index \({ $n }\).
    .title = Multiply the factors of all the steps
rec-product-general = In each step we multiply by { $factor }. So we multiply the factors of all the steps up to the index \({ $n }\). No first value is given, so there is a constant for { $first }.
    .title = Multiply the factors of all the steps
rec-work-out-sum = We work out the sum.
    .title = Work out the sum
rec-work-out-product = We work out the product.
    .title = Work out the product
rec-constant-changed = A constant plus a number is again any number, so we call this { $constant } as well.
    .title = Put the numbers into the constant
rec-factor-changed = A constant times a number is again any number, so we call this { $constant } as well.
    .title = Put the numbers into the constant
rec-shifted-sum = We let { $var } start at another number, so that the terms get simpler.
    .title = Shift the index of the sum
rec-first-term = We let { $var } start at another number, so that the terms get simpler. Then the first value is the first term of the sum.
    .title = Shift the index of the sum
rec-constant-factor = Every term has the factor { $factor }, so we take it out in front of the sum.
    .title = Take out the constant factor
rec-shifted-product = We put in the first value and let { $var } start at 1. There is no simpler formula for this product.
    .title = Write the result
rec-fixed-point = A sequence whose elements are all the same number solves the recurrence when { $equation }.
    .title = Find a constant solution
rec-less-constant = We look at the difference from the constant solution { $level }: { $new }. Then the number that is added in each step is gone.
    .title = Subtract the constant solution
rec-factor = We leave out the part that is added and look for one solution. It is the product of the factors of all the steps.
    .title = Solve the recurrence without the added part
rec-over-factor = We divide by { $factor }: { $new }. Then nothing is multiplied any more, and we only add in each step.
    .title = Divide by this solution
rec-first-value = We put in { $first }.
    .title = Put in the first value
rec-changing-factors = The coefficients change with \({ $n }\). We take the factors out that make them change: { $new }. For the new sequence the coefficients are numbers.
    .title = Take out the changing factors
rec-difference = We look at { $new }. This is chosen so that each element of the new sequence depends only on the one before.
    .title = Reduce to first order
rec-lower = We know that { $new }, and now we know its value. So the old sequence also follows from only one element before.
    .title = Write the recurrence of first order
rec-inner-lower = This recurrence of first order gives the elements we look for.
    .title = Solve the recurrence of first order
rec-inner = We solve this simpler recurrence first.
    .title = Solve the new recurrence
rec-back = We know that { $new }. We solve this for the element of the old sequence.
    .title = Go back to the old sequence

# -- not linear
rec-reciprocal = We take the reciprocal: { $new }. Then the recurrence is linear.
    .title = Take the reciprocal
rec-fixed-points = If an element solves { $equation }, all later elements are the same. We need these numbers for the next step.
    .title = Find the fixed points
rec-one-fixed-point = If an element solves { $equation }, all later elements are the same. There is only one such number.
    .title = Find the fixed point
rec-two-points = We use the two fixed points { $one } and { $two }: with { $new }, each element is a number times the one before.
    .title = Substitute with the two fixed points
rec-one-point = We use the fixed point { $one }: with { $new }, the same number is added in each step.
    .title = Substitute with the fixed point
rec-stays = The first element is a fixed point, so every element is { $value }.
    .title = The sequence is constant
rec-same-value = We put { $value } in for each element. The recurrence holds for every { $n }, so every element is { $value }.
    .title = The sequence is constant
rec-power = Each element is the one before to the power { $power }. So the exponent of { $first } is multiplied by { $power } in each step.
    .title = Follow the exponent
rec-scaled = We multiply by { $factor }: { $new }. Then there is no number in front of the power any more.
    .title = Remove the number in front of the power
rec-logarithm = We take the logarithm to the base { $base }: { $new }. It turns products into sums and powers into products, so the new recurrence is linear.
    .title = Take the logarithm
rec-squares = We square both sides and look at the squares: { $new }.
    .title = Look at the squares
rec-square = We complete the square and use { $new }. Then only a square and a number are left.
    .title = Complete the square
rec-two-powers = We know that \(\left(t + \frac{ "{" }1{ "}" }{ "{" }t{ "}" }\right)^2 - 2 = t^2 + \frac{ "{" }1{ "}" }{ "{" }t^2{ "}" }\). So when an element has the form \(t + \frac{ "{" }1{ "}" }{ "{" }t{ "}" }\), the exponents of \(t\) are doubled in each step. The first element has this form: { $start }.
    .title = Write the first element as a sum of two powers
rec-two-cosines = We know that \((2\cos\theta)^2 - 2 = 2\cos(2\theta)\). So when an element has the form \(2\cos\theta\), the angle is doubled in each step. The first element has this form: { $start }.
    .title = Write the first element with a cosine
rec-period = We work out the elements one after the other: { $elements }. After { $period } steps we have the first element again. An element depends only on the one before it, so everything repeats from there.
    .title = Work out the elements until they repeat
rec-period-several = We work out the elements one after the other: { $elements }. After { $period } steps we have the same elements in a row again. An element depends only on the ones just before it, so everything repeats from there.
    .title = Work out the elements until they repeat
rec-newton = This is Newton's method for { $root }. With { $new }, each element is the square of the one before.
    .title = Substitute with the two square roots

# -- several sequences
rec-express = We solve this equation for { $other }.
    .title = Express one sequence by the other one
rec-eliminate = We put this into the other equation. Then we have a recurrence for { $one } alone. Its first values follow from the given ones.
    .title = Get a recurrence for one sequence
rec-eliminate-general = We put this into the other equation. Then we have a recurrence for { $one } alone.
    .title = Get a recurrence for one sequence
rec-other = We know that { $known }. We put this into the expression for the other sequence.
    .title = Find the other sequence
rec-put-other = We know that { $known }. We put this into the other equation.
    .title = Put in the known sequence
rec-both = We have the formulas of both sequences.
    .title = Write both formulas

# -- n and a part of n
rec-powers = We take the powers { $n }, because then we can divide again and again and always get whole numbers. We write { $new }.
    .title = Look at the powers
rec-back-powers = From { $n } we get { $logarithm }. We put this in.
    .title = Go back to n

# -- generating functions
generating-no-recurrence = We find a generating function for a recurrence with constant coefficients, such as a_{ "{" }n+2{ "}" }=5a_{ "{" }n+1{ "}" }-6a_n, for a formula such as a_n=n^2, and for sequences whose formula we find. This one is of another kind.
generating-no-function = We do not find a function whose power series is { $series }.
generating-diverges = The series { $series } converges only for \({ $x } = 0\): the elements grow too fast. So there is no generating function of this kind.
generating-start = A generating function begins with the element 0 or a later one.
generating-does-not-fit = The given value { $element } = { $value } does not fit the formula: it gives { $own }.
generating-no-elements = We do not find a formula for { $element }.
gen-define = We put all elements of the sequence into one power series: { $element } is the number in front of { $power }. Its sum { $call } is called the generating function of the sequence. The recurrence gives an equation for it.
    .title = Define the generating function
gen-define-formula = We put all elements of the sequence into one power series: { $element } is the number in front of { $power }. Its sum { $call } is called the generating function of the sequence.
    .title = Define the generating function
gen-add = The recurrence holds for all \({ $n } \ge { $from }\). We multiply it by { $power } and add up all these equations.
    .title = Multiply by a power and add
gen-with-g = Each sum on both sides is almost { $call }: some first terms are missing, or the power is too high.
    .title = Write the sums with the generating function
gen-part-same = This is { $call } itself.
    .title = Write the sum with the generating function
gen-part-first = This is { $call } without { $gone }.
    .title = Write the sum with the generating function
gen-part-power = We take { $power } out of the sum. What is left is { $call }.
    .title = Write the sum with the generating function
gen-part-both = We take { $power } out of the sum. What is left is { $call } without { $gone }.
    .title = Write the sum with the generating function
gen-known = This is a geometric series.
    .title = Use the geometric series
gen-known-power = This is a known series. It follows from the geometric series by differentiating.
    .title = Use a known series
gen-known-wave = This is a known series. It follows from the geometric series with a complex number, written in polar form.
    .title = Use a known series
gen-known-several = We take each part on its own. These are known series, which follow from the geometric series.
    .title = Use known series
gen-sum = We find the sum of this power series.
    .title = Find the sum of the series
gen-collect = We bring everything with { $call } to the left side and the rest to the right side.
    .title = Collect the terms with the generating function
gen-divide = We divide by { $divisor }.
    .title = Solve for the generating function
gen-fractions = We write this as a sum of simple fractions, because we know the power series of each of them.
    .title = Partial fractions
gen-fraction-one = We write this so that we can use a known series.
    .title = Prepare for a known series
gen-factor = We factor the denominator. Each factor has the form \(1 - r{ $x }\).
    .title = Factor the denominator
gen-form = There is one fraction with an unknown number for each factor.
    .title = Choose the form
gen-form-powers = There is one fraction with an unknown number for each factor. A factor with an exponent also has one for each smaller exponent.
    .title = Choose the form
gen-form-wave = There is one fraction with an unknown number for each factor. For a factor without real zeros we take the two fractions whose power series we know.
    .title = Choose the form
gen-clear = We multiply both sides by the denominator.
    .title = Multiply by the denominator
gen-compare = Both sides are the same polynomial, so the numbers in front of each power of \({ $x }\) are equal.
    .title = Compare the coefficients
gen-values = We multiply by a factor of the denominator and then put in the number for which this factor is 0. Then only one unknown number is left.
    .title = Find the unknown numbers
gen-values-compared = We multiply both sides by the denominator and compare the numbers in front of each power. This gives a linear system for the unknown numbers.
    .title = Find the unknown numbers
gen-expand = We write each fraction as its power series and add these up.
    .title = Write the power series
gen-expand-shifted = We write each fraction as its power series and add these up. The factor { $front } in front shifts all powers.
    .title = Write the power series
gen-table = This is a geometric series.
    .title = Use the geometric series
gen-table-power = This follows from the geometric series by differentiating.
    .title = Use a known series
gen-table-wave = This is a known series. It follows from the geometric series with a complex number, written in polar form.
    .title = Use a known series
gen-read = Two power series are equal only when the numbers in front of each power are. So { $element } is the number in front of { $power }.
    .title = Read off the elements
gen-elements = We do not know the power series of { $call } in a simple form. So we find { $element } from the recurrence itself.
    .title = Find the elements from the recurrence
gen-formula = First we find a formula for the elements.
    .title = Find a formula for the elements
gen-function = So this is the generating function.
    .title = Write the generating function
gen-result = This is the generating function, and these are the elements of the sequence.
    .title = Write the answer
gen-worked-out = The formula contains a sum, so we work it out first.
    .title = Work out the sum in the formula
gen-first-terms = The number inside { $size } is not negative from \({ $n } = { $first }\) on. So we write the terms before it one by one, and leave out the absolute value in the rest.
    .title = Write the first terms one by one
gen-known-sign = The number inside { $size } is never negative here, so we may leave out the absolute value.
    .title = Leave out the absolute value
gen-apart = We write { $f } with the numbers that stand in front of { $power } in known series.
    .title = Write the elements with known series
gen-known-series = Each part is a known series, so we know its sum.
    .title = Use known series
gen-known-series-shifted = The sum begins with a higher power, so we take { $front } out. Each part is a known series, so we know its sum.
    .title = Use known series
gen-together = We add the fractions.
    .title = Add the fractions
generating-near = This holds for all { $x } that are close enough to 0.
gen-binomial-letter = This is the binomial series. When { $last } is a whole number that is not negative, the sum is finite and it is the binomial theorem.
    .title = Use the binomial series
gen-known-angle = This is a known series. It follows from the geometric series with the complex number \(e^{ "{" }i{ $angle }{ "}" }\): its real part has the cosines and its imaginary part has the sines.
    .title = Use a known series
gen-all-zero = Every element is 0, so the sum is 0.
    .title = Add up zeros
gen-partial-sums = Each element is the one before it plus the next number of the sum. This gives a recurrence.
    .title = Write a recurrence
gen-binomial = The number { $element } is 0 for \({ $n } > { $last }\), so the sum is finite. The binomial theorem gives its value.
    .title = Use the binomial theorem
