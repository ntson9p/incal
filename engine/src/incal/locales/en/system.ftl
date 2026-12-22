# Systems of equations (ADR-0017 §6, P4.7)

## Routing errors

route-system-inequality = Systems with inequalities in them are not supported yet; write a system of equations, for example x+y=5, x-y=1.
route-system-size = Systems with more than 6 unknowns are not supported yet.

## Substitution

sys-solve-equation = The equation { $equation } has one unknown, { $u }, so we solve it on its own.
    .title = Solve { $equation }

sys-solve-for-one = In { $equation } the coefficient of { $u } is { $c }, so it is quick to solve this equation for { $u }: we move the other terms to the other side.
    .title = Solve { $equation } for { $u }

sys-solve-for = We solve { $equation } for { $u }: we move the other terms to the other side and divide by the coefficient of { $u }.
    .title = Solve { $equation } for { $u }

sys-solve-for-divide = { $w } cannot be 0: then { $equation } would read { $zero }, which is false. So we may divide by { $c } to solve { $equation } for { $u }, and no solution is lost.
    .title = Solve { $equation } for { $u }

sys-substitute = We replace { $u } with { $value } in { $equation }. This leaves an equation with one unknown.
    .title = Substitute { $solved }

sys-substitute-cases = In each case we replace { $u } with its value in { $equation }. This leaves an equation with one unknown.
    .title = Substitute the value of { $u }

sys-substitute-in = We replace { $u } with { $value } in { $equation }.
    .title = Substitute { $solved }

sys-substitute-in-cases = In each case we replace { $u } with its value in { $equation }.
    .title = Substitute the values of { $u }

sys-substitute-others = We replace { $u } with { $value } in the other equations, so { $u } no longer appears in them.
    .title = Substitute { $solved }

sys-substitute-others-cases = In each case we replace { $u } with its value in the other equations, so { $u } no longer appears in them.
    .title = Substitute the values of { $u }

sys-check = With the values found, { $equation } reads { $result }, which is true, so it tells us nothing new and we drop it.
    .title = Check the equation left

sys-check-cases = In each case the equations left without unknowns are true, so they tell us nothing new and we drop them.
    .title = Check the equations left

sys-check-drop-cases = In some cases an equation left without unknowns is false, so those cases give no solution and we drop them.
    .title = Drop the cases that fail

sys-check-none = With the values found, { $equation } is false, so the system has no solution.
    .title = No solution

sys-check-none-cases = In every case an equation left without unknowns is false, so the system has no solution.
    .title = No solution

sys-move-all = We write { $equation } with every term on the left and 0 on the right.
    .title = Move every term to the left

sys-factor = Every term of { $poly } has degree 2 in { $u } and { $w }, so it factors like a quadratic.
    .title = Factor { $poly }

sys-zero-product = A product is 0 exactly when one of its factors is 0, so each factor gives { $u } in terms of { $w }.
    .title = Set each factor equal to 0

sys-cases = The system splits into { $n } cases, one for each value of { $u }; we finish each case on its own.
    .title = Split into cases

sys-drop-cases = In some cases the equation in { $u } has no solution, so those cases give no solution and we drop them.
    .title = Drop the cases without a solution

sys-no-solution = No value of { $u } satisfies the equation, so the system has no solution.
    .title = No solution

sys-back-substitute = Now that we know { $solved }, we put this value into { $equation } to find the other unknown.
    .title = Substitute { $solved }

sys-back-substitute-all = Now that we know { $solved }, we put this value into the equations above.
    .title = Substitute { $solved }

sys-back-substitute-all-cases = In each case we put the value of { $u } into the equations above.
    .title = Back-substitute

sys-back-substitute-cases = In each case we put the value of { $u } into { $equation } to find the other unknown.
    .title = Substitute the value of { $u }

sys-simplify = We work out the values.
    .title = Simplify

sys-order = We tidy up: the unknowns in order, and the solutions sorted by their values.
    .title = Reorder

sys-free = Every equation holds whatever { $free } is, so { $free } can be any real number; the other unknowns depend on it.
    .title = { $free } is free

sys-free-several = Every equation holds whatever { $free } are, so they can be any real numbers; the other unknowns depend on them.
    .title = { $free } are free

## Cases by a common factor

sys-factor-common = With every term on the left, { $equation } has the common factor { $factor }, which we take out: { $result }.
    .title = Factor out { $factor }

sys-zero-product-factors = A product is 0 exactly when one of its factors is 0, so { $equation } holds exactly when { $parts }.
    .title = Set each factor equal to 0

sys-cases-factors = The system splits into { $n } cases, one for each factor; we solve each case on its own.
    .title = Split into cases

sys-case = We solve the system in the case { $condition }.
    .title = Case { $k }: { $condition }

sys-collect = The solutions of the system are those of the cases together.
    .title = Collect the solutions

sys-collect-none = No case has a solution, so the system has no solution.
    .title = No solution

## Elimination

sys-standard-form = We write each equation with the unknowns on the left, in the same order, and the number on the right.
    .title = Line up the unknowns

sys-whole-numbers = We multiply { $equation } by { $c }, so that every coefficient is a whole number.
    .title = Clear the fractions

sys-eliminate-add = The terms in { $u } are opposite, so adding the two equations cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-subtract = The terms in { $u } are equal, so subtracting { $first } from { $second } cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-one-add = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are opposite. Adding it to { $other } cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-one-subtract = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are equal. Subtracting it from { $other } cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-one-add-second = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are opposite. Adding { $other } to it cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-one-subtract-second = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are equal. Subtracting { $other } from it cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-add = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $first } by { $a } and { $second } by { $b }, so that the terms in { $u } are opposite: { $scaled1 } and { $scaled2 }. Adding them cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-scale-subtract = No unknown has the coefficient 1 or −1, so we eliminate one. We multiply { $first } by { $a } and { $second } by { $b }, so that the terms in { $u } are equal: { $scaled1 } and { $scaled2 }. Subtracting the first from the second cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-one-add = We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are opposite. Adding it to { $other } cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-one-subtract = We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are equal. Subtracting it from { $other } cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-one-add-second = We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are opposite. Adding { $other } to it cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-one-subtract-second = We multiply { $scaled } by { $k } to get { $new }: now the terms in { $u } are equal. Subtracting { $other } from it cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-add = We multiply { $first } by { $a } and { $second } by { $b }, so that the terms in { $u } are opposite: { $scaled1 } and { $scaled2 }. Adding them cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-eliminate-powers-scale-subtract = We multiply { $first } by { $a } and { $second } by { $b }, so that the terms in { $u } are equal: { $scaled1 } and { $scaled2 }. Subtracting the first from the second cancels { $u } and leaves { $result }.
    .title = Eliminate { $u }

sys-contradiction = Equation { $i } now reads { $equation }, which is never true, so the system has no solution.
    .title = No solution

sys-drop-identity = Equation { $i } now reads \(0 = 0\), which is always true, so we drop it.
    .title = Drop equation { $i }

## Elimination on the rows (three or more equations)

sys-swap = We swap equations { $i } and { $j }, so that the equation with the simplest coefficient of { $u } is on top; we use it to eliminate { $u } from the equations below.
    .title = Swap equations { $i } and { $j }

sys-row-subtract = We subtract { $k } times equation { $i } from equation { $j }, which removes { $u } from it.
    .title = Eliminate { $u } from equation { $j }

sys-row-subtract-one = We subtract equation { $i } from equation { $j }, which removes { $u } from it.
    .title = Eliminate { $u } from equation { $j }

sys-row-add = We add { $k } times equation { $i } to equation { $j }, which removes { $u } from it.
    .title = Eliminate { $u } from equation { $j }

sys-row-add-one = We add equation { $i } to equation { $j }, which removes { $u } from it.
    .title = Eliminate { $u } from equation { $j }

sys-row-scale-subtract = We multiply equation { $j } by { $p } and subtract { $k } times equation { $i }, which removes { $u } from it and keeps whole numbers.
    .title = Eliminate { $u } from equation { $j }

sys-row-scale-subtract-one = We multiply equation { $j } by { $p } and subtract equation { $i }, which removes { $u } from it and keeps whole numbers.
    .title = Eliminate { $u } from equation { $j }

sys-row-scale-add = We multiply equation { $j } by { $p } and add { $k } times equation { $i }, which removes { $u } from it and keeps whole numbers.
    .title = Eliminate { $u } from equation { $j }

sys-row-scale-add-one = We multiply equation { $j } by { $p } and add equation { $i }, which removes { $u } from it and keeps whole numbers.
    .title = Eliminate { $u } from equation { $j }

sys-divide-row = Every number in equation { $i } is a multiple of { $g }, so we divide it by { $d }.
    .title = Divide equation { $i } by { $d }

## One unknown

sys-common = The solutions of the system are the values of { $u } that satisfy every equation, so we keep the values common to all of them.
    .title = Keep the common solutions
