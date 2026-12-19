# Engine-level messages: sub-problems, combining, gaps and groups.
# Style (CLAUDE.md): short, present tense, "we"; say why when not obvious.

core-subproblem = We work out { $problem } on its own; it equals { $result }.
    .title = Find { $problem }

core-combine = We put the results of the parts back together.
    .title = Combine the results

core-gap = { $engine } computes this part; step-by-step rules for it are not available yet.
    .title = Computed without steps

simplify = We tidy up the result.
    .title = Simplify

## Routing errors

route-unknown-task = This task is not known. Use "auto" or "differentiate".
route-unsupported = Only derivatives are supported so far. Write the problem as a derivative, for example d/dx(x^2), or choose the task "differentiate".
route-ambiguous-variable = The expression has several variables; we cannot tell which one to differentiate by. Write the derivative explicitly, for example with d/dx.
