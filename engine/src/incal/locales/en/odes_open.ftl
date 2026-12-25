# Differential equations without a simple formula (ADR-0020 §4, P5.13).

# -- integrals without a closed form
ode-open = We find no closed form for { $integral }. So we write an antiderivative as an integral from { $start } to { $x }: its derivative is the function inside, { $f }.
    .title = Keep the integral
ode-values = We follow the solution from its value at \({ $x } = { $start }\) in small steps, so small that all the digits shown are right.
    .title = Work out decimal values
ode-open-integral = We find no closed form for the integral in the answer.
ode-open-integrals = We find no closed form for the integrals in the answer.
