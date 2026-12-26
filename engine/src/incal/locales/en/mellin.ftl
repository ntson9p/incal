# Mellin transforms and their inverses (ADR-0022 §7)
assume-mellin = We use the Mellin transform \(F(s) = \int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" } f(x)\,dx\). It belongs to the numbers \(s\) for which this integral exists.
mellin-unknown = We do not find a formula for this Mellin transform.
mellin-unknown-inverse = We do not find a formula for this inverse Mellin transform.
mellin-no-letter = The problem uses too many letters: no letter is left for the solution.
mellin-none-power = There is no Mellin transform: \(\int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" } \cdot { $f }\,dx\) exists for no \(s\). Next to 0 the integral of a power needs a large \(s\), and for large \(x\) it needs a small one.
mellin-none-strip = There is no Mellin transform: the integral \(\int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" } f(x)\,dx\) exists for no \(s\). Either it has no value next to 0, or none for large \(x\).
mellin-none-pole = There is no Mellin transform: the function has a pole at \(x = { $a }\), so the integral \(\int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" } f(x)\,dx\) does not exist.
mellin-impulse-place = The impulse is at \(x = { $a }\). The Mellin transform only uses \(x > 0\), and there the function is 0. So its transform is 0.
    .title = See that nothing is left
mellin-strip-form = We can read a strip like \(0 < s < 1\), \(s > 2\) or \(s < 0\).
mellin-strip-pole = The function has no value at \(s = { $a }\), and this number lies inside the given strip. So there is no function with this transform on this strip. A strip goes from one such number to the next.
mellin-note-principal = The function has a pole at \(x = { $a }\). There we take the principal value of the integral: we leave out a small part around the pole, equally wide on both sides, and let its width go to 0.
mellin-note-limit = At \({ $v } = { $s }\) the formula stands for its limit.
mellin-note-strip = The problem gives no strip, so we take { $strip }. On another strip the same transform belongs to another function. To ask for it, write the strip after the transform.
mellin-note-wider = The parts cancel next to 0 or for large \(x\). So the integral exists for more \(s\) than the integrals of the parts, and the formula holds there, too.

# -- steps of the transform
mellin-linear = The transform of a sum is the sum of the transforms, and a constant factor stays in front.
    .title = Split the sum and take out constants
mellin-constant = A constant factor stays in front of the transform. Here it is { $c }.
    .title = Take out the constant
mellin-each = We find every transform on its own.
    .title = Find each transform
mellin-one = The result is { $value }.
    .title = Find one of the transforms
mellin-simplify = We write the result in a shorter form.
    .title = Simplify
mellin-powers-dropped = A power \(x^q\) has no Mellin transform of its own: \(\int_0^1 x^{ "{" }s-1{ "}" }x^q\,dx = \frac{ "{" }1{ "}" }{ "{" }s+q{ "}" }\) needs \(s > -q\), and \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }x^q\,dx = -\frac{ "{" }1{ "}" }{ "{" }s+q{ "}" }\) needs \(s < -q\). The two values cancel. So the part { $powers } does not change the formula. It only moves the strip: with it the integral exists for { $strip }.
    .title = Leave out the powers of x
mellin-strips-apart = The transforms of the parts exist on different strips. Their formulas also hold outside of these strips, and there we can add them. The integral of the whole function exists for { $strip }.
    .title = Add the transforms of the parts
mellin-shift = A factor \(x^m\) moves the transform: \(\mathcal{ "{" }M{ "}" }\{ "{" }x^m g(x)\{ "}" } = \int_0^{ "{" }\infty{ "}" } x^{ "{" }s+m-1{ "}" }g(x)\,dx = G(s+m)\). Without this factor we have { $image }. Now \(m = { $m }\), so we write { $place } in place of \(s\).
    .title = Use the rule for a power of x
mellin-log-factor = A factor \(\ln x\) becomes a derivative, because \(\frac{ "{" }d{ "}" }{ "{" }ds{ "}" }x^{ "{" }s-1{ "}" } = x^{ "{" }s-1{ "}" }\ln x\): \(\mathcal{ "{" }M{ "}" }\{ "{" }(\ln x)^k g(x)\{ "}" } = G^{ "{" }(k){ "}" }(s)\). Here \(k = { $k }\) and { $image }.
    .title = Use the rule for a factor ln x
mellin-derivative = We work out the derivative.
    .title = Work out the derivative
mellin-scale = With \(u = ax\) in the integral we get \(\mathcal{ "{" }M{ "}" }\{ "{" }h(ax)\{ "}" } = a^{ "{" }-s{ "}" }H(s)\). Here \(a = { $a }\) and { $image }.
    .title = Use the rule for a factor of x
mellin-power = With \(u = x^p\) in the integral we get \(\mathcal{ "{" }M{ "}" }\{ "{" }h(x^p)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }|p|{ "}" }H\left(\frac{ "{" }s{ "}" }{ "{" }p{ "}" }\right)\). Here \(p = { $p }\) and { $image }.
    .title = Use the rule for a power inside
mellin-scale-power = With \(u = ax^p\) in the integral we get \(\mathcal{ "{" }M{ "}" }\{ "{" }h(ax^p)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }|p|{ "}" }a^{ "{" }-s/p{ "}" }H\left(\frac{ "{" }s{ "}" }{ "{" }p{ "}" }\right)\). Here \(a = { $a }\), \(p = { $p }\) and { $image }.
    .title = Use the rule for a power inside
mellin-front = This is { $c } times a function of the table: { $image }.
    .title = Compare with the table
mellin-zero = The function is 0 for all \(x > 0\), so its transform is 0.
    .title = See that nothing is left
mellin-definition = We use the definition \(F(s) = \int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }f(x)\,dx\). The function has another formula on every part, and where it is 0 nothing has to be integrated.
    .title = Write the integral for each part
mellin-power-integral = We integrate the power: \(\int x^{ "{" }s+n-1{ "}" }\,dx = \frac{ "{" }x^{ "{" }s+n{ "}" }{ "}" }{ "{" }s+n{ "}" }\).
    .title = Integrate the power
mellin-power-integrals = We integrate every power: \(\int x^{ "{" }s+n-1{ "}" }\,dx = \frac{ "{" }x^{ "{" }s+n{ "}" }{ "}" }{ "{" }s+n{ "}" }\).
    .title = Integrate the powers
mellin-impulse = The impulse is at \(x = { $a }\). An integral with \(\delta(x-a)\) is the value of the rest at \(x = a\), here also of the factor \(x^{ "{" }s-1{ "}" }\).
    .title = Use the impulse
mellin-partial-fractions = We split the fraction into partial fractions, because the table has rows for them.
    .title = Split into partial fractions
mellin-waves-apart = We write the product of sines and cosines as a sum. Then the table can be used.
    .title = Write the product as a sum
mellin-hyperbolic = We write the hyperbolic functions with exponentials.
    .title = Write with exponentials
mellin-expand = We multiply out, so that every term is in the table.
    .title = Multiply out
mellin-exponents = We put the exponentials together: \(e^{ "{" }a{ "}" }e^{ "{" }b{ "}" } = e^{ "{" }a+b{ "}" }\).
    .title = Join the exponentials
mellin-name = We call the transform of the unknown function { $name }.
    .title = Name the transform
mellin-derivatives = We integrate by parts. When \(x^{ "{" }s-1{ "}" }f(x)\) goes to 0 at both ends, \(\mathcal{ "{" }M{ "}" }\{ "{" }f'(x)\{ "}" } = -(s-1)F(s-1)\). We use this once for every derivative, here { "{" } $k { "}" } times.
    .title = Use the rule for derivatives
mellin-convolution = This is the convolution that belongs to the Mellin transform: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\int_0^{ "{" }\infty{ "}" } f\left(\frac{ "{" }x{ "}" }{ "{" }v{ "}" }\right)g(v)\,\frac{ "{" }dv{ "}" }{ "{" }v{ "}" }\right\{ "}" } = F(s)\,G(s)\).
    .title = Use the convolution rule
mellin-integral-from-zero = We integrate by parts: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\int_0^x g(v)\,dv\right\{ "}" } = -\frac{ "{" }G(s+1){ "}" }{ "{" }s{ "}" }\). Here { $image }.
    .title = Use the rule for an integral
mellin-integral-to-end = We integrate by parts: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\int_x^{ "{" }\infty{ "}" } g(v)\,dv\right\{ "}" } = \frac{ "{" }G(s+1){ "}" }{ "{" }s{ "}" }\). Here { $image }.
    .title = Use the rule for an integral

# -- the table
mellin-table-exp = This is the definition of the gamma function: \(\Gamma(s) = \int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }e^{ "{" }-x{ "}" }\,dx\) for { $strip }.
    .title = Recognize the gamma function
mellin-table-sine = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\sin x\{ "}" } = \Gamma(s)\sin\frac{ "{" }\pi s{ "}" }{ "{" }2{ "}" }\) for { $strip }. It comes from \(\mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-ax{ "}" }\{ "}" } = a^{ "{" }-s{ "}" }\,\Gamma(s)\) with \(a = i\).
    .title = Read the transform from the table
mellin-table-cosine = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\cos x\{ "}" } = \Gamma(s)\cos\frac{ "{" }\pi s{ "}" }{ "{" }2{ "}" }\) for { $strip }. It comes from \(\mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-ax{ "}" }\{ "}" } = a^{ "{" }-s{ "}" }\,\Gamma(s)\) with \(a = i\).
    .title = Read the transform from the table
mellin-table-reflection = This is a row of the table: \(\int_0^{ "{" }\infty{ "}" } \frac{ "{" }x^{ "{" }s-1{ "}" }{ "}" }{ "{" }1+x{ "}" }\,dx = \Gamma(s)\,\Gamma(1-s) = \frac{ "{" }\pi{ "}" }{ "{" }\sin(\pi s){ "}" }\) for { $strip }.
    .title = Read the transform from the table
mellin-table-beta = With \(v = \frac{ "{" }x{ "}" }{ "{" }1+x{ "}" }\) the integral becomes the beta function: \(\int_0^{ "{" }\infty{ "}" } \frac{ "{" }x^{ "{" }s-1{ "}" }{ "}" }{ "{" }(1+x)^r{ "}" }\,dx = \frac{ "{" }\Gamma(s)\,\Gamma(r-s){ "}" }{ "{" }\Gamma(r){ "}" }\) for { $strip }.
    .title = Recognize the beta function
mellin-table-log = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\ln(1+x)\{ "}" } = \frac{ "{" }\pi{ "}" }{ "{" }s\sin(\pi s){ "}" }\) for { $strip }. Integration by parts leads it back to \(\frac{ "{" }1{ "}" }{ "{" }1+x{ "}" }\).
    .title = Read the transform from the table
mellin-table-log-pole = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\ln|1-x|\{ "}" } = \frac{ "{" }\pi\cot(\pi s){ "}" }{ "{" }s{ "}" }\) for { $strip }.
    .title = Read the transform from the table
mellin-table-arctan = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\arctan x\{ "}" } = -\frac{ "{" }\pi{ "}" }{ "{" }2s\cos\frac{ "{" }\pi s{ "}" }{ "{" }2{ "}" }{ "}" }\) for { $strip }. Integration by parts leads it back to \(\frac{ "{" }1{ "}" }{ "{" }1+x^2{ "}" }\).
    .title = Read the transform from the table
mellin-table-arccot = This is a row of the table: the transform of the inverse cotangent is \(\frac{ "{" }\pi{ "}" }{ "{" }2s\cos\frac{ "{" }\pi s{ "}" }{ "{" }2{ "}" }{ "}" }\) for { $strip }. Integration by parts leads it back to \(\frac{ "{" }1{ "}" }{ "{" }1+x^2{ "}" }\).
    .title = Read the transform from the table
mellin-table-erfc = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\operatorname{ "{" }erfc{ "}" }(x)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }\sqrt{ "{" }\pi{ "}" }\,s{ "}" }\Gamma\left(\frac{ "{" }s+1{ "}" }{ "{" }2{ "}" }\right)\) for { $strip }. Integration by parts leads it back to \(e^{ "{" }-x^2{ "}" }\).
    .title = Read the transform from the table
mellin-table-erf = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\operatorname{ "{" }erf{ "}" }(x)\{ "}" } = -\frac{ "{" }1{ "}" }{ "{" }\sqrt{ "{" }\pi{ "}" }\,s{ "}" }\Gamma\left(\frac{ "{" }s+1{ "}" }{ "{" }2{ "}" }\right)\) for { $strip }. Integration by parts leads it back to \(e^{ "{" }-x^2{ "}" }\).
    .title = Read the transform from the table
mellin-table-exp-integral = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }E_1(x)\{ "}" } = \frac{ "{" }\Gamma(s){ "}" }{ "{" }s{ "}" }\) for { $strip }. Integration by parts leads it back to \(e^{ "{" }-x{ "}" }\).
    .title = Read the transform from the table
mellin-table-exp-integral-negative = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }\operatorname{ "{" }Ei{ "}" }(-x)\{ "}" } = -\frac{ "{" }\Gamma(s){ "}" }{ "{" }s{ "}" }\) for { $strip }. Integration by parts leads it back to \(e^{ "{" }-x{ "}" }\).
    .title = Read the transform from the table
mellin-table-bose = With \(\frac{ "{" }1{ "}" }{ "{" }e^x-1{ "}" } = e^{ "{" }-x{ "}" } + e^{ "{" }-2x{ "}" } + e^{ "{" }-3x{ "}" } + \cdots\) and \(\mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-nx{ "}" }\{ "}" } = n^{ "{" }-s{ "}" }\,\Gamma(s)\) the sum over \(n\) is the zeta function: \(\Gamma(s)\,\zeta(s)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-fermi = With \(\frac{ "{" }1{ "}" }{ "{" }e^x+1{ "}" } = \frac{ "{" }1{ "}" }{ "{" }e^x-1{ "}" } - \frac{ "{" }2{ "}" }{ "{" }e^{ "{" }2x{ "}" }-1{ "}" }\) this comes from the row \(\Gamma(s)\,\zeta(s)\): \((1-2^{ "{" }1-s{ "}" })\,\Gamma(s)\,\zeta(s)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-csch = With \(\frac{ "{" }1{ "}" }{ "{" }\sinh x{ "}" } = 2(e^{ "{" }-x{ "}" } + e^{ "{" }-3x{ "}" } + e^{ "{" }-5x{ "}" } + \cdots)\) the sum over the odd numbers is \((1-2^{ "{" }-s{ "}" })\,\zeta(s)\). So the transform is \(2(1-2^{ "{" }-s{ "}" })\,\Gamma(s)\,\zeta(s)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-csch-squared = With \(\frac{ "{" }1{ "}" }{ "{" }\sinh^2 x{ "}" } = 4(e^{ "{" }-2x{ "}" } + 2e^{ "{" }-4x{ "}" } + 3e^{ "{" }-6x{ "}" } + \cdots)\) the sum is a zeta function: \(2^{ "{" }2-s{ "}" }\,\Gamma(s)\,\zeta(s-1)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-sech-squared = With \(\frac{ "{" }1{ "}" }{ "{" }\cosh^2 x{ "}" } = 4(e^{ "{" }-2x{ "}" } - 2e^{ "{" }-4x{ "}" } + 3e^{ "{" }-6x{ "}" } - \cdots)\) the sum is a zeta function: \(2^{ "{" }2-s{ "}" }(1-2^{ "{" }2-s{ "}" })\,\Gamma(s)\,\zeta(s-1)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-log-bose = With \(\ln(1-e^{ "{" }-x{ "}" }) = -e^{ "{" }-x{ "}" } - \frac{ "{" }e^{ "{" }-2x{ "}" }{ "}" }{ "{" }2{ "}" } - \frac{ "{" }e^{ "{" }-3x{ "}" }{ "}" }{ "{" }3{ "}" } - \cdots\) the sum is a zeta function: \(-\Gamma(s)\,\zeta(s+1)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-log-fermi = With \(\ln(1+e^{ "{" }-x{ "}" }) = e^{ "{" }-x{ "}" } - \frac{ "{" }e^{ "{" }-2x{ "}" }{ "}" }{ "{" }2{ "}" } + \frac{ "{" }e^{ "{" }-3x{ "}" }{ "}" }{ "{" }3{ "}" } - \cdots\) the sum is a zeta function: \((1-2^{ "{" }-s{ "}" })\,\Gamma(s)\,\zeta(s+1)\) for { $strip }.
    .title = Recognize the zeta function
mellin-table-log-quotient = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\frac{ "{" }\ln x{ "}" }{ "{" }x-1{ "}" }\right\{ "}" } = \frac{ "{" }\pi^2{ "}" }{ "{" }\sin^2(\pi s){ "}" }\) for { $strip }. The function has no pole at 1, because \(\ln 1 = 0\).
    .title = Read the transform from the table
mellin-table-pole = This is a row of the table, with the principal value at the pole: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\frac{ "{" }1{ "}" }{ "{" }1-x{ "}" }\right\{ "}" } = \pi\cot(\pi s)\) for { $strip }.
    .title = Read the transform from the table
mellin-table-part = The integral from 0 to 1 is a beta function: \(\int_0^1 x^{ "{" }s-1{ "}" }(1-x)^{ "{" }b-1{ "}" }\,dx = \frac{ "{" }\Gamma(s)\,\Gamma(b){ "}" }{ "{" }\Gamma(s+b){ "}" }\) for { $strip }.
    .title = Recognize the beta function
mellin-table-part-after = With \(v = \frac{ "{" }1{ "}" }{ "{" }x{ "}" }\) the integral from 1 on is a beta function: \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }(x-1)^{ "{" }b-1{ "}" }\,dx = \frac{ "{" }\Gamma(b)\,\Gamma(1-b-s){ "}" }{ "{" }\Gamma(1-s){ "}" }\) for { $strip }.
    .title = Recognize the beta function
mellin-table-gauss = With \(x = e^v\) this is the integral of \(e^{ "{" }sv-cv^2{ "}" }\) over all \(v\), and completing the square gives \(\sqrt{ "{" }\frac{ "{" }\pi{ "}" }{ "{" }c{ "}" }{ "}" }\,e^{ "{" }s^2/(4c){ "}" }\). It exists for all \(s\).
    .title = Substitute x = e^v
mellin-table-damped-sine = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-ax{ "}" }\sin(bx)\{ "}" } = \frac{ "{" }\Gamma(s){ "}" }{ "{" }(a^2+b^2)^{ "{" }s/2{ "}" }{ "}" }\sin\left(s\arctan\frac{ "{" }b{ "}" }{ "{" }a{ "}" }\right)\) for \(s > -1\). Here \(a = { $a }\) and \(b = { $b }\).
    .title = Read the transform from the table
mellin-table-damped-cosine = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }e^{ "{" }-ax{ "}" }\cos(bx)\{ "}" } = \frac{ "{" }\Gamma(s){ "}" }{ "{" }(a^2+b^2)^{ "{" }s/2{ "}" }{ "}" }\cos\left(s\arctan\frac{ "{" }b{ "}" }{ "{" }a{ "}" }\right)\) for \(s > 0\). Here \(a = { $a }\) and \(b = { $b }\).
    .title = Read the transform from the table
mellin-table-log-sine = With \(x = e^{ "{" }v{ "}" }\) the integral becomes one of \(e^{ "{" }sv{ "}" }\sin(bv)\), and this gives \(\frac{ "{" }b{ "}" }{ "{" }s^2+b^2{ "}" }\) up to the sign. Here \(b = { $b }\), for { $strip }.
    .title = Substitute x = e^v
mellin-table-log-cosine = With \(x = e^{ "{" }v{ "}" }\) the integral becomes one of \(e^{ "{" }sv{ "}" }\cos(bv)\), and this gives \(\frac{ "{" }s{ "}" }{ "{" }s^2+b^2{ "}" }\) up to the sign. Here \(b = { $b }\), for { $strip }.
    .title = Substitute x = e^v
mellin-table-quadratic = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\frac{ "{" }1{ "}" }{ "{" }x^2+2rx\cos\theta+r^2{ "}" }\right\{ "}" } = \frac{ "{" }\pi r^{ "{" }s-2{ "}" }\sin((1-s)\theta){ "}" }{ "{" }\sin\theta\,\sin(\pi s){ "}" }\) for \(0 < s < 2\). Here \(r = { $r }\) and \(\theta = { $theta }\).
    .title = Read the transform from the table

# -- the inverse transform
mellin-inverse-row = We read a row of the table backwards: { $image } for { $strip }.
    .title = Read the function from the table
mellin-inverse-rules = We compare with a row of the table: { $image } for { $strip }. The rules for a factor of \(x\), a power inside and a factor \(x^m\) change it into the function that we need.
    .title = Compare with the table
mellin-inverse-known = This is the row of the table.
    .title = Take the row of the table
mellin-inverse-power = With \(x^p\) in place of \(x\) we have \(\mathcal{ "{" }M{ "}" }\{ "{" }h(x^p)\{ "}" } = \frac{ "{" }1{ "}" }{ "{" }|p|{ "}" }H\left(\frac{ "{" }s{ "}" }{ "{" }p{ "}" }\right)\). Here \(p = { $p }\).
    .title = Put in a power of x
mellin-inverse-shift = A factor \(x^m\) puts \(s+m\) in place of \(s\). Here \(m = { $m }\).
    .title = Multiply by a power of x
mellin-inverse-scale = With \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\) we get the factor \(b^s\): \(\mathcal{ "{" }M{ "}" }\left\{ "{" }h\left(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\right)\right\{ "}" } = b^s\,H(s)\). Here \(b = { $b }\), so \(x\) becomes { $u }.
    .title = Put in a factor of x
mellin-inverse-poles-left = The table gives { $f }, but for { $usual }. The problem asks for { $strip }, which is to the left of it. The function is \(\frac{ "{" }1{ "}" }{ "{" }2\pi i{ "}" }\int F(s)\,x^{ "{" }-s{ "}" }\,ds\) along a vertical line. When this line goes to the left over a pole \(s_0\) of \(F(s)\), the function loses \(\operatorname{ "{" }Res{ "}" }_{ "{" }s=s_0{ "}" } F(s)\,x^{ "{" }-s{ "}" }\). Together this is { $terms }.
    .title = Go over the poles to the other strip
mellin-inverse-poles-right = The table gives { $f }, but for { $usual }. The problem asks for { $strip }, which is to the right of it. The function is \(\frac{ "{" }1{ "}" }{ "{" }2\pi i{ "}" }\int F(s)\,x^{ "{" }-s{ "}" }\,ds\) along a vertical line. When this line goes to the right over a pole \(s_0\) of \(F(s)\), the function gains \(\operatorname{ "{" }Res{ "}" }_{ "{" }s=s_0{ "}" } F(s)\,x^{ "{" }-s{ "}" }\). Together this is { $terms }.
    .title = Go over the poles to the other strip
mellin-inverse-linear = The inverse transform of a sum is the sum of the inverse transforms, and a constant factor stays in front.
    .title = Split the sum and take out constants
mellin-inverse-each = We find every inverse transform on its own.
    .title = Find each inverse transform
mellin-inverse-expand = We multiply out, so that every term is in the table.
    .title = Multiply out
mellin-inverse-fractions = We split the fraction into simple fractions.
    .title = Split into partial fractions
mellin-inverse-join = We put the parts together.
    .title = Put the parts together
mellin-inverse-impulse = The constant 1 is the transform of the impulse at \(x = 1\): \(\int_0^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\,\delta(x-1)\,dx = 1\). In the same way \(b^{ "{" }s-1{ "}" }\) belongs to \(\delta(x-b)\).
    .title = Use an impulse
mellin-inverse-pole-right = For \(s > { $at }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,dx = \frac{ "{" }1{ "}" }{ "{" }s-r{ "}" }\), here with \(r = { $at }\). So { $below } in the denominator belongs to a power of \(x\) that ends at \(x = 1\).
    .title = Read the simple fraction
mellin-inverse-pole-right-scaled = For \(s > { $at }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,dx = \frac{ "{" }1{ "}" }{ "{" }s-r{ "}" }\), here with \(r = { $at }\). So { $below } in the denominator belongs to a power of \(x\) that ends at \(x = 1\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-pole-left = For \(s < { $at }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,dx = -\frac{ "{" }1{ "}" }{ "{" }s-r{ "}" }\), here with \(r = { $at }\). So { $below } in the denominator belongs to a power of \(x\) that begins at \(x = 1\).
    .title = Read the simple fraction
mellin-inverse-pole-left-scaled = For \(s < { $at }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,dx = -\frac{ "{" }1{ "}" }{ "{" }s-r{ "}" }\), here with \(r = { $at }\). So { $below } in the denominator belongs to a power of \(x\) that begins at \(x = 1\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-pole-power-right = For \(s > { $at }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,(-\ln x)^{ "{" }n-1{ "}" }\,dx = \frac{ "{" }(n-1)!{ "}" }{ "{" }(s-r)^n{ "}" }\), here with \(r = { $at }\).
    .title = Read the simple fraction
mellin-inverse-pole-power-right-scaled = For \(s > { $at }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,(-\ln x)^{ "{" }n-1{ "}" }\,dx = \frac{ "{" }(n-1)!{ "}" }{ "{" }(s-r)^n{ "}" }\), here with \(r = { $at }\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-pole-power-left = For \(s < { $at }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,(-\ln x)^{ "{" }n-1{ "}" }\,dx = -\frac{ "{" }(n-1)!{ "}" }{ "{" }(s-r)^n{ "}" }\), here with \(r = { $at }\).
    .title = Read the simple fraction
mellin-inverse-pole-power-left-scaled = For \(s < { $at }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\,x^{ "{" }-r{ "}" }\,(-\ln x)^{ "{" }n-1{ "}" }\,dx = -\frac{ "{" }(n-1)!{ "}" }{ "{" }(s-r)^n{ "}" }\), here with \(r = { $at }\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-waves-right = With \(x = e^{ "{" }-v{ "}" }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\cos(b\ln x)\,dx = \frac{ "{" }s{ "}" }{ "{" }s^2+b^2{ "}" }\) and \(\int_0^1 x^{ "{" }s-1{ "}" }\sin(b\ln x)\,dx = -\frac{ "{" }b{ "}" }{ "{" }s^2+b^2{ "}" }\) for \(s > 0\). With \(s - r\) in place of \(s\) there is the factor \(x^{ "{" }-r{ "}" }\), here with \(r = { $at }\).
    .title = Read the simple fraction
mellin-inverse-waves-right-scaled = With \(x = e^{ "{" }-v{ "}" }\) we have \(\int_0^1 x^{ "{" }s-1{ "}" }\cos(b\ln x)\,dx = \frac{ "{" }s{ "}" }{ "{" }s^2+b^2{ "}" }\) and \(\int_0^1 x^{ "{" }s-1{ "}" }\sin(b\ln x)\,dx = -\frac{ "{" }b{ "}" }{ "{" }s^2+b^2{ "}" }\) for \(s > 0\). With \(s - r\) in place of \(s\) there is the factor \(x^{ "{" }-r{ "}" }\), here with \(r = { $at }\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-waves-left = With \(x = e^{ "{" }v{ "}" }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\cos(b\ln x)\,dx = -\frac{ "{" }s{ "}" }{ "{" }s^2+b^2{ "}" }\) and \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\sin(b\ln x)\,dx = \frac{ "{" }b{ "}" }{ "{" }s^2+b^2{ "}" }\) for \(s < 0\). With \(s - r\) in place of \(s\) there is the factor \(x^{ "{" }-r{ "}" }\), here with \(r = { $at }\).
    .title = Read the simple fraction
mellin-inverse-waves-left-scaled = With \(x = e^{ "{" }v{ "}" }\) we have \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\cos(b\ln x)\,dx = -\frac{ "{" }s{ "}" }{ "{" }s^2+b^2{ "}" }\) and \(\int_1^{ "{" }\infty{ "}" } x^{ "{" }s-1{ "}" }\sin(b\ln x)\,dx = \frac{ "{" }b{ "}" }{ "{" }s^2+b^2{ "}" }\) for \(s < 0\). With \(s - r\) in place of \(s\) there is the factor \(x^{ "{" }-r{ "}" }\), here with \(r = { $at }\). The factor \(b^s\) with \(b = { $b }\) puts \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\).
    .title = Read the simple fraction
mellin-inverse-times-s = A factor \(s\) belongs to a derivative: \(\mathcal{ "{" }M{ "}" }\{ "{" }-x\,h'(x)\{ "}" } = s\,H(s)\). Here { $image }.
    .title = Use the rule for a factor s
mellin-inverse-times-line = A factor \(s - r\) belongs to a derivative: \(\mathcal{ "{" }M{ "}" }\{ "{" }-x\,h'(x) - r\,h(x)\{ "}" } = (s-r)\,H(s)\). Here \(r = { $r }\) and { $image }.
    .title = Use the rule for a factor s - r
mellin-inverse-over-line = Dividing by \(s - r\) belongs to an integral: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }x^{ "{" }-r{ "}" }\int_x^{ "{" }\infty{ "}" } v^{ "{" }r-1{ "}" }h(v)\,dv\right\{ "}" } = \frac{ "{" }H(s){ "}" }{ "{" }s-r{ "}" }\) for \(s > r\). Here \(r = { $r }\) and { $image }.
    .title = Use the rule for dividing by s - r
mellin-inverse-over-line-left = Dividing by \(s - r\) belongs to an integral: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }-x^{ "{" }-r{ "}" }\int_0^x v^{ "{" }r-1{ "}" }h(v)\,dv\right\{ "}" } = \frac{ "{" }H(s){ "}" }{ "{" }s-r{ "}" }\) for \(s < r\). Here \(r = { $r }\) and { $image }.
    .title = Use the rule for dividing by s - r
mellin-inverse-convolution = A product of two transforms belongs to the integral \(\int_0^{ "{" }\infty{ "}" } f\left(\frac{ "{" }x{ "}" }{ "{" }v{ "}" }\right)g(v)\,\frac{ "{" }dv{ "}" }{ "{" }v{ "}" }\). Here { $one } and { $two }.
    .title = Use the convolution rule
mellin-inverse-name = This is the function that belongs to the given transform.
    .title = Name the function
mellin-inverse-name-scale = A factor \(b^s\) belongs to \(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\) in place of \(x\): \(\mathcal{ "{" }M{ "}" }\left\{ "{" }f\left(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\right)\right\{ "}" } = b^s\,F(s)\). Here \(b = { $b }\).
    .title = Use the rule for a factor b^s
mellin-inverse-name-power = With \(ks\) in place of \(s\) there is a power inside: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\frac{ "{" }1{ "}" }{ "{" }|k|{ "}" }f(x^{ "{" }1/k{ "}" })\right\{ "}" } = F(ks)\). Here \(k = { $k }\).
    .title = Use the rule for ks in place of s
mellin-inverse-name-shift = With \(s+m\) in place of \(s\) there is a factor \(x^m\): \(\mathcal{ "{" }M{ "}" }\{ "{" }x^m f(x)\{ "}" } = F(s+m)\). Here \(m = { $m }\).
    .title = Use the rule for s + m in place of s
mellin-inverse-name-log = The derivative of the transform belongs to a factor \(\ln x\): \(\mathcal{ "{" }M{ "}" }\{ "{" }\ln x\,f(x)\{ "}" } = F'(s)\).
    .title = Use the rule for a derivative
mellin-inverse-name-rules = We use the rules \(\mathcal{ "{" }M{ "}" }\{ "{" }x^m f(x)\{ "}" } = F(s+m)\), \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\frac{ "{" }1{ "}" }{ "{" }|k|{ "}" }f(x^{ "{" }1/k{ "}" })\right\{ "}" } = F(ks)\), \(\mathcal{ "{" }M{ "}" }\left\{ "{" }f\left(\frac{ "{" }x{ "}" }{ "{" }b{ "}" }\right)\right\{ "}" } = b^s\,F(s)\) and \(\mathcal{ "{" }M{ "}" }\{ "{" }\ln x\,f(x)\{ "}" } = F'(s)\). Here \(k = { $k }\), \(m = { $m }\) and \(b = { $b }\).
    .title = Use the rules for the given transform
mellin-table-log-poles = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\ln\left|\frac{ "{" }1+x{ "}" }{ "{" }1-x{ "}" }\right|\right\{ "}" } = \frac{ "{" }\pi{ "}" }{ "{" }s{ "}" }\tan\frac{ "{" }\pi s{ "}" }{ "{" }2{ "}" }\) for { $strip }. It is the difference of the rows for \(\ln(1+x)\) and \(\ln|1-x|\).
    .title = Read the transform from the table
mellin-table-bessel = This is a row of the table: \(\mathcal{ "{" }M{ "}" }\{ "{" }J_n(x)\{ "}" } = 2^{ "{" }s-1{ "}" }\,\frac{ "{" }\Gamma\left(\frac{ "{" }n+s{ "}" }{ "{" }2{ "}" }\right){ "}" }{ "{" }\Gamma\left(1+\frac{ "{" }n-s{ "}" }{ "{" }2{ "}" }\right){ "}" }\) for \(-n < s < \frac{ "{" }3{ "}" }{ "{" }2{ "}" }\). It comes from the power series \(J_n(x) = \sum_{ "{" }k=0{ "}" }^{ "{" }\infty{ "}" } \frac{ "{" }(-1)^k{ "}" }{ "{" }k!\,\Gamma(n+k+1){ "}" }\left(\frac{ "{" }x{ "}" }{ "{" }2{ "}" }\right)^{ "{" }n+2k{ "}" }\). The upper end is \(\frac{ "{" }3{ "}" }{ "{" }2{ "}" }\) because \(J_n(x)\) is a wave whose size falls like \(\frac{ "{" }1{ "}" }{ "{" }\sqrt{ "{" }x{ "}" }{ "}" }\).
    .title = Read the transform from the table
mellin-inverse-front = The given transform is { $c } times the last one: { $claim }. So the function has the factor { $c }, too.
    .title = Put in the constant factor
mellin-inverse-same = This is the given transform, written in another way.
    .title = Compare with the given transform
mellin-inverse-log = The derivative of a transform belongs to a factor \(\ln x\): \(\mathcal{ "{" }M{ "}" }\{ "{" }\ln x\,g(x)\{ "}" } = G'(s)\). The given transform is such a derivative, because \(\Gamma'(s) = \Gamma(s)\,\psi(s)\). Here { $image }.
    .title = Use the rule for a derivative
mellin-inverse-zero = Only the function 0 has the transform 0.
    .title = The transform is 0
mellin-convolution-product = This is the second form of the convolution. With \(u = xv\) the inner integral over \(x\) gives \(v^{ "{" }-s{ "}" }F(s)\), and \(v^{ "{" }-s{ "}" } = v^{ "{" }(1-s)-1{ "}" }\). So \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\int_0^{ "{" }\infty{ "}" } f(xv)\,g(v)\,dv\right\{ "}" } = F(s)\,G(1-s)\).
    .title = Use the convolution rule
mellin-inverse-convolution-product = A product of two transforms belongs to a convolution. The second factor is a function of \(1-s\), so we use the form \(\mathcal{ "{" }M{ "}" }\left\{ "{" }\int_0^{ "{" }\infty{ "}" } f(xv)\,g(v)\,dv\right\{ "}" } = F(s)\,G(1-s)\). Here { $one } and { $two }.
    .title = Use the convolution rule
mellin-inverse-gamma = The gamma functions cancel in part, because \(\Gamma(z+1) = z\,\Gamma(z)\): { $claim }.
    .title = Use \(\Gamma(z+1) = z\,\Gamma(z)\)
