SymPy 1.14.0

| # | LaTeX input | Intended | ANTLR backend | Lark backend |
|---|---|---|---|---|
| 1 | `\int x^2\,dx` | Integral(x**2, x) | `Integral(x**2, x)` | `Integral(x**2, x)` |
| 2 | `\int \frac{1}{x}dx` | Integral(1/x, x) | `Integral(1/x, x)` | `Integral(1/x, x)` |
| 3 | `\int\frac{dx}{x^2+1}` | Integral(1/(x**2+1), x) | `Integral(1/(x**2 + 1), x)` | `Integral(1/(x**2 + 1), x)` |
| 4 | `\int_0^1 x e^{x}\,dx` | Integral(x*exp(x), (x,0,1)) | `Integral(e**x*x, (x, 0, 1))` | `Integral(e**x*x, (x, 0, 1))` |
| 5 | `\int \sin^2 x\cos x\,dx` | Integral(sin(x)**2*cos(x), x) | `Integral(sin(x)**2*cos(x), x)` | `Tree('_ambig', [Integral(sin(x*cos(x))**2, x), Integral(sin(x)**2*cos(x), x)])` |
| 6 | `\int \sin^{-1}(x)\,dx` | Integral(asin(x), x) | `Integral(asin(x), x)` | `Integral(asin(x), x)` |
| 7 | `\int \ln x\,dx` | Integral(log(x), x) | `Integral(log(x, E), x)` | `Integral(log(x), x)` |
| 8 | `\int \sqrt{1-x^2}\,dx` | Integral(sqrt(1-x**2), x) | `Integral(sqrt(1 - x**2), x)` | `Integral(sqrt(1 - x**2), x)` |
| 9 | `\int x\sqrt{x+1}\,\mathrm{d}x` | Integral(x*sqrt(x+1), x) | `Integral(x*((mathrm*(d*x))*sqrt(x + 1)), x)` | `Integral(x*sqrt(x + 1), x)` |
| 10 | `\int_{0}^{\infty} e^{-x^2}dx` | Integral(exp(-x**2), (x,0,oo)) | `Integral(e**(-x**2), (x, 0, oo))` | `Integral(e**(-x**2), (x, 0, oo))` |
| 11 | `\iint_D xy\,dA` | double integral (needs region) | `iint_{D}*(x*(dA*y))` | **error** UnexpectedCharacters: No terminal matches '\' in the current parser context, at line 1 col 1 |
| 12 | `\lim_{x\to 0}\frac{\sin x}{x}` | Limit(sin(x)/x, x, 0) | `Limit(sin(x)/x, x, 0, dir='+-')` | `Limit(sin(x)/x, x, 0, dir='+-')` |
| 13 | `\lim_{x\to 0^+} x\ln x` | Limit(x*log(x), x, 0, '+') | `Limit(x*log(x, E), x, 0, dir='+')` | `Limit(x*log(x), x, 0, dir='+')` |
| 14 | `\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^x` | Limit((1+1/x)**x, x, oo) | `Limit((1 + 1/x)**x, x, oo, dir='-')` | `Tree('_ambig', [Limit((1 + 1/x)**x, x, oo, dir='-'), Limit(1 + 1/x, x, oo, dir='-')**x])` |
| 15 | `\lim_{n\to\infty}\sqrt[n]{n}` | Limit(n**(1/n), n, oo) | `Limit(n**(1/n), n, oo, dir='-')` | `Limit(n**(1/n), n, oo, dir='-')` |
| 16 | `\frac{d}{dx}\left(x^2\sin x\right)` | Derivative(x**2*sin(x), x) | `Derivative(x**2*sin(x), x)` | **error** UnexpectedCharacters: No terminal matches '\' in the current parser context, at line 1 col 22 |
| 17 | `\frac{d}{dx}\sin(2x)` | Derivative(sin(2*x), x) | `Derivative(sin(2*x), x)` | `Derivative(sin(2*x), x)` |
| 18 | `\frac{d^2}{dx^2}e^{3x}` | Derivative(exp(3*x), (x,2)) | `e**(3*x)*(d**2/(dx**2))` | **error** VisitError: Error trying to process rule "adjacent_expressions": |
| 19 | `\frac{\partial}{\partial y}(x^2y^3)` | Derivative(x**2*y**3, y) | `Derivative(x**2*y**3, y)` | **error** UnexpectedCharacters: No terminal matches '\' in the current parser context, at line 1 col 7 |
| 20 | `(x^3+2x)'` | Derivative(x**3+2*x, x) | `x**3 + 2*x` | **error** VisitError: Error trying to process rule "matrix_prime": |
| 21 | `y''+3y'+2y=0` | ODE y''+3y'+2y=0 | `Eq(2*y + (3*y' + y''), 0)` | `Eq(2*y + 3*y' + y'', 0)` |
| 22 | `\frac{dy}{dx}=xy` | ODE dy/dx = x*y | `Eq(Derivative(y, x), x*y)` | `False` |
| 23 | `x^2-5x+6=0` | Eq(x**2-5*x+6, 0) | `Eq((x**2 - 5*x) + 6, 0)` | `Eq(x**2 - 5*x + 6, 0)` |
| 24 | `2\sin x\cos x` | 2*sin(x)*cos(x) | `2*(sin(x)*cos(x))` | `Tree('_ambig', [2*sin(x*cos(x)), 2*sin(x)*cos(x)])` |
| 25 | `\sin 2x` | sin(2*x) | `sin(2*x)` | `sin(2*x)` |
| 26 | `\sin x y` | sin(x)*y  (conventional) | `sin(x*y)` | `sin(x*y)` |
| 27 | `\log_2 8` | log(8, 2) | `log(8, 2)` | `3` |
| 28 | `\log 100` | log(100, 10) or ln -- locale dependent | `log(100, E)` | `log(100)` |
| 29 | `e^{i\pi}+1` | exp(I*pi)+1 | `e**(i*pi) + 1` | **error** UnexpectedCharacters: No terminal matches '\' in the current parser context, at line 1 col 5 |
| 30 | `f(x+1)` | ambiguous: f applied vs f*(x+1) | `f(x + 1)` | `Tree('_ambig', [f(x + 1), f*(x + 1)])` |
| 31 | `a(b+c)` | a*(b+c) | `a(b + c)` | `Tree('_ambig', [a(b + c), a*(b + c)])` |
| 32 | `\|x-1\|+\|x+1\|` | Abs(x-1)+Abs(x+1) | `Abs(x - 1) + Abs(x + 1)` | `Abs(x - 1) + Abs(x + 1)` |
| 33 | `\sum_{n=1}^{\infty}\frac{1}{n^2}` | Sum(1/n**2, (n,1,oo)) | `Sum(1/(n**2), (n, 1, oo))` | `Sum(n**(-2), (n, 1, oo))` |
| 34 | `\begin{pmatrix}1&2\\3&4\end{pmatrix}^{-1}` | Matrix inverse | **error** LaTeXParsingError: I don't understand this | `Matrix([
[1, 2],
[3, 4]])**(-1)` |
| 35 | `\det\begin{bmatrix}1&2\\3&4\end{bmatrix}` | det of matrix | **error** LaTeXParsingError: I don't understand this | `-2` |
| 36 | `2\frac{1}{2}` | mixed number 5/2 (K-12) or 2*(1/2) | `2/2` | `1` |
| 37 | `x^2y` | x**2*y | `x**2*y` | **error** UnexpectedCharacters: No terminal matches 'y' in the current parser context, at line 1 col 4 |
| 38 | `\cos^{2}\theta+\sin^{2}\theta` | cos(theta)**2+sin(theta)**2 | `sin(theta)**2 + cos(theta)**2` | `Tree('_ambig', [cos(theta + sin(theta)**2)**2, sin(theta)**2 + cos(theta)**2])` |
| 39 | `\arctan\left(\frac{x}{2}\right)` | atan(x/2) | `atan(x/2)` | `atan(x/2)` |
| 40 | `\operatorname{sech} x` | sech(x) | `operatorname*(x*(s*(e*(c*h))))` | **error** UnexpectedCharacters: No terminal matches '\' in the current parser context, at line 1 col 1 |
| 41 | `x -` | INVALID input: must be rejected | `x` | **error** UnexpectedEOF: Unexpected end-of-input. Expected one of:  |
| 42 | `\frac{1}{` | INVALID input: must be rejected | **error** LaTeXParsingError: I expected something else here | **error** UnexpectedEOF: Unexpected end-of-input. Expected one of:  |
