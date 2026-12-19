"""Spike: how well does SymPy's parse_latex handle real solver input?

Runs each LaTeX input through both SymPy backends (ANTLR and Lark) and
records whether it parsed, and what it produced, so a human can judge
whether the reading is the intended one.

Usage: python latex_parse_spike.py > latex_parse_results.md
"""
import signal
import sympy
from sympy.parsing.latex import parse_latex

# (latex, intended meaning) -- typical inputs a Symbolab-like UI receives.
CASES = [
    (r"\int x^2\,dx", "Integral(x**2, x)"),
    (r"\int \frac{1}{x}dx", "Integral(1/x, x)"),
    (r"\int\frac{dx}{x^2+1}", "Integral(1/(x**2+1), x)"),
    (r"\int_0^1 x e^{x}\,dx", "Integral(x*exp(x), (x,0,1))"),
    (r"\int \sin^2 x\cos x\,dx", "Integral(sin(x)**2*cos(x), x)"),
    (r"\int \sin^{-1}(x)\,dx", "Integral(asin(x), x)"),
    (r"\int \ln x\,dx", "Integral(log(x), x)"),
    (r"\int \sqrt{1-x^2}\,dx", "Integral(sqrt(1-x**2), x)"),
    (r"\int x\sqrt{x+1}\,\mathrm{d}x", "Integral(x*sqrt(x+1), x)"),
    (r"\int_{0}^{\infty} e^{-x^2}dx", "Integral(exp(-x**2), (x,0,oo))"),
    (r"\iint_D xy\,dA", "double integral (needs region)"),
    (r"\lim_{x\to 0}\frac{\sin x}{x}", "Limit(sin(x)/x, x, 0)"),
    (r"\lim_{x\to 0^+} x\ln x", "Limit(x*log(x), x, 0, '+')"),
    (r"\lim_{x\to\infty}\left(1+\frac{1}{x}\right)^x", "Limit((1+1/x)**x, x, oo)"),
    (r"\lim_{n\to\infty}\sqrt[n]{n}", "Limit(n**(1/n), n, oo)"),
    (r"\frac{d}{dx}\left(x^2\sin x\right)", "Derivative(x**2*sin(x), x)"),
    (r"\frac{d}{dx}\sin(2x)", "Derivative(sin(2*x), x)"),
    (r"\frac{d^2}{dx^2}e^{3x}", "Derivative(exp(3*x), (x,2))"),
    (r"\frac{\partial}{\partial y}(x^2y^3)", "Derivative(x**2*y**3, y)"),
    (r"(x^3+2x)'", "Derivative(x**3+2*x, x)"),
    (r"y''+3y'+2y=0", "ODE y''+3y'+2y=0"),
    (r"\frac{dy}{dx}=xy", "ODE dy/dx = x*y"),
    (r"x^2-5x+6=0", "Eq(x**2-5*x+6, 0)"),
    (r"2\sin x\cos x", "2*sin(x)*cos(x)"),
    (r"\sin 2x", "sin(2*x)"),
    (r"\sin x y", "sin(x)*y  (conventional)"),
    (r"\log_2 8", "log(8, 2)"),
    (r"\log 100", "log(100, 10) or ln -- locale dependent"),
    (r"e^{i\pi}+1", "exp(I*pi)+1"),
    (r"f(x+1)", "ambiguous: f applied vs f*(x+1)"),
    (r"a(b+c)", "a*(b+c)"),
    (r"|x-1|+|x+1|", "Abs(x-1)+Abs(x+1)"),
    (r"\sum_{n=1}^{\infty}\frac{1}{n^2}", "Sum(1/n**2, (n,1,oo))"),
    (r"\begin{pmatrix}1&2\\3&4\end{pmatrix}^{-1}", "Matrix inverse"),
    (r"\det\begin{bmatrix}1&2\\3&4\end{bmatrix}", "det of matrix"),
    (r"2\frac{1}{2}", "mixed number 5/2 (K-12) or 2*(1/2)"),
    (r"x^2y", "x**2*y"),
    (r"\cos^{2}\theta+\sin^{2}\theta", "cos(theta)**2+sin(theta)**2"),
    (r"\arctan\left(\frac{x}{2}\right)", "atan(x/2)"),
    (r"\operatorname{sech} x", "sech(x)"),
    (r"x -", "INVALID input: must be rejected"),
    (r"\frac{1}{", "INVALID input: must be rejected"),
]


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def run(backend, latex):
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(5)
    try:
        return "ok", str(parse_latex(latex, backend=backend))
    except Timeout:
        return "timeout", ""
    except Exception as e:  # noqa: BLE001 - we want to record every failure
        return "error", f"{type(e).__name__}: {str(e).splitlines()[0][:80]}"
    finally:
        signal.alarm(0)


def cell(status, out):
    out = " ".join(out.split()).replace("|", "\\|")
    if status == "ok":
        return f"`{out}`"
    return f"**{status}** {out}"


def main():
    print(f"SymPy {sympy.__version__}\n")
    print("| # | LaTeX input | Intended | ANTLR backend | Lark backend |")
    print("|---|---|---|---|---|")
    for i, (latex, intended) in enumerate(CASES, 1):
        a = cell(*run("antlr", latex))
        l = cell(*run("lark", latex))
        tex = latex.replace("|", "\\|")
        print(f"| {i} | `{tex}` | {intended} | {a} | {l} |")


if __name__ == "__main__":
    main()
