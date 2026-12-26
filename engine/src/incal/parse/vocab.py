"""The command vocabulary of the parser.

Tuples and dicts (not sets) wherever order could reach an output, so that
error messages and suggestions are deterministic.
"""

from __future__ import annotations

from incal.ir.nodes import COMBINATORIAL, KNOWN_FUNCTIONS

GREEK: tuple[str, ...] = (
    "alpha",
    "beta",
    "gamma",
    "delta",
    "epsilon",
    "varepsilon",
    "zeta",
    "eta",
    "theta",
    "vartheta",
    "iota",
    "kappa",
    "lambda",
    "mu",
    "nu",
    "xi",
    "rho",
    "varrho",
    "sigma",
    "varsigma",
    "tau",
    "upsilon",
    "phi",
    "varphi",
    "chi",
    "psi",
    "omega",
)
"""Lowercase Greek letter commands read as real symbols (``\\pi`` is the
constant and not listed)."""

CONSTANT_ATOMS: tuple[str, ...] = ("pi", "infty", "exponentialE", "imaginaryI")
"""Commands that are constants. ``\\exponentialE``/``\\imaginaryI`` (MathLive,
also produced from ``\\mathrm{e}``/``\\mathrm{i}``) are unambiguous."""

ATOMS: frozenset[str] = frozenset(GREEK) | frozenset(CONSTANT_ATOMS)
"""Commands that form an operand on their own."""

FUNCTION_ALIASES: dict[str, str] = {
    "arcsinh": "arsinh",
    "arccosh": "arcosh",
    "arctanh": "artanh",
    "argsinh": "arsinh",
    "argcosh": "arcosh",
    "argtanh": "artanh",
    "arsh": "arsinh",
    "arch": "arcosh",
    "arth": "artanh",
    "cosec": "csc",
    "Li": "polylog",
    "sign": "sgn",
    "signum": "sgn",
    "Pi": "EllipticPi",
}
"""Other spellings of known functions, accepted as ``\\name`` or
``\\operatorname{name}`` and read as the IR name (``\\operatorname{arcsinh}``
→ ``arsinh``)."""

FUNCTIONS: frozenset[str] = (
    (KNOWN_FUNCTIONS - COMBINATORIAL - {"zeta"}) | {"lg"} | frozenset(FUNCTION_ALIASES)
)
"""``\\zeta`` is a letter, and ``\\zeta(s)`` a function (:mod:`incal.parse.interpret`).
Function names: ``\\sin`` … and ``\\operatorname{…}`` of a known name.
``\\lg`` is base-10 log.

Accepted spellings, as ``\\name`` or ``\\operatorname{name}``: ``sin cos tan
cot sec csc``, ``arcsin arccos arctan arccot arcsec arccsc``, ``sinh cosh tanh
coth sech csch``, ``arsinh arcosh artanh`` (also ``arcsinh arccosh arctanh``,
``argsinh argcosh argtanh``, ``arsh arch arth``), ``cosec`` (= ``csc``),
``exp ln log lg``, ``abs``, the special functions, ``Li`` (the
polylogarithm ``\\operatorname{Li}_s(z)``, order as a subscript) and
``\\Pi`` (the elliptic integral ``\\Pi(n; \\varphi \\mid m)``)."""

OPERATOR_LETTERS: dict[str, str] = {"F": "EllipticF", "E": "EllipticE", "K": "EllipticK"}
"""``\\operatorname{F}``, ``\\operatorname{E}`` and ``\\operatorname{K}``: the
elliptic integrals ``F(\\varphi \\mid m)``, ``E(\\varphi \\mid m)``, ``E(m)``
and ``K(m)`` (parameter ``m = k^2``). Upright, so that ``K(m)`` and
``E(m)`` are not a product; ``F`` and ``E`` in italics are elliptic
integrals only with the bar, ``F(\\varphi \\mid m)``."""

SUBSCRIPTED: tuple[str, ...] = ("log", "polylog", "expint")
"""Functions that take a subscript: ``\\log_b x``, ``\\operatorname{Li}_s(z)``
and ``E_n(x)`` (the exponential integral; ``E`` followed by ``_`` is read
as it, since subscripted variables are not supported)."""

SEPARATORS: dict[str, str] = {",": ",", ";": ";", "mid": "|"}
"""Argument separators inside ``( )`` and how :class:`~incal.parse.raw.RTuple`
records them: ``;`` and ``\\mid`` only in the special functions
``\\Pi(n; \\varphi \\mid m)``, ``{}_2F_1(a, b; c; z)``, ``F(\\varphi \\mid m)``."""

SCRIPT_LETTERS: tuple[str, ...] = ("mathcal", "mathscr", "mathfrak")
"""``\\mathcal{L}``: transforms are written with a letter in one of these fonts
(ADR-0021 §3)."""
SCRIPT_U = "mathcalU"
"""The letter of ``\\mathcal{U}(t-2)``, the unit step function."""
TRANSFORM_COMMANDS: dict[str, str] = {
    "laplace": "laplace",
    "fourier": "fourier",
    "ztransform": "z_transform",
    "mellin": "mellin",
}
"""Commands of transforms and the kind of :class:`~incal.ir.nodes.Transform`."""
SCRIPT_TRANSFORMS: dict[str, str] = {
    "L": "laplace",
    "F": "fourier",
    "Z": "ztransform",
    "M": "mellin",
}
"""``\\mathcal{F}`` is the command ``fourier`` (ADR-0022)."""
LATER_TRANSFORMS: dict[str, str] = {"H": "Hankel"}

MULTIPLY: tuple[str, ...] = ("cdot", "times", "div")
"""Product-level operator commands; ``\\div`` is division, like ``/``."""

FACTOR_COMMANDS: tuple[str, ...] = (
    "frac",
    "sqrt",
    "lvert",
    "ldot",
    "int",
    "iint",
    "iiint",
    "lim",
    "partial",
    "sum",
    "prod",
    "binom",
    "dot",
    "ddot",
    "dddot",
    *TRANSFORM_COMMANDS,
    "begin",
)
"""Commands that start an operand (besides atoms and functions). ``ldot``
is ``\\left.`` after normalization."""

DOTS: dict[str, int] = {"dot": 1, "ddot": 2, "dddot": 3}
"""``\\dot{x}``: derivatives with respect to the time ``t`` (ADR-0020 §3)."""

INTEGRALS: dict[str, int] = {"int": 1, "iint": 2, "iiint": 3}
"""Integral signs and how many integrals each stands for."""

BIG_OPERATORS: tuple[str, ...] = ("sum", "prod")
"""``\\sum`` and ``\\prod``: an index with bounds, and what is added or
multiplied (ADR-0019 §3)."""

BINOMIALS: frozenset[str] = frozenset({"dbinom", "tbinom"})
"""Other sizes of ``\\binom``, normalized to it."""

ARROWS: tuple[str, ...] = ("to", "rightarrow", "longrightarrow")
"""Limit arrows, normalized to ``\\to``."""

FUNCTION_LETTERS: tuple[str, ...] = ("f", "g", "h", "F", "G")
"""Letters read as a function when a bracket group follows (docs/04 §2)."""

ARGUMENT_BREAKS: frozenset[str] = frozenset(
    {
        ",",
        ";",
        ":",
        " ",
        "quad",
        "qquad",
        "enspace",
        "thinspace",
        "medspace",
        "thickspace",
    }
)
"""Spacing commands that end an unbracketed function argument:
``\\sin x\\, e^x`` is ``\\sin(x) e^x``. Plain blanks do not
(``\\sin x y`` is ``\\sin(xy)``, docs/04 §2)."""

INVERSE_NOTATION: dict[str, str] = {
    "sin": "arcsin",
    "cos": "arccos",
    "tan": "arctan",
    "cot": "arccot",
    "sec": "arcsec",
    "csc": "arccsc",
    "sinh": "arsinh",
    "cosh": "arcosh",
    "tanh": "artanh",
}
"""``\\sin^{-1}`` → ``arcsin`` (docs/04 §2)."""

# -- normalization ----------------------------------------------------------
SPACING: frozenset[str] = frozenset(
    {
        ",",
        ";",
        ":",
        "!",
        ">",
        " ",
        "\t",
        "\n",
        "\r",
        "quad",
        "qquad",
        "enspace",
        "thinspace",
        "medspace",
        "thickspace",
        "negthinspace",
        "negmedspace",
        "negthickspace",
    }
)
"""Spacing commands, dropped (``\\,`` …)."""

DROPPED: frozenset[str] = frozenset(
    {
        "displaystyle",
        "textstyle",
        "scriptstyle",
        "scriptscriptstyle",
        "limits",
        "nolimits",
        # font commands: the command goes, its group stays
        "mathbf",
        "boldsymbol",
        "bm",
        "mathit",
        "mathnormal",
    }
)
"""Presentation-only commands without arguments of their own."""

FRAC_ALIASES: frozenset[str] = frozenset({"dfrac", "tfrac", "cfrac"})

ANNOTATIONS: frozenset[str] = frozenset(
    {"htmlClass", "htmlId", "htmlStyle", "htmlData", "cssId", "class", "color", "textcolor"}
)
"""Commands whose first group is dropped: ``\\htmlClass{hl-1}{X}`` → ``{X}``,
``\\color{red}`` → nothing, ``\\textcolor{red}{X}`` → ``{X}``."""

NAMED: frozenset[str] = frozenset({"mathrm", "operatorname"})
"""``\\mathrm{d}``, ``\\operatorname{arccot}``: a name in a group."""

DELIMITER_SIDE: dict[str, str] = {
    "left": "open",
    "right": "close",
    **{
        f"{size}{suffix}": side
        for size in ("big", "Big", "bigg", "Bigg")
        for suffix, side in (("", "plain"), ("l", "open"), ("r", "close"), ("m", "plain"))
    },
}
"""Sizing commands that take a delimiter: ``\\left(`` → ``(``."""

BRACKET_COMMANDS: dict[str, str] = {"lbrack": "[", "rbrack": "]", "vert": "|"}
"""Delimiter commands with a plain-character equivalent."""

RELATIONS: dict[str, str] = {
    "=": "=",
    "<": "<",
    ">": ">",
    "lt": "<",
    "gt": ">",
    "le": "<=",
    "leq": "<=",
    "leqslant": "<=",
    "ge": ">=",
    "geq": ">=",
    "geqslant": ">=",
    "ne": "!=",
    "neq": "!=",
    "approx": "~=",
    "equiv": "===",
}
"""Relation characters and commands, by the relation they write: ``=``,
``<``, ``<=``, ``>``, ``>=``, ``!=``, ``~=`` (``\\approx``, read so that an
answer parses back, ADR-0017 §7; never a problem) (also ``<=`` and ``>=`` typed as two
characters, and the Unicode ``≤ ≥ ≠``, which normalize to commands);
``===`` (``\\equiv``) is an identity to prove (ADR-0018 §2)."""

PHRASES: dict[str, str] = {"about": "about"}
"""The words of ``\\text{…}`` the parser reads, by the claim kind they start
(ADR-0018 §2: ``\\text{about } y = -1``, the axis of a volume of
revolution); spaces around the words and their case do not matter."""

OTHERWISE: tuple[str, ...] = (
    "otherwise",
    "else",
    "for all other",
    "for other",
    "in all other",
    "if otherwise",
)
"""How the last piece of a function may begin (``\\text{for all other } t``)."""
CONDITION_WORDS: frozenset[str] = frozenset(
    {"if", "for", "when", "where", "on", "as", "for all", "whenever", "if and only if"}
)
"""Words before the condition of a piece."""
LINK_WORDS: frozenset[str] = frozenset(
    {"for", "for all", "for every", "if", "when", "whenever", "where", "with", "on", "given"}
    | {"given that", "such that", "provided", "provided that"}
)
"""``f(t) = t \\text{ for } 0 \\le t < 2``, ``\\text{ where } a > 0``: read as a comma."""

PERIOD_WORDS: frozenset[str] = frozenset(
    {"period", "with period", "and period", "of period", "has period", "and has period"}
)
"""``\\text{period } 2\\pi``: read as ``T = 2\\pi``."""
PERIOD: str = "T"

# -- friendly errors --------------------------------------------------------
UNSUPPORTED: dict[str, str] = {
    "oint": "Line integrals come in a later version (Phase 6).",
    "limsup": "Upper and lower limits come in a later version.",
    "liminf": "Upper and lower limits come in a later version.",
    "pm": "",
    "mp": "",
    "over": "Write division as `\\frac{a}{b}` or `a/b`.",
    "{": "Sets come in a later version.",
    "}": "Sets come in a later version.",
    "|": "Norms come in a later version.",
    "\\": "Write a system as `\\begin{cases} x+y=5 \\\\ x-y=1 \\end{cases}`, or separate "
    "its equations with commas.",
    "text": "",
    "begin": "Environments such as matrices come in a later version; a system "
    "(`\\begin{cases}`) must be the whole input. A function in pieces needs a value and a "
    "condition in each line, as in `\\begin{cases} t & t<2 \\\\ 0 & t\\ge 2 \\end{cases}`.",
    "end": "Environments such as matrices come in a later version; a system "
    "(`\\begin{cases}`) must be the whole input.",
    "choose": "Write a binomial coefficient as `\\binom{n}{k}`.",
    "cdots": "Write the general term, as in `\\sum_{n=0}^{\\infty} \\frac{1}{2^n}`: several "
    "patterns fit any first terms.",
    "ldots": "Write the general term, as in `\\sum_{n=0}^{\\infty} \\frac{1}{2^n}`: several "
    "patterns fit any first terms.",
    "dots": "Write the general term, as in `\\sum_{n=0}^{\\infty} \\frac{1}{2^n}`: several "
    "patterns fit any first terms.",
    "langle": "",
    "rangle": "",
    "lfloor": "",
    "rfloor": "",
    "lceil": "",
    "rceil": "",
    "Vert": "Norms come in a later version.",
    "lVert": "Norms come in a later version.",
    "rVert": "Norms come in a later version.",
    "prime": "Write a prime right after the expression, as in `f'(x)` or `y^{\\prime}`.",
    "vec": "",
    "overline": "",
    "bar": "",
    "hat": "",
    "circ": "",
    "nabla": "",
    "ell": "",
    "hbar": "",
    "varpi": "",
    "max": "",
    "min": "",
    "det": "",
    "gcd": "",
    "mod": "",
    "bmod": "",
    "pmod": "",
    **{
        name: "Capital Greek letters come in a later version."
        for name in (
            "Gamma",
            "Delta",
            "Theta",
            "Lambda",
            "Xi",
            "Sigma",
            "Upsilon",
            "Phi",
            "Psi",
            "Omega",
        )
    },
}
"""Known LaTeX commands outside the supported subset, with an optional hint
naming the phase that brings them (docs/10)."""

ENVIRONMENTS: dict[str, str] = {
    "cases": "A system must be the whole input, as in "
    "`\\begin{cases} x+y=5 \\\\ x-y=1 \\end{cases}`.",
    "vmatrix": "Determinants come in a later version (Phase 6).",
    "Vmatrix": "Norms of matrices come in a later version (Phase 6).",
    "matrix": "Matrices come in a later version (Phase 6).",
    "pmatrix": "Matrices come in a later version (Phase 6).",
    "bmatrix": "Matrices come in a later version (Phase 6).",
    "Bmatrix": "Matrices come in a later version (Phase 6).",
    "array": "Matrices come in a later version (Phase 6); a system written with `array` "
    "must be the whole input.",
    "aligned": "A system written with `aligned` must be the whole input.",
    "align": "A system written with `align` must be the whole input.",
    "gathered": "A system written with `gathered` must be the whole input.",
    "split": "Write one expression or equation per input.",
}
"""``\\begin{name}`` environments, with the phase that brings them."""

CHAR_ERRORS: dict[str, tuple[str, str]] = {
    "*": (
        "parse-unsupported",
        "Write multiplication as `\\cdot` or `\\times`, or put the factors side by side.",
    ),
    "&": ("parse-unsupported", "Alignment with `&` is not supported."),
    ".": ("parse-unexpected-character", "A `.` must stand between digits, as in `2.5`."),
    **{
        ch: ("parse-unexpected-character", "Write powers with `^`, as in `x^2`.")
        for ch in "⁰¹²³⁴⁵⁶⁷⁸⁹"
    },
}
"""Characters outside the grammar with a specific message."""

KNOWN_COMMANDS: tuple[str, ...] = tuple(
    sorted(
        ATOMS
        | FUNCTIONS
        | {"frac", "sqrt", "cdot", "times", "int", "lim", "partial", "sum", "prod", "binom"}
        | {"leq", "geq", "neq"},
        key=lambda s: (-len(s), s),
    )
)
"""Longest first: used to suggest ``\\sin x`` for ``\\sinx``."""


def split_suggestion(name: str) -> str | None:
    """For an unknown command such as ``sinx``, the reading ``sin x``."""
    for known in KNOWN_COMMANDS:
        if name.startswith(known) and len(name) > len(known):
            return f"{known} {name[len(known) :]}"
    return None
