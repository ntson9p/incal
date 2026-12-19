"""The command vocabulary of the parser.

Tuples and dicts (not sets) wherever order could reach an output, so that
error messages and suggestions are deterministic.
"""

from __future__ import annotations

from incal.ir.nodes import KNOWN_FUNCTIONS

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

FUNCTIONS: frozenset[str] = KNOWN_FUNCTIONS | {"lg"}
"""Function names: ``\\sin`` … and ``\\operatorname{…}`` of a known name.
``\\lg`` is base-10 log."""

MULTIPLY: tuple[str, ...] = ("cdot", "times")

FACTOR_COMMANDS: tuple[str, ...] = ("frac", "sqrt", "lvert")
"""Commands that start an operand (besides atoms and functions)."""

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

# -- friendly errors --------------------------------------------------------
UNSUPPORTED: dict[str, str] = {
    "int": "Integrals come in a later version.",
    "iint": "Integrals come in a later version.",
    "iiint": "Integrals come in a later version.",
    "oint": "Integrals come in a later version.",
    "sum": "Sums come in a later version.",
    "prod": "Products come in a later version.",
    "lim": "Limits come in a later version.",
    "partial": "Partial derivatives come in a later version.",
    "le": "Inequalities come in a later version.",
    "leq": "Inequalities come in a later version.",
    "ge": "Inequalities come in a later version.",
    "geq": "Inequalities come in a later version.",
    "lt": "Inequalities come in a later version.",
    "gt": "Inequalities come in a later version.",
    "ne": "Inequalities come in a later version.",
    "neq": "Inequalities come in a later version.",
    "approx": "",
    "to": "",
    "rightarrow": "",
    "pm": "",
    "mp": "",
    "div": "Write division as `\\frac{a}{b}`.",
    "over": "Write division as `\\frac{a}{b}`.",
    "{": "Sets come in a later version.",
    "}": "Sets come in a later version.",
    "|": "Norms come in a later version.",
    "\\": "Write one expression on one line.",
    "text": "",
    "begin": "Matrices and systems come in a later version.",
    "end": "Matrices and systems come in a later version.",
    "binom": "",
    "choose": "",
    "langle": "",
    "rangle": "",
    "lfloor": "",
    "rfloor": "",
    "lceil": "",
    "rceil": "",
    "Vert": "Norms come in a later version.",
    "lVert": "Norms come in a later version.",
    "rVert": "Norms come in a later version.",
    "prime": "",
    "vec": "",
    "overline": "",
    "bar": "",
    "hat": "",
    "dot": "",
    "ddot": "",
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
            "Pi",
            "Sigma",
            "Upsilon",
            "Phi",
            "Psi",
            "Omega",
        )
    },
}
"""Known LaTeX commands outside the Phase 0 subset, with an optional hint."""

CHAR_ERRORS: dict[str, tuple[str, str]] = {
    "!": ("parse-unsupported", "Factorials (`!`) are not supported yet."),
    "'": (
        "parse-unsupported",
        "Primes such as `f'(x)` are not supported yet; write `\\frac{d}{dx}` "
        "in front of the expression.",
    ),
    "<": ("parse-unsupported", "Inequalities are not supported yet."),
    ">": ("parse-unsupported", "Inequalities are not supported yet."),
    ",": (
        "parse-unsupported",
        "Commas are not supported yet; write decimals with a point, as in `2.5`.",
    ),
    "/": ("parse-unsupported", "Division with `/` is not supported yet; write `\\frac{a}{b}`."),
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
    sorted(ATOMS | FUNCTIONS | {"frac", "sqrt", "cdot", "times"}, key=lambda s: (-len(s), s))
)
"""Longest first: used to suggest ``\\sin x`` for ``\\sinx``."""


def split_suggestion(name: str) -> str | None:
    """For an unknown command such as ``sinx``, the reading ``sin x``."""
    for known in KNOWN_COMMANDS:
        if name.startswith(known) and len(name) > len(known):
            return f"{known} {name[len(known) :]}"
    return None
