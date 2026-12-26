"""The phrases of claims (ADR-0018 §3).

A claim is a statement about the problem's function with a fixed meaning
(``Claim(kind, items)`` in :mod:`incal.ir.nodes`). This table gives each
kind its words, in English like the connectives ``\\text{ or }``
(ADR-0017 §1); the LaTeX and text printers write them, and the corpus
checks split answers on them. The table has no other use: a phrase is
never parsed into a claim, except the inputs ``about`` (ADR-0018 §2),
``from_right`` and ``from_left`` (ADR-0019 §3).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final, Literal

type Layout = Literal["label", "subject", "relation", "words", "expansion", "side"]


@dataclass(frozen=True, slots=True)
class Phrase:
    """The words of a claim kind.

    ``label``: the label, then the items separated by commas
    (``vertical asymptotes: x = -1, x = 1``); ``one`` and ``many`` are the
    label for one item and for several. ``subject``: the one item, then
    ``one`` (``f is odd``). ``relation``: the two items with ``one`` between
    them (``L \\equiv R``, LaTeX only). ``words``: ``one`` alone, for a claim
    without items (``diverges``). ``expansion``: the items joined by ``=``,
    with dots after the last (``f = 1 + x + \\cdots``). ``side``: a letter and
    a number with ``one``, the side from which it comes close (``x = 0^{+}``).
    ``none``: the words
    for a claim that lists nothing (``no vertical asymptotes``).
    """

    layout: Layout
    one: str
    many: str = ""
    none: str = ""

    def label(self, count: int) -> str:
        """The label for ``count`` items."""
        return self.one if count == 1 or not self.many else self.many


def _listed(one: str, many: str, none: str) -> Phrase:
    return Phrase("label", one, many, none)


PHRASES: Final[dict[str, Phrase]] = {
    # the last piece of a function in pieces (ADR-0021)
    "otherwise": Phrase("words", "otherwise"),
    # a letter in a Fourier series (ADR-0022)
    "not_whole": Phrase("subject", " is not a whole number"),
    # parity and period
    "even": Phrase("subject", " is even"),
    "odd": Phrase("subject", " is odd"),
    "neither": Phrase("subject", " is neither even nor odd"),
    "period": _listed("period: ", "", "not periodic"),
    # intercepts and asymptotes
    "x_intercepts": _listed("x-intercept: ", "x-intercepts: ", "no x-intercepts"),
    "y_intercept": _listed("y-intercept: ", "", "no y-intercept"),
    "vertical_asymptotes": _listed(
        "vertical asymptote: ", "vertical asymptotes: ", "no vertical asymptotes"
    ),
    "horizontal_asymptotes": _listed(
        "horizontal asymptote: ", "horizontal asymptotes: ", "no horizontal asymptotes"
    ),
    "slant_asymptotes": _listed("slant asymptote: ", "slant asymptotes: ", "no slant asymptotes"),
    # intervals: listed with commas, never joined into a union
    "increasing": _listed("increasing on ", "", "increasing on no interval"),
    "decreasing": _listed("decreasing on ", "", "decreasing on no interval"),
    "constant": _listed("constant on ", "", "constant on no interval"),
    "concave_up": _listed("concave up on ", "", "concave up on no interval"),
    "concave_down": _listed("concave down on ", "", "concave down on no interval"),
    # points
    "local_max": _listed("local maximum: ", "local maxima: ", "no local maximum"),
    "local_min": _listed("local minimum: ", "local minima: ", "no local minimum"),
    "saddle": _listed("saddle point: ", "saddle points: ", "no saddle points"),
    "inflection_points": _listed(
        "inflection point: ", "inflection points: ", "no inflection points"
    ),
    "maximum": _listed("maximum: ", "", "no maximum"),
    "minimum": _listed("minimum: ", "", "no minimum"),
    # identities
    "identity": Phrase("relation", "\\equiv"),
    "not_identity": Phrase("relation", "\\not\\equiv"),
    "counterexample": _listed("counterexample: ", "", ""),
    # convergence of a series of numbers (ADR-0019 §5)
    "converges": Phrase("words", "converges"),
    "converges_absolutely": Phrase("words", "converges absolutely"),
    "converges_conditionally": Phrase("words", "converges conditionally"),
    "diverges": Phrase("words", "diverges"),
    # where a power series converges: "for" a statement, "for all" x, "only for" x = 0
    "converges_for": _listed("converges for ", "", ""),
    "converges_everywhere": _listed("converges for all ", "", ""),
    "converges_only": _listed("converges only for ", "", ""),
    "radius": _listed("radius of convergence: ", "", ""),
    # expansions: the function, its series (if known) and its first terms
    "expansion": Phrase("expansion", " + \\cdots"),
    "valid_for": _listed("for ", "", ""),
    "valid_everywhere": _listed("for all ", "", ""),
    # an input: the axis of a volume of revolution
    "about": _listed("about ", "", ""),
    # an input: the point of an expansion with a side, x = 0^+ (ADR-0019 §3)
    "from_right": Phrase("side", "+"),
    "from_left": Phrase("side", "-"),
}
"""Every claim kind and its words."""

RELATION_TEXT: Final = {"identity": "≡", "not_identity": "≢"}
"""The relation signs of ``identity`` and ``not_identity`` in plain text."""

PARTS_LATEX: Final = ";\\ "
"""Between the parts of an answer (a tuple with the hint ``parts``)."""
PARTS_TEXT: Final = "; "
