r"""The unit step function and the unit impulse in the input (ADR-0021 §3).

``u(t-2)`` is a product in ``5u(t-2) = 1`` and the unit step function in a Laplace
transform and in a differential equation. This module finds the second kind and turns
it into one node before letters get their meaning, so that ``u`` and ``\delta'(t)`` are
never taken for unknown functions.

A letter is read this way when

* it is ``u``, ``U``, ``H`` or ``\theta`` (step) or ``\delta`` (impulse),
* it stands in ``\mathcal{L}\{…\}``, in a differential equation for another letter, or
  the client asked for a transform,
* each time it occurs, brackets with the variable in them follow (``y'' + uy = u(t)``
  keeps its product), and
* it is not an unknown function itself (``u'' + u = 0``, ``\delta'' + \delta = 0``).

``u_{2}(t)`` is ``u(t-2)``. The names ``\mathcal{U}``, ``\operatorname{Heaviside}``,
``\operatorname{UnitStep}`` and ``\operatorname{DiracDelta}`` have no other meaning.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping
from dataclasses import dataclass, replace
from typing import Final

from incal.ir.fourier import SERIES_TASKS
from incal.ir.nodes import TRANSFORMS
from incal.ir.transforms import family, is_inverse
from incal.parse import vocab
from incal.parse.areas import functions_inside
from incal.parse.differentials import numbered_order, value_call, walk
from incal.parse.errors import Span
from incal.parse.raw import (
    RAtom,
    Raw,
    RCall,
    RDeriv,
    RGroup,
    RIndexed,
    RLetter,
    RNum,
    RPow,
    RPrime,
    RProduct,
    RRel,
    RSwitch,
    RTransform,
    RTuple,
    map_children,
    strip,
)

STEP_LETTERS: Final[dict[str, str]] = {"u": "u", "U": "U", "H": "H", "theta": "theta"}
"""The letters of the unit step function and the hint of their notation."""
STEP_NAMES: Final[dict[str, str]] = {
    vocab.SCRIPT_U: "script",
    "Heaviside": "H",
    "UnitStep": "u",
}
IMPULSE_LETTER: Final = "delta"
IMPULSE_NAMES: Final = ("DiracDelta",)
SWITCH_NAMES: Final = (*STEP_NAMES, *IMPULSE_NAMES)
"""Names that always need brackets after them."""
INDEXED: Final = ("u", vocab.SCRIPT_U, IMPULSE_LETTER)
"""``u_{a}(t)`` and ``\\delta_{a}(t)``: the place as an index."""
TIME_LETTERS: Final = ("t", "x", "tau", "z")
"""Letters that a step function depends on when nothing names its variable."""
FREQUENCY_LETTERS: Final = ("omega", "w", "xi", "k", "nu", "f", "s", "p", "q")
"""The same for the inverse Fourier transform."""
SHOWN: Final[dict[str, str]] = {"theta": "θ", "delta": "δ"}


def _has_switches(kind: str) -> bool:
    """``u(t-2)`` is a step function in the functions of transforms of this kind; in a
    Fourier transform also on the other side: ``u(\\omega+1) - u(\\omega-1)``."""
    return kind in TRANSFORMS and (not is_inverse(kind) or family(kind) == "fourier")


def _is_call(side: Raw) -> bool:
    """``f(t)`` or ``x[n]`` alone on the left of a definition"""
    whole = strip(side)
    return isinstance(whole, RProduct) and value_call(_rounded(whole)) is not None


def _rounded(side: RProduct) -> RProduct:
    last = side.factors[-1]
    if isinstance(last, RGroup) and last.bracket == "[":
        return replace(side, factors=(*side.factors[:-1], replace(last, bracket="(")))
    return side


def _in_task(task: str) -> bool:
    """Tasks in which ``u(t-2)`` is a step function"""
    return task in SERIES_TASKS or _has_switches(task)


@dataclass(frozen=True, slots=True)
class Reading:
    """A letter read as a step function or an impulse, where it first stands."""

    kind: str
    letter: str
    span: Span
    product: bool
    """The client chose the product."""


def with_switches(root: Raw, overrides: Mapping[str, str], task: str) -> tuple[Raw, list[Reading]]:
    """``root`` with a node for each unit step and impulse, and what was read."""
    finder = _Finder(root, overrides, task)
    active = _in_task(task) or finder.differential
    return finder.with_definitions(root, active), finder.found


class _Finder:
    def __init__(self, root: Raw, overrides: Mapping[str, str], task: str) -> None:
        self.overrides = overrides
        self.found: list[Reading] = []
        self.unknown = unknown_letters(root)
        others = [n for n in self.unknown if n != IMPULSE_LETTER]
        if others or _in_task(task) or any(isinstance(r, RTransform) for r in walk(root)):
            self.unknown = others  # \delta'(t) beside another function is an impulse
        self.differential = bool(self.unknown)
        self.kind = task if task in TRANSFORMS else ""
        """The transform around a place"""
        self.bare = bare_letters(root, (*STEP_LETTERS, IMPULSE_LETTER))

    def with_definitions(self, root: Raw, active: bool) -> Raw:
        r"""In ``\mathcal{L}\{f(t)\}, f(t) = u(t-2)`` the definition is read like the inside
        of the transform."""
        kinds = [r.kind for r in walk(root) if isinstance(r, RTransform)]
        if active or not isinstance(root, RTuple) or not any(map(_has_switches, kinds)):
            return self.read(root, active)
        items: list[Raw] = []
        for item in root.items:
            whole = strip(item)
            defines = isinstance(whole, RRel) and _is_call(whole.lhs)
            before = self.kind
            if defines:
                self.kind = next(k for k in kinds if _has_switches(k))
            items.append(self.read(item, defines))
            self.kind = before
        return replace(root, items=tuple(items))

    def read(self, raw: Raw, active: bool) -> Raw:
        if isinstance(raw, RTransform):
            before, self.kind = self.kind, raw.kind
            body = self.read(raw.body, _has_switches(raw.kind))
            self.kind = before
            target = None if raw.target is None else self.read(raw.target, active)
            return replace(raw, body=body, target=target)
        out = map_children(raw, lambda kid: self.read(kid, active))
        if isinstance(out, RProduct):
            return self._product(_spliced(raw, out), active)
        if isinstance(out, RCall) and isinstance(out.arg, RProduct):
            return _cut(out)
        return out

    def _product(self, raw: RProduct, active: bool) -> Raw:
        factors: list[Raw] = []
        ops: list[str] = []
        i, n = 0, len(raw.factors)
        while i < n:
            if i:
                ops.append(raw.ops[i - 1])
            joined = None
            if i + 1 < n and raw.ops[i] == "juxt":
                joined = self._joined(raw.factors[i], raw.factors[i + 1], active)
            factors.append(raw.factors[i] if joined is None else joined)
            i += 1 if joined is None else 2
        return factors[0] if len(factors) == 1 else RProduct(tuple(factors), tuple(ops), raw.span)

    def _joined(self, f: Raw, g: Raw, active: bool) -> Raw | None:
        """``u(t-2)`` or ``u(t-2)^2`` for the factors ``u`` and ``(t-2)``."""
        if isinstance(g, RPow):
            inner = self._joined(f, g.base, active)
            return None if inner is None else RPow(inner, g.exp, (f.span[0], g.span[1]))
        if not (isinstance(g, RGroup) and g.bracket in ("(", "[")):
            return None
        order, base = _order(f)
        name, index = name_and_index(base)
        if name is None:
            return None
        style = STEP_NAMES.get(name) or STEP_LETTERS.get(name)
        impulse = name == IMPULSE_LETTER or name in IMPULSE_NAMES
        if not impulse and (style is None or order):
            return None
        if index is not None and name not in INDEXED:
            return None
        span = (f.span[0], g.span[1])
        kind = "impulse" if impulse else "step"
        if name in STEP_LETTERS or name == IMPULSE_LETTER:
            if not (active and self._fits(name, g, indexed=index is not None)):
                return None
            product = self.overrides.get(f"unit-{kind}") == "product"
            if all(r.letter != name for r in self.found):
                self.found.append(Reading(kind, name, span, product))
            if product:
                return None
        return RSwitch(kind, style or "", g.inner, index, order, span)

    def _fits(self, name: str, group: RGroup, *, indexed: bool) -> bool:
        if any(n.partition("_")[0] == name for n in (*self.unknown, *self.bare)):
            return False
        letters = {r.name for r in walk(group.inner) if isinstance(r, (RLetter, RAtom))}
        usual: tuple[str, ...] = TIME_LETTERS
        if self.kind and family(self.kind) == "fourier" and is_inverse(self.kind):
            usual = (*FREQUENCY_LETTERS, "x")
            if name in ("H", "U") and isinstance(strip(group), (RLetter, RAtom)):
                return False  # H(\\omega) is a transform
        elif self.kind == "z_transform":
            usual = ("n", "k", "m", *TIME_LETTERS)
        if letters & {*self.unknown} or not letters & {*usual}:
            return False
        return not indexed or isinstance(strip(group), (RLetter, RAtom))


def _order(f: Raw) -> tuple[int, Raw]:
    """How often ``\\delta'`` or ``\\delta^{(3)}`` is differentiated, and the letter."""
    if isinstance(f, RPrime) and not f.dots:
        return f.order, f.base
    if (order := numbered_order(f)) is not None and isinstance(f, RPow):
        return order, f.base
    return 0, f


def name_and_index(raw: Raw) -> tuple[str | None, Raw | None]:
    """The letter and its index: ``u``, ``u_{2}``, ``u_{2\\pi}``."""
    if isinstance(raw, RIndexed):
        return raw.name, raw.index
    if not isinstance(raw, (RLetter, RAtom)):
        return None, None
    name, _, index = raw.name.partition("_")
    if not index:
        return name, None
    if index.isdigit():
        return name, RNum(index, raw.span)
    return name, RAtom(index, raw.span) if index in vocab.GREEK else RLetter(index, raw.span)


def unknown_letters(root: Raw) -> list[str]:
    """The letters that are differentiated somewhere in the input, or are functions under
    an integral of an equation."""
    out: list[str] = []
    for raw in walk(root):
        base: Raw | None = None
        if isinstance(raw, RPrime) or numbered_order(raw) is not None:
            assert isinstance(raw, (RPrime, RPow))
            base = strip(raw.base)
        elif isinstance(raw, RDeriv):
            base = strip(raw.operand)
            if isinstance(base, RProduct):  # \\frac{d}{dt}(y(t))
                base = base.factors[0]
        if isinstance(base, (RLetter, RAtom)) and base.name not in out:
            out.append(base.name)
    return list(dict.fromkeys([*out, *functions_inside(root)]))


def bare_letters(root: Raw, names: Collection[str]) -> list[str]:
    """The letters among ``names`` that stand somewhere without brackets after them."""
    called = set()  # identities; membership only
    for raw in walk(root):
        if isinstance(raw, RProduct):
            for i, (f, g) in enumerate(zip(raw.factors, raw.factors[1:], strict=False)):
                core = g.base if isinstance(g, RPow) else g
                if raw.ops[i] == "juxt" and isinstance(core, RGroup) and core.bracket in "([":
                    called.add(id(_order(f)[1]))
    found = [r for r in walk(root) if isinstance(r, (RLetter, RAtom)) and id(r) not in called]
    return [r.name for r in found if r.name in names]


def _cut(call: RCall) -> Raw:
    """``\\sin t u(t-2)`` is ``\\sin(t) u(t-2)`` and ``\\sin t(u(t) - u(t-2))`` is
    ``\\sin(t)(u(t) - u(t-2))``: a step function is not a part of the argument before it."""
    assert isinstance(call.arg, RProduct)
    arg = call.arg
    k = next((i for i, f in enumerate(arg.factors) if i and _switches(f, arg.factors[:i])), None)
    if k is None:
        return call
    first: Raw = arg.factors[0]
    if k > 1:
        first = RProduct(arg.factors[:k], arg.ops[: k - 1], _around(arg.factors[:k]))
    rest = arg.factors[k:]
    head = replace(call, arg=first, span=(call.span[0], first.span[1]))
    return RProduct((head, *rest), ("juxt", *arg.ops[k:]), (call.span[0], arg.span[1]))


def _switches(raw: Raw, before: tuple[Raw, ...]) -> bool:
    """A step function, or a bracket with one after something that can be an argument"""
    core = raw.base if isinstance(raw, RPow) else raw
    if isinstance(core, RGroup) and any(isinstance(r, RSwitch) for r in walk(core)):
        return any(isinstance(r, RLetter) for f in before for r in walk(f))
    return _is_switch(raw)


def _is_switch(raw: Raw) -> bool:
    return isinstance(raw, RSwitch) or (isinstance(raw, RPow) and isinstance(raw.base, RSwitch))


def _around(factors: tuple[Raw, ...]) -> Span:
    return (factors[0].span[0], factors[-1].span[1])


def _spliced(before: Raw, after: RProduct) -> RProduct:
    """The factors of a call that was cut stand in the product around it."""
    assert isinstance(before, RProduct)
    factors: list[Raw] = []
    ops: list[str] = []
    for i, (old, new) in enumerate(zip(before.factors, after.factors, strict=True)):
        if i:
            ops.append(after.ops[i - 1])
        if isinstance(old, RCall) and isinstance(new, RProduct):
            factors.extend(new.factors)
            ops.extend(new.ops)
        else:
            factors.append(new)
    return RProduct(tuple(factors), tuple(ops), after.span)


__all__ = [
    "SHOWN",
    "SWITCH_NAMES",
    "Reading",
    "bare_letters",
    "unknown_letters",
    "with_switches",
]
