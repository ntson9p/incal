"""Pattern matching for rules (docs/03 §5).

A pattern is an IR tree that may contain ``Wild`` (one expression) and, as
an operand of ``Add``/``Mul``, one ``WildSeq`` (the remaining operands).

* ``Add`` and ``Mul`` are matched **associatively–commutatively**: each
  fixed pattern operand may match any operand of the expression, and the
  ``WildSeq`` collects the rest in written order. Without a ``WildSeq`` the
  operand counts must be equal.
* Matches are enumerated in a **deterministic** order: pattern operands in
  order, each trying expression operands from left to right.
* A ``Wild`` guard sees the candidate and the bindings made so far; checks
  that need the whole match (``c`` free of ``x``) belong in the rule guard.

Optional wildcards with defaults and discrimination-tree indexing (needed for
Rubi) are planned extensions (docs/03 §5 items 3–4).
"""

from __future__ import annotations

from collections.abc import Iterator, Mapping
from typing import cast

from incal.ir.nodes import Add, Expr, Mul, Sym, Wild, WildSeq

Binding = Expr | tuple[Expr, ...]
Bindings = dict[str, Binding]


def match(
    pattern: Expr, expr: Expr, bindings: Mapping[str, Binding] | None = None
) -> Iterator[Bindings]:
    """Yield every way ``pattern`` matches ``expr``, as fresh dicts."""
    yield from _match(pattern, expr, dict(bindings or {}))


def first_match(pattern: Expr, expr: Expr) -> Bindings | None:
    """The first match or ``None``."""
    return next(match(pattern, expr), None)


def get_expr(bindings: Mapping[str, Binding], name: str) -> Expr:
    """The expression bound to a ``Wild``."""
    value = bindings[name]
    if isinstance(value, tuple):
        raise TypeError(f"{name!r} is bound to a sequence, not an expression")
    return value


def get_seq(bindings: Mapping[str, Binding], name: str) -> tuple[Expr, ...]:
    """The operands bound to a ``WildSeq``."""
    value = bindings[name]
    if not isinstance(value, tuple):
        raise TypeError(f"{name!r} is bound to an expression, not a sequence")
    return value


def _match(pattern: Expr, expr: Expr, b: Bindings) -> Iterator[Bindings]:
    if isinstance(pattern, Wild):
        if pattern.name in b:
            if b[pattern.name] == expr:
                yield b
            return
        if pattern.guard is None or pattern.guard(expr, b):
            yield {**b, pattern.name: expr}
        return
    if isinstance(pattern, WildSeq):
        raise ValueError("a WildSeq may only appear as an operand of Add or Mul")
    if pattern.head() != expr.head():
        return
    if isinstance(pattern, (Add, Mul)):
        yield from _match_ac(pattern.children(), expr.children(), b)
        return
    yield from _match_ordered(pattern.children(), expr.children(), b)


def _match_ordered(
    patterns: tuple[Expr, ...], exprs: tuple[Expr, ...], b: Bindings
) -> Iterator[Bindings]:
    if len(patterns) != len(exprs):
        return
    if not patterns:
        yield b
        return
    for b1 in _match(patterns[0], exprs[0], b):
        yield from _match_ordered(patterns[1:], exprs[1:], b1)


def _match_ac(
    patterns: tuple[Expr, ...], exprs: tuple[Expr, ...], b: Bindings
) -> Iterator[Bindings]:
    seqs = [p for p in patterns if isinstance(p, WildSeq)]
    if len(seqs) > 1:
        raise ValueError("at most one WildSeq per Add/Mul pattern")
    fixed = tuple(p for p in patterns if not isinstance(p, WildSeq))
    seq = seqs[0] if seqs else None
    if len(fixed) > len(exprs) or (seq is None and len(fixed) != len(exprs)):
        return
    for b1, used in _assign(fixed, exprs, frozenset(), b):
        rest = tuple(e for i, e in enumerate(exprs) if i not in used)
        if seq is None:
            yield b1
        elif seq.name in b1:
            if b1[seq.name] == rest:
                yield b1
        else:
            yield {**b1, seq.name: rest}


def _assign(
    fixed: tuple[Expr, ...], exprs: tuple[Expr, ...], used: frozenset[int], b: Bindings
) -> Iterator[tuple[Bindings, frozenset[int]]]:
    if not fixed:
        yield b, used
        return
    for i, e in enumerate(exprs):
        if i in used:
            continue
        for b1 in _match(fixed[0], e, b):
            yield from _assign(fixed[1:], exprs, used | {i}, b1)


def var_wild(name: str) -> Sym:
    """A ``Wild`` that matches only a symbol, for positions typed ``Sym``
    (the variable of a ``Derivative``, ``Integral`` or ``Limit`` pattern).

    Patterns are only matched, never rebuilt, so presenting the wildcard as
    a ``Sym`` to the type checker is safe.
    """
    return cast(Sym, Wild(name, lambda e, _b: isinstance(e, Sym)))
