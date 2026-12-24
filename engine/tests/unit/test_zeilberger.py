r"""Zeilberger's algorithm (P5.7): polynomials in several letters against SymPy,
terms made of factorials, and the certificates, whose recurrences are compared
with published ones and whose identity is worked out by SymPy."""

from __future__ import annotations

import random
from collections.abc import Iterator
from dataclasses import replace
from fractions import Fraction
from functools import reduce
from itertools import pairwise

import pytest
import sympy
from sums_by_adding import VALUES, added, expression

from incal.algebra import mpoly
from incal.algebra.hypergeometric import NotProperError, read_term, standard
from incal.algebra.hypergeometric import expression as written
from incal.algebra.mpoly import MPoly
from incal.algebra.zeilberger import Certificate, K, N, TooLongError, find
from incal.ir.nodes import Domain, Expr, Sum, Sym
from incal.ir.subst import free_letters, substitute
from incal.oracle.sympy_adapter import to_sympy
from incal.parse import parse_latex
from incal.verify.telescoping import holds

X, Y, Z = sympy.symbols("x y z")


# -- polynomials -----------------------------------------------------------------------------------
def random_polynomials(seed: int, count: int) -> Iterator[MPoly]:
    rng = random.Random(seed)
    for _ in range(count):
        out: MPoly = {}
        for _ in range(rng.randint(1, 4)):
            powers = tuple(rng.randint(0, 2) for _ in range(3))
            c = Fraction(rng.choice([-5, -3, -2, -1, 1, 2, 4]), rng.choice([1, 1, 2, 3]))
            out = mpoly.plus(out, {powers: c})
        if out:
            yield out


def in_sympy(p: MPoly) -> sympy.Expr:
    return sympy.Add(
        *(
            sympy.Rational(c.numerator, c.denominator) * X**a * Y**b * Z**d
            for (a, b, d), c in p.items()
        )
    )


def test_polynomials_against_sympy() -> None:
    ps = list(random_polynomials(5, 40))
    for p, q, r in zip(ps, ps[1:], ps[2:], strict=False):
        u, v, w = map(in_sympy, (p, q, r))
        assert sympy.expand(in_sympy(mpoly.product(p, q)) - u * v) == 0
        assert sympy.expand(in_sympy(mpoly.plus(p, q, -2)) - u + 2 * v) == 0
        assert sympy.expand(in_sympy(mpoly.shifted(p, 1, 3)) - u.subs(Y, Y + 3)) == 0
        assert mpoly.quotient(mpoly.product(p, q), q) == p
        # the greatest common divisor, up to a number
        found = in_sympy(mpoly.gcd(mpoly.product(p, r), mpoly.product(q, r)))
        known = sympy.gcd(sympy.expand(u * w), sympy.expand(v * w))
        assert sympy.simplify(found / known).is_number, (u, v, w)


def test_common_divisors_of_long_polynomials() -> None:
    ps = list(random_polynomials(8, 60))
    parts = [reduce(mpoly.product, ps[i : i + 5]) for i in range(0, 55, 5)]
    for a, b in pairwise(parts):  # nothing in common, but very long rests
        p, q = mpoly.plus(a, mpoly.constant(1, 3)), mpoly.plus(b, mpoly.constant(3, 3))
        assert sympy.gcd(sympy.expand(in_sympy(p)), sympy.expand(in_sympy(q))).is_number
        assert mpoly.gcd(p, q) == mpoly.constant(1, 3)
    for a, b, r in zip(ps[::2], ps[1::2], ps[20:], strict=False):
        p, q = mpoly.product(a, r), mpoly.product(b, r)
        known = sympy.gcd(sympy.expand(in_sympy(p)), sympy.expand(in_sympy(q)))
        assert sympy.cancel(in_sympy(mpoly.gcd(p, q)) / known).is_number, r


def test_a_limit_for_common_divisors() -> None:
    p, q, r = (reduce(mpoly.product, random_polynomials(i, 4)) for i in (1, 2, 3))
    p, q = mpoly.product(p, r), mpoly.product(q, r)
    with pytest.raises(TooLongError):
        mpoly.gcd(p, q, [50])


def test_a_division_with_a_rest() -> None:
    x, one = mpoly.letter(0, 3), mpoly.constant(1, 3)
    assert mpoly.quotient(mpoly.plus(mpoly.product(x, x), one), mpoly.plus(x, one)) is None


# -- terms -----------------------------------------------------------------------------------------
def letters_of(s: Expr) -> tuple[Sym, ...]:
    assert isinstance(s, Sum)
    n = next(x for x in s.upper.free_symbols())
    others = sorted(free_letters(s) - {n, s.var}, key=lambda x: x.name)
    return (s.var, n, *others)


def summed(term: str) -> Sum:
    s = parse_latex(rf"\sum_{{k=0}}^{{n}} {term}").expr
    assert isinstance(s, Sum)
    return s


TERMS = [
    r"\binom{n}{k}",
    r"\binom{n}{k}^3",
    r"\binom{2k}{k}\binom{2n-2k}{n-k}",
    r"(-1)^k\binom{n}{k}\frac{1}{2k+1}",
    r"\binom{n+k}{k}2^{-k}",
    r"\frac{(-1)^k(2k)!}{4^k(k!)^2(2k-1)}",
    r"\frac{1}{\binom{n}{k}}",
    r"\binom{n}{k}\binom{n+k}{k}x^k",
    r"(k^2+n)\binom{n-k}{k}(-3)^{n-k}",
    r"\binom{n}{k}\frac{1}{x+k}",
    r"\binom{a}{k}\binom{b}{n-k}",
    r"\frac{k\cdot k!}{(n+k+1)!}",
]


@pytest.mark.parametrize("term", TERMS)
def test_a_term_has_the_values_of_its_expression(term: str) -> None:
    s = summed(term)
    letters = letters_of(s)
    t = read_term(s.expr, letters)
    problem = to_sympy(s.expr)
    others = {
        x.name: sympy.Integer(6 + i) if x.domain is Domain.INTEGER else VALUES[x.name]
        for i, x in enumerate(letters[2:])
    }
    for form in (t, standard(t), t.moved(N, 2), t.moved(K, 1)):
        by_n, by_k = (2 if form == t.moved(N, 2) else 0), (1 if form == t.moved(K, 1) else 0)
        back = to_sympy(written(form))
        for n in range(1, 6):
            for k in range(n + 1 - by_k):
                env = {**others, "n": sympy.Integer(n), "k": sympy.Integer(k)}
                moved = {**env, "n": sympy.Integer(n + by_n), "k": sympy.Integer(k + by_k)}
                known = added(problem, moved)
                at = {x: Fraction(int(env[x.name].p), int(env[x.name].q)) for x in letters}
                own = form.value(at)
                assert own is not None
                assert sympy.Rational(own.numerator, own.denominator) == known
                assert sympy.simplify(added(back, env) - known) == 0


@pytest.mark.parametrize(
    "term",
    [
        r"\sqrt{k}\binom{n}{k}",
        r"\binom{n}{k}k^n",
        r"2^{k^2}",
        r"\sin(k)\binom{n}{k}",
        r"\binom{nk}{k}",
        r"\frac{1}{k^2+n^2+1}",
    ],
)
def test_terms_of_another_kind(term: str) -> None:
    s = summed(term)
    with pytest.raises(NotProperError):
        read_term(s.expr, letters_of(s))


# -- recurrences and their certificates ------------------------------------------------------------
def certificate_of(term: str, order: int) -> Certificate:
    s = summed(term)
    for j in range(order):
        assert find(read_term(s.expr, letters_of(s)), j) is None
    found = find(read_term(s.expr, letters_of(s)), order)
    assert found is not None
    return found


def in_n(p: MPoly) -> sympy.Expr:
    n, x = sympy.symbols("n x")
    return sympy.Add(
        *(
            sympy.Rational(c.numerator, c.denominator)
            * n ** m[N]
            * (x ** m[2] if len(m) > 2 else 1)
            for m, c in p.items()
        )
    )


PUBLISHED = [
    # Franel: (n+1)^2 a_{n+1} = (7n^2+7n+2) a_n + 8n^2 a_{n-1}
    (r"\binom{n}{k}^3", ["(n+1)^2", "-(7n^2+7n+2)", "-8n^2"]),
    # Apéry, for ζ(2): (n+1)^2 u_{n+1} = (11n^2+11n+3) u_n + n^2 u_{n-1}
    (r"\binom{n}{k}^2\binom{n+k}{k}", ["(n+1)^2", "-(11n^2+11n+3)", "-n^2"]),
    # Apéry, for ζ(3): (n+1)^3 u_{n+1} = (34n^3+51n^2+27n+5) u_n - n^3 u_{n-1}
    (
        r"\binom{n}{k}^2\binom{n+k}{k}^2",
        ["(n+1)^3", "-(34n^3+51n^2+27n+5)", "n^3"],
    ),
    # Delannoy: (n+1) D_{n+1} = 3(2n+1) D_n - n D_{n-1}
    (r"\binom{n}{k}\binom{n+k}{k}", ["n+1", "-3(2n+1)", "n"]),
    # Bonnet, for the polynomials of Legendre: (n+1) P_{n+1} = (2n+1) x P_n - n P_{n-1}
    (
        r"\binom{n}{k}\binom{n+k}{k}\left(\frac{x-1}{2}\right)^k",
        ["n+1", "-(2n+1)x", "n"],
    ),
]


@pytest.mark.parametrize(("term", "published"), PUBLISHED)
def test_published_recurrences(term: str, published: list[str]) -> None:
    found = [in_n(c) for c in certificate_of(term, 2).coefficients]
    n = sympy.Symbol("n")
    # the published ones start at n - 1
    known = [
        expression(c)
        .subs({s: sympy.Symbol(s.name) for s in expression(c).free_symbols})
        .subs(n, n + 1)
        for c in reversed(published)
    ]
    quotients = {sympy.cancel(a / b) for a, b in zip(found, known, strict=True)}
    assert len(quotients) == 1


CERTIFICATES = [
    (r"\binom{n}{k}", 1),
    (r"\binom{n}{k}^2", 1),
    (r"\binom{2k}{k}\binom{2n-2k}{n-k}", 1),
    (r"(-1)^k\binom{n}{k}\frac{1}{2k+1}", 1),
    (r"(-1)^k\binom{n}{k}\frac{1}{x+k}", 1),
    (r"\binom{a}{k}\binom{b}{n-k}", 1),
    (r"\binom{n}{k}^3", 2),
    (r"\binom{n}{k}^2\binom{n+k}{k}^2", 2),
    (r"\binom{n}{k}\binom{n+k}{k}x^k", 2),
    (r"\frac{1}{\binom{n}{k}}", 1),
    (r"\binom{n}{k}^4", 2),
]


@pytest.mark.parametrize(("term", "order"), CERTIFICATES)
def test_certificates_worked_out_by_sympy(term: str, order: int) -> None:
    c = certificate_of(term, order)
    assert holds(c)
    f, g = to_sympy(summed(term).expr), to_sympy(written(c.right))

    def value(e: sympy.Expr, n: int, k: int) -> sympy.Expr:
        return added(e, {**VALUES, "n": sympy.Integer(n), "k": sympy.Integer(k)})

    tried = 0
    for n in range(3, 8):
        for k in range(1, n - 1):
            at = [
                VALUES[x.name] if x.name in VALUES else {"n": n, "k": k}[x.name]
                for x in c.term.letters
            ]
            fronts = [
                sympy.Add(
                    *(
                        sympy.Rational(v.numerator, v.denominator)
                        * sympy.Mul(*(sympy.sympify(b) ** e for b, e in zip(at, m, strict=True)))
                        for m, v in p.items()
                    )
                )
                for p in c.coefficients
            ]
            left = sum(a * value(f, n + j, k) for j, a in enumerate(fronts))
            assert sympy.nsimplify(left - value(g, n, k + 1) + value(g, n, k)) == 0
            tried += 1
    assert tried >= 10


@pytest.mark.parametrize(("term", "order"), CERTIFICATES)
def test_a_changed_certificate_does_not_hold(term: str, order: int) -> None:
    c = certificate_of(term, order)
    one = mpoly.constant(1, c.term.size)
    changed = [
        replace(c, coefficients=(*c.coefficients[:i], mpoly.plus(p, one), *c.coefficients[i + 1 :]))
        for i, p in enumerate(c.coefficients)
    ]
    changed.append(replace(c, top=mpoly.plus(c.top, one)))
    changed.append(replace(c, top=mpoly.scaled(c.top, 2)))
    changed.append(replace(c, term=c.term.moved(K, 1)))
    assert not any(holds(x) for x in changed)


def test_the_search_has_a_limit() -> None:
    s = summed(r"\binom{n}{k}^6")
    t = read_term(s.expr, letters_of(s))
    with pytest.raises(TooLongError):
        for j in range(5):
            find(t, j, [20_000])


def test_whole_letters_are_told_from_real_ones() -> None:
    """``\\binom{x}{2} \\binom{3}{2}`` for ``x = 1/2``, where ``x`` may be any number."""
    s = summed(r"\binom{x}{k}\binom{n}{k}")
    k, n, whole = letters_of(s)
    x = Sym("x")
    at = {k: Fraction(2), n: Fraction(3)}
    t = read_term(substitute(s.expr, {whole: x}), (k, n, x))
    known = sympy.binomial(sympy.Rational(1, 2), 2) * sympy.binomial(3, 2)
    assert t.value({**at, x: Fraction(1, 2)}) == Fraction(int(known.p), int(known.q))
    assert read_term(s.expr, (k, n, whole)).value({**at, whole: Fraction(1, 2)}) is None
