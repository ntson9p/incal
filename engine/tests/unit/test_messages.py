from __future__ import annotations

import pytest

from incal.algebra.rules import registry as algebra_rules
from incal.algebra.simplify import registry as simplify_rules
from incal.algebra.values import registry as value_rules
from incal.core.rules import Context
from incal.ir.build import add, deriv, frac, mul, power, sqrt, sub, sym
from incal.ir.nodes import Derivative, Int, Neg, Root
from incal.parse.interpret import ALL_RULES, RULES
from incal.present.document import format_msg, steps_doc
from incal.present.messages import Bundle, MathValue, MessageError, load_bundle, parse_ftl
from incal.solvers.derivative import registry as derivative_rules
from incal.solvers.derivative import solve_derivative_partial, variants

x = sym("x")


def test_parse_messages_and_attributes() -> None:
    msgs = parse_ftl("# comment\nhello = Hi { $name }!\n    .title = Greeting\n\nbye = Bye\n")
    assert set(msgs) == {"hello", "hello.title", "bye"}
    assert msgs["hello"].variables() == ("name",)


def test_multiline_and_string_literals() -> None:
    msgs = parse_ftl('m = first\n    second { "{" }x{ "}" }\n')
    bundle_like = msgs["m"]
    assert bundle_like.parts == ("first\nsecond {x}",)


@pytest.mark.parametrize(
    "source",
    [
        "m = { $n ->\n    [one] one\n   *[other] many\n}\n",
        "m = { other-message }\n",
        "m = { -term }\n",
        "    .title = orphan\n",
        "not a message\n",
        "m = a\nm = b\n",
    ],
)
def test_unsupported_or_malformed_syntax_is_rejected(source: str) -> None:
    with pytest.raises(MessageError):
        parse_ftl(source)


def test_math_inside_and_outside_delimiters() -> None:
    b = Bundle("en", parse_ftl("m = rule { $f } with \\(n = { $n }\\).\n"))
    params = {"f": MathValue("x^{2}", "x^2"), "n": MathValue("3", "3")}
    assert b.format("m", params) == "rule \\(x^{2}\\) with \\(n = 3\\)."
    assert b.format("m", params, text=True) == "rule x^2 with n = 3."
    with pytest.raises(MessageError):
        b.format("m", {"f": MathValue("x", "x")})
    with pytest.raises(MessageError):
        b.format("missing", {})


def test_english_bundle_loads() -> None:
    bundle = load_bundle("en")
    assert bundle.has("diff-power") and bundle.has("diff-power.title")
    with pytest.raises(MessageError):
        load_bundle("xx")


def test_every_rule_has_its_messages() -> None:
    bundle = load_bundle("en")
    keys = [*algebra_rules.messages(), *simplify_rules.messages(), *value_rules.messages()]
    keys += [*derivative_rules.messages(), *variants.registry.messages(), *variants.MESSAGES]
    keys += ["core-subproblem", "core-combine", "core-gap", "simplify", "evaluate"]
    keys += ["core-check", "core-check-reorder", "core-check-integrand"]
    keys += ["core-check-common-denominator"]
    missing = [k for key in keys for k in (key, f"{key}.title") if not bundle.has(k)]
    assert not missing


def test_every_step_of_a_problem_set_renders() -> None:
    """Formatting raises if a message needs a parameter the rule does not
    supply, so rendering all steps checks parameters too."""
    bundle = load_bundle("en")
    problems = [
        deriv(add(mul(Int(3), power(x, 2)), mul(Int(5), x), Neg(Int(7))), x),
        deriv(frac(Int(3), power(x, 2)), x),
        deriv(frac(power(x, 2), Int(2)), x),
        deriv(sqrt(x), x),
        deriv(Neg(power(x, 4)), x),
        Derivative(sub(power(x, 3), x), x, 2),
        deriv(Root(x, Int(4)), x),
        deriv(power(x, 0), x),
        deriv(Int(3), x),
    ]
    rendered = 0
    for p in problems:
        d = solve_derivative_partial(p, Context(variable=x))
        docs = steps_doc(d.steps, bundle)
        rendered += len(docs)
        for top in d.steps:
            for s in top.walk():
                assert format_msg(bundle, s.title)
                if s.explanation is not None:
                    assert format_msg(bundle, s.explanation, text=True)
    assert rendered >= len(problems)


def test_every_routing_message_exists() -> None:
    bundle = load_bundle("en")
    keys = [
        "route-unknown-task",
        "route-unsupported",
        "route-ambiguous-variable",
        "route-point-form",
        "route-line-needs-point",
        "route-point-not-on-curve",
        "route-implicit-needs-equation",
        "route-implicit-variables",
        "assume-explicit-function",
    ]
    assert all(bundle.format(k, {}) for k in keys)


def test_every_parser_assumption_has_a_message() -> None:
    bundle = load_bundle("en")
    sample = {
        "fn": "sin",
        "inverse": "arcsin",
        "written": "1/2x",
        "whole": "3",
        "numerator": "1",
        "denominator": "2",
        "var": "t",
        "list": "1,5",
        "decimal": "1.5",
        "argument": "x-1",
    }
    assert set(RULES) <= set(ALL_RULES)
    for rule in ALL_RULES:
        for key in rule.message_keys():
            assert bundle.has(key), key
            needed = bundle.messages[key].variables()
            assert bundle.format(key, {k: sample[k] for k in needed})
