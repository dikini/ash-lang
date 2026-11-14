#!/usr/bin/env python3
"""Bounded comparison governed by credibility-assessment.md; not Ash semantics."""

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import tempfile
from typing import Callable


@dataclass(frozen=True)
class Done:
    value: object


@dataclass(frozen=True)
class Request:
    instance: tuple
    operation: str
    payload: object
    continuation: Callable


def bind(tree, function):
    if isinstance(tree, Done):
        return function(tree.value)
    return Request(
        tree.instance,
        tree.operation,
        tree.payload,
        lambda reply: bind(tree.continuation(reply), function),
    )


def perform(instance, payload=None):
    operation = {"A": "a", "B": "b"}.get(instance[0], "ask")
    return Request(instance, operation, payload, Done)


def handle(tree, instance, clause, *, deep=True, preserve_forward=True):
    if isinstance(tree, Done):
        return tree
    if tree.instance != instance:
        return Request(
            tree.instance,
            tree.operation,
            tree.payload,
            lambda reply: (handle(tree.continuation(reply), instance, clause, deep=deep,
                                  preserve_forward=preserve_forward)
                           if preserve_forward else tree.continuation(reply)),
        )

    used = False

    def consume():
        nonlocal used
        if used:
            raise RuntimeError("continuation consumed twice")
        used = True

    def resume(reply):
        consume()
        remainder = tree.continuation(reply)
        return handle(remainder, instance, clause, deep=deep,
                      preserve_forward=preserve_forward) if deep else remainder

    def discard():
        consume()
        return Done(None)

    # Clause work is outside this handler; only resume reinstalls it.
    return clause(tree.payload, resume, discard)


def finish(tree):
    if not isinstance(tree, Done):
        raise RuntimeError(f"unhandled model request: {tree.instance}")
    return tree.value


def same_value(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, tuple):
        return len(a) == len(b) and all(same_value(x, y) for x, y in zip(a, b))
    return a == b


ASK = ("Ask", ())
A = ("A", ())
B = ("B", ())
ASK_INT = ("Ask", ("Int",))
ASK_BOOL = ("Ask", ("Bool",))


def basic():
    body = bind(perform(ASK, 5), lambda value: Done(value + 1))
    return handle(
        body,
        ASK,
        lambda value, resume, discard: bind(resume(value * 2), lambda result: Done(result + 100)),
    )


def nested_same(*, deep=True):
    body = bind(
        perform(ASK, 1),
        lambda first: bind(perform(ASK, 2), lambda second: Done(first + second)),
    )
    inner = handle(
        body,
        ASK,
        lambda value, resume, discard: bind(perform(ASK, value), lambda x: resume(x + 1)),
        deep=deep,
    )
    return handle(inner, ASK, lambda value, resume, discard: resume(value + 10))


def forwarding(*, preserve_forward=True):
    body = bind(perform(A, 1), lambda value: perform(B, value))
    inner = handle(body, B, lambda value, resume, discard: resume(value + 100),
                   preserve_forward=preserve_forward)
    return handle(inner, A, lambda value, resume, discard: resume(value + 10))


def abandoning():
    body = bind(perform(ASK, 1), lambda value: Done(value + 1000))
    return handle(body, ASK, lambda value, resume, discard: bind(discard(), lambda _: Done(value + 7)))


def reply_answer():
    body = bind(perform(ASK), lambda value: Done(value == 42))
    return handle(body, ASK, lambda value, resume, discard: resume(42))


def exact_instances():
    body = bind(perform(ASK_INT), lambda x: bind(perform(ASK_BOOL), lambda y: Done((x, y))))
    inner = handle(body, ASK_INT, lambda value, resume, discard: resume(1))
    return handle(inner, ASK_BOOL, lambda value, resume, discard: resume(True))


def same_row_functions():
    def call(function):
        body = bind(function(), lambda value: Done(value + 1))
        return handle(body, ASK, lambda value, resume, discard: bind(discard(), lambda _: Done(42)))

    return bind(call(lambda: Done(1)), lambda left: bind(call(lambda: perform(ASK)),
                                                         lambda right: Done((left, right))))


def ash_blocks(path):
    return re.findall(r"```ash\n(.*?)\n```", path.read_text(), re.DOTALL)


def main():
    root = Path(__file__).resolve().parents[3]
    ash = root / "target/debug/ash"
    note = ash_blocks(root / "docs/design/DN-0064-logical-account-of-ash-effects.md")
    six = ash_blocks(root / "docs/design/effects-logic/correspondence.md")
    cases = [
        ("request and resumed answer", basic, 111, "111 : Int", note[0], None),
        ("same instance and deep resume", nested_same, 25, "25 : Int", note[1], None),
        ("forwarding", forwarding, 111, "111 : Int", note[2], None),
        ("resource-free discard", abandoning, 8, "8 : Int", note[3], None),
        ("distinct reply and answer", reply_answer, True, "true : Bool", six[0], None),
        ("exact generic instances", exact_instances, (1, True), "(1, true) : (Int, Bool)", six[1], None),
        ("same row across modules", same_row_functions, (2, 42), "(2, 42) : (Int, Int)", six[3], six[2]),
    ]
    if not ash.is_file():
        raise SystemExit(f"Build the Ash interpreter first: {ash}")
    with tempfile.TemporaryDirectory(prefix="ash-effects-logic-") as directory:
        tmp = Path(directory)
        for name, model, expected, expected_ash, source, library in cases:
            model_result = finish(model())
            if not same_value(model_result, expected):
                raise AssertionError(f"{name}: model {model_result!r} != {expected!r}")
            (tmp / "main.ash").write_text(source + "\n")
            if library is not None:
                (tmp / "library.ash").write_text(library + "\n")
            result = subprocess.run([str(ash), str(tmp / "main.ash")], capture_output=True, text=True)
            if result.returncode != 0 or result.stdout.strip() != expected_ash:
                raise AssertionError(f"{name}: Ash exit={result.returncode}, "
                                     f"stdout={result.stdout!r}, stderr={result.stderr!r}")
            print(f"PASS {name}: {expected_ash}")

    shallow_result = finish(nested_same(deep=False))
    if shallow_result == 25:
        raise AssertionError("negative control did not distinguish shallow resume")
    print(f"PASS negative control: shallow resume gives {shallow_result}, not 25")
    try:
        finish(forwarding(preserve_forward=False))
    except RuntimeError as error:
        if "unhandled model request" not in str(error):
            raise
        print("PASS negative control: losing the crossed handler leaves B unhandled")
    else:
        raise AssertionError("negative control did not expose the lost handler")


if __name__ == "__main__":
    main()
