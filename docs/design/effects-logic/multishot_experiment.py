#!/usr/bin/env python3
"""Resource-free exploration governed by multiplicity-and-witnesses.md."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from operation_tree_experiment import Done, Request, bind, finish, handle, perform


CHOOSE = ("Choose", ())
AUDIT = ("Audit", ())


def reusable_handle(tree, instance, clause):
    if isinstance(tree, Done):
        return tree
    if tree.instance != instance:
        return Request(
            tree.instance,
            tree.operation,
            tree.payload,
            lambda reply: reusable_handle(tree.continuation(reply), instance, clause),
        )

    # Each call handles the same resource-free remainder under the delimiter.
    def resume(reply):
        return reusable_handle(tree.continuation(reply), instance, clause)

    return clause(tree.payload, resume)


def two_branches(_payload, resume):
    return bind(
        resume(True),
        lambda left: bind(resume(False), lambda right: Done(left + right)),
    )


def choice_body():
    return bind(perform(CHOOSE), lambda choice: Done(1 if choice else 2))


def audited_body():
    def branch(choice):
        return bind(
            perform(AUDIT, "true" if choice else "false"),
            lambda _: Done(1 if choice else 2),
        )

    return bind(
        perform(AUDIT, "prefix"),
        lambda _: bind(perform(CHOOSE), branch),
    )


def main():
    root = Path(__file__).resolve().parents[3]
    note = root / "docs/design/effects-logic/multiplicity-and-witnesses.md"
    examples = re.findall(r"```ash\n(.*?)\n```", note.read_text(), re.DOTALL)
    if len(examples) != 1:
        raise AssertionError(f"expected one current-Ash example, found {len(examples)}")

    model_result = finish(reusable_handle(choice_body(), CHOOSE, two_branches))
    if model_result != 3:
        raise AssertionError(f"expected two-branch result 3, got {model_result!r}")
    print("PASS reusable model: two branches return 3")

    events = []

    def audit(payload, resume):
        events.append(payload)
        return resume(None)

    tree = reusable_handle(audited_body(), CHOOSE, two_branches)
    result = finish(reusable_handle(tree, AUDIT, audit))
    if result != 3 or events != ["prefix", "true", "false"]:
        raise AssertionError(f"unexpected audit result: {result!r}, {events!r}")
    print(f"PASS shared outer audit: result {result}, events {events}")

    try:
        handle(choice_body(), CHOOSE, lambda payload, resume, discard: two_branches(payload, resume))
    except RuntimeError as error:
        if str(error) != "continuation consumed twice":
            raise
        print("PASS one-shot model rejects the second resume")
    else:
        raise AssertionError("the one-shot model accepted a second resumption")

    with tempfile.TemporaryDirectory(prefix="ash-multiplicity-") as directory:
        source = Path(directory) / "choice.ash"
        source.write_text(examples[0] + "\n")
        result = subprocess.run(
            [str(root / "target/debug/ash"), "--message-format", "json", str(source)],
            capture_output=True,
            text=True,
        )
        diagnostic = json.loads(result.stdout or result.stderr)
        if result.returncode != 1 or diagnostic.get("reason") != "effect.resume-already-consumed":
            raise AssertionError(f"unexpected Ash result: {result.returncode}, {diagnostic}")
        print("PASS current Ash rejects second resume: effect.resume-already-consumed")


if __name__ == "__main__":
    main()
