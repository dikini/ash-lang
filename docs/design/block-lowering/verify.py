#!/usr/bin/env python3
"""Check the DN-0071 references and optional validated-Core lowerings."""

import argparse
import ctypes as c
import hashlib
import json
import os
from functools import partial
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CASES = json.loads((HERE / "cases.json").read_text())


def ash_bool(value):
    return "true" if value else "false"


def ash_tuple(fields):
    return "(" + ", ".join(fields) + ")"


def ash_list(prefix, tail):
    for bit in reversed(prefix):
        tail = f"Cons({ash_bool(bit)}, {tail})"
    return tail


def fold_source():
    worker = (HERE / "fold.ash").read_text()
    helpers, bindings, calls = [], [], []
    for case in CASES["fold"]:
        name = case["name"]
        tail = case.get("tail", "Nil")
        repeat = case.get("repeat", 1)
        if repeat != 1:
            helpers.append(
                f"repeat_{name} : (Int, Int, Flags) -> Flags\n"
                f"repeat_{name} (n, end, xs) = match n == end {{\n"
                "    true => xs\n"
                f"    false => repeat_{name} (n + 1, end, {ash_list(case['prefix'], 'xs')})\n"
                "}\n"
            )
            expression = f"repeat_{name} (0, {repeat}, {tail})"
        else:
            expression = ash_list(case["prefix"], tail)
        bindings.append(f"    let {name} = {expression}\n")
        calls.extend(f"fold ({ash_bool(seed)}, {name})" for seed in (False, True))
    signature = ash_tuple(["Bool"] * len(calls))
    return worker + "\n" + "\n".join(helpers) + (
        f"\nmain : Unit -> {signature}\nmain () = {{\n"
        + "".join(bindings)
        + f"    {ash_tuple(calls)}\n}}\n"
    )


def expected_fold():
    return ash_tuple(ash_bool(value) for case in CASES["fold"] for value in case["expected"])


def reference_source(worker, result_type, calls):
    return (HERE / f"{worker}.ash").read_text() + (
        f"\nmain : Unit -> {ash_tuple([result_type] * len(calls))}\n"
        "main () = (\n    " + ",\n    ".join(calls) + "\n)\n"
    )


def word(value):
    # The fixture uses unsigned source literals and admits the required I32
    # range through machine arithmetic, including the signed minimum.
    return f"word {value}" if value >= 0 else f"negative (word {-value - 1})"


def reference_ash(ash, directory):
    fixtures = [
        ("fold", fold_source(), expected_fold()),
        (
            "chain",
            reference_source(
                "chain", "M.I32Arithmetic",
                [f"chain {ash_tuple(map(word, case['inputs']))}" for case in CASES["chain"]],
            ),
            ash_tuple(
                "I32Unrepresentable" if case["expected"] is None else f"I32Value({case['expected']})"
                for case in CASES["chain"]
            ),
        ),
        (
            "handler",
            reference_source(
                "handler", "Bool",
                [f"dispatch {ash_tuple(map(ash_bool, row[:3]))}" for row in CASES["handler"]],
            ),
            ash_tuple(ash_bool(row[3]) for row in CASES["handler"]),
        ),
    ]
    for name, source, expected in fixtures:
        path = directory / f"{name}.ash"
        path.write_text(source)
        check_ash(ash, path, expected)
    for control in CASES["core_controls"]:
        path = ROOT / control["path"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == control["sha256"], path
        if "expected" in control:
            check_ash(ash, path, control["expected"])


def check_ash(ash, path, expected):
    result = subprocess.check_output(
        [ash, "--root", f"std={ROOT / 'libraries/std'}", path], text=True
    ).strip()
    observed = result.split(" : ", 1)[0]
    assert observed == expected, (path, observed, expected)
    print(f"Core {path.name}: {observed}", flush=True)


class Cons(c.Structure):
    _fields_ = [("bit", c.c_uint8), ("rest", c.c_void_p)]


def check_native_fold(library):
    fold = library.test_fold
    fold.argtypes = [c.c_int, c.c_void_p]
    heads = {}
    backing = []
    for case in CASES["fold"]:
        head = heads[case["tail"]] if "tail" in case else None
        for bit in reversed(case["prefix"] * case.get("repeat", 1)):
            cell = Cons(bit, head)
            backing.append(cell)
            head = c.addressof(cell)
        heads[case["name"]] = head
        for seed, expected in enumerate(case["expected"]):
            assert fold(seed, head) == expected, (case["name"], seed)


def check_native_chain(library, observed=False):
    chain = library.test_chain
    chain.argtypes = [c.c_int] * 3 + [c.POINTER(c.c_int)]
    if observed:
        chain.argtypes += [c.POINTER(c.c_uint8)]
    for case in CASES["chain"]:
        a, b, factor = case["inputs"]
        expected = case["expected"]
        value = c.c_int()
        args = [a, b, factor, c.byref(value)]
        if observed:
            entered = (c.c_uint8 * 2)()
            args.append(entered)
        assert chain(*args) == (expected is not None), (a, b, factor)
        assert value.value == (0 if expected is None else expected), (a, b, factor)
        if observed:
            assert list(entered) == [1, int(case["multiply"])], (a, b, factor)


def check_dispatch(dispatch, control=None):
    dispatch.argtypes = [c.c_int] * 3
    for *inputs, expected in CASES["handler"]:
        if control is not None:
            expected = control(*inputs)
        assert dispatch(*inputs) == expected, inputs


def check_native_reference(library):
    check_native_fold(library)
    check_native_chain(library)
    check_dispatch(library.test_dispatch)
    check_dispatch(library.test_dispatch_calls)


def run_native(source, directory, tools, check):
    llvm = directory / "workers.ll"
    llvm.write_text(source)
    bitcode = directory / "workers.bc"
    subprocess.run([tools.llvm_as, llvm, "-o", bitcode], check=True)
    subprocess.run([tools.opt, "-passes=verify", "-disable-output", bitcode], check=True)
    for level in ("O0", "O2"):
        image = directory / f"workers-{level}.so"
        subprocess.run(
            [tools.clang, f"--target={CASES['target']}", f"-{level}", "-Werror",
             "-shared", "-fPIC", llvm, "-o", image],
            check=True,
        )
        check(c.CDLL(str(image)))
        print(f"Native {level}: all pinned inputs agree", flush=True)


def lower_worker(directory, name, test):
    entry = directory / f"{name}.ash"
    environment = dict(os.environ, ASH_DN0071_ENTRY=str(entry))
    subprocess.run(
        ["cargo", "test", "--lib", "--offline", "--locked", f"dn0071::checks::{test}",
         "--", "--exact", "--ignored", "--nocapture"],
        cwd=ROOT,
        env=environment,
        check=True,
    )
    return entry


def lower_fold(directory, tools):
    entry = lower_worker(directory, "fold", "boolean_fold")
    native = directory / "lowered-fold"
    native.mkdir()
    source = entry.with_suffix(".lowered.ll").read_text()
    print("Checking Boolean fold LLVM emitted from validated Core", flush=True)
    run_native(source + "\n" + (HERE / "fold-abi.ll").read_text(), native, tools, check_native_fold)


def lower_chain(directory, tools):
    entry = lower_worker(directory, "chain", "checked_chain")
    for observed, name, suffix, adapter in (
        (False, "lowered-chain", ".lowered.ll", "chain-abi.ll"),
        (True, "observed-chain", ".observed.ll", "chain-observed-abi.ll"),
    ):
        native = directory / name
        native.mkdir()
        source = entry.with_suffix(suffix).read_text()
        print(f"Checking {name} LLVM emitted from validated Core", flush=True)
        run_native(source + "\n" + (HERE / adapter).read_text(), native, tools,
                   partial(check_native_chain, observed=observed))


def lower_handler(directory, tools):
    entry = lower_worker(directory, "handler", "fixed_handler")
    for name, suffix, control in (
        ("ordinary-handler", ".lowered.ll", None),
        ("local-handler", ".local.ll", None),
        ("non-tail-handler", ".non_tail.ll", lambda accept, _payload, mask: accept and mask),
        ("escaping-handler", ".escaping.ll", lambda _accept, payload, mask: payload ^ mask),
    ):
        native = directory / name
        native.mkdir()
        source = entry.with_suffix(suffix).read_text()
        if suffix == ".local.ll":
            adapter, symbol = "reference-abi.ll", "test_dispatch"
        else:
            adapter, symbol = "handler-abi.ll", "test_dispatch_calls"
        print(f"Checking {name} LLVM", flush=True)
        run_native(source + "\n" + (HERE / adapter).read_text(), native, tools,
                   lambda library: check_dispatch(getattr(library, symbol), control))


def main():
    if not __debug__:
        raise SystemExit("DN-0071 verification requires Python assertions")

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ash", type=Path, required=True)
    parser.add_argument("--lower-fold", action="store_true")
    parser.add_argument("--lower-chain", action="store_true")
    parser.add_argument("--lower-handler", action="store_true")
    parser.add_argument("--clang", default="clang-21")
    parser.add_argument("--llvm-as", default="llvm-as-21")
    parser.add_argument("--opt", default="opt-21")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="ash-dn0071-") as temp:
        directory = Path(temp)
        reference_ash(args.ash.resolve(), directory)
        source = "\n".join(
            (HERE / file).read_text()
            for file in ("reference.ll", "fold-abi.ll", "chain-abi.ll", "reference-abi.ll", "handler-abi.ll")
        )
        run_native(source, directory, args, check_native_reference)
        if args.lower_fold:
            lower_fold(directory, args)
        if args.lower_chain:
            lower_chain(directory, args)
        if args.lower_handler:
            lower_handler(directory, args)


if __name__ == "__main__":
    main()
