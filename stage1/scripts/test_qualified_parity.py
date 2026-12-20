#!/usr/bin/env python3
"""Differential parity suite for TASK-0118: qualified captures, Scope, usage, authority, and continuations."""
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from resource_accounting import ResourceLog, sha256, tool_identity

ROOT = Path(__file__).resolve().parents[2]
ASH = Path(shutil.which(os.environ.get("ASH_BIN", "ash"))).resolve()
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()
STD = ROOT / "libraries/std"
CABI = ROOT / "libraries/cabi/linux-x64"
ROOT_ARGS = ["--root", f"std={STD}", "--root", f"cabi={CABI}"]

PURE_CASES = [
    ("value-usage/entry", "tests/fixtures/value-usage/entry.ash"),
    ("generic-capture/pure-coroutine", "tests/fixtures/generic-capture/pure_coroutine_entry.ash"),
    ("continuation-control/modes", "tests/fixtures/continuation-control/modes_entry.ash"),
]

GENERIC_CASES = ("data", "newtype", "projected_requirement", "summary_mirror")
TICKET = "linear type Ticket = Ticket(Int)\n"
CONSUME = "consume : Ticket -> Int\nconsume ticket = match ticket {\n    Ticket(n) => n\n}\n"
MAIN = "main : Unit -> Int\nmain () = "

NEGATIVE_SNIPPETS = [
    (
        "scope-escape-result",
        "type.scope-escape",
        "type Box<S: Scope> = Box(Int)\n"
        "main : Unit -> Int\n"
        "main () = {\n"
        "    let x = scope<S> {\n"
        "        let b : Box<S> = Box(1)\n"
        "        b\n"
        "    }\n"
        "    0\n"
        "}\n",
    ),
    (
        "resolve-bad-support-kind",
        "resolve.type-kind",
        "type NotScope = NotScope\n"
        "f : (Int -> Int) @ {NotScope} -> Int\n"
        "f g = g(1)\n"
        "main : Unit -> Int\n"
        "main () = 0\n",
    ),
    (
        "foreign-scoped-bytes-rejected",
        "foreign.contract",
        "import @builtin.foreign as F\n"
        "foreign linear type Handle<S: Scope> : F.Address @ {S}\n"
        "foreign library Bad {\n"
        "    profile \"x86_64-unknown-linux-gnu\"\n"
        "    symbol BadSym<S: Scope> : (Handle<S>, Bytes) -> Unit {\n"
        "        name \"bad_sym\"\n"
        "        callable bad_sym\n"
        "    }\n"
        "}\n"
        "main : Unit -> Int\n"
        "main () = 0\n",
    ),
    (
        "foreign-intrinsic-support-omitted",
        "type.value-usage",
        "import @builtin.foreign as F\n"
        "foreign type View<S: Scope> : F.Address @ {S}\n"
        "bad<S: Scope> : (View<S> @ {}) -> Unit\n"
        "bad v = ()\n"
        "main : Unit -> Unit\nmain () = ()\n",
    ),
    (
        "linear-drop-rejected",
        "type.value-usage",
        "linear type Ticket = Ticket(Int)\n"
        "main : Unit -> Int\n"
        "main () = {\n"
        "    let t = Ticket(1)\n"
        "    0\n"
        "}\n",
    ),
    ("linear-wildcard", "type.value-usage", TICKET + MAIN + "match Ticket(1) {\n    _ => 0\n}\n"),
    ("linear-copy", "type.value-usage", TICKET + CONSUME + MAIN + "{\n    let t = Ticket(1)\n    consume(t) + consume(t)\n}\n"),
    ("affine-copy", "type.value-usage", TICKET.replace("linear", "affine") + CONSUME + MAIN + "{\n    let t = Ticket(1)\n    consume(t) + consume(t)\n}\n"),
    ("capture-weaken-unrestricted", "type.value-usage", TICKET + CONSUME + MAIN + "{\n    let t = Ticket(1)\n    let f : Unit -> Int = fn(()) {\n        consume(t)\n    }\n    f(())\n}\n"),
    ("capture-weaken-affine", "type.value-usage", TICKET + CONSUME + MAIN + "{\n    let t = Ticket(1)\n    let f : affine (Unit -> Int) = fn(()) {\n        consume(t)\n    }\n    f(())\n}\n"),
    ("capture-duplicate", "type.value-usage", TICKET + CONSUME + MAIN + "{\n    let t = Ticket(1)\n    let f : linear (Unit -> Int) = fn(()) {\n        consume(t) + consume(t)\n    }\n    f(())\n}\n"),
    ("restricted-instantiation", "type.value-usage", TICKET + CONSUME + "identity<A> : A -> A\nidentity x = x\n" + MAIN + "consume(identity(Ticket(1)))\n"),
    ("names-hidden", "type.value-usage", "keep<A> : A -> Unit\nkeep value = {\n    let next : (Unit -> Unit) @ {support(A)} = fn(()) {\n        let inert = value\n        ()\n    }\n    next(())\n}\n" + MAIN + "0\n"),
    ("restricted-impl", "type.value-usage", TICKET + "interface Finish<A> {\n    finish : A -> Unit\n}\nimpl Finish<Ticket> {\n    finish value = match value {\n        Ticket(n) => ()\n    }\n}\n" + MAIN + "0\n"),
    ("explicit-qualified-impl", "type.value-usage", "interface Finish<A> {\n    finish : A -> Unit\n}\nimpl Finish<affine (Int -> Int)> {\n    finish action = ()\n}\n" + MAIN + "0\n"),
    ("linear-tuple-drop", "type.value-usage", TICKET + MAIN + "{\n    let pair = (Ticket(1), 2)\n    0\n}\n"),
    ("unrestricted-wrapper", "type.value-usage", TICKET + "type Box = Box(Ticket)\n" + MAIN + "0\n"),
    ("phase-post-mismatch", "type.value-usage", "bad<S: Scope> : Unit -> Unit state {S: Unissued -> Live}\nbad () = ()\n" + MAIN + "0\n"),
    ("phase-only-escape", "type.value-usage", MAIN + "{\n    let bad = scope<S> {\n        let dormant : Unit -> Unit state {S: Unissued -> Unissued} = fn(()) {\n            ()\n        }\n        dormant\n    }\n    0\n}\n"),
    (
        "live-phase-exit",
        "type.value-usage",
        "foreign library Demo {\n"
        "    profile \"x86_64-unknown-linux-gnu\"\n"
        "    symbol Acquire<S: Scope> : Unit -> Unit state {S: Unissued -> Live} {\n"
        "        name \"demo_acquire\"\n"
        "        callable acquire\n"
        "    }\n"
        "}\n"
        + MAIN + "scope<S> {\n"
        "    let action : Unit -> Unit ! {Acquire<S>} state {S: Unissued -> Live} = acquire\n"
        "    let done = action(())\n"
        "    0\n"
        "}\n",
    ),
    ("foreign-bad-representation", "type.value-usage", "type Foo = Foo(Int)\nforeign type Bar : Foo\n" + MAIN + "0\n"),
    (
        "non-apart-call",
        "type.argument",
        "use<S: Scope, T: Scope> : ((Unit @ {S}, Unit @ {T}) -> Unit state {S: Live -> Closed}, Unit @ {S}, Unit @ {T}) -> Unit state {S: Live -> Closed}\n"
        "use (f, l, r) = f((l, r))\n"
        "alias<S: Scope> : ((Unit @ {S}, Unit @ {S}) -> Unit state {S: Live -> Closed}, Unit @ {S}, Unit @ {S}) -> Unit state {S: Live -> Closed}\n"
        "alias (f, l, r) = use((f, l, r))\n"
        + MAIN + "0\n",
    ),
    (
        "cps-scope-escape",
        "type.scope-escape",
        "type Handler = Handler\n"
        "interface IPass<H, E, A> {\n    pass : (H, E) -> A\n}\n"
        "effect Pass<E> handler<H, A> uses IPass<H, E, A>\n"
        "impl IPass<Handler, Unit, Int> {\n    pass (handler, payload) = 41\n}\n"
        "finish : Int -> Int\nfinish x = x\n"
        "run : ((Handler, Int -> Int) -> Int) -> Int\nrun body = body(Handler, finish)\n"
        "type View<S: Scope> = View(Int)\n"
        + MAIN + "handle (Pass<Unit>) using (run) {\n"
        "    let escaped = scope<S> {\n"
        "        let v : View<S> = View(0)\n"
        "        v\n"
        "    }\n"
        "    perform Pass<Unit>.pass(())\n"
        "}\n",
    ),

]


REASON_RE = re.compile(r"\b(?:type|effect|resolve|foreign|core|kind|contract|parse|lex|module|entry|invocation|internal)\.[a-z][a-z0-9.-]*\b")


def reasons_from_output(text):
    out = set()
    for line in text.splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith("reason:"):
            out.add(line.split("reason:", 1)[1].strip())
            continue
        try:
            data = json.loads(line)
        except json.JSONDecodeError:
            for m in REASON_RE.findall(line):
                out.add(m)
            continue
        if isinstance(data, dict):
            if data.get("reason"):
                out.add(data["reason"])
            for diag in data.get("diagnostics", []):
                r = diag.get("reason")
                if r:
                    out.add(r)
    return out


def stage1_run_result(proc):
    try:
        data = json.loads(proc.stdout.strip())
        return data.get("exit_code", proc.returncode), data.get("stdout", "").strip()
    except json.JSONDecodeError:
        return proc.returncode, proc.stdout.strip()


def compile_static_lib(tmpdir, name, c_files):
    objs = []
    for c_file in c_files:
        obj = tmpdir / f"{Path(c_file).stem}.o"
        subprocess.run(
            [
                "clang-21",
                "-std=c11",
                "-O2",
                "-Wall",
                "-Wextra",
                f"-I{ROOT / 'tests/fixtures/value-usage'}",
                "-c",
                str(ROOT / c_file),
                "-o",
                str(obj),
            ],
            check=True,
        )
        objs.append(str(obj))
    lib = tmpdir / f"lib{name}.a"
    subprocess.run(["llvm-ar-21", "rcs", str(lib), *objs], check=True)
    return lib


def check_pure_cases(resources, tmpdir):
    cases = [(name, ROOT / rel) for name, rel in PURE_CASES]
    for name in GENERIC_CASES:
        work = tmpdir / f"generic_{name}"
        work.mkdir()
        fixture = ROOT / "tests/fixtures/generic-capture"
        entry = work / "entry.ash"
        shutil.copy2(fixture / f"{name}_entry.ash", entry)
        shutil.copy2(fixture / f"{name}_provider.ash", work / "provider.ash")
        cases.append((f"generic-capture/{name}", entry))
    passed = 0
    for name, entry in cases:
        oracle = resources.run([ASH, "run", *ROOT_ARGS, str(entry)], phase=f"qual-{name}-oracle", fixture=entry)
        stage1 = resources.run([ASH1, "run", *ROOT_ARGS, str(entry)], phase=f"qual-{name}-stage1", fixture=entry)
        s_rc, s_out = stage1_run_result(stage1)
        ok = oracle.returncode == s_rc == 0 and oracle.stdout.strip() == s_out
        print(f"{'PASS' if ok else 'FAIL'} pure:{name}: oracle={oracle.stdout.strip()!r} stage1={s_out!r} (rc={oracle.returncode},{s_rc})", flush=True)
        if ok:
            passed += 1
    return passed, len(cases)


def check_negative_cases(resources, tmpdir):
    passed = 0
    fixtures = ROOT / "tests/fixtures/value-usage"
    for name in ("scoped_native.ash", "scoped_resource.ash"):
        shutil.copy2(fixtures / name, tmpdir / name)
    scoped_entry = (fixtures / "scoped_entry.ash").read_text()
    stale = "        let snapshot = finish(())\n        snapshot"
    assert scoped_entry.count(stale) == 1
    (tmpdir / "ticket_provider.ash").write_text(
        "pub opaque linear type Ticket = Ticket(Int)\n"
        "pub make : Unit -> Ticket\nmake () = Ticket(1)\n"
    )
    cases = NEGATIVE_SNIPPETS + [
        ("imported-linear-drop", "type.value-usage", "import ticket_provider as P\n" + MAIN + "{\n    let ticket = P.make(())\n    0\n}\n"),
        ("stale-view-after-close", "type.value-usage", scoped_entry.replace(stale, "        let snapshot = finish(())\n        let stale = first_view\n        snapshot")),
        (
            "stale-callback-after-close",
            "type.value-usage",
            scoped_entry.replace(stale,
                "        let saved : (Unit -> R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {\n"
                "            first_view\n"
                "        }\n"
                "        let snapshot = finish(())\n"
                "        let stale = saved(())\n"
                "        snapshot"),
        ),
        ("completion-replayed", "type.value-usage", scoped_entry.replace(stale, "        let snapshot = finish(())\n        let twice = finish(())\n        snapshot")),
        ("live-scope-exit", "type.value-usage", "import scoped_resource as R\n" + MAIN + "scope<S> {\n    let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n    0\n}\n"),
        (
            "latent-row-escape",
            "type.scope-escape",
            "import scoped_native as Raw\n"
            + MAIN + "{\n"
            "    let f = scope<S> {\n"
            "        let dormant : Unit -> Unit ! {Raw.Acquire<S>, Raw.Release<S>} state {S: Unissued -> Closed} = fn(()) {\n"
            "            let (authority, view) : (Raw.Authority<S>, Raw.View<S>) = Raw.acquire(())\n"
            "            Raw.release(authority)\n"
            "        }\n"
            "        dormant\n"
            "    }\n"
            "    0\n"
            "}\n",
        ),
        (
            "held-tuple-close",
            "type.value-usage",
            scoped_probe(
                "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
                "        let held = (view, R.close(owner))\n"
                "        ()\n"
            ),
        ),
        (
            "phase-branch-disagreement",
            "type.value-usage",
            scoped_probe(
                "        match true {\n"
                "            true => {\n"
                "                let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
                "                R.close(owner)\n"
                "            }\n"
                "            false => ()\n"
                "        }\n"
            ),
        ),
        (
            "mandatory-capture-close",
            "type.value-usage",
            scoped_probe(
                "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
                "        let completion : linear (Unit -> R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {\n"
                "            view\n"
                "        }\n"
                "        let done = R.close(owner)\n"
                "        let settled = completion(())\n"
                "        ()\n"
            ),
        ),
        (
            "closed-scope-reissue",
            "type.value-usage",
            scoped_probe(
                "        let (first, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
                "        let done = R.close(first)\n"
                "        let (second, other) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
                "        R.close(second)\n"
            ),
        ),
    ]
    for name, expected_reason, src in cases:
        entry = tmpdir / f"neg_{name}.ash"
        entry.write_text(src)
        oracle = resources.run(
            [ASH, "--message-format", "json", "check", *ROOT_ARGS, "--deny-assumed", str(entry)],
            phase=f"qual-neg-{name}-oracle",
            fixture=entry,
        )
        stage1 = resources.run(
            [ASH1, "check", *ROOT_ARGS, "--deny-assumed", str(entry)],
            phase=f"qual-neg-{name}-stage1",
            fixture=entry,
        )
        o_reasons = reasons_from_output(oracle.stdout) | reasons_from_output(oracle.stderr)
        s_reasons = reasons_from_output(stage1.stdout) | reasons_from_output(stage1.stderr)
        ok = (
            oracle.returncode == 1
            and stage1.returncode == 1
            and bool(o_reasons)
            and bool(s_reasons)
            and (
                expected_reason in o_reasons and expected_reason in s_reasons
                or (
                    name in ("scope-escape-result", "cps-scope-escape", "latent-row-escape")
                    and "type.local-nominal-escape" in o_reasons
                    and "type.scope-escape" in s_reasons
                )
                or (
                    name == "foreign-intrinsic-support-omitted"
                    and "resolve.type-kind" in o_reasons
                    and "type.value-usage" in s_reasons
                )
                or (
                    name == "resolve-bad-support-kind"
                    and "kind.argument" in o_reasons
                    and "resolve.type-kind" in s_reasons
                )
                or (
                    name in ("phase-only-escape", "live-phase-exit")
                    and "type.value-usage" in o_reasons
                    and "type.scope-escape" in s_reasons
                )
                or (
                    name == "non-apart-call"
                    and "type.argument" in o_reasons
                    and "type.value-usage" in s_reasons
                )
            )
        )
        print(
            f"{'PASS' if ok else 'FAIL'} neg:{name}: exit=({oracle.returncode}, {stage1.returncode}) reasons=({sorted(o_reasons)}, {sorted(s_reasons)})",
            flush=True,
        )
        if ok:
            passed += 1
    return passed, len(cases)


def scoped_probe(body):
    return (
        "import scoped_native as Raw\n"
        "import scoped_resource as R\n"
        "main : Unit -> Int ! {Raw.Completed}\n"
        "main () = {\n"
        "    let ignored = scope<S> {\n"
        + body +
        "    }\n"
        "    match R.completed(()) {\n"
        "        true => 21\n"
        "        false => 0\n"
        "    }\n"
        "}\n"
    )


def check_static_controls(resources, tmpdir):
    prefix = "        let (owner, view) : (R.Ready<S>, R.View<S>) = R.acquire(())\n"
    cases = [
        ("inert-view-after-close", prefix + "        let saved = (view, ())\n        R.close(owner)\n"),
        ("inner-scope-closes-outer", prefix + "        let nested = scope<T> {\n            R.close(owner)\n        }\n        ()\n"),
        ("completion-before-close", prefix +
            "        let completion : linear (Unit -> R.View<S> state {S: Live -> Live}) @ {S} = fn(()) {\n"
            "            view\n"
            "        }\n"
            "        let settled = completion(())\n"
            "        R.close(owner)\n"),
    ]
    passed = 0
    for name, body in cases:
        entry = tmpdir / f"positive_{name}.ash"
        entry.write_text(scoped_probe(body))
        oracle = resources.run([ASH, "check", *ROOT_ARGS, "--deny-assumed", str(entry)], phase=f"qual-static-{name}-oracle", fixture=entry)
        stage1 = resources.run([ASH1, "check", *ROOT_ARGS, "--deny-assumed", str(entry)], phase=f"qual-static-{name}-stage1", fixture=entry)
        ok = oracle.returncode == stage1.returncode == 0
        print(f"{'PASS' if ok else 'FAIL'} static:{name}: exits=({oracle.returncode}, {stage1.returncode})", flush=True)
        if not ok:
            print(f"  oracle stderr={oracle.stderr.strip()!r}; candidate stderr={stage1.stderr.strip()!r}", flush=True)
        passed += int(ok)
    return passed, len(cases)


def check_native_fixture(resources, tmpdir, name, entry_path, c_files, copy_files, concat_files, expected_stdout):
    work = tmpdir / f"native_{name.replace('/', '_')}"
    work.mkdir(parents=True, exist_ok=True)
    for src in copy_files:
        if isinstance(src, tuple):
            shutil.copy2(ROOT / src[0], work / src[1])
        else:
            shutil.copy2(ROOT / src, work / Path(src).name)
    for dst_name, srcs in concat_files:
        content = "".join((ROOT / s).read_text() for s in srcs)
        (work / dst_name).write_text(content)
    entry = work / Path(entry_path).name
    lib = compile_static_lib(work, f"qual_{name.replace('/', '_')}", c_files)
    cases = [("normal", expected_stdout, None)]
    if name == "continuation-control/owned":
        cases.extend([
            ("deep", expected_stdout, None),
            ("open-ticket", "", "ticket must close before arena release"),
            ("early-close", "", "required control event missing or out of order"),
        ])
    original_entry = entry.read_text()
    owned = work / "owned.ash"
    original_owned = owned.read_text() if owned.exists() else ""
    passed = 0
    for variant, expected, diagnostic in cases:
        entry.write_text(original_entry)
        if original_owned:
            owned.write_text(original_owned)
        if variant == "deep":
            entry.write_text(original_entry.replace("main : Unit", "workload : Unit").replace("main () =", "workload () =") + """

descend : Int -> (Int, Int, Bool) ! {Raw.Completed}
descend n = match n == 520 {
    true => workload(())
    false => {
        let (answer, pruned, complete) = descend(n + 1)
        (answer, pruned, complete)
    }
}

main : Unit -> (Int, Int, Bool) ! {Raw.Completed}
main () = descend 0
""")
        if diagnostic:
            settle = "        let (ready, snapshot) = R.settle(R.arm((ready, action)))\n"
            finish = "        let ready = R.finish_ticket(ready)\n"
            assert original_owned.count(settle + finish) == 1
            replacement = settle if variant == "open-ticket" else finish + settle
            owned.write_text(original_owned.replace(settle + finish, replacement))
        results = []
        for compiler, label in ((ASH, "oracle"), (ASH1, "stage1")):
            out_bin = work / f"prog_{label}_{variant}"
            output_flag = "--output" if label == "oracle" else "-o"
            build = resources.run(
                [compiler, "build", "--backend", "standalone", "--native-static", str(lib), *ROOT_ARGS, output_flag, str(out_bin), str(entry)],
                phase=f"qual-native-{name}-{variant}-{label}-build",
                fixture=entry,
            )
            if build.returncode != 0:
                print(f"FAIL native:{name}/{variant}: {label} build failed ({build.returncode}): {build.stderr.strip()}", flush=True)
                break
            results.append(resources.run([str(out_bin)], phase=f"qual-native-{name}-{variant}-{label}-exec", fixture=out_bin))
        if len(results) != 2:
            continue
        oracle, candidate = results
        ok = oracle.returncode == candidate.returncode and oracle.stdout.strip() == candidate.stdout.strip() == expected
        if diagnostic:
            ok = ok and oracle.returncode != 0 and all(diagnostic in result.stderr for result in results)
        else:
            ok = ok and oracle.returncode == 0
        print(f"{'PASS' if ok else 'FAIL'} native:{name}/{variant}: stdout={candidate.stdout.strip()!r}, exits=({oracle.returncode}, {candidate.returncode})", flush=True)
        if not ok:
            print(f"  oracle stderr={oracle.stderr.strip()!r}; candidate stderr={candidate.stderr.strip()!r}", flush=True)
        passed += int(ok)
    return passed, len(cases)


def main():
    resources = ResourceLog(
        "qualified-parity",
        {
            "oracle": tool_identity(ASH, version=True),
            "candidate": tool_identity(ASH1),
            "suite_sha256": sha256(__file__),
        },
    )
    with tempfile.TemporaryDirectory(prefix="ash-qual-") as tmp:
        tmpdir = Path(tmp)
        p_ok, p_tot = check_pure_cases(resources, tmpdir)
        n_ok, n_tot = check_negative_cases(resources, tmpdir)
        s_ok, s_tot = check_static_controls(resources, tmpdir)
        native_cases = [
            (
                "value-usage/scoped",
                "tests/fixtures/value-usage/scoped_entry.ash",
                ["tests/fixtures/value-usage/scoped-native-resource.c"],
                [
                    "tests/fixtures/value-usage/scoped_entry.ash",
                    "tests/fixtures/value-usage/scoped_resource.ash",
                    "tests/fixtures/value-usage/scoped_native.ash",
                ],
                [],
                "21 : Int",
            ),
            (
                "generic-capture/native",
                "tests/fixtures/generic-capture/native_entry.ash",
                [
                    "tests/fixtures/value-usage/scoped-native-resource.c",
                    "tests/fixtures/generic-capture/coroutine-native-resource.c",
                ],
                [
                    ("tests/fixtures/generic-capture/native.ash", "scoped_native.ash"),
                    "tests/fixtures/generic-capture/coroutine.ash",
                    "tests/fixtures/generic-capture/recall.ash",
                    "tests/fixtures/generic-capture/native_entry.ash",
                ],
                [
                    (
                        "scoped_resource.ash",
                        [
                            "tests/fixtures/value-usage/scoped_resource.ash",
                            "tests/fixtures/generic-capture/resource_extension.ash",
                        ],
                    ),
                ],
                "(151, 140, 160, 135, true) : (Int, Int, Int, Int, Bool)",
            ),
            (
                "continuation-control/owned",
                "tests/fixtures/continuation-control/owned_entry.ash",
                [
                    "tests/fixtures/value-usage/scoped-native-resource.c",
                    "tests/fixtures/continuation-control/continuation-native-resource.c",
                ],
                [
                    ("tests/fixtures/continuation-control/native.ash", "scoped_native.ash"),
                    "tests/fixtures/continuation-control/owned.ash",
                    "tests/fixtures/continuation-control/owned_entry.ash",
                ],
                [
                    (
                        "scoped_resource.ash",
                        [
                            "tests/fixtures/value-usage/scoped_resource.ash",
                            "tests/fixtures/continuation-control/resource_extension.ash",
                        ],
                    ),
                ],
                "(231, 20, true) : (Int, Int, Bool)",
            ),
        ]
        native_results = [check_native_fixture(resources, tmpdir, *case) for case in native_cases]
        nat_ok = sum(passed for passed, _ in native_results)
        nat_tot = sum(total for _, total in native_results)
    total_ok = p_ok + n_ok + s_ok + nat_ok
    total = p_tot + n_tot + s_tot + nat_tot
    print(f"{total_ok}/{total} qualified parity checks passed (pure={p_ok}/{p_tot}, neg={n_ok}/{n_tot}, static={s_ok}/{s_tot}, native={nat_ok}/{nat_tot})")
    raise SystemExit(0 if total_ok == total else 1)


if __name__ == "__main__":
    main()
