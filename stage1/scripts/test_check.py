#!/usr/bin/env python3
"""Compare Stage-1 check admission with Stage-0 for manifests and passive foreign declarations."""

import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from resource_accounting import ResourceLog, sha256, tool_identity


ROOT = Path(__file__).resolve().parents[2]
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()
ASH = Path(shutil.which("ash")).resolve()
STD = ASH.parent.parent / "lib/ash/std"
CABI = ROOT / "libraries/cabi/linux-x64"


def reasons(result):
    found = set()
    for line in (result.stdout + "\n" + result.stderr).splitlines():
        try:
            report = json.loads(line)
        except ValueError:
            continue
        if not isinstance(report, dict):
            continue
        if report.get("reason"):
            found.add(report["reason"])
        for diagnostic in report.get("diagnostics", []):
            found.add(diagnostic["reason"])
    return found


def compare(resources, name, args, expected, reason=None, cwd=ROOT, fixture=None):
    results = [
        resources.run([binary, "check", "--message-format", "json", *args],
                      phase=f"{name}-{side}", fixture=fixture, cwd=cwd)
        for side, binary in (("oracle", ASH), ("candidate", ASH1))
    ]
    codes = tuple(result.returncode for result in results)
    observed = tuple(reasons(result) for result in results)
    passed = codes == (expected, expected)
    if reason:
        passed = passed and all(reason in diagnostics for diagnostics in observed)
    print(f"{'PASS' if passed else 'FAIL'} {name}: {codes} {observed}", flush=True)
    return passed


def foreign_source(signature, body="main : Unit -> Unit\nmain () = ()",
                   profile="x86_64-unknown-linux-gnu", link="sample"):
    return f'''no prelude
import @builtin.foreign as F
import @builtin.machine as M
foreign library Sample {{
    profile "{profile}"
    symbol Call : {signature} {{
        name "{link}"
        callable invoke
    }}
}}
{body}
'''


def main():
    resources = ResourceLog("check", {"oracle": tool_identity(ASH, version=True),
                                      "candidate": tool_identity(ASH1),
                                      "suite_sha256": sha256(__file__)})
    outcomes = []
    with TemporaryDirectory(prefix="ash-check-") as directory:
        path = Path(directory)
        cases = [
            ("unit", foreign_source("Unit -> Unit"), 0, None),
            ("address-pair", foreign_source("F.Address -> (F.Address, F.Address)"), 0, None),
            ("bytes-slice", foreign_source("(Bytes, M.USize) -> Bytes"), 0, None),
            ("scalar-abi", foreign_source("(M.CChar, M.CLongLong, M.CULongLong, M.ISize) -> M.USize"), 0, None),
            ("checked-native-entry", foreign_source("Unit -> Unit", "main : Unit -> Unit ! {Call}\nmain () = invoke(())"), 0, None),
            ("integer", foreign_source("Int -> Unit"), 1, "foreign.contract"),
            ("string", foreign_source("String -> Unit"), 1, "foreign.contract"),
            ("unit-in-tuple", foreign_source("(Unit, Bytes) -> Unit"), 1, "foreign.contract"),
            ("bytes-tuple-result", foreign_source("Unit -> (Bytes, Bytes)"), 1, "foreign.contract"),
            ("wrong-profile", foreign_source("Unit -> Unit", profile="unsupported"), 1, "foreign.contract"),
            ("empty-link", foreign_source("Unit -> Unit", link=""), 1, "foreign.contract"),
        ]
        for name, source, expected, reason in cases:
            fixture = path / f"{name}.ash"
            fixture.write_text(source)
            outcomes.append(compare(resources, name, [str(fixture)], expected, reason, fixture=fixture))

        src = path / "src"
        src.mkdir()
        entry = src / "main.ash"
        entry.write_text("no prelude\nimport @std.core.option (Some)\nmain : Unit -> Bool\nmain () = match Some(true) {\n Some(x) => x\n _ => false\n}\n")
        manifest = path / "Ash.toml"
        manifest.write_text('[package]\nentry = "src/main.ash"\n[roots]\nstd = "@toolchain"\n')
        outcomes.append(compare(resources, "explicit-manifest", ["--manifest", str(manifest)], 0, fixture=manifest))
        outcomes.append(compare(resources, "discovered-manifest", [], 0, cwd=src, fixture=manifest))
        outcomes.append(compare(resources, "cli-root-override", ["--manifest", str(manifest), "--root", f"std={STD}"], 0, fixture=manifest))
        outcomes.append(compare(resources, "invalid-root-name", ["--root", f"BadName={STD}", str(entry)], 2, "invocation.invalid-root-name", fixture=entry))
        outcomes.append(compare(resources, "unavailable-root", ["--root", f"unused={path / 'nonexistent'}", str(entry)], 2, "invocation.root-unavailable", fixture=entry))
        outcomes.append(compare(resources, "file-root", ["--root", f"unused={entry}", str(entry)], 2, "invocation.root-unavailable", fixture=entry))
        outcomes.append(compare(resources, "duplicate-root", ["--root", f"std={STD}", "--root", f"std={STD}", str(entry)], 2, fixture=entry))
        outcomes.append(compare(resources, "positional-opt-out", [str(entry)], 1, "module.unknown-root", cwd=path, fixture=entry))
        outcomes.append(compare(resources, "flag-after-positional", [str(entry), "--deny-assumed"], 2, fixture=entry))
        outcomes.append(compare(resources, "duplicate-deny-assumed", ["--deny-assumed", "--deny-assumed", str(entry)], 2, fixture=entry))
        bad = path / "Bad.toml"
        bad.write_text('[package]\nunknown = "x"\n')
        outcomes.append(compare(resources, "invalid-manifest", ["--manifest", str(bad)], 2, fixture=bad))

        human_bad = path / "integer.ash"
        human = resources.run([ASH1, "check", "--message-format", "human", human_bad],
                              phase="human-stderr", fixture=human_bad)
        human_ok = human.returncode == 1 and not human.stdout and "foreign.contract" in human.stderr
        print(f"{'PASS' if human_ok else 'FAIL'} human-stderr", flush=True)
        outcomes.append(human_ok)

        relocated_std = path / "relocated-std"
        relocated_std.mkdir()
        (relocated_std / "probe.ash").write_text("no prelude\npub ok : Unit -> Bool\nok () = true\n")
        custom_entry = path / "custom.ash"
        custom_entry.write_text("no prelude\nimport @std.probe as P\nmain : Unit -> Bool\nmain () = P.ok(())\n")
        custom_manifest = path / "Custom.toml"
        custom_manifest.write_text('[package]\nentry = "custom.ash"\n[roots]\nstd = "@toolchain"\n')
        custom_oracle = resources.run([ASH, "check", "--manifest", custom_manifest, "--root", f"std={relocated_std}"], phase="relocated-toolchain-oracle", fixture=custom_manifest)
        custom_candidate = resources.run(["env", f"ASH_STD_ROOT={relocated_std}", ASH1, "check", "--manifest", custom_manifest], phase="relocated-toolchain-candidate", fixture=custom_manifest)
        relocated_ok = custom_oracle.returncode == 0 and custom_candidate.returncode == 0
        print(f"{'PASS' if relocated_ok else 'FAIL'} relocated-toolchain", flush=True)
        outcomes.append(relocated_ok)

        wrapper = path / "posix.ash"
        wrapper.write_text("no prelude\nimport @cabi.posix_sys as Posix\nmain : Unit -> Unit\nmain () = ()\n")
        outcomes.append(compare(resources, "posix-library", ["--root", f"std={STD}", "--root", f"cabi={CABI}", str(wrapper)], 0, fixture=wrapper))

        contract_cases = [
            ("law-proved", [], 0, None,
             "no prelude\ntype B = A\n    | C\nflip : B -> B\nflip x = match x {\n    A => C\n    C => A\n}\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nprove inv = Inv(flip)\nmain : Unit -> Unit\nmain () = ()\n"),
            ("law-open", [], 1, "contract.law-open",
             "no prelude\ntype B = A\n    | C\nconst_a : B -> B\nconst_a _ = A\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nprove inv = Inv(const_a)\nmain : Unit -> Unit\nmain () = ()\n"),
            ("law-assumed-allowed", [], 0, None,
             "no prelude\ntype B = A\n    | C\nconst_a : B -> B\nconst_a _ = A\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nunsafe assume inv = Inv(const_a)\nmain : Unit -> Unit\nmain () = ()\n"),
            ("law-assumed-denied", ["--deny-assumed"], 1, "contract.assumed",
             "no prelude\ntype B = A\n    | C\nconst_a : B -> B\nconst_a _ = A\nlaw Inv(f : B -> B) = forall (x : B). f(f(x)) = x\nunsafe assume inv = Inv(const_a)\nmain : Unit -> Unit\nmain () = ()\n"),
            ("contract-ok", [], 0, None,
             "no prelude\nf : Bool -> Bool requires arg = true ensures result = true\nf x = x\nmain : Unit -> Bool\nmain () = f(true)\n"),
            ("contract-postcondition", [], 1, "contract.postcondition",
             "no prelude\nf : Bool -> Bool requires arg = true ensures result = false\nf x = x\nmain : Unit -> Bool\nmain () = f(true)\n"),
            ("contract-precondition", [], 1, "contract.precondition",
             "no prelude\nf : Bool -> Bool requires arg = true\nf x = x\nmain : Unit -> Bool\nmain () = f(false)\n"),
            ("contract-ensures-assumed-denied", ["--deny-assumed"], 1, "contract.assumed",
             "no prelude\nf : Bool -> Bool ensures result = true by unsafe assume\nf x = x\nmain : Unit -> Bool\nmain () = f(false)\n"),
            ("contract-unbound-not-eq", [], 1, "contract.postcondition",
             "no prelude\nf : Int -> Int ensures not arg = arg\nf x = x\nmain : Unit -> Int\nmain () = f(1)\n"),
            ("contract-hetero-eq", [], 1, "contract.fragment",
             "no prelude\nf : Int -> Int ensures not true = 1\nf x = x\nmain : Unit -> Int\nmain () = f(1)\n"),
            ("contract-deep-box-string", [], 1, "contract.fragment",
             "no prelude\ntype Box<A> = Box(A)\nf : Box<Box<Box<Box<String>>>> -> Bool ensures true\nf _ = true\nmain : Unit -> Unit\nmain () = ()\n"),
            ("contract-main-precondition", [], 1, "contract.precondition",
             "no prelude\nmain : Unit -> Bool requires false\nmain () = true\n"),
            ("contract-letrec-precondition", [], 1, None,
             "no prelude\nf : Bool -> Bool requires arg = true\nf x = x\nmain : Unit -> Bool\nmain () = {\n    let rec h : Unit -> Bool = fn(ignored) {\n        f(false)\n    }\n    h(())\n}\n"),
            ("impl-assumed-denied", ["--deny-assumed"], 1, "contract.assumed",
             "no prelude\nlaw Dummy<T>(f : T -> T) = forall (x : T). f(x) = x\ninterface I<T> {\n    op : T -> T\n    law Dummy<T>(op)\n}\nimpl I<Int> {\n    op x = 0\n    unsafe assume Dummy<Int>(op)\n}\nmain : Unit -> Unit\nmain () = ()\n"),
            ("block-assume-ill-typed", [], 1, "contract.fragment",
             "no prelude\nf : Unit -> Unit\nf () = {\n    unsafe assume 1\n    ()\n}\nmain : Unit -> Unit\nmain () = f(())\n"),
        ]
        for name, extra_args, expected, reason, source in contract_cases:
            fixture = path / f"{name}.ash"
            fixture.write_text(source)
            outcomes.append(compare(resources, name, [*extra_args, str(fixture)], expected, reason, fixture=fixture))

        dep_dir = path / "trust_dep"
        dep_dir.mkdir()
        (dep_dir / "helper.ash").write_text(
            "no prelude\nsecret : Unit -> Bool\nsecret () = {\n    unsafe assume true\n    true\n}\npub call : Unit -> Bool\ncall () = secret(())\n"
        )
        trans_entry = path / "transitive_assume.ash"
        trans_entry.write_text("no prelude\nimport @dep.helper as H\nmain : Unit -> Bool\nmain () = H.call(())\n")
        outcomes.append(compare(
            resources,
            "transitive-private-assume-denied",
            ["--deny-assumed", "--root", f"dep={dep_dir}", str(trans_entry)],
            1,
            "contract.assumed",
            fixture=trans_entry,
        ))

    outcomes.append(compare(resources, "stage1-manifest", ["--manifest", str(ROOT / "stage1/Ash.toml"), "--deny-assumed"], 0, fixture=ROOT / "stage1/src/main.ash"))
    print(f"{sum(outcomes)}/{len(outcomes)} differential checks passed")
    return 0 if all(outcomes) else 1


if __name__ == "__main__":
    raise SystemExit(main())
