#!/usr/bin/env python3
"""Compare Core and standalone execution for the real-client Stage-0 fixtures."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import time

from stage0_client import ENTRY, FIXTURE, PROVIDER, REPLAY_CASES, SCOPE_PROVIDERS, TRUST, checksum, unwrap

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--ash", type=Path, required=True)
parser.add_argument("--client-evidence", type=Path, required=True)
parser.add_argument("--evidence", type=Path, required=True)
args = parser.parse_args()
ash = args.ash.resolve()
client = args.client_evidence.resolve()
initial = json.loads((client / "pins-initial.json").read_text())
client_report = json.loads((client / "result.json").read_text())
assert client_report["pins_final"]["ash"] == str(ash)
destination = args.evidence.resolve()
destination.mkdir(parents=True, exist_ok=False)
env = {**os.environ, "LC_ALL": "C"}
report = {"compiler": str(ash), "client_receipt": str(client / "result.json"),
          "client_receipt_hash": checksum(client / "result.json"),
          "assumption_policy": "deny", "checks": []}

def pins(paths):
    return {str(path): checksum(path) for path in paths}

def run(label, expected, *args, environment=env, timeout=90):
    started = time.monotonic()
    process = subprocess.run(args, env=environment, capture_output=True, timeout=timeout)
    (destination / f"{label}.stdout").write_bytes(process.stdout)
    (destination / f"{label}.stderr").write_bytes(process.stderr)
    report["checks"].append({
        "name": label, "argv": [str(arg) for arg in args], "exit": process.returncode,
        "elapsed_seconds": time.monotonic() - started,
    })
    assert process.returncode == expected, (label, process.returncode, process.stderr.decode())
    return process

def manifest(label, replay, workspace):
    candidate = replay["candidate"]
    hole = {**candidate["hole"], "file": str(workspace / Path(candidate["hole"]["file"]).name)}
    output = destination / f"{label}-selection.json"
    output.write_text(json.dumps({"holes": [{**hole, "selected": candidate["expression"]}]}) + "\n")
    return output

def pair(label, entry, result, selection=None):
    executable = destination / f"{label}.elf"
    extra = ["--synthesis-input", selection] if selection else ["--no-synthesis"]
    options = ["--deny-assumed", "--cache-dir", destination / "cache", *extra, entry]
    sources = [*sorted(entry.parent.glob("*.ash")), *([selection] if selection else [])]
    before = pins(sources)
    checked = run(f"{label}-core", 0, ash, *options)
    run(f"{label}-build", 0, ash, "build", "--backend", "standalone", "--output", executable, *options)
    native = run(f"{label}-elf", 0, executable)
    target = f"{result} : Int\n".encode()
    assert checked.stdout == native.stdout == target and not checked.stderr and not native.stderr
    assert before == pins(sources)
    report[label] = {"observation": target.decode(), "inputs": before, "standalone_command": str(executable)}

def fixture(label, names, original=None):
    workspace = destination / label
    workspace.mkdir()
    for name in names:
        path = workspace / name
        if original is not None:
            path.write_text(original[name])
        else:
            path.write_bytes((client / "workspace" / name).read_bytes())
        assert checksum(path) == initial["sources"][name], name
    return workspace


for name, (_, _, expected) in REPLAY_CASES.items():
    entry = f"case-{name}.ash"
    workspace = fixture(name, [entry, "plan.ash"] if name == "plan" else [entry])
    reply = json.loads((client / f"{name}-candidates.stdout").read_text())
    replay = unwrap(reply)["selection"]
    pair(name, workspace / entry, expected, manifest(name, replay, workspace))

workspace = fixture("linear", ["scope-linear.ash"])
replay = client_report["scope_inspections"]["scope-linear"]["selection"]
pair("linear", workspace / "scope-linear.ash", "17", manifest("linear", replay, workspace))

workspace = fixture("scope-linked", ["scope-linked.ash", *SCOPE_PROVIDERS])
replay = client_report["scope_inspections"]["scope-linked"]["selection"]
selected = manifest("scope-linked", replay, workspace)
repo = Path(__file__).resolve().parents[2]
sources = repo / "tests" / "fixtures" / "value-usage"
native_sources = ["scoped-native-resource.c", "scoped-native-resource.h"]
for name in native_sources:
    (workspace / name).write_bytes((sources / name).read_bytes())
pinned = pins([selected, *sorted(workspace.glob("*.ash")), *(workspace / name for name in native_sources)])
provider = workspace / "provider.a"
object_file = workspace / "provider.o"
run("scope-linked-cc", 0, "cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic",
    "-c", workspace / native_sources[0], "-o", object_file)
run("scope-linked-ar", 0, "ar", "crs", provider, object_file)
settings = ["--deny-assumed", "--cache-dir", destination / "cache", "--synthesis-input", selected,
            workspace / "scope-linked.ash"]
evaluator = workspace / "evaluator"
run("scope-linked-core-build", 0, ash, "build", "--backend", "evaluator", "--output", evaluator,
    "--cargo-target-dir", repo / "target" / "ffi-native-hosts", "--native-static", provider,
    *settings, environment={**env, "CARGO_BUILD_JOBS": "1"}, timeout=900)
standalone = workspace / "standalone"
run("scope-linked-elf-build", 0, ash, "build", "--backend", "standalone", "--output", standalone,
    "--native-static-for", f"ScopedNative={provider}", *settings)
core = run("scope-linked-core", 0, evaluator)
elf = run("scope-linked-elf", 0, standalone)
assert core.stdout == b"21\n" and elf.stdout == b"21 : Int\n"
assert not core.stderr and not elf.stderr
assert pinned == {path: checksum(Path(path)) for path in pinned}
report["scope_linked"] = {"core": core.stdout.decode(), "standalone": elf.stdout.decode(), "inputs": pinned}

original = {"entry.ash": ENTRY, "provider.ash": PROVIDER, "trust.ash": TRUST}
workspace = fixture("split", original, original)
replay = json.loads((client / "split-replay.json").read_text())
pair("split", workspace / "entry.ash", FIXTURE["expected"]["value"], manifest("split", replay, workspace))
observations = {}
for name in ("correct", "faulty"):
    reply = json.loads((client / f"property-{name}.stdout").read_text())
    observations[name] = unwrap(reply)["test"]
hole = replay["candidate"]["hole"]
property_inputs = {
    "workspace": str(workspace),
    "assumption_policy": "allow",
    "source_digests": {name: initial["sources"][name] for name in original},
    "fill": {"hole": {**hole, "file": str(workspace / Path(hole["file"]).name)},
             "expression": replay["candidate"]["expression"]},
    "correct": observations["correct"]["inputs"]["request"],
    "faulty": observations["faulty"]["inputs"]["request"],
    "counterexample": observations["faulty"]["counterexample"],
}
property_manifest = destination / "split-property-inputs.json"
property_manifest.write_text(json.dumps(property_inputs, indent=2) + "\n")
report["property_manifest"] = {"path": str(property_manifest), "hash": checksum(property_manifest)}

workspace = fixture("law-good", ["law_good_entry.ash", "law_good.ash"])
pair("selected-interface", workspace / "law_good_entry.ash", "17")
workspace = fixture("law-bad", ["law_bad_entry.ash", "law_bad.ash"])
name = destination / "rejected-law.elf"
options = ["--message-format", "json", "--deny-assumed", "--no-cache", "--no-synthesis",
           workspace / "law_bad_entry.ash"]
negative_core = run("bad-law-core", 1, ash, *options)
negative_elf = run("bad-law-elf", 1, ash, "build", "--backend", "standalone", "--output", name, *options)
assert negative_core.stderr == negative_elf.stderr and not name.exists()
assert json.loads(negative_core.stderr)["reason"] == "contract.law-open"

assumed = destination / "assuming"
assumed.mkdir()
changed_pins = json.loads((client / "pins-assumption-edit.json").read_text())["sources"]
for source in original:
    target = assumed / source
    target.write_bytes((client / "workspace" / source).read_bytes())
    assert checksum(target) == changed_pins[source], source
pick = manifest("assuming", replay, assumed)
output = destination / "allowed-program"
settings = ["--message-format", "json", "--cache-dir", destination / "cache",
            "--synthesis-input", pick, assumed / "entry.ash"]
core = run("allow-core", 0, ash, *settings)
built = run("allow-build", 0, ash, "build", "--backend", "standalone", "--output", output, *settings)
native = run("allow-elf", 0, output)
assert core.stdout == native.stdout == b"257 : Int\n"
notices = [json.loads(line) for line in core.stderr.splitlines()]
assert len(notices) == 1 and notices[0]["severity"] == "notice"
assert Path(notices[0]["assumption"]["file"]) == assumed / "trust.ash"
assert core.stderr == built.stderr
strict_output = destination / "denied-program"
strict = run("deny-core", 1, ash, "--deny-assumed", *settings)
denied = run("deny-build", 1, ash, "build", "--backend", "standalone", "--output", strict_output,
             "--deny-assumed", *settings)
assert strict.stderr == denied.stderr and not strict_output.exists()
diagnostic = json.loads(strict.stderr)
assert diagnostic["reason"] == "contract.assumed"
report["transitive_assumption"] = {"allow_notices": notices, "strict_diagnostic": diagnostic}

portable = destination / "portable.ash"
portable.write_text("main : Unit -> Int\nmain () = 42\n")
mismatch = destination / "mismatch.json"
mismatch.write_text('{"kind":"fixture","expected":{"kind":"result","value":"43","value_type":"Int"}}\n')
failed = run("wrong-expectation", 1, ash, "test", "--workspace", destination, "--no-cache",
             "--deny-assumed", "--spec-input", mismatch, portable)
assert json.loads(failed.stdout)["test"]["status"] == "mismatched"
missing_elf = destination / "missing.elf"
failed = run("missing-toolchain", 2, ash, "build", "--backend", "standalone",
             "--message-format", "json", "--no-cache", "--deny-assumed", "--output", missing_elf, portable,
             environment={**env, "PATH": str(destination / "no-tools")})
assert json.loads(failed.stderr)["reason"] == "build.llvm-toolchain" and not missing_elf.exists()

for command in ("rustc", "cargo", "cc", "ar", "clang-21", "opt-21", "llvm-ar-21", "llvm-objcopy-21"):
    version = subprocess.run([command, "--version"], env=env, capture_output=True, timeout=10, check=True)
    (destination / f"{command}.version").write_bytes(version.stdout)
(destination / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print(destination / "result.json")
