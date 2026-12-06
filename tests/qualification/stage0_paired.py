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
repo = Path(__file__).resolve().parents[2]
commit = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
checkout_status = ["git", "-C", repo, "status", "--porcelain", "--untracked-files=all"]
checkout = subprocess.check_output(checkout_status)
client = args.client_evidence.resolve()
initial = json.loads((client / "pins-initial.json").read_text())
client_report = json.loads((client / "result.json").read_text())
assert client_report["pins_final"]["ash"] == str(ash)
destination = args.evidence.resolve()
destination.mkdir(parents=True, exist_ok=False)
env = {**os.environ, "LC_ALL": "C"}
report = {"compiler": str(ash), "commit": commit, "checkout_clean": not checkout,
          "client_receipt": str(client / "result.json"),
          "client_receipt_hash": checksum(client / "result.json"),
          "checks": [], "links": {}}

def pins(paths):
    return {str(path): checksum(path) for path in paths}

def run(label, expected, *args, environment=env, timeout=90, stdout=subprocess.PIPE):
    started = time.monotonic()
    process = subprocess.run(args, env=environment, stdout=stdout,
                             stderr=subprocess.PIPE, timeout=timeout)
    (destination / f"{label}.stdout").write_bytes(process.stdout or b"")
    (destination / f"{label}.stderr").write_bytes(process.stderr)
    report["checks"].append({
        "name": label, "argv": [str(arg) for arg in args], "exit": process.returncode,
        "elapsed_seconds": time.monotonic() - started,
        **({"stdout_sink": stdout.name} if stdout != subprocess.PIPE else {}),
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
    build_standalone(f"{label}-build", executable, *options)
    native = run(f"{label}-elf", 0, executable)
    target = f"{result} : Int\n".encode()
    assert checked.stdout == native.stdout == target and not checked.stderr and not native.stderr
    assert before == pins(sources)
    report[label] = {"policy": "deny", "observation": target.decode(), "inputs": before,
                     "standalone_command": str(executable)}

SYSTEM_LINK_INPUTS = {
    "Scrt1.o", "crti.o", "crtn.o", "crtbeginS.o", "crtendS.o",
    "libgcc.a", "libgcc_s.so", "libgcc_s.so.1", "libdl.a", "libdl.so",
    "libc.so", "libc.so.6", "libc_nonshared.a", "ld-linux-x86-64.so.2",
}


def loaded_paths(map_file):
    return [Path(line.removeprefix("LOAD ")) for line in map_file.read_text().splitlines()
            if line.startswith("LOAD ")]


def build_standalone(label, output, *options, archive=None):
    builds = output.parent / ".ash-build"
    previous = set(builds.glob("*/native-link.map"))
    process = run(label, 0, ash, "build", "--backend", "standalone", "--output", output, *options)
    [link] = set(builds.glob("*/native-link.map")) - previous
    project = link.parent
    project_inputs = [project / "ash-program.o"]
    recorded = [link, project / "native-build.log"]
    if archive is not None:
        partial = project / "native-archive-0.map"
        assert loaded_paths(partial) == [project / "native-adapter-0.o", archive]
        project_inputs.append(project / "native-archive-0.o")
        recorded.append(partial)
    loads = loaded_paths(link)
    actual = [entry for entry in loads if entry.parent == project]
    assert actual == project_inputs, (label, actual)
    assert all(entry.name in SYSTEM_LINK_INPUTS and entry.parts[1] in ("lib", "lib64", "usr")
               for entry in loads if entry.parent != project), (label, loads)
    report["links"][label] = {"loads": [str(entry) for entry in loads], "receipts": pins(recorded)}
    return process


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

workspace = fixture("call-goal", ["call-goal.ash", "guarded_provider.ash"])
replay = client_report["contract_inspections"]["call-goal"]["selection"]
pair("call-goal", workspace / "call-goal.ash", "42", manifest("call-goal", replay, workspace))

workspace = fixture("linear", ["scope-linear.ash"])
replay = client_report["scope_inspections"]["scope-linear"]["selection"]
pair("linear", workspace / "scope-linear.ash", "17", manifest("linear", replay, workspace))

workspace = fixture("scope-linked", ["scope-linked.ash", *SCOPE_PROVIDERS])
replay = client_report["scope_inspections"]["scope-linked"]["selection"]
selected = manifest("scope-linked", replay, workspace)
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
build_standalone("scope-linked-elf-build", standalone, "--native-static-for",
                 f"ScopedNative={provider}", *settings, archive=provider)
core = run("scope-linked-core", 0, evaluator)
elf = run("scope-linked-elf", 0, standalone)
assert core.stdout == b"21\n" and elf.stdout == b"21 : Int\n"
assert not core.stderr and not elf.stderr
assert pinned == {path: checksum(Path(path)) for path in pinned}
report["scope_linked"] = {"policy": "deny", "core": core.stdout.decode(),
                          "standalone": elf.stdout.decode(), "inputs": pinned}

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
law_sources = ["law_good_entry.ash", "law_good.ash"]
workspace = fixture("law-good", law_sources)
pair("selected-interface", workspace / "law_good_entry.ash", "17")
law_path = client / "law-property.stdout"
law_reply = unwrap(json.loads(law_path.read_text()))
assert law_reply["test"]["status"] == "passed", law_reply
property_inputs["selected_law"] = {
    "workspace": str(workspace),
    "assumption_policy": "allow",
    "source_digests": {name: initial["sources"][name] for name in law_sources},
    "request": law_reply["test"]["inputs"]["request"],
}
property_manifest = destination / "split-property-inputs.json"
property_manifest.write_text(json.dumps(property_inputs, indent=2) + "\n")
report["property_manifest"] = {"path": str(property_manifest), "hash": checksum(property_manifest),
                               "client_property_replies": pins([law_path, *(
                                   client / f"property-{name}.stdout" for name in ("correct", "faulty")
                               )])}
report["client_selection_inputs"] = pins([client / name for name in (
    "pins-initial.json", "pins-assumption-edit.json", "split-replay.json", "split-assumed-fill-replay.json",
)])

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


def pair_assumed(label, workspace, replay, expected, origin):
    pick = manifest(label, replay, workspace)
    pinned = pins([pick, *sorted(workspace.glob("*.ash"))])
    output = workspace / "allowed-program"
    settings = ["--message-format", "json", "--cache-dir", destination / "cache",
                "--synthesis-input", pick, workspace / "entry.ash"]
    core = run(f"{label}-allow-core", 0, ash, *settings)
    built = build_standalone(f"{label}-allow-build", output, *settings)
    native = run(f"{label}-allow-elf", 0, output)
    assert core.stdout == native.stdout == f"{expected} : Int\n".encode() and not native.stderr
    notices = [json.loads(line) for line in core.stderr.splitlines()]
    assert len(notices) == 1 and notices[0]["severity"] == "notice"
    assert Path(notices[0]["assumption"]["file"]) == workspace / origin
    assert core.stderr == built.stderr
    strict_output = workspace / "denied-program"
    strict = run(f"{label}-deny-core", 1, ash, "--deny-assumed", *settings)
    denied = run(f"{label}-deny-build", 1, ash, "build", "--backend", "standalone", "--output", strict_output,
                 "--deny-assumed", *settings)
    assert strict.stderr == denied.stderr and not strict_output.exists()
    diagnostic = json.loads(strict.stderr)
    assert diagnostic["reason"] == "contract.assumed"
    [label_origin] = [item for item in diagnostic["labels"] if item["role"] == "primary"]
    assert label_origin["relationship"] == "assumption_origin"
    assert label_origin["path"] == notices[0]["assumption"]["file"]
    assert label_origin["byte_start"] == notices[0]["assumption"]["offset"]
    assert pinned == {path: checksum(Path(path)) for path in pinned}
    report[label] = {"allow": {"observation": core.stdout.decode(), "notices": notices},
                     "deny": {"diagnostic": diagnostic}, "inputs": pinned}


pair_assumed("transitive_assumption", assumed, replay, "257", "trust.ash")
assumed_fill = json.loads((client / "split-assumed-fill-replay.json").read_text())
workspace = fixture("assuming-fill", original, original)
pair_assumed("assumption_dependent_fill", workspace, assumed_fill, "0", "provider.ash")

portable = destination / "portable.ash"
portable.write_text("main : Unit -> Int\nmain () = 42\n")
pair("portable", portable, "42")
with open("/dev/full", "wb", buffering=0) as full:
    core = run("terminal-output-core", 2, ash, "--message-format", "json", "--no-cache",
               "--deny-assumed", "--no-synthesis", portable, stdout=full)
    native = run("terminal-output-elf", 2, destination / "portable.elf",
                 "--message-format", "json", stdout=full)
assert core.stderr == native.stderr
assert json.loads(core.stderr)["reason"] == "internal.output-write"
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
version = subprocess.check_output(["rustc", "--version", "--verbose"], env=env, timeout=10)
(destination / "rustc.version").write_bytes(version)
assert subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip() == commit
assert subprocess.check_output(checkout_status) == checkout
(destination / "result.json").write_text(json.dumps(report, indent=2) + "\n")
print(destination / "result.json")
