"""Measure the initial Ash LLVM profile through the release build command."""

import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SCALAR = """invert : Bool -> Bool
invert value = match value {
    true => false
    false => true
}
main : Unit -> Bool
main () = invert false
"""
BACKENDS = ("evaluator", "llvm")
WRAPPER = """#!/usr/bin/env python3
import json
import os
from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

name = Path(sys.argv[0]).name
tools = json.loads(os.environ["ASH_QUALIFY_TOOLS"])
args = sys.argv[1:]
start = perf_counter_ns()
status = subprocess.call([tools[name], *args])
if "--version" not in args:
    label = f"cargo {args[0]}" if name == "cargo" else name
    with open(os.environ["ASH_QUALIFY_LOG"], "a", encoding="utf-8") as log:
        print(json.dumps([label, perf_counter_ns() - start]), file=log)
sys.exit(status)
"""


def handler(repetitions):
    """A strict batch over the same pinned Boolean inputs and results."""
    rows = json.loads((HERE / "shared-handler-cases.json").read_text())
    calls = [
        f"dispatch_{row['op']}({', '.join(map(boolean, row['inputs']))})"
        for row in rows
    ]
    expected = [boolean(row["expected"]) for row in rows]
    workers = (HERE / "shared-handler.ash").read_text()
    main = f"""
matrix : Unit -> Bool
matrix () = match ({', '.join(calls)}) {{
    ({', '.join(expected)}) => true
    _ => false
}}
"""
    if repetitions == 1:
        return workers + main + "\nmain : Unit -> Bool\nmain () = matrix ()\n"
    calls = ", ".join(["matrix ()"] * repetitions)
    expected = ", ".join(["true"] * repetitions)
    return workers + main + f"""
main : Unit -> Bool
main () = match ({calls}) {{
    ({expected}) => true
    _ => false
}}
"""


def boolean(value):
    return str(value).lower()


def timed(args, env=None):
    start = perf_counter_ns()
    result = subprocess.run(args, env=env, capture_output=True)
    elapsed = perf_counter_ns() - start
    if result.returncode:
        raise RuntimeError(f"{args} exited {result.returncode}\n{result.stderr.decode()}")
    return elapsed, result.stdout


def measured_build(ash, entry, backend, binary, cache, env):
    log = Path(env["ASH_QUALIFY_LOG"])
    log.unlink(missing_ok=True)
    elapsed, _ = timed(
        [ash, "build", "--backend", backend, "--cargo-target-dir", cache,
         "--output", binary, entry],
        env,
    )
    phases = {}
    for line in log.read_text().splitlines():
        phase, duration = json.loads(line)
        phases[phase] = phases.get(phase, 0) + duration
    phases["total"] = elapsed
    return {name: round(duration / 1e6, 3) for name, duration in phases.items()}


def text_bytes(binary):
    result = subprocess.check_output(["size", "-A", binary], text=True)
    return int(next(line.split()[1] for line in result.splitlines()
                    if line.split()[:1] == [".text"]))


def inspect_ir(directory):
    reports = {}
    for source in directory.glob(".ash-build/*/ash-module.ll"):
        text = source.read_text()
        if "call i64 @ash_llvm_handler_method(" in text:
            kind = "handler"
        elif " = call { i32, i1 } @llvm.smul.with.overflow.i32(" in text:
            kind = "checked"
        else:
            kind = "scalar"
        if kind in reports:
            continue
        optimized = subprocess.check_output(
            ["opt-21", "-passes=default<O2>", "-S", source, "-o", "-"], text=True
        )
        assembly = subprocess.check_output(
            ["llvm-objdump-21", "-d", "--no-show-raw-insn", source.with_suffix(".o")],
            text=True,
        )
        reports[kind] = {
            "ordinary_method_calls_in_ir": text.count("call i64 @ash_llvm_handler_method("),
            "ordinary_indirect_calls_in_ir": text.count("call i64 %target"),
            "ordinary_indirect_calls_after_o2": len(re.findall(
                r"call i64 %[\w.]+\(ptr [^,]+, ptr [^)]+\)", optimized
            )),
            "fixed_method_indirect_calls_after_o2": len(re.findall(
                r"call i64 %[\w.]+\(ptr [^,]+, ptr [^)]+\)",
                optimized.partition("define internal i64 @ash_llvm_handler_method(")[2]
                .partition("\n}")[0],
            )),
            "direct_scalar_calls_in_ir": text.count("call i64 @ash_llvm_fn_"),
            "overflow_intrinsic_calls_after_o2": len(re.findall(
                r"call \{ i32, i1 \} @llvm\.s(?:add|mul)\.with\.overflow\.i32\(",
                optimized,
            )),
            "overflow_jumps_in_object": sum(
                line.split()[1] in ("jo", "jno")
                for line in assembly.splitlines() if len(line.split()) > 1
            ),
        }
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ash", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--build-samples", type=int, default=3)
    parser.add_argument("--execution-samples", type=int, default=31)
    args = parser.parse_args()
    if args.build_samples < 1 or args.execution_samples < 1:
        parser.error("sample counts must be positive")
    tools = {name: shutil.which(name) for name in ("cargo", "opt-21", "clang-21", "cc")}
    if not all(tools.values()):
        parser.error("cargo, opt-21, clang-21 and cc must be on PATH")
    with TemporaryDirectory(prefix="ash-llvm-qualification-") as scratch:
        directory = Path(scratch)
        wrappers = directory / "tools"
        wrappers.mkdir()
        for tool in tools:
            script = wrappers / tool
            script.write_text(WRAPPER)
            script.chmod(0o700)
        env = dict(
            os.environ,
            PATH=str(wrappers) + os.pathsep + os.environ["PATH"],
            ASH_QUALIFY_TOOLS=json.dumps(tools),
            ASH_QUALIFY_LOG=str(directory / "tools.jsonl"),
        )
        ash = args.ash.resolve(strict=True)
        cache = args.cache.resolve()
        fixtures = {
            "scalar": SCALAR,
            "checked": (ROOT / "tests/fixtures/program-build-llvm/checked-i32.ash").read_text(),
            "handler": handler(1),
            "handler_batch": handler(64),
        }
        report = {}
        for name, source in fixtures.items():
            entry = directory / f"{name}.ash"
            entry.write_text(source)
            binaries = {backend: directory / f"{name}-{backend}" for backend in BACKENDS}
            builds = {backend: [] for backend in BACKENDS}
            for index in range(args.build_samples + 1):
                # Warm once, then alternate order to keep tool/cache drift paired.
                for backend in BACKENDS if index % 2 == 0 else reversed(BACKENDS):
                    sample = measured_build(ash, entry, backend, binaries[backend], cache, env)
                    if index:
                        builds[backend].append(sample)
            samples = {backend: [] for backend in BACKENDS}
            for index in range(args.execution_samples):
                for backend in BACKENDS if index % 2 == 0 else reversed(BACKENDS):
                    elapsed, output = timed([binaries[backend]])
                    assert output == b"true\n", (name, backend, output)
                    samples[backend].append(elapsed / 1e6)
            report[name] = {
                backend: {
                    "build_ms": {
                        phase: median(sample[phase] for sample in builds[backend])
                        for phase in builds[backend][0]
                    },
                    "execution_ms": round(median(samples[backend]), 3),
                    "file_bytes": binaries[backend].stat().st_size,
                    "text_bytes": text_bytes(binaries[backend]),
                }
                for backend in BACKENDS
            }
        machine = platform.uname()
        print(json.dumps({
            "system": f"{machine.system} {machine.release} {machine.machine}",
            "toolchain": subprocess.check_output([tools["clang-21"], "--version"], text=True).splitlines()[0],
            "build_samples": args.build_samples,
            "execution_samples": args.execution_samples,
            "results": report,
            "ir": inspect_ir(directory),
        }, indent=2))


if __name__ == "__main__":
    main()
