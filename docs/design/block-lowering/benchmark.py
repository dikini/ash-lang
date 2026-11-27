#!/usr/bin/env python3
"""Measure the DN-0071 handler through Core, blocks, and LLVM 21."""

import argparse
import hashlib
import json
import os
import platform
import re
import statistics
import subprocess
from pathlib import Path
from time import perf_counter_ns

from verify import CASES, HERE, ROOT, ash_bool, ash_tuple, reference_source

VARIANTS = ("ordinary", "local")
NATIVE_LANES = [(variant, level) for level in ("O0", "O2") for variant in VARIANTS]
ROWS = CASES["handler"]
INPUTS = "".join(str(4 * a + 2 * p + m) for a, p, m, _ in ROWS)
EXPECTED = "".join(str(int(row[3])) for row in ROWS)


def run(*command):
    return subprocess.check_output(command, text=True).strip()


def timed(*command):
    start = perf_counter_ns()
    run(*command)
    return perf_counter_ns() - start


def native_inputs(directory):
    clang = ["clang-21", f"--target={CASES['target']}", "-Werror"]
    harness = directory / "harness.o"
    run(*clang, "-O2", "-Wall", "-Wextra", "-c", HERE / "benchmark.c", "-o", harness)
    adapters = {}
    for variant, worker, template in (
        ("ordinary", "dispatch_calls", "handler-abi.ll"),
        ("local", "dispatch", "reference-abi.ll"),
    ):
        adapter = directory / f"{variant}-abi.ll"
        text = (HERE / template).read_text().replace("test_dispatch_calls(", "test_dispatch(")
        adapter.write_text(
            f'target triple = "{CASES["target"]}"\n\n'
            f"declare i1 @{worker}(i1, i1, i1)\n\n{text}"
        )
        adapters[variant] = adapter.with_suffix(".o")
        run(*clang, "-O2", "-c", adapter, "-o", adapters[variant])

        ir = directory / f"handler.{variant}.ll"
        run("opt-21", "-passes=verify", "-disable-output", ir)
        run("opt-21", "-passes=default<O2>", "-S", ir, "-o",
            directory / f"{variant}-optimized.ll")
    return clang, harness, adapters


def inspect(obj):
    assembly = run("llvm-objdump-21", "-d", "--no-show-raw-insn", obj)
    obj.with_suffix(".asm").write_text(assembly + "\n")
    section_sizes = run("llvm-size-21", "-A", obj).splitlines()
    text_bytes = next(int(line.split()[1]) for line in section_sizes if line.startswith(".text "))
    stack = {}
    for line in obj.with_suffix(".su").read_text().splitlines():
        site, count, kind = line.rsplit(maxsplit=2)
        if kind != "static":
            raise ValueError(f"unexpected stack usage {line}")
        stack[site.rsplit(":", 1)[-1]] = int(count)
    return {
        "text_bytes": text_bytes,
        "call_sites": len(re.findall(r"^\s*[0-9a-f]+:\s+callq\b", assembly, re.MULTILINE)),
        "stack_bytes_by_symbol": stack,
    }


def native_samples(directory, rust, samples, rounds):
    clang, harness, adapters = native_inputs(directory)
    results = {}
    for index in range(samples):
        # Rotate lanes so they do not always follow the same neighbor.
        lanes = NATIVE_LANES[index % len(NATIVE_LANES):] + NATIVE_LANES[:index % len(NATIVE_LANES)]
        for variant, level in lanes:
            name = f"{variant}-{level}"
            ir = directory / f"handler.{variant}.ll"
            obj = directory / f"{name}.o"
            exe = directory / name
            compile_ns = timed(*clang, f"-{level}", "-fstack-usage", "-c", ir, "-o", obj)
            link_ns = timed(*clang, harness, adapters[variant], obj, "-o", exe)
            one_shot_ns = timed(exe, "0", INPUTS, EXPECTED)
            worker_ns = int(run(exe, str(rounds), INPUTS, EXPECTED))
            prefix = rust["samples"][index][1 + VARIANTS.index(variant)]
            end_to_end_ns = (
                prefix["prepare_ns"] + prefix["emit_ns"] + prefix["teardown_ns"]
                + compile_ns + link_ns + one_shot_ns
            )
            results.setdefault(name, []).append({
                "worker_ns": worker_ns, "compile_ns": compile_ns, "link_ns": link_ns,
                "one_shot_ns": one_shot_ns, "end_to_end_ns": end_to_end_ns,
            })
    shapes = {f"{variant}-{level}": inspect(directory / f"{variant}-{level}.o")
              for variant, level in NATIVE_LANES}
    code = []
    for variant in VARIANTS:
        text = directory / f"{variant}-O2.text"
        run("llvm-objcopy-21", f"--dump-section=.text={text}",
            directory / f"{variant}-O2.o", directory / f"{variant}-O2-copy.o")
        code.append(text.read_bytes())
    return results, shapes, code[0] == code[1]


def summarize(samples, key, divisor):
    values = [row[key] / divisor for row in samples]
    return [round(statistic(values), 3) for statistic in (statistics.median, min, max)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the receipt and artifacts")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--core-rounds", type=int, default=4000)
    parser.add_argument("--block-rounds", type=int, default=200000)
    parser.add_argument("--native-rounds", type=int, default=4000000)
    args = parser.parse_args()
    if not 0 < args.samples or not all(
        0 < rounds <= 2**32 - 1 for rounds in (args.core_rounds, args.block_rounds, args.native_rounds)
    ):
        parser.error("samples and rounds must be positive, and rounds must fit in u32")
    os.sched_setaffinity(0, {args.cpu})
    directory = args.output.resolve()
    directory.mkdir()
    entry = directory / "handler.ash"
    entry.write_text(reference_source(
        "handler", "Bool", [f"dispatch {ash_tuple(map(ash_bool, row[:3]))}" for row in ROWS],
    ))
    settings = {"samples": args.samples, "core_rounds": args.core_rounds,
                "block_rounds": args.block_rounds}
    subprocess.run(
        ["cargo", "test", "--release", "--lib", "--offline", "--locked",
         "dn0071::benchmark::fixed_handler_costs", "--", "--exact", "--ignored"],
        cwd=ROOT, env=dict(os.environ, ASH_DN0071_ENTRY=str(entry),
                           ASH_DN0071_BENCH=json.dumps(settings)), check=True,
    )
    rust = json.loads(entry.with_suffix(".rust.json").read_text())
    native, shapes, o2_equal = native_samples(directory, rust, args.samples, args.native_rounds)
    summary = {}
    for i, (lane, rounds) in enumerate(zip(
        ("Core", "block-ordinary", "block-local"),
        (args.core_rounds, args.block_rounds, args.block_rounds),
    )):
        rows = [sample[i] for sample in rust["samples"]]
        summary[lane] = {
            "ns_per_input": summarize(rows, "worker_ns", len(ROWS) * rounds),
            "prepare_ms": summarize(rows, "prepare_ns", 1_000_000),
            "end_to_end_ms": summarize(rows, "end_to_end_ns", 1_000_000),
        }
    for lane, rows in native.items():
        summary[lane] = {
            "ns_per_input": summarize(rows, "worker_ns", len(ROWS) * args.native_rounds),
            "compile_ms": summarize(rows, "compile_ns", 1_000_000),
            "one_shot_ms": summarize(rows, "one_shot_ns", 1_000_000),
            "end_to_end_ms": summarize(rows, "end_to_end_ns", 1_000_000),
        }
    receipt = {
        "platform": platform.platform(), "cpu": args.cpu,
        "cpu_model": next(line.split(":", 1)[1].strip()
                          for line in Path("/proc/cpuinfo").read_text().splitlines()
                          if line.startswith("model name")),
        "rust": run("rustc", "--version"),
        "clang": run("clang-21", "--version").splitlines()[0],
        "target": CASES["target"], "reference_core": CASES["reference_core"],
        "checkout_head": run("git", "-C", ROOT, "rev-parse", "HEAD"),
        "probe_sha256": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted(HERE.iterdir())
            if path.name != "benchmark-results.json" and path.suffix != ".md" and path.is_file()
        },
        "source_sha256": hashlib.sha256(entry.read_bytes()).hexdigest(),
        "worker_ir_sha256": {
            variant: hashlib.sha256(entry.with_suffix(f".{variant}.ll").read_bytes()).hexdigest()
            for variant in VARIANTS
        },
        "settings": {**settings, "native_rounds": args.native_rounds},
        "inputs": INPUTS, "expected": EXPECTED,
        "summary_median_min_max": summary, "core_counts": rust["core_counts"],
        "native_shapes": shapes, "o2_worker_text_identical": o2_equal,
        "rust_samples": rust["samples"], "native_samples": native,
    }
    (directory / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"timings": summary, "core": rust["core_counts"], "native": shapes,
                      "o2_worker_text_identical": o2_equal}, indent=2))


if __name__ == "__main__":
    main()
