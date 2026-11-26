#!/usr/bin/env python3
"""Measure the two DN-0071 shared handler calling conventions."""

import argparse
import hashlib
import json
import os
import platform
import subprocess
from pathlib import Path
from time import perf_counter_ns

from benchmark import inspect, run, summarize, timed
from shared_native import Native, disassemble, reaches_callback
from verify import HERE, ROOT, shared_source

FORMS = ("ordinary", "local")
LEVELS = ("O0", "O2")
BATCHES = ("accept", "decline", "mixed")
CODING = "0123456789ABCDEFGHIJKLMNOPQRSTUV"


def command_args(rows):
    def code(row):
        bits = 16 if row["op"] == "and" else 0
        for i, bit in enumerate(row["inputs"]):
            bits |= int(bit) << (3 - i)
        return CODING[bits]

    return "".join(map(code, rows)), "".join(str(int(row["expected"])) for row in rows)


def measure_part(operation, *args):
    start = perf_counter_ns()
    operation(*args)
    return perf_counter_ns() - start


def native_samples(directory, entry, batch_args, rust, args):
    natives = {form: Native(directory / form, entry, args, form) for form in FORMS}
    harness = directory / "benchmark.o"
    run(*natives["ordinary"].clang, "-O2", "-Wall", "-Wextra", "-c", HERE / "shared-benchmark.c",
        "-o", harness)
    results = {f"{form}-{level}": [] for level in LEVELS for form in FORMS}
    images = {}
    for i, rust_sample in enumerate(rust["samples"]):
        for level in LEVELS:
            for form in FORMS[::(-1 if i % 2 else 1)]:
                native = natives[form]
                lane = f"{form}-{level}"
                caller = native.directory / f"caller-{level}.o"
                method = native.directory / f"method-{level}.o"
                image = native.directory / level
                caller_ns = measure_part(native.compile, native.caller, caller, level)
                method_ns = measure_part(native.compile, native.method, method, level)
                link_ns = measure_part(native.link, image, (caller, method, harness), False)
                one_shot_ns = timed(image, "0", *batch_args["mixed"])
                steady_ns = [int(run(image, str(args.native_rounds), *batch_args[batch]))
                             for batch in BATCHES]
                prefix = rust_sample[1 + FORMS.index(form)]
                end_to_end_ns = (
                    prefix["core_ns"] + prefix["lower_ns"] + prefix["emit_ns"] + prefix["drop_ns"]
                    + caller_ns + method_ns + link_ns + one_shot_ns
                )
                results[lane].append({
                    "steady_ns": steady_ns, "caller_ns": caller_ns, "method_ns": method_ns,
                    "compile_ns": caller_ns + method_ns, "link_ns": link_ns, "one_shot_ns": one_shot_ns,
                    "end_to_end_ns": end_to_end_ns,
                })
                images[lane] = image

    code = {}
    for lane, image in images.items():
        form, level = lane.split("-")
        native = natives[form]
        method_symbol = "shared_ask" if form == "ordinary" else "shared_ask_step"
        code[lane] = {
            part: inspect(native.directory / f"{part}-{level}.o") for part in ("caller", "method")
        }
        symbols = ["shared_xor", "shared_and", method_symbol]
        if form == "ordinary":
            symbols.extend(("shared_after_xor", "shared_after_and"))
        for symbol in symbols:
            code[lane][symbol] = disassemble(image, symbol).split("Disassembly of section .text:")[-1].strip()
        if form == "ordinary":
            code[lane]["reaches_indirect"] = reaches_callback(image)
        if level == "O2":
            for part in ("caller", "method"):
                optimized = native.directory / f"{part}-optimized.ll"
                run(args.opt, "-passes=default<O2>,verify", "-S", getattr(native, part), "-o", optimized)
                code[lane][f"{part}_optimized_ir"] = "\n".join(
                    line for line in optimized.read_text().splitlines()
                    if not line.startswith(("; ModuleID =", "source_filename ="))
                )

    baseline = natives["ordinary"]
    combined = baseline.directory / "combined"
    baseline.link(combined, (baseline.combined(), harness), False)
    run(combined, "0", *batch_args["mixed"])
    code["ordinary-combined-O2"] = {
        "reaches_indirect": reaches_callback(combined),
        **{symbol: disassemble(combined, symbol).split("Disassembly of section .text:")[-1].strip()
           for symbol in ("shared_xor", "shared_and")},
    }
    return results, code


def stats(rust, native, batches, args):
    summary = {}
    for i, lane in enumerate(("core", "block-ordinary", "block-local")):
        rows = [sample[i] for sample in rust["samples"]]
        rounds = args.block_rounds if i else args.core_rounds
        keys = ["core_ns", "end_to_end_ns"] + (["lower_ns", "emit_ns", "drop_ns"] if i else [])
        summary[lane] = {key.replace("_ns", "_ms"): summarize(rows, key, 1e6) for key in keys}
        summary[lane]["ns_per_input"] = {
            batch: summarize([{"ns": row["steady_ns"][j]} for row in rows],
                             "ns", rounds * len(batches[batch]))
            for j, batch in enumerate(BATCHES)
        }
    for lane, rows in native.items():
        keys = ("compile_ns", "caller_ns", "method_ns", "link_ns", "one_shot_ns", "end_to_end_ns")
        summary[lane] = {key.replace("_ns", "_ms"): summarize(rows, key, 1e6) for key in keys}
        summary[lane]["ns_per_input"] = {
            batch: summarize([{"ns": row["steady_ns"][j]} for row in rows],
                             "ns", args.native_rounds * len(batches[batch]))
            for j, batch in enumerate(BATCHES)
        }
    paired = {}
    for level in LEVELS:
        pairs = list(zip(native[f"ordinary-{level}"], native[f"local-{level}"], strict=True))
        paired[level] = {
            batch: summarize(
                [{"saved": ordinary["steady_ns"][j] - local["steady_ns"][j]} for ordinary, local in pairs],
                "saved", args.native_rounds * len(batches[batch]),
            )
            for j, batch in enumerate(BATCHES)
        }
    return summary, paired


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new directory for the receipt and LLVM artifacts")
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--core-rounds", type=int, default=300)
    parser.add_argument("--block-rounds", type=int, default=50000)
    parser.add_argument("--native-rounds", type=int, default=1500000)
    parser.set_defaults(clang="clang-21", llvm_as="llvm-as-21", opt="opt-21")
    args = parser.parse_args()
    settings = {name: getattr(args, name)
                for name in ("samples", "core_rounds", "block_rounds", "native_rounds")}
    if not all(0 < count <= 2**32 - 1 for count in settings.values()):
        parser.error("samples and rounds must be positive 32-bit counts")
    os.sched_setaffinity(0, {args.cpu})
    directory = args.output.resolve()
    directory.mkdir()
    entry = directory / "shared-handler.ash"
    rows = json.loads((HERE / "shared-handler-cases.json").read_text())
    batches = {
        "accept": [row for row in rows if row["inputs"][0]],
        "decline": [row for row in rows if not row["inputs"][0]],
        "mixed": rows,
    }
    entry.write_text(shared_source(rows))
    for batch in BATCHES[:2]:
        entry.with_suffix(f".{batch}.ash").write_text(shared_source(batches[batch]))
    subprocess.run(
        ["cargo", "test", "--release", "--lib", "--offline", "--locked",
         "dn0071::lower::handler::shared::benchmark::shared_costs", "--", "--exact", "--ignored"],
        cwd=ROOT, env=dict(os.environ, ASH_DN0071_ENTRY=str(entry),
                           ASH_DN0071_BENCH=json.dumps(settings)), check=True,
    )
    rust = json.loads(entry.with_suffix(".rust.json").read_text())
    batch_args = {name: command_args(rows) for name, rows in batches.items()}
    native, code = native_samples(directory, entry, batch_args, rust, args)
    summary, paired = stats(rust, native, batches, args)
    receipt = {
        "checkout_head": run("git", "-C", ROOT, "rev-parse", "HEAD"),
        "platform": platform.platform(), "cpu": args.cpu,
        "cpu_model": next(line.split(":", 1)[1].strip()
                          for line in Path("/proc/cpuinfo").read_text().splitlines()
                          if line.startswith("model name")),
        "clang": run(args.clang, "--version").splitlines()[0],
        "settings": settings, "batch_arguments": batch_args,
        "input_sha256": {
            path.name: hashlib.sha256(path.read_bytes()).hexdigest() for path in [
                entry, *sorted(directory.glob("*.ll")),
                *(HERE / name for name in ("shared-handler-cases.json", "shared-handler.rs",
                                          "shared-blocks.rs", "shared-local.rs", "shared-bench.rs",
                                          "shared-benchmark.c", "shared_native.py", "benchmark_shared.py")),
            ]
        },
        "summary_median_min_max": summary, "paired_savings_ns_per_input": paired,
        "rust": {"tool": run("rustc", "--version"), **rust}, "native_samples": native, "code": code,
    }
    (directory / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"summary": summary, "paired_savings_ns_per_input": paired}, indent=2))


if __name__ == "__main__":
    main()
