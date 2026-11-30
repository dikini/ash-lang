#!/usr/bin/env python3
"""Measure ordered graph backtracking from the Ash fixture against Python."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIXTURE = ROOT / "tests/fixtures/backtracking-graph/search.ash"
sys.path.insert(0, str(HERE.parent / "pure"))
import run as timing


def expected_route(goal):
    if goal == 9:
        return "Miss"
    route = "Nil"
    for index in range(8, 0, -1):
        label = 20 if index == 1 else 21
        route = f"Cons(Edge({label}, Step({index})), {route})"
    return f"Hit(Route(Start, {route}))"


def prepare_case(directory, depth, goal):
    directory.mkdir()
    entry = directory / "entry.ash"
    shutil.copyfile(HERE / "entry.ash", entry)
    shutil.copyfile(FIXTURE, directory / "search.ash")
    (directory / "size.ash").write_text(
        f"pub depth : Unit -> Int\ndepth () = {depth}\n\n"
        f"pub goal : Unit -> Int\ngoal () = {goal}\n"
    )
    return entry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ash", default=ROOT / "target/release/ash", type=Path)
    parser.add_argument("--depth", action="append", type=timing.positive_int)
    parser.add_argument("--repeats", default=7, type=timing.positive_int)
    parser.add_argument("--warmups", default=2, type=timing.nonnegative_int)
    parser.add_argument("--goal", choices=("hit", "miss"), default="hit")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--cargo-target-dir", type=Path, default=ROOT / "target")
    parser.add_argument("--compiler-source-root", type=Path, default=ROOT,
                        help="compiler checkout to fingerprint when building hosts")
    backends = parser.add_mutually_exclusive_group()
    backends.add_argument("--source-only", action="store_true")
    backends.add_argument("--standalone", action="store_true",
                          help="also build and measure standalone LLVM")
    args = parser.parse_args()
    ash = args.ash.resolve()
    if sys.platform != "linux" or not timing.TIME.is_file():
        parser.error("Linux and GNU /usr/bin/time are required")
    if not ash.is_file() or not os.access(ash, os.X_OK):
        parser.error(f"Ash executable missing: {ash}")
    depths = list(dict.fromkeys(args.depth or [6, 9, 12]))
    if max(depths) > 20:
        parser.error("depth above 20 exceeds a microbenchmark-size graph")
    goal = 8 if args.goal == "hit" else 9
    expected = expected_route(goal)
    output = (args.output or ROOT / "target/search-benchmark" / str(time.time_ns())).resolve()
    output.mkdir(parents=True, exist_ok=False)
    entries = {depth: prepare_case(output / str(depth), depth, goal) for depth in depths}
    python = Path(sys.executable).resolve()
    inputs = [
        ash, python, timing.TIME, FIXTURE, Path(__file__).resolve(),
        Path(timing.__file__), HERE / "entry.ash", HERE / "search.py",
        *(path for entry in entries.values() for path in entry.parent.glob("*.ash")),
    ]
    if not args.source_only:
        compiler_root = args.compiler_source_root.resolve()
        inputs.extend(compiler_root / name for name in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "build.rs"))
        inputs.extend(compiler_root.glob(".cargo/*.toml"))
        inputs.extend(compiler_root.glob("locales/*.ftl"))
        inputs.extend(path for path in (compiler_root / "src").rglob("*") if path.is_file())
    llvm_tools = {}
    if args.standalone:
        for name in ("clang-21", "opt-21", "llvm-objcopy-21"):
            tool = shutil.which(name)
            if tool is None:
                parser.error(f"{name} is required for the LLVM lane")
            tool = Path(tool).resolve()
            inputs.append(tool)
            version = subprocess.check_output([tool, "--version"], text=True).strip()
            if "21.1.8" not in version.split():
                parser.error(f"{name} must be version 21.1.8")
            llvm_tools[name] = {"path": str(tool), "version": version}
    receipt = {
        "schema_version": 1,
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "platform": platform.platform(),
        "cpu_model": next((line.split(":", 1)[1].strip()
                           for line in Path("/proc/cpuinfo").read_text().splitlines()
                           if line.startswith("model name")), "unknown"),
        "cpu_affinity": sorted(os.sched_getaffinity(0)),
        "python": sys.version,
        "rustc": subprocess.check_output(["rustc", "--version"], cwd=ROOT, text=True).strip(),
        "llvm_tools": llvm_tools,
        "git_head": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        "git_status": subprocess.check_output(["git", "status", "--short"], cwd=ROOT, text=True),
        "arguments": vars(args),
        "order_seed": 0,
        "inputs_before": timing.fingerprint(inputs),
        "cases": {},
        "complete": False,
    }
    rng = random.Random(receipt["order_seed"])
    try:
        for depth, entry in entries.items():
            case = {
                "vertices": (1 << depth) + 8 + (goal == 9),
                "expected": expected,
                "build": {},
                "warmups": {},
                "runs": {},
            }
            receipt["cases"][depth] = case
            print(f"Depth {depth}, {case['vertices']} vertices", flush=True)
            lanes = {
                "source_core": ([ash, entry], f"{expected} : Result<Route<Vertex, Int>>"),
                "python": ([python, "-I", "-B", HERE / "search.py", str(depth), str(goal)], expected),
            }
            if not args.source_only:
                selected = ("evaluator", "standalone") if args.standalone else ("evaluator",)
                for backend in selected:
                    host = entry.parent / backend
                    command = [
                        ash, "build", "--backend", backend, "--output", host,
                    ]
                    if backend == "evaluator":
                        command.extend(("--cargo-target-dir", args.cargo_target_dir.resolve()))
                    sample = timing.measure([*command, entry], 1200)
                    case["build"][backend] = sample
                    timing.require_success(sample)
                    result = f"{expected} : Result<Route<Vertex, Int>>" if backend == "standalone" else expected
                    lanes[backend] = ([host], result)
            case["host_hashes"] = timing.fingerprint(
                entry.parent / backend for backend in case["build"]
            )
            for round_index in range(args.warmups + args.repeats):
                order = list(lanes)
                rng.shuffle(order)
                results = case["warmups"] if round_index < args.warmups else case["runs"]
                for lane in order:
                    argv, result = lanes[lane]
                    sample = timing.measure(argv, 120)
                    results.setdefault(lane, []).append(sample)
                    timing.require_success(sample, result)
            case["summary"] = {lane: timing.summarize(samples) for lane, samples in case["runs"].items()}
            for lane, summary in case["summary"].items():
                wall_ms = summary["wall_seconds"]["median"] * 1000
                cpu_ms = summary["cpu_seconds"]["median"] * 1000
                rss_kib = summary["peak_rss_kib"]["median"]
                print(f"  {lane:<12} {wall_ms:8.1f} ms wall  {cpu_ms:8.1f} ms CPU  {rss_kib:>8} KiB")
        receipt["inputs_after"] = timing.fingerprint(inputs)
        if receipt["inputs_before"] != receipt["inputs_after"]:
            raise RuntimeError("benchmark inputs changed during measurement")
        receipt["complete"] = True
    finally:
        path = output / "results.json"
        path.write_text(json.dumps(receipt, indent=2, default=str) + "\n")
        print(f"Receipt: {path}")


if __name__ == "__main__":
    main()
