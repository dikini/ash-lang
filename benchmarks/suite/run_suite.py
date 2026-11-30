#!/usr/bin/env python3
"""Run the pinned Ash benchmark suite or its independent backend probes."""

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys
from uuid import uuid4

from oracles import prime_lines

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROGRAMS = HERE / "programs"
PROBES = HERE / "probes"
TARGET = "x86_64-unknown-linux-gnu"
ASH_LANES = {"core": "evaluator", "standalone": "standalone"}
LANES = (*ASH_LANES, "c", "rust", "python", "typescript")
PINS = {
    "clang": ("21.1.8", "clang-21"),
    "opt": ("21.1.8", "opt-21"),
    "objcopy": ("21.1.8", "llvm-objcopy-21"),
    "ar": ("21.1.8", "llvm-ar-21"),
    "rustc": ("1.97.1", "rustc"),
    "cargo": ("1.97.1", "cargo"),
    "python": ("3.12.9", "python3"),
    "node": ("v24.0.1", "node"),
    "tsc": ("5.9.3", str(HERE / "toolchain/node_modules/typescript/lib/tsc.js")),
}
EXECUTION_BOUNDARY = (
    "Fresh process from spawn through exit, including startup, workload, "
    "result output and teardown. Oracle checked afterward."
)

# Reuse the original timer, input generator, and oracles.
sys.path.insert(0, str(HERE.parent / "search"))
sys.path.insert(0, str(HERE.parent / "pure"))
import run as timing
sys.path.pop(0)
# The two retained runners originally both used run.py as their executable name.
search_spec = importlib.util.spec_from_file_location("search_benchmark", HERE.parent / "search/run.py")
search = importlib.util.module_from_spec(search_spec)
search_spec.loader.exec_module(search)


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def source_record(path, generated=()):
    record = {
        "path": str(path.relative_to(ROOT)) if path.is_relative_to(ROOT) else str(path),
        "sha256": digest(path),
    }
    if path in generated:
        record["content"] = path.read_text()
    return record


def validate_sample(sample, expected=None, trim_end=False, expected_reason=None):
    if sample["exit_code"] != (2 if expected_reason else 0) or sample["timed_out"]:
        return False
    if expected_reason:
        try:
            diagnostic = json.loads(sample["stderr"])
        except ValueError:
            return False
        if not isinstance(diagnostic, dict) or diagnostic.get("reason") != expected_reason:
            return False
    observed = sample["stdout"].rstrip() if trim_end else sample["stdout"]
    return expected is None or expected == observed


def sample_command(argv, phase, timeout, expected=None, trim_end=False,
                   round_index=None, position=None, expected_reason=None):
    try:
        sample = timing.measure(argv, timeout)
    except OSError as error:
        sample = {
            "argv": list(map(str, argv)),
            "exit_code": None, "timed_out": False, "stdout": "", "stderr": str(error),
            "wall_seconds": None, "user_seconds": None, "system_seconds": None,
            "cpu_seconds": None, "peak_rss_kib": None,
        }
    sample.update(phase=phase, round=round_index, position=position, returncode=sample["exit_code"])
    sample["valid"] = validate_sample(sample, expected, trim_end, expected_reason)
    if not sample["valid"]:
        if sample["timed_out"]:
            failure = "timeout"
        elif sample["exit_code"] is None:
            failure = "spawn"
        elif sample["exit_code"] != 0:
            failure = "command"
        else:
            failure = "oracle"
        sample["failure_phase"] = phase
        sample["failure"] = failure
    return sample


def available_tool(name, executable, expected, version_argv=None):
    path = shutil.which(str(executable))
    if path is None or not Path(path).is_file():
        return {"issue": f"Tool missing: {executable}", "pin": expected}
    path = Path(path).resolve()
    argv = [str(path), "--version"] if version_argv is None else version_argv
    try:
        version = subprocess.check_output(argv, text=True, stderr=subprocess.STDOUT, cwd=ROOT).strip()
    except subprocess.CalledProcessError as error:
        return {"issue": "Version check failed", "path": str(path), "version": error.output, "pin": expected}
    record = {"path": str(path), "version": version, "sha256": digest(path), "pin": expected}
    if expected and not re.search(r"(?<![\w.])" + re.escape(expected) + r"(?![\w.])", version):
        record["issue"] = f"{name} does not match {expected}"
    return record


def collect_tools(args, mode):
    names = ("clang", "opt", "objcopy", "ar", "rustc", "cargo") if mode == "probes" else PINS
    result = {}
    for name in names:
        expected, executable = PINS[name]
        if name == "tsc":
            continue
        if name == "python":
            executable = args.python
        if name == "node":
            executable = args.node
        if name in ("cargo", "rustc"):
            try:
                executable = subprocess.check_output(
                    ["rustup", "which", "--toolchain", expected, name],
                    text=True, stderr=subprocess.STDOUT, cwd=ROOT,
                ).strip()
            except (OSError, subprocess.CalledProcessError) as error:
                result[name] = {"pin": expected, "issue": str(error)}
                continue
        result[name] = available_tool(name, executable, expected)
    if mode != "probes":
        tsc = args.tsc.resolve()
        if "issue" in result["node"]:
            result["tsc"] = {"issue": "Node required to check tsc", "pin": PINS["tsc"][0]}
        elif not tsc.is_file():
            result["tsc"] = {"issue": f"Tool missing: {tsc}", "pin": PINS["tsc"][0]}
        else:
            # A package library script is intentionally run via the pinned Node binary.
            argv = [result["node"]["path"], str(tsc), "--version"]
            result["tsc"] = available_tool("tsc", argv[0], PINS["tsc"][0], argv)
            result["tsc"].update(path=str(tsc), sha256=digest(tsc))
            compiler = tsc.with_name("_tsc.js")
            if compiler.is_file():
                result["tsc"]["implementation"] = source_record(compiler)
    result["gnu_time"] = available_tool("gnu_time", timing.TIME, None)
    return result


def machine():
    info = Path("/proc/cpuinfo").read_text().splitlines()
    memory = Path("/proc/meminfo").read_text().splitlines()
    governors = sorted({path.read_text().strip() for path in
                        Path("/sys/devices/system/cpu").glob("cpu*/cpufreq/scaling_governor")})
    return {
        "system": platform.platform(), "architecture": platform.machine(),
        "libc": list(platform.libc_ver()), "target": TARGET,
        "cpu_model": next(line.split(":", 1)[1].strip() for line in info if line.startswith("model name")),
        "memory": next(line.split(":", 1)[1].strip() for line in memory if line.startswith("MemTotal")),
        "logical_cpus": os.cpu_count(), "affinity": sorted(os.sched_getaffinity(0)),
        "scaling_governors": governors,
    }


def compiler_snapshot():
    compiler_roots = (".cargo", "Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain.toml",
                      "src", "libraries", "locales")
    changed = git("status", "--porcelain", "--untracked-files=all", "--", *compiler_roots)
    if changed:
        raise RuntimeError(f"the compiler/runtime inputs differ from HEAD:\n{changed}")
    paths = [ROOT / path for path in git("ls-files", "--", *compiler_roots).splitlines()]
    by_path = {str(path.relative_to(ROOT)): digest(path) for path in paths}
    return hashlib.sha256(json.dumps(by_path, sort_keys=True).encode()).hexdigest()


def base_case(workload, title, inputs, expected, suffix="", oracle=None, **extra):
    return {
        "id": workload + suffix, "workload": workload, "title": title, "input": inputs,
        "expected_stdout": expected,
        "oracle": oracle or "Exact stdout bytes (UTF-8), successful exit and no timeout.",
        "boundary": EXECUTION_BOUNDARY, **extra,
    }


def native_case(name, filename=None):
    stem = PROGRAMS / (filename or name)
    return {lane: [stem.with_suffix(suffix)] for lane, suffix in
            (("c", ".c"), ("rust", ".rs"), ("python", ".py"), ("typescript", ".ts"))}


def plan_cases(profile, output):
    pure = HERE.parent / "pure"
    for workload, title, inputs in (
        ("fibonacci", "Recursive Fibonacci", {"start": 0, "exclusive_end": 22}),
        ("boolean_map_fold", "Boolean linked-list map/fold", {"elements": 400}),
    ):
        sources = native_case(workload)
        sources.update(core=[pure / f"{workload}.ash"], standalone=[pure / f"{workload}.ash"],
                       python=[pure / f"{workload}.py"])
        result_type = "Int" if workload == "fibonacci" else "Bool"
        yield base_case(workload, title, inputs, timing.CASES[workload] + "\n",
                        standalone_type=result_type), sources, [], []

    if profile == "smoke":
        return

    for depth in (6, 9, 12):
        for goal in (8, 9):
            entry = search.prepare_case(output / f"graph-{depth}-{goal}-inputs", depth, goal)
            sources = native_case("graph")
            ash_sources = [entry, entry.with_name("search.ash"), entry.with_name("size.ash")]
            sources.update(core=ash_sources, standalone=ash_sources, python=[search.HERE / "search.py"])
            title = f"Ordered graph backtracking · depth {depth} · {'hit' if goal == 8 else 'miss'}"
            yield base_case("graph", title, {
                "depth": depth, "goal": goal, "vertices": (1 << depth) + 8 + (goal == 9),
            }, search.expected_route(goal) + "\n", f"-{depth}-{goal}",
               standalone_type="Result<Route<Vertex, Int>>"), sources, [str(depth), str(goal)], ash_sources

    for name in ("QwQ", "T_T"):
        title = f"Hello world · {name}" + (" · upstream fixture" if name == "T_T" else "")
        yield base_case("helloworld", title, {"argv": [name], "upstream_timed": name == "QwQ"},
                        f"Hello world {name}!", f"-{name}",
                        oracle="Successful exit and exact payload after upstream TrimEnd.",
                        trim_end=True), native_case("helloworld"), [name], []

    hello = PROGRAMS / "helloworld.ash"
    yield (base_case("helloworld", "Hello world · fixed Ash input", {"name_in_source": "QwQ"},
                     '"Hello world QwQ!"\n', "-ash-fixed",
                     adaptation="The input is fixed in source and the executable renders a quoted String. "
                     "The greeting is preformatted. This measures startup and observation alone.",
                     standalone_type="String"),
           {"core": [hello], "standalone": [hello]}, [], [])

    # Independent Eratosthenes counts with odd-only extended slices, outside timing.
    nsieve_oracles = json.loads((HERE / "nsieve-oracles.json").read_text())
    for exponent in (4, 5, 10, 12):
        yield (base_case("nsieve", f"nsieve · exponent {exponent}",
                         {"exponent": exponent, "upstream_timed": exponent >= 10},
                         nsieve_oracles[str(exponent)], f"-{exponent}"),
               native_case("nsieve"), [str(exponent)], [])

    for count in (100, 200, 1000, 4000):
        yield (base_case("coro-prime-sieve", f"Coroutine prime sieve · {count}",
                         {"prime_count": count, "upstream_timed": count >= 1000},
                         prime_lines(count), f"-{count}",
                         implementation="A retained producer and ordered, dynamically extended "
                         "filter sequence are driven by an explicit synchronous control loop. "
                         "Each candidate stops at its first rejecting filter."),
               native_case("coro-prime-sieve", "coro_prime_sieve"), [str(count)], [])


def lane_commands(lane, entry, artifact, run_args, tools, cache, native_inputs):
    def tool(name):
        return tools[name]["path"]

    if lane in ASH_LANES:
        argv = [tool("ash"), "build", "--message-format", "json", "--backend",
                ASH_LANES[lane], "--target", TARGET, "--output", artifact]
        if lane == "core":
            argv.extend(("--cargo-target-dir", cache))
        for flag, path in native_inputs:
            argv.extend((flag, path))
        argv.append(entry)
        return argv, [artifact, *run_args]
    if lane == "c":
        return ([tool("clang"), "-O3", "-std=c17", "-ffp-contract=off", entry, "-o", artifact],
                [artifact, *run_args])
    if lane == "rust":
        return ([tool("rustc"), "--edition", "2024", "-C", "opt-level=3", entry, "-o", artifact],
                [artifact, *run_args])
    if lane == "typescript":
        return ([tool("node"), tool("tsc"), "--strict", "--target", "ES2022",
                 "--module", "commonjs", "--outDir", artifact.parent, entry],
                [tool("node"), artifact, *run_args])
    return None, [tool("python"), "-I", "-B", entry, *run_args]


def run_case(case, sources, arguments, generated, tools, args, rng, directory,
             only=None, native_inputs=()):
    lane_tools = {
        "core": ("ash", "cargo", "rustc"),
        "standalone": ("ash", "clang", "opt", "objcopy"),
        "c": ("clang",), "rust": ("rustc",), "python": ("python",),
        "typescript": ("tsc", "node"),
    }
    commands = {}
    case["lanes"] = {}
    print(f"{case['id']}", flush=True)
    for lane in LANES:
        if lane not in sources or (only is not None and lane not in only):
            continue
        paths = sources[lane]
        source_paths = [*paths, *(path for _, path in native_inputs)]
        record = {
            "sources": [source_record(path, generated) for path in source_paths],
            "artifact": None, "builds": [], "samples": [],
            "build_boundary": ("Interpreter startup and Python compilation are part of execution."
                               if lane == "python" else
                               "One process for source-to-executable build or TypeScript emit. "
                               "Includes compiler startup, linking where applicable, and teardown."),
        }
        case["lanes"][lane] = record
        issues = [f"{name}: {tools[name]['issue']}" for name in lane_tools[lane] if "issue" in tools[name]]
        if issues:
            record["issue"] = "Toolchain: " + "; ".join(issues)
            print(f"  {lane}: {record['issue']}", flush=True)
            continue

        build_dir = directory / case["id"] / lane
        build_dir.mkdir(parents=True)
        entry = paths[0]
        artifact = build_dir / (entry.stem + ".js" if lane == "typescript" else "program")
        # Ash measurement cases fix their inputs in source. The argv probe
        # deliberately passes a positional argument to both Ash backends.
        run_args = () if lane in ASH_LANES and args.profile != "probes" else arguments
        argv, command = lane_commands(lane, entry, artifact, run_args, tools, args.cache, native_inputs)
        if argv:
            phase = "transpile" if lane == "typescript" else "build"
            build = sample_command(argv, phase, args.build_timeout)
            if build["valid"] and not artifact.is_file():
                build.update(valid=False, failure_phase=phase, failure="missing-artifact")
            record["builds"].append(build)
            if not build["valid"]:
                if lane in ASH_LANES:
                    for line in build["stderr"].splitlines():
                        try:
                            diagnostic = json.loads(line)
                        except ValueError:
                            continue
                        if diagnostic.get("reason") == "build.standalone-unsupported-program":
                            build["failure_phase"] = "backend-preparation"
                        elif diagnostic.get("responsibility") == "source":
                            build["failure_phase"] = "source-check"
                        elif diagnostic.get("reason", "").startswith("build.native-"):
                            build["failure_phase"] = "native-build"
                    retained_logs = build_dir.glob(".ash-build/*/native-build.log")
                    build["native_logs"] = [
                        {"path": str(log.relative_to(ROOT)) if log.is_relative_to(ROOT) else str(log),
                         "text": log.read_text(errors="replace")}
                        for log in sorted(retained_logs)
                    ]
                print(f"  {lane}: {phase} failed ({build['failure']})", flush=True)
                continue
        else:
            # For Python retain the actual interpreter hash as the executable.
            artifact = Path(command[0])
        record["artifact"] = source_record(artifact)
        expected = case["expected_stdout"]
        expected_reason = None
        if lane == "standalone":
            expected_reason = case.get("standalone_reason")
            if expected_reason:
                command = [command[0], "--message-format", "json", *command[1:]]
                expected = ""
                record["expected_reason"] = expected_reason
            else:
                payload = expected.removesuffix("\n")
                expected = f"{payload} : {case['standalone_type']}\n"
            record["expected_stdout"] = expected
        commands[lane] = command, expected, expected_reason

    for round_index in range(-args.warmups, args.repeats):
        order = list(commands)
        rng.shuffle(order)
        for position, lane in enumerate(order):
            phase = "warmup" if round_index < 0 else "run"
            command, expected, expected_reason = commands[lane]
            sample = sample_command(command, phase, args.timeout, expected,
                                    case.get("trim_end", False), round_index, position,
                                    expected_reason)
            case["lanes"][lane]["samples"].append(sample)
            if not sample["valid"]:
                print(f"  {lane}: {phase} {round_index} failed ({sample['failure']})", flush=True)


def probe_cases(output, tools, args, receipt):
    float_source = ROOT / "libraries/cabi/linux-x64/float_status.c"
    provider_source = PROBES / "provider.c"
    archive = output / "libprobe.a"
    needs = ("clang", "ar")
    if all("issue" not in tools[name] for name in needs):
        objects = []
        for source in (float_source, provider_source):
            obj = output / (source.stem + ".o")
            build = sample_command([tools["clang"]["path"], "-O2", "-fno-fast-math", "-c", source, "-o", obj],
                                   "probe-provider-build", args.build_timeout)
            receipt["setup"].append(build)
            if build["valid"]:
                objects.append(obj)
        if len(objects) == 2:
            build = sample_command([tools["ar"]["path"], "rcs", archive, *objects],
                                   "probe-provider-archive", args.build_timeout)
            receipt["setup"].append(build)
            if build["valid"]:
                receipt["provider"] = {
                    "sources": [source_record(path) for path in (float_source, provider_source)],
                    "archive": source_record(archive),
                }

    libm = None
    if "issue" not in tools["clang"]:
        name = subprocess.check_output(
            [tools["clang"]["path"], "-print-file-name=libm.so.6"], text=True
        ).strip()
        path = Path(name)
        if path.is_absolute() and path.is_file():
            libm = path.resolve()
    definitions = json.loads((PROBES / "cases.json").read_text())
    for item in definitions:
        case = base_case(item["id"], item["title"], item.get("input", {}), item["expected_stdout"])
        case["purpose"] = item["purpose"]
        for name in ("standalone_type", "standalone_reason"):
            if name in item:
                case[name] = item[name]
        paths = [ROOT / path for path in (item["source"], *item.get("extra_sources", []))]
        native_inputs = []
        if item.get("native"):
            if archive.is_file():
                native_inputs.append(("--native-static", archive))
            else:
                case["issue"] = "Probe provider unavailable. See setup."
        if item.get("libm"):
            if libm is None:
                case["issue"] = "Toolchain: Clang could not locate libm.so.6"
            else:
                native_inputs.append(("--native-shared", libm))
        yield case, {lane: paths for lane in ASH_LANES}, item.get("argv", []), [], native_inputs


def successful(case, lane, repeats):
    samples = case["lanes"][lane]["samples"]
    measured = [sample for sample in samples if sample["phase"] == "run"]
    return len(measured) == repeats and all(sample["valid"] for sample in samples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=("smoke", "full", "probes"))
    parser.add_argument("--output", required=True, type=Path, help="new directory for binaries and receipt")
    parser.add_argument("--case", action="append", help="select a case ID (repeatable)")
    parser.add_argument("--seed", type=int, default=591721)
    parser.add_argument("--repeats", type=timing.positive_int)
    parser.add_argument("--warmups", type=timing.nonnegative_int)
    parser.add_argument("--timeout", type=timing.positive_float, default=120)
    parser.add_argument("--build-timeout", type=timing.positive_float, default=1200)
    parser.add_argument("--cache", type=Path, default=ROOT / "target",
                        help="shared Cargo target directory for the compiler and generated hosts")
    parser.add_argument("--python", default=sys.executable)
    parser.add_argument("--node", default=PINS["node"][1])
    parser.add_argument("--tsc", type=Path, default=Path(PINS["tsc"][1]))
    parser.add_argument("--ash-revision", help="refuse to build from another HEAD")
    args = parser.parse_args()
    args.repeats = args.repeats if args.repeats is not None else {"smoke": 2, "probes": 1, "full": 5}[args.profile]
    args.warmups = args.warmups if args.warmups is not None else int(args.profile == "full")
    args.cache = args.cache.resolve()
    if sys.platform != "linux" or platform.machine() != "x86_64" or platform.libc_ver()[0] != "glibc":
        parser.error("Run this suite on Linux x86-64 GNU.")
    revision = git("rev-parse", "HEAD")
    if args.ash_revision and revision != args.ash_revision:
        parser.error(f"HEAD {revision} does not match requested Ash revision {args.ash_revision}")
    compiler_before = compiler_snapshot()
    # Keep the compiler and generated evaluator on the same Rust profile and source tree.
    for key in tuple(os.environ):
        if key.startswith(("CARGO_PROFILE_RELEASE_", "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_")):
            del os.environ[key]
    for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WORKSPACE_WRAPPER",
                "NODE_OPTIONS", "CARGO_BUILD_TARGET", "LD_PRELOAD", "LD_LIBRARY_PATH"):
        os.environ.pop(key, None)
    os.environ.update(LC_ALL="C", TZ="UTC", RUSTC_WRAPPER="", RUSTUP_TOOLCHAIN=PINS["rustc"][0])
    tools = collect_tools(args, args.profile)
    if "issue" in tools["gnu_time"] or "GNU" not in tools["gnu_time"].get("version", ""):
        parser.error("GNU /usr/bin/time is required.")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    receipt_path = output / "receipt.json"
    probe_mode = args.profile == "probes"
    collection = "probes" if probe_mode else "cases"
    upstream = json.loads((HERE / "reference.json").read_text())["upstream"]
    inputs = [Path(__file__).resolve(), Path(timing.__file__), Path(search.__file__),
              HERE / "reference.json"]
    if probe_mode:
        inputs.extend((PROBES / "cases.json", PROBES / "provider.c",
                       ROOT / "libraries/cabi/linux-x64/float_status.c"))
    else:
        inputs.extend((HERE / "toolchain/package-lock.json",
                       HERE / "nsieve-oracles.json", HERE / "oracles.py"))
    receipt = {
        "schema_version": 1, "kind": "probe" if probe_mode else "measurement",
        "id": f"{args.profile}-{uuid4().hex[:12]}", "profile": args.profile,
        "started_at": utc_now(), "ash_revision": revision, "upstream_revision": upstream["revision"],
        "seed": args.seed, "repeats": args.repeats, "warmups": args.warmups, "tools": tools,
        "ash_backends": ASH_LANES,
        "machine": machine(), "setup": [], collection: [],
        "arguments": dict(vars(args)), "compiler_inputs_sha256": compiler_before,
        "runner": [source_record(path) for path in inputs],
        "complete": False,
    }
    try:
        compiler = args.cache / "release/ash"
        tools["ash"] = {"issue": "Pinned compiler preparation failed"}
        if all("issue" not in tools[name] for name in ("cargo", "rustc")):
            build = sample_command(
                [tools["cargo"]["path"], "build", "--offline", "--locked", "--release", "--bin", "ash",
                 "--jobs", "1", "--target-dir", args.cache], "compiler-setup", args.build_timeout,
            )
            receipt["setup"].append(build)
            if build["valid"] and compiler.is_file():
                tools["ash"] = {"path": str(compiler), "version": revision, "sha256": digest(compiler)}
        if probe_mode:
            jobs = probe_cases(output, tools, args, receipt)
        else:
            jobs = ((*case, ()) for case in plan_cases(args.profile, output))
        rng = random.Random(args.seed)
        requested = set(args.case or [])
        seen = set()
        frozen = {ROOT / source["path"]: source["sha256"] for source in receipt["runner"]}
        for tool in tools.values():
            if "sha256" in tool:
                frozen[ROOT / tool["path"]] = tool["sha256"]
            if "implementation" in tool:
                artifact = tool["implementation"]
                frozen[ROOT / artifact["path"]] = artifact["sha256"]
        # Check inputs across the full run, including the constructions from earlier cases.
        jobs = [job for job in jobs if not requested or job[0]["id"] in requested]
        for case, sources, argv, generated, native_inputs in jobs:
            seen.add(case["id"])
            for paths in sources.values():
                for path in paths:
                    frozen[path] = digest(path)
            for _, path in native_inputs:
                frozen[path] = digest(path)
        if requested - seen:
            raise ValueError(f"unknown cases: {', '.join(sorted(requested - seen))}")
        for case, sources, argv, generated, native_inputs in jobs:
            receipt[collection].append(case)
            if case.get("issue"):
                case["lanes"] = {lane: {"sources": [source_record(path) for path in paths],
                                        "artifact": None, "builds": [], "samples": [],
                                        "issue": case["issue"]} for lane, paths in sources.items()}
                continue
            run_case(case, sources, argv, generated, tools, args, rng, output,
                     native_inputs=native_inputs)
            for lane in case["lanes"].values():
                if lane["artifact"]:
                    frozen[ROOT / lane["artifact"]["path"]] = lane["artifact"]["sha256"]
        changed = [str(path) for path, sha256 in frozen.items() if not path.is_file() or digest(path) != sha256]
        if revision != git("rev-parse", "HEAD") or compiler_before != compiler_snapshot() or changed:
            raise RuntimeError(f"benchmark inputs changed during collection: {changed}")
        receipt["complete"] = True
        receipt["all_oracles_passed"] = all(successful(case, lane, args.repeats)
                                             for case in receipt[collection] for lane in case["lanes"])
    except BaseException as error:
        receipt["error"] = str(error)
        raise
    finally:
        receipt["finished_at"] = utc_now()
        receipt_path.write_text(json.dumps(receipt, indent=2, default=str) + "\n")
        print(f"Receipt {receipt_path}", flush=True)
    return 0 if probe_mode or receipt["all_oracles_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
