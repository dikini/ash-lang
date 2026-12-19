#!/usr/bin/env python3
"""Differential standalone native build tests for `ash1 build` (TASK-0116)."""
import json
import os
import shutil
import tempfile
from pathlib import Path

from resource_accounting import ResourceLog, sha256, tool_identity

ROOT = Path(__file__).resolve().parents[2]
ASH = Path(shutil.which(os.environ.get("ASH_BIN", "ash"))).resolve()
ASH1 = Path(os.environ.get("ASH1_BIN", str(ROOT / "stage1/scripts/ash1"))).resolve()
STD = ROOT / "libraries/std"
CABI = ROOT / "libraries/cabi/linux-x64"
POSIX_O = ROOT / "stage1/build/posix_sys.o"
MANIFEST = ROOT / "tests/stage1-diff/manifest.json"


def run_oracle_and_native(resources, name, entry, roots, expected_exit, tmpdir):
    root_args = []
    for r in roots:
        root_args.extend(["--root", f"{r['name']}={ROOT / r['path']}"])
    oracle = resources.run(
        [ASH, "run", "--no-cache", *root_args, str(ROOT / entry)],
        phase=f"build-{name}-oracle",
        fixture=ROOT / entry,
    )
    out_bin = tmpdir / f"bin_{name.replace('/', '_')}"
    build = resources.run(
        [ASH1, "build", "--backend", "standalone", *root_args, "-o", str(out_bin), str(ROOT / entry)],
        phase=f"build-{name}-compile",
        fixture=ROOT / entry,
    )
    if expected_exit != 0:
        ok = oracle.returncode == expected_exit and build.returncode == expected_exit
        print(f"{'PASS' if ok else 'FAIL'} {name}: exit=({oracle.returncode}, {build.returncode})", flush=True)
        return ok
    if build.returncode != 0:
        print(f"FAIL {name}: ash1 build failed ({build.returncode}): {build.stderr.strip()}", flush=True)
        return False
    native = resources.run(
        [str(out_bin)],
        phase=f"build-{name}-exec",
        fixture=out_bin,
    )
    ok = (
        oracle.returncode == 0
        and native.returncode == 0
        and oracle.stdout.strip() == native.stdout.strip()
    )
    if not ok:
        print(
            f"FAIL {name}: oracle=({oracle.returncode}, {oracle.stdout.strip()!r}) "
            f"native=({native.returncode}, {native.stdout.strip()!r})",
            flush=True,
        )
    else:
        print(f"PASS {name}: {native.stdout.strip()}", flush=True)
    return ok


def main() -> int:
    resources = ResourceLog(
        "build",
        {
            "oracle": tool_identity(ASH, version=True),
            "candidate": tool_identity(ASH1),
            "suite_sha256": sha256(__file__),
        },
    )
    data = json.loads(MANIFEST.read_text())
    outcomes = []

    with tempfile.TemporaryDirectory(prefix="ash1-build-test-") as tmp:
        tmpdir = Path(tmp)

        # 1. All 23 curated end-to-end run cases from tests/stage1-diff/manifest.json
        for case in data["end_to_end"]:
            outcomes.append(
                run_oracle_and_native(
                    resources,
                    case["id"],
                    case["entry"],
                    case.get("roots", []),
                    case.get("expected_exit", 0),
                    tmpdir,
                )
            )

        # 2. Native POSIX foreign-call probe: stdout, native argv (without ASH1_ARGC), and real exit code (without stage1_host.c)
        posix_probe = tmpdir / "posix_probe.ash"
        posix_probe.write_text(
            """no prelude
import @builtin.machine as M
import @builtin.string as S
import @std.core.result (Ok, Err)
import @std.data.list (List, Nil, Cons)
import @std.sys.env as EnvMod
import @std.sys.env (Env, impl IEnv)
import @std.sys.io as IoMod
import @std.sys.io (Io, impl IIo)
import @std.text.string (join)
import @cabi.posix_sys as Posix

foreign library NativeExit {
    profile "x86_64-unknown-linux-gnu"
    symbol Exit : M.I32 -> Unit {
        name "ash_stage1_exit"
        callable native_exit
    }
}

get_args : Unit -> List<String> ! {Env}
using (Env : EnvMod.EnvHandler) answering EnvMod.EnvStep<List<String>>
get_args () = perform Env.args ()

write_out : String -> Unit ! {Io}
using (Io : IoMod.IoHandler) answering IoMod.IoStep<Unit>
write_out s = match perform Io.write_stdout (S.to_utf8(s)) {
    Ok(_) => ()
    Err(_) => ()
}

tail_args : List<String> -> List<String>
tail_args xs = match xs {
    Nil => Nil
    Cons(_, rest) => rest
}

to_i32 : Int -> M.I32
to_i32 n = match M.i32_from_int(n) {
    M.I32Converted(v) => v
    M.I32OutOfRange => to_i32(1)
}

main : Unit -> Unit ! {Posix.EnvArgs, Posix.EnvGetVar, Posix.EnvCwd, Posix.IoReadStdin, Posix.IoWriteStdout, Posix.IoWriteStderr, Posix.ResultStatus, Posix.ResultData, Posix.ResultFree, Exit}
main () = {
    let args = handle (Env) using (Posix.run_env) {
        get_args ()
    }
    let msg = join((",", tail_args(args)))
    let _ = handle (Io) using (Posix.run_io) {
        write_out(msg)
    }
    native_exit(to_i32(42))
}
"""
        )
        probe_bin = tmpdir / "posix_probe_bin"
        probe_build = resources.run(
            [
                ASH1, "build", "--backend", "standalone",
                "--root", f"std={STD}",
                "--root", f"cabi={CABI}",
                "--native-lib", str(POSIX_O),
                "-o", str(probe_bin),
                str(posix_probe),
            ],
            phase="posix-probe-build",
            fixture=posix_probe,
        )
        if probe_build.returncode != 0:
            print(f"FAIL posix-probe: build failed ({probe_build.returncode}): {probe_build.stderr.strip()}", flush=True)
            outcomes.append(False)
        else:
            probe_exec = resources.run(
                [str(probe_bin), "alpha", "beta"],
                phase="posix-probe-exec",
                fixture=probe_bin,
            )
            probe_ok = probe_exec.returncode == 42 and probe_exec.stdout == "alpha,beta"
            print(
                f"{'PASS' if probe_ok else 'FAIL'} posix-probe: exit={probe_exec.returncode} stdout={probe_exec.stdout!r}",
                flush=True,
            )
            outcomes.append(probe_ok)

        # 3. --deny-assumed rejection in ash1 build
        assumed_src = tmpdir / "assumed_build.ash"
        assumed_src.write_text(
            "no prelude\nf : Bool -> Bool ensures result = true by unsafe assume\nf x = x\nmain : Unit -> Bool\nmain () = f(false)\n"
        )
        assumed_bin = tmpdir / "assumed_bin"
        assumed_build = resources.run(
            [ASH1, "build", "--deny-assumed", "-o", str(assumed_bin), str(assumed_src)],
            phase="build-deny-assumed",
            fixture=assumed_src,
        )
        assumed_ok = assumed_build.returncode == 1 and "contract.assumed" in assumed_build.stderr and not assumed_bin.exists()
        print(f"{'PASS' if assumed_ok else 'FAIL'} build-deny-assumed: exit={assumed_build.returncode}", flush=True)
        outcomes.append(assumed_ok)

    print(f"{sum(outcomes)}/{len(outcomes)} standalone native build checks passed", flush=True)
    return 0 if all(outcomes) else 1


if __name__ == "__main__":
    raise SystemExit(main())
