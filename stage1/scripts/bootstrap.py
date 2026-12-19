#!/usr/bin/env python3
"""Repeatable Stage-1 self-hosting bootstrap and convergence check (TASK-0117)."""

import os
from pathlib import Path
import shutil
import sys

from resource_accounting import ResourceLog, sha256, tool_identity


ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "stage1/Ash.toml"
ASH0 = Path(shutil.which(os.environ.get("ASH_BIN", "ash"))).resolve()
ASH1 = ROOT / "stage1/scripts/ash1"
ASH1_BIN = ROOT / "stage1/build/ash1"
LIBPOSIX = ROOT / "stage1/build/libstage1_posix.a"
ASH2 = ROOT / "stage1/build/ash2"
ASH3 = ROOT / "stage1/build/ash3"


def main() -> int:
    resources = ResourceLog(
        "bootstrap",
        {
            "oracle": tool_identity(ASH0, version=True),
            "stage1": tool_identity(ASH1_BIN),
            "stage1_launcher": tool_identity(ASH1),
            "libstage1_posix": tool_identity(LIBPOSIX),
            "suite_sha256": sha256(__file__),
        },
    )

    if not ASH1_BIN.is_file():
        print(f"FAIL: missing {ASH1_BIN}; run ./stage1/scripts/build.sh first", flush=True)
        return 1
    if not LIBPOSIX.is_file():
        print(f"FAIL: missing {LIBPOSIX}; run ./stage1/scripts/build.sh first", flush=True)
        return 1

    r2 = resources.run(
        [ASH1, "build", "--manifest", str(MANIFEST), "--deny-assumed", "-o", str(ASH2)],
        phase="ash1-to-ash2",
        cwd=ROOT,
    )
    if r2.returncode != 0:
        print(f"FAIL ash1->ash2 ({r2.returncode}): {r2.stderr.strip()}", flush=True)
        return 1
    h2 = sha256(ASH2)
    print(f"PASS ash1->ash2: {ASH2} sha256={h2}", flush=True)

    r3 = resources.run(
        [ASH2, "build", "--manifest", str(MANIFEST), "--deny-assumed", "-o", str(ASH3)],
        phase="ash2-to-ash3",
        cwd=ROOT,
    )
    if r3.returncode != 0:
        print(f"FAIL ash2->ash3 ({r3.returncode}): {r3.stderr.strip()}", flush=True)
        return 1
    h3 = sha256(ASH3)
    print(f"PASS ash2->ash3: {ASH3} sha256={h3}", flush=True)

    if h2 != h3:
        print(f"FAIL convergence: sha256(ash2)={h2} != sha256(ash3)={h3}", flush=True)
        return 1
    print(f"PASS convergence: ash2 and ash3 are byte-identical ({h2})", flush=True)

    r_chk = resources.run(
        [ASH2, "check", "--manifest", str(MANIFEST), "--deny-assumed"],
        phase="ash2-self-check",
        cwd=ROOT,
    )
    if r_chk.returncode != 0:
        print(f"FAIL ash2 check ({r_chk.returncode}): {r_chk.stderr.strip()}", flush=True)
        return 1
    print("PASS ash2 self-check (no ASH1_ARGC wrapper)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
