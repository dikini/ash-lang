#!/usr/bin/env python3
"""Check the closed Boolean result of each pure Stage-1 test entry."""
import json
from pathlib import Path
import shutil
import sys
import tomllib

from resource_accounting import ResourceLog, sha256, tool_identity

stage1 = Path(__file__).resolve().parents[1]
manifest = tomllib.loads((stage1 / "Ash.toml").read_text())
ash = Path(shutil.which("ash") or "ash").resolve()
roots = []
for name, path in manifest["roots"].items():
    resolved = ash.parent.parent / "lib/ash/std" if path == "@toolchain" else stage1 / path
    roots += ["--root", f"{name}={resolved}"]
fixture_manifest = stage1 / "tests/expected_true.json"
try:
    work_limit = json.loads(fixture_manifest.read_text()).get("work_limit")
except (OSError, ValueError, AttributeError):
    work_limit = None
resources = ResourceLog("fixtures", {"stage0": tool_identity(ash, version=True),
                                     "manifest_sha256": sha256(stage1 / "Ash.toml"),
                                     "fixture_manifest_sha256": sha256(fixture_manifest),
                                     "suite_sha256": sha256(__file__)})
failed = False
for entry in manifest["test"]["entries"]:
    result = resources.run(
        [str(ash), "test", "--workspace", str(stage1.parent),
         "--assumption-policy", "deny", *roots, "--spec-input",
         str(fixture_manifest), str(stage1 / entry)],
        phase="stage0-fixture", fixture=stage1 / entry, work_limit=work_limit,
    )
    try:
        report = json.loads(result.stdout)
    except json.JSONDecodeError:
        report = {}
    passed = result.returncode == 0 and (report.get("test") or {}).get("status") == "passed"
    print(f"{'PASS' if passed else 'FAIL'} {entry}", flush=True)
    if not passed:
        failed = True
        print(json.dumps({"status": report.get("status"), "diagnostics": report.get("diagnostics"),
                          "test": report.get("test"), "stderr": result.stderr}, indent=2))
sys.exit(1 if failed else 0)
