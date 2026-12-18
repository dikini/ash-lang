"""Check that observational resource logging preserves command results."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from resource_accounting import ResourceLog, sha256, tool_identity


class ResourceAccountingTests(unittest.TestCase):
    def test_records_fixture_failure_and_preserves_output(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture = Path(directory) / "fixture.ash"
            fixture.write_text("main : Unit -> Bool\nmain () = false\n")
            resources = ResourceLog("test", {}, root=directory)
            wire = {"revision": "fixture-revision", "status": "exhausted", "test": {
                "status": "exhausted", "observation": {"reason": "runtime.work-budget-exhausted"}}}
            result = resources.run(
                [sys.executable, "-c", f"import sys; print({json.dumps(wire)!r}); "
                 "print('diagnostic', file=sys.stderr); sys.exit(7)"],
                phase="fixture", fixture=fixture, work_limit=999,
            )
            self.assertEqual(result.returncode, 7)
            self.assertEqual(json.loads(result.stdout), wire)
            self.assertEqual(result.stderr, "diagnostic\n")
            header, start, record = map(json.loads, resources.path.read_text().splitlines())
            self.assertEqual(start["kind"], "process_start")
            self.assertEqual(start["fixture"], record["fixture"])
            self.assertEqual(header["schema_version"], 1)
            self.assertIsNotNone(header["accounting_sha256"])
            self.assertEqual(record["fixture"]["sha256"], sha256(fixture))
            self.assertEqual(record["fixture_status"], "exhausted")
            self.assertEqual(record["terminal_reason"], "runtime.work-budget-exhausted")
            self.assertEqual(record["work_limit"], 999)
            self.assertIsNone(record["work_used"])
            self.assertEqual(record["returncode"], 7)
            self.assertGreaterEqual(record["wall_seconds"], 0)
            if sys.platform == "linux":
                self.assertGreater(record["peak_rss_kib"], 0)
                self.assertGreaterEqual(record["user_cpu_seconds"], 0)
                self.assertGreaterEqual(record["system_cpu_seconds"], 0)

    def test_unavailable_counters_preserve_command_results(self):
        with tempfile.TemporaryDirectory() as directory:
            resources = ResourceLog("test", {}, root=directory)
            with patch("resource_accounting.sys.platform", "unsupported"):
                result = resources.run([sys.executable, "-c", "print('ok')"], phase="test")
            self.assertEqual((result.returncode, result.stdout), (0, "ok\n"))
            record = json.loads(resources.path.read_text().splitlines()[-1])
            self.assertIsNone(record["peak_rss_kib"])
            self.assertIsNone(record["user_cpu_seconds"])
            self.assertIsNone(record["system_cpu_seconds"])

    def test_unwritable_resource_log_preserves_command_results(self):
        with tempfile.TemporaryDirectory() as directory:
            resources = ResourceLog("test", {}, root=directory)
            resources.path = resources.path.parent  # Writing to a directory fails.
            result = resources.run([sys.executable, "-c", "print('ok')"], phase="test")
            self.assertEqual((result.returncode, result.stdout), (0, "ok\n"))
            self.assertIsNone(resources.path)

    def test_check_output_still_raises_for_failed_command(self):
        with tempfile.TemporaryDirectory() as directory:
            resources = ResourceLog("test", {}, root=directory)
            with self.assertRaises(subprocess.CalledProcessError) as failure:
                resources.check_output([sys.executable, "-c", "raise SystemExit(4)"], phase="test")
            self.assertEqual(failure.exception.returncode, 4)
            record = json.loads(resources.path.read_text().splitlines()[-1])
            self.assertEqual(record["returncode"], 4)

    def test_check_output_inherits_stderr_and_records_diagnostic_reasons(self):
        runner = """
from contextlib import nullcontext
import sys
from unittest.mock import patch
from resource_accounting import ResourceLog

resources = ResourceLog("test", {}, root=sys.argv[1])
command = [sys.executable, "-c", "import os; os.write(2, bytes([255])); print(" + repr(sys.argv[2]) + ")"]
context = patch("resource_accounting.sys.platform", "unsupported") if sys.argv[3] == "fallback" else nullcontext()
with context:
    print(resources.check_output(command, phase="run"), end="")
"""
        wire = {"exit_code": 1, "diagnostics": [{"reason": "runtime.work-budget-exhausted"}]}
        for mode in ("native", "fallback"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as directory:
                result = subprocess.run(
                    [sys.executable, "-c", runner, directory, json.dumps(wire), mode],
                    cwd=Path(__file__).parent, capture_output=True,
                )
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(json.loads(result.stdout), wire)
                self.assertIn(b"\xff", result.stderr)
                path, = (Path(directory) / "stage1/build/verification-resources").glob("*.jsonl")
                record = json.loads(path.read_text().splitlines()[-1])
                self.assertEqual(record["diagnostic_reasons"], ["runtime.work-budget-exhausted"])
                self.assertEqual(record["reported_exit_code"], 1)

    def test_tool_identity_resolves_against_execution_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "bin/tool"
            path.parent.mkdir()
            path.write_bytes(b"tool")
            path.chmod(0o755)
            self.assertEqual(tool_identity("bin/tool", cwd=directory),
                             {"path": str(path), "sha256": sha256(path)})


if __name__ == "__main__":
    unittest.main()
