"""Check that wall-time comparisons only use valid, paired execution samples."""

import unittest
from pathlib import Path

from build import median_metric, paired_speedup, receipt_lanes, render_case, valid_runs


def sample(round_number, wall, *, phase="run", valid=True, exit_code=0, timed_out=False):
    return {
        "round": round_number, "wall_seconds": wall, "phase": phase, "valid": valid,
        "returncode": exit_code, "timed_out": timed_out,
    }


class DashboardMeasurements(unittest.TestCase):
    def test_receipt_lanes_preserve_historical_backend_identity(self):
        lanes = [{"id": "core", "title": "Ash Core"}, {"id": "llvm", "title": "Ash LLVM"}]
        self.assertEqual(receipt_lanes({}, lanes)[1],
                         {"id": "llvm", "title": "Ash hosted LLVM"})
        self.assertEqual(receipt_lanes({"ash_backends": {"standalone": "standalone"}}, lanes)[1],
                         {"id": "standalone", "title": "Ash standalone LLVM"})

    def test_measurement_displays_the_recorded_standalone_stdout_oracle(self):
        lanes = [{"id": "core", "title": "Ash Core"}, {"id": "llvm", "title": "Ash LLVM"}]
        case = {
            "id": "fibonacci", "title": "Fibonacci", "input": {}, "boundary": "Fresh process",
            "expected_stdout": "17711\n",
            "lanes": {"core": {}, "standalone": {"expected_stdout": "17711 : Int\n"}},
        }
        receipt = {"id": "current", "_file": Path("receipt.json"),
                   "ash_backends": {"standalone": "standalone"}}
        html = render_case(case, receipt, lanes, Path("."))
        self.assertIn("<dt>Expected stdout for other lanes</dt><dd>17711\n</dd>", html)
        self.assertIn("<dt>Ash standalone LLVM expected stdout</dt><dd>17711 : Int\n</dd>", html)

        legacy = {**case, "lanes": {"core": {}, "llvm": {}}}
        html = render_case(legacy, {"id": "legacy", "_file": Path("legacy.json")}, lanes, Path("."))
        self.assertIn("<dt>Expected stdout</dt><dd>17711\n</dd>", html)
        self.assertIn("Ash hosted LLVM", html)

    def test_only_successful_runs_contribute_to_median(self):
        lane = {"samples": [
            sample(-1, 120, phase="warmup"),
            sample(0, 2),
            sample(1, 4),
            sample(2, 120, valid=False),
            sample(3, 120, exit_code=1),
            sample(4, 120, timed_out=True),
        ]}
        self.assertEqual(median_metric(valid_runs(lane), "wall_seconds"), 3)

    def test_speedup_pairs_rounds_within_the_case(self):
        case = {"lanes": {
            "core": {"samples": [
                sample(0, 2), sample(1, 4), sample(2, 64, valid=False),
            ]},
            "llvm": {"samples": [
                sample(0, 1), sample(1, 0.5, valid=False), sample(2, 1),
            ]},
            "c": {"samples": [sample(2, 1), sample(3, 0.5)]},
        }}
        self.assertEqual(paired_speedup(case, "llvm"), (2.0, 1))
        self.assertIsNone(paired_speedup(case, "c"))
        self.assertIsNone(paired_speedup(case, "core"))


if __name__ == "__main__":
    unittest.main()
