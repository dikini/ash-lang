"""Regression checks for the benchmark comparison boundary."""

import unittest

from run_suite import validate_sample


class ResultValidation(unittest.TestCase):
    def test_checks_exact_stdout_and_exit(self):
        good = {"exit_code": 0, "timed_out": False, "stdout": "17711\n"}
        self.assertTrue(validate_sample(good, "17711\n"))
        self.assertFalse(validate_sample(good, "17712\n"))
        self.assertFalse(validate_sample({**good, "exit_code": 1}, "17711\n"))
        self.assertFalse(validate_sample({**good, "timed_out": True}, "17711\n"))

    def test_trailing_whitespace_is_only_allowed_when_requested(self):
        sample = {"exit_code": 0, "timed_out": False, "stdout": "payload\n"}
        self.assertFalse(validate_sample(sample, "payload"))
        self.assertTrue(validate_sample(sample, "payload", trim_end=True))


if __name__ == "__main__":
    unittest.main()
