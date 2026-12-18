"""Best-effort process accounting for the existing Stage-1 verification commands."""

from contextlib import ExitStack
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]


def sha256(path):
    try:
        with Path(path).open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()
    except OSError:
        return None


def tool_identity(command, *, version=False, cwd=None):
    try:
        directory = Path(cwd or ".").resolve()
        search_path = os.pathsep.join(str(directory / entry) for entry in os.get_exec_path())
        requested = directory / command if os.path.dirname(command) else command
        path = Path(shutil.which(requested, path=search_path) or directory / command).resolve()
    except (OSError, RuntimeError):
        return {"path": str(command), "sha256": None}
    identity = {"path": str(path), "sha256": sha256(path)}
    if version:
        try:
            result = subprocess.run([path, "version", "--verbose"], cwd=directory, capture_output=True,
                                    text=True, timeout=5)
            identity["version"] = result.stdout.strip() if result.returncode == 0 else None
        except (OSError, UnicodeError, subprocess.TimeoutExpired):
            identity["version"] = None
    return identity


def unmeasured_run(command, cwd, capture, capture_stderr):
    return subprocess.run(command, cwd=cwd, text=True,
                          stdout=subprocess.PIPE if capture else None,
                          stderr=subprocess.PIPE if capture and capture_stderr else None)


def process_result(command, cwd, capture, capture_stderr):
    """Use wait4's per-child Linux counters, avoiding cumulative child RSS."""
    counters = {"user_cpu_seconds": None, "system_cpu_seconds": None, "peak_rss_kib": None}
    if sys.platform != "linux" or not hasattr(os, "wait4"):
        return unmeasured_run(command, cwd, capture, capture_stderr), counters

    with ExitStack() as stack:
        try:
            stdout = stack.enter_context(tempfile.TemporaryFile(mode="w+t")) if capture else None
            stderr = stack.enter_context(tempfile.TemporaryFile(mode="w+t")) if capture and capture_stderr else None
        except OSError:
            return unmeasured_run(command, cwd, capture, capture_stderr), counters
        with subprocess.Popen(command, cwd=cwd, stdout=stdout, stderr=stderr) as child:
            try:
                _, status, usage = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(status)
            except BaseException:
                child.kill()
                raise
        counters = {"user_cpu_seconds": usage.ru_utime, "system_cpu_seconds": usage.ru_stime,
                    "peak_rss_kib": usage.ru_maxrss}
        if stdout is not None:
            stdout.seek(0)
        if stderr is not None:
            stderr.seek(0)
        return subprocess.CompletedProcess(command, child.returncode,
                                           stdout.read() if stdout is not None else None,
                                           stderr.read() if stderr is not None else None), counters


class ResourceLog:
    def __init__(self, suite, tools, root=ROOT):
        self.path = None
        directory = Path(root) / "stage1/build/verification-resources"
        try:
            directory.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(prefix=f"{suite}-", suffix=".jsonl",
                                             dir=directory, delete=False) as report:
                self.path = Path(report.name)
        except OSError as error:
            print(f"resource accounting unavailable: {error}", file=sys.stderr)
        if self.path is not None:
            self.record({"kind": "run", "schema_version": 1, "suite": suite,
                         "started_at": datetime.now(timezone.utc).isoformat(),
                         "accounting_sha256": sha256(__file__),
                         "host": {"system": platform.system(), "release": platform.release(),
                                  "machine": platform.machine()}, "tools": tools})
            if self.path is not None:
                print(f"resource accounting: {self.path}", file=sys.stderr)

    def record(self, record):
        if self.path is None:
            return
        try:
            with self.path.open("a", encoding="utf-8") as report:
                report.write(json.dumps(record) + "\n")
        except OSError as error:
            print(f"resource accounting unavailable: {error}", file=sys.stderr)
            self.path = None

    def run(self, command, *, phase, fixture=None, work_limit=None, cwd=None,
            capture=True, capture_stderr=True):
        command = [str(arg) for arg in command]
        if self.path is None:
            return unmeasured_run(command, cwd, capture, capture_stderr)
        source = None
        if fixture is not None:
            fixture = Path(fixture)
            source = {"path": str(fixture), "sha256": sha256(Path(cwd or ".") / fixture)}
        context = {"phase": phase, "command": command, "cwd": str(Path(cwd or ".").resolve()),
                   "fixture": source, "work_limit": work_limit, "work_used": None}
        self.record({"kind": "process_start", **context})
        if self.path is None:
            return unmeasured_run(command, cwd, capture, capture_stderr)
        start = time.monotonic()
        try:
            result, counters = process_result(command, cwd, capture, capture_stderr)
        except OSError as error:
            self.record({"kind": "process", **context, "returncode": None,
                         "launch_error": str(error), "wall_seconds": time.monotonic() - start,
                         "user_cpu_seconds": None, "system_cpu_seconds": None, "peak_rss_kib": None})
            raise
        elapsed = time.monotonic() - start
        observation = {}
        if capture:
            try:
                report = json.loads(result.stdout)
            except (TypeError, ValueError, RecursionError):
                report = None
            if isinstance(report, dict):
                test = report.get("test")
                observation = {"revision": report.get("revision"),
                               "reported_status": report.get("status"),
                               "reported_exit_code": report.get("exit_code")}
                diagnostics = report.get("diagnostics")
                if isinstance(diagnostics, list):
                    observation["diagnostic_reasons"] = [
                        item["reason"] for item in diagnostics
                        if isinstance(item, dict) and isinstance(item.get("reason"), str)
                    ]
                if isinstance(test, dict):
                    observation["fixture_status"] = test.get("status")
                    terminal = test.get("observation")
                    if isinstance(terminal, dict):
                        observation["terminal_reason"] = terminal.get("reason")
        self.record({"kind": "process", **context, "returncode": result.returncode,
                     "wall_seconds": elapsed, **counters, **observation})
        return result

    def check_output(self, command, **kwargs):
        result = self.run(command, capture_stderr=False, **kwargs)
        result.check_returncode()
        return result.stdout


if __name__ == "__main__":
    command = sys.argv[1:]
    if not command:
        sys.exit("usage: resource_accounting.py COMMAND [ARG ...]")
    resources = ResourceLog("command", {"command": tool_identity(command[0]),
                                        "ambient_stage0": tool_identity("ash", version=True),
                                        "ambient_stage1": tool_identity(ROOT / "stage1/build/ash1")})
    result = resources.run(command, phase="command", capture=False)
    sys.exit(result.returncode if result.returncode >= 0 else 128 - result.returncode)
