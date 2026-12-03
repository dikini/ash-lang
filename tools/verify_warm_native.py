#!/usr/bin/env python3
"""Run both native parity suites with a prebuilt Ash runtime archive."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


CLANG_GUARD = """#!/usr/bin/env python3
import os
from pathlib import Path
import sys

arguments = sys.argv[1:]
paths = [Path(argument) for argument in arguments if not argument.startswith('-')]
events = []
for path in paths:
    if path.suffix == '.c' and path.parent.name == 'rt-slices':
        # output/.ash-build/project/rt-slices/source.c
        permitted = (path.parents[3] / '.ash-test-cold-runtime').is_file()
        events.append(('cold-c' if permitted else 'blocked-c', path))
    if '-r' in arguments and path.name in ('libash_rt_v1.a', 'libash_rt_isolated.a'):
        # output/.ash-build/project/libash_rt_v1.a
        if not (path.parents[2] / '.ash-test-cold-runtime').is_file():
            events.append(('warm-link', path))
with open(os.environ['ASH_TEST_RUNTIME_TRACE'], 'a', encoding='utf-8') as trace:
    for event, path in events:
        trace.write(f'{event} {path}\\n')
if any(event == 'blocked-c' for event, _ in events):
    sys.exit('unexpected runtime C compilation during warm parity')
compiler = os.environ['ASH_TEST_REAL_CLANG']
os.execv(compiler, [compiler, *arguments])
"""


def main():
    repo = Path(__file__).resolve().parents[1]
    compiler = shutil.which("clang-21")
    if compiler is None:
        sys.exit("clang-21 is required for warm parity verification")

    with tempfile.TemporaryDirectory(prefix="ash-warm-native-") as temporary:
        directory = Path(temporary)
        entry = directory / "seed.ash"
        cache = directory / "cache"
        entry.write_text("main : Unit -> Bool\nmain () = true\n", encoding="utf-8")
        environment = dict(
            os.environ, CARGO_BUILD_JOBS="1", XDG_CACHE_HOME=str(directory / "xdg-cache"),
        )
        environment.pop("ASH_CACHE_DIR", None)
        subprocess.run(
            ["cargo", "run", "--locked", "--bin", "ash", "--", "build", "--backend", "standalone",
             "--cache-dir", cache, "--output", directory / "seed", entry],
            cwd=repo, env=environment, check=True,
        )
        digest, = cache.glob("native/v1/*/libash_rt_v1.a.sha256")
        print(f"Warm runtime archive SHA-256 {digest.read_text(encoding='ascii').strip()}", flush=True)

        tools = directory / "tools"
        tools.mkdir()
        wrapper = tools / "clang-21"
        wrapper.write_text(CLANG_GUARD, encoding="utf-8")
        wrapper.chmod(0o700)
        trace = directory / "clang.log"
        trace.touch()
        environment.update(
            ASH_TEST_WARM_RUNTIME_CACHE=str(cache),
            ASH_TEST_REAL_CLANG=os.path.abspath(compiler),
            ASH_TEST_RUNTIME_TRACE=str(trace),
            PATH=f"{tools}{os.pathsep}{environment['PATH']}",
        )
        result = subprocess.run(
            ["cargo", "test", "--locked", "--test", "program_build_standalone", "--test",
             "program_build_native", "--", "--include-ignored", "--test-threads=1"],
            cwd=repo, env=environment,
        )
        events = trace.read_text(encoding="utf-8").splitlines()
        warm_paths = [Path(event.removeprefix("warm-link ")) for event in events
                      if event.startswith("warm-link ")]
        standalone_links = sum(any(part.startswith("ash-standalone-build-") for part in path.parts)
                               for path in warm_paths)
        native_links = sum(any(part.startswith("ash-native-public-e2e-") for part in path.parts)
                           for path in warm_paths)
        cold_compilations = sum(event.startswith("cold-c ") for event in events)
        unexpected = [event for event in events if event.startswith("blocked-c ")]
        print(f"Warm runtime links: program_build_standalone={standalone_links}, "
              f"program_build_native={native_links}")
        print(f"Runtime C compilations: cold controls={cold_compilations}, warm={len(unexpected)}")
        for event in unexpected:
            print(event, file=sys.stderr)
        return result.returncode or int(
            bool(unexpected) or cold_compilations == 0 or min(standalone_links, native_links) == 0
        )


if __name__ == "__main__":
    sys.exit(main())
