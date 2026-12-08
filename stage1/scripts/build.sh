#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
STAGE1_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_ROOT="$(cd "${STAGE1_DIR}/.." && pwd)"
BUILD_DIR="${STAGE1_DIR}/build"

mkdir -p "${BUILD_DIR}"

CC="${CC:-clang-21}"
if ! command -v "${CC}" >/dev/null 2>&1; then
    CC="cc"
fi

"${CC}" -std=c11 -O2 -Wall -Wextra -Werror -fPIC -c \
    "${REPO_ROOT}/libraries/cabi/linux-x64/posix_sys.c" \
    -o "${BUILD_DIR}/posix_sys.o"

"${CC}" -std=c11 -O2 -Wall -Wextra -Werror -fPIC -c \
    "${STAGE1_DIR}/native/stage1_host.c" \
    -o "${BUILD_DIR}/stage1_host.o"

ar crs "${BUILD_DIR}/libstage1_posix.a" \
    "${BUILD_DIR}/posix_sys.o" \
    "${BUILD_DIR}/stage1_host.o"

ash build --manifest "${STAGE1_DIR}/Ash.toml" --deny-assumed "$@"
