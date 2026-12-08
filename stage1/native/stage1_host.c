/* Minimal process-exit host shim for the Stage-1 Ash compiler binary.
 *
 * Compiled Ash binaries print `<value> : <Type>` when `main` returns normally.
 * Exiting through `ash_stage1_exit` lets Stage-1 return real POSIX exit codes
 * and keep stdout clean for CLI tools and `ash-diff` JSON output.
 */
#include <stdint.h>
#include <stdlib.h>

void ash_stage1_exit(int32_t code) {
    exit((int)code);
}
