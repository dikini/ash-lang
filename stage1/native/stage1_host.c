/* Minimal process-exit host shim for the Stage-1 Ash compiler binary.
 *
 * Compiled Ash binaries print `<value> : <Type>` when `main` returns normally.
 * Exiting through `ash_stage1_exit` lets Stage-1 return real POSIX exit codes
 * and keep stdout clean for CLI tools and `ash-diff` JSON output.
 */
#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

void ash_stage1_exit(int32_t code) {
    exit((int)code);
}

int32_t ash_stage1_append_file(const uint8_t *path, size_t path_len, const uint8_t *data, size_t data_len) {
    char *cpath = (char *)malloc(path_len + 1);
    if (cpath == NULL) return -1;
    if (path_len > 0) {
        memcpy(cpath, path, path_len);
    }
    cpath[path_len] = '\0';
    int fd = open(cpath, O_WRONLY | O_CREAT | O_APPEND, 0644);
    free(cpath);
    if (fd < 0) return (int32_t)errno;
    size_t off = 0;
    while (off < data_len) {
        ssize_t n = write(fd, data + off, data_len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            int e = errno;
            close(fd);
            return (int32_t)e;
        }
        off += (size_t)n;
    }
    close(fd);
    return 0;
}
