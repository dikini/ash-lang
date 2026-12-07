/* Linux x86-64 POSIX adapter for @std.sys.{fs,io,env,process} (CP-0046). */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

typedef struct {
    const uint8_t *ptr;
    size_t len;
} AshBytesSlice;

typedef struct {
    uint8_t *data;
    size_t len;
    uint8_t *err_data;
    size_t err_len;
    int32_t status;
} AshSysResult;

static AshSysResult *result_alloc(int32_t status) {
    AshSysResult *r = (AshSysResult *)calloc(1, sizeof(AshSysResult));
    if (r != NULL) {
        r->status = status;
    }
    return r;
}

static char *copy_cstr(const uint8_t *bytes, size_t len) {
    if (len > 0 && bytes == NULL) {
        errno = EINVAL;
        return NULL;
    }
    if (len > 0 && memchr(bytes, '\0', len) != NULL) {
        errno = EINVAL;
        return NULL;
    }
    char *out = (char *)malloc(len + 1);
    if (out == NULL) {
        errno = ENOMEM;
        return NULL;
    }
    if (len > 0) {
        memcpy(out, bytes, len);
    }
    out[len] = '\0';
    return out;
}

static bool write_all_fd(int fd, const uint8_t *data, size_t len, int32_t *out_err) {
    size_t written = 0;
    while (written < len) {
        ssize_t n = write(fd, data + written, len - written);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            if (out_err != NULL) {
                *out_err = (int32_t)errno;
            }
            return false;
        }
        written += (size_t)n;
    }
    if (out_err != NULL) {
        *out_err = 0;
    }
    return true;
}

static bool append_chunk(uint8_t **buf, size_t *len, size_t *cap,
                         const uint8_t *chunk, size_t chunk_len) {
    if (chunk_len == 0) {
        return true;
    }
    if (*len + chunk_len > *cap) {
        size_t next_cap = (*cap == 0) ? 4096 : *cap;
        while (next_cap < *len + chunk_len) {
            if (next_cap > SIZE_MAX / 2) {
                errno = ENOMEM;
                return false;
            }
            next_cap *= 2;
        }
        uint8_t *resized = (uint8_t *)realloc(*buf, next_cap);
        if (resized == NULL) {
            errno = ENOMEM;
            return false;
        }
        *buf = resized;
        *cap = next_cap;
    }
    memcpy(*buf + *len, chunk, chunk_len);
    *len += chunk_len;
    return true;
}

static bool read_all_fd(int fd, uint8_t **out_buf, size_t *out_len, int32_t *out_err) {
    uint8_t *buf = NULL;
    size_t len = 0;
    size_t cap = 0;
    uint8_t scratch[4096];
    for (;;) {
        ssize_t n = read(fd, scratch, sizeof(scratch));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            *out_err = (int32_t)errno;
            free(buf);
            return false;
        }
        if (n == 0) {
            break;
        }
        if (!append_chunk(&buf, &len, &cap, scratch, (size_t)n)) {
            *out_err = (int32_t)errno;
            free(buf);
            return false;
        }
    }
    *out_buf = buf;
    *out_len = len;
    *out_err = 0;
    return true;
}

/* Result handle inspection and release */

int32_t ash_posix_result_status(void *handle) {
    AshSysResult *r = (AshSysResult *)handle;
    if (r == NULL) {
        return ENOMEM;
    }
    return r->status;
}

AshBytesSlice ash_posix_result_data(void *handle) {
    AshSysResult *r = (AshSysResult *)handle;
    if (r == NULL || r->data == NULL || r->len == 0) {
        return (AshBytesSlice){ NULL, 0 };
    }
    return (AshBytesSlice){ r->data, r->len };
}

AshBytesSlice ash_posix_result_err(void *handle) {
    AshSysResult *r = (AshSysResult *)handle;
    if (r == NULL || r->err_data == NULL || r->err_len == 0) {
        return (AshBytesSlice){ NULL, 0 };
    }
    return (AshBytesSlice){ r->err_data, r->err_len };
}

void ash_posix_result_free(void *handle) {
    AshSysResult *r = (AshSysResult *)handle;
    if (r == NULL) {
        return;
    }
    free(r->data);
    free(r->err_data);
    free(r);
}

/* Filesystem (@std.sys.fs) */

void *ash_posix_fs_read_file(const uint8_t *path, size_t path_len) {
    char *cpath = copy_cstr(path, path_len);
    if (cpath == NULL) {
        return result_alloc((int32_t)errno);
    }
    int fd = open(cpath, O_RDONLY);
    free(cpath);
    if (fd < 0) {
        return result_alloc((int32_t)errno);
    }
    AshSysResult *r = result_alloc(0);
    if (r == NULL) {
        close(fd);
        return NULL;
    }
    int32_t err = 0;
    if (!read_all_fd(fd, &r->data, &r->len, &err)) {
        r->status = err;
    }
    close(fd);
    return r;
}

int32_t ash_posix_fs_write_file(const uint8_t *path, size_t path_len,
                                const uint8_t *data, size_t data_len) {
    char *cpath = copy_cstr(path, path_len);
    if (cpath == NULL) {
        return (int32_t)errno;
    }
    int fd = open(cpath, O_WRONLY | O_CREAT | O_TRUNC, 0666);
    free(cpath);
    if (fd < 0) {
        return (int32_t)errno;
    }
    int32_t err = 0;
    if (data_len > 0 && data == NULL) {
        close(fd);
        return EINVAL;
    }
    write_all_fd(fd, data, data_len, &err);
    if (close(fd) != 0 && err == 0) {
        err = (int32_t)errno;
    }
    return err;
}

int32_t ash_posix_fs_exists(const uint8_t *path, size_t path_len) {
    char *cpath = copy_cstr(path, path_len);
    if (cpath == NULL) {
        return 0;
    }
    int ok = (access(cpath, F_OK) == 0) ? 1 : 0;
    free(cpath);
    return ok;
}

/* Standard I/O (@std.sys.io) */

void *ash_posix_io_read_stdin(void) {
    AshSysResult *r = result_alloc(0);
    if (r == NULL) {
        return NULL;
    }
    int32_t err = 0;
    if (!read_all_fd(STDIN_FILENO, &r->data, &r->len, &err)) {
        r->status = err;
    }
    return r;
}

int32_t ash_posix_io_write_stdout(const uint8_t *data, size_t len) {
    if (len > 0 && data == NULL) {
        return EINVAL;
    }
    int32_t err = 0;
    write_all_fd(STDOUT_FILENO, data, len, &err);
    return err;
}

int32_t ash_posix_io_write_stderr(const uint8_t *data, size_t len) {
    if (len > 0 && data == NULL) {
        return EINVAL;
    }
    int32_t err = 0;
    write_all_fd(STDERR_FILENO, data, len, &err);
    return err;
}

/* Environment (@std.sys.env) */

void *ash_posix_env_get_var(const uint8_t *key, size_t key_len) {
    char *ckey = copy_cstr(key, key_len);
    if (ckey == NULL) {
        return result_alloc((int32_t)errno);
    }
    const char *val = getenv(ckey);
    free(ckey);
    if (val == NULL) {
        return result_alloc(ENOENT);
    }
    AshSysResult *r = result_alloc(0);
    if (r == NULL) {
        return NULL;
    }
    size_t vlen = strlen(val);
    if (vlen > 0) {
        r->data = (uint8_t *)malloc(vlen);
        if (r->data == NULL) {
            r->status = ENOMEM;
            return r;
        }
        memcpy(r->data, val, vlen);
        r->len = vlen;
    }
    return r;
}

void *ash_posix_env_cwd(void) {
    AshSysResult *r = result_alloc(0);
    if (r == NULL) {
        return NULL;
    }
    size_t cap = 4096;
    char *buf = (char *)malloc(cap);
    if (buf == NULL) {
        r->status = ENOMEM;
        return r;
    }
    while (getcwd(buf, cap) == NULL) {
        if (errno != ERANGE || cap > SIZE_MAX / 2) {
            r->status = (int32_t)errno;
            free(buf);
            return r;
        }
        cap *= 2;
        char *next = (char *)realloc(buf, cap);
        if (next == NULL) {
            r->status = ENOMEM;
            free(buf);
            return r;
        }
        buf = next;
    }
    r->data = (uint8_t *)buf;
    r->len = strlen(buf);
    return r;
}

void *ash_posix_env_args(void) {
    static const uint8_t path[] = "/proc/self/cmdline";
    return ash_posix_fs_read_file(path, sizeof(path) - 1);
}

/* Subprocess (@std.sys.process) */

/*
 * Status codes returned by ash_posix_process_run:
 *   >= 0 : child exit code (or 128 + signal)
 *   -2   : program not found (ENOENT)
 *   -1   : spawn / pipe / exec failure
 */
void *ash_posix_process_run(const uint8_t *prog, size_t prog_len,
                            const uint8_t *args_nul, size_t args_nul_len,
                            const uint8_t *stdin_data, size_t stdin_len) {
    char *cprog = copy_cstr(prog, prog_len);
    if (cprog == NULL) {
        return result_alloc(-1);
    }

    /* Count NUL-terminated arguments in args_nul. */
    size_t argc = 1;
    for (size_t i = 0; i < args_nul_len; ++i) {
        if (args_nul[i] == '\0') {
            argc += 1;
        }
    }
    char *args_copy = NULL;
    if (args_nul_len > 0) {
        args_copy = (char *)malloc(args_nul_len + 1);
        if (args_copy == NULL) {
            free(cprog);
            return result_alloc(-1);
        }
        memcpy(args_copy, args_nul, args_nul_len);
        args_copy[args_nul_len] = '\0';
    }
    char **argv = (char **)calloc(argc + 2, sizeof(char *));
    if (argv == NULL) {
        free(args_copy);
        free(cprog);
        return result_alloc(-1);
    }
    size_t idx = 0;
    argv[idx++] = cprog;
    if (args_copy != NULL) {
        size_t pos = 0;
        while (pos < args_nul_len) {
            argv[idx++] = args_copy + pos;
            while (pos < args_nul_len && args_copy[pos] != '\0') {
                pos += 1;
            }
            pos += 1;
        }
    }
    argv[idx] = NULL;

    int in_pipe[2] = { -1, -1 };
    int out_pipe[2] = { -1, -1 };
    int err_pipe[2] = { -1, -1 };
    int exec_pipe[2] = { -1, -1 };

    if (pipe(in_pipe) != 0 || pipe(out_pipe) != 0 ||
        pipe(err_pipe) != 0 || pipe(exec_pipe) != 0) {
        goto fail_pipes;
    }
    if (fcntl(exec_pipe[1], F_SETFD, FD_CLOEXEC) != 0) {
        goto fail_pipes;
    }

    pid_t pid = fork();
    if (pid < 0) {
        goto fail_pipes;
    }
    if (pid == 0) {
        close(in_pipe[1]);
        close(out_pipe[0]);
        close(err_pipe[0]);
        close(exec_pipe[0]);

        if (dup2(in_pipe[0], STDIN_FILENO) < 0 ||
            dup2(out_pipe[1], STDOUT_FILENO) < 0 ||
            dup2(err_pipe[1], STDERR_FILENO) < 0) {
            int err = errno;
            ssize_t ignored = write(exec_pipe[1], &err, sizeof(err));
            (void)ignored;
            _exit(127);
        }
        close(in_pipe[0]);
        close(out_pipe[1]);
        close(err_pipe[1]);

        execvp(cprog, argv);
        int err = errno;
        ssize_t ignored = write(exec_pipe[1], &err, sizeof(err));
        (void)ignored;
        _exit(127);
    }

    close(in_pipe[0]);
    close(out_pipe[1]);
    close(err_pipe[1]);
    close(exec_pipe[1]);

    if (stdin_len > 0 && stdin_data != NULL) {
        int32_t ignored = 0;
        write_all_fd(in_pipe[1], stdin_data, stdin_len, &ignored);
    }
    close(in_pipe[1]);

    AshSysResult *r = result_alloc(0);
    if (r == NULL) {
        close(out_pipe[0]);
        close(err_pipe[0]);
        close(exec_pipe[0]);
        waitpid(pid, NULL, 0);
        free(argv);
        free(args_copy);
        free(cprog);
        return NULL;
    }

    /* Drain stdout and stderr concurrently with poll to prevent pipe deadlock. */
    size_t out_cap = 0;
    size_t err_cap = 0;
    struct pollfd fds[2];
    fds[0].fd = out_pipe[0];
    fds[0].events = POLLIN;
    fds[1].fd = err_pipe[0];
    fds[1].events = POLLIN;
    int open_count = 2;
    uint8_t scratch[4096];

    while (open_count > 0) {
        int ready = poll(fds, 2, -1);
        if (ready < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        for (int i = 0; i < 2; ++i) {
            if (fds[i].fd < 0) {
                continue;
            }
            if (fds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = read(fds[i].fd, scratch, sizeof(scratch));
                if (n > 0) {
                    if (i == 0) {
                        append_chunk(&r->data, &r->len, &out_cap, scratch, (size_t)n);
                    } else {
                        append_chunk(&r->err_data, &r->err_len, &err_cap, scratch, (size_t)n);
                    }
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    close(fds[i].fd);
                    fds[i].fd = -1;
                    open_count -= 1;
                }
            }
        }
    }
    if (fds[0].fd >= 0) close(fds[0].fd);
    if (fds[1].fd >= 0) close(fds[1].fd);

    int exec_err = 0;
    ssize_t en = read(exec_pipe[0], &exec_err, sizeof(exec_err));
    close(exec_pipe[0]);

    int wstatus = 0;
    while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}

    free(argv);
    free(args_copy);
    free(cprog);

    if (en == (ssize_t)sizeof(exec_err)) {
        r->status = (exec_err == ENOENT) ? -2 : -1;
        return r;
    }
    if (WIFEXITED(wstatus)) {
        r->status = (int32_t)WEXITSTATUS(wstatus);
    } else if (WIFSIGNALED(wstatus)) {
        r->status = 128 + (int32_t)WTERMSIG(wstatus);
    } else {
        r->status = -1;
    }
    return r;

fail_pipes:
    if (in_pipe[0] >= 0) close(in_pipe[0]);
    if (in_pipe[1] >= 0) close(in_pipe[1]);
    if (out_pipe[0] >= 0) close(out_pipe[0]);
    if (out_pipe[1] >= 0) close(out_pipe[1]);
    if (err_pipe[0] >= 0) close(err_pipe[0]);
    if (err_pipe[1] >= 0) close(err_pipe[1]);
    if (exec_pipe[0] >= 0) close(exec_pipe[0]);
    if (exec_pipe[1] >= 0) close(exec_pipe[1]);
    free(argv);
    free(args_copy);
    free(cprog);
    return result_alloc(-1);
}
