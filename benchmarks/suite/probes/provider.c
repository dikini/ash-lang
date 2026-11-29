/* Capability probes only. Lease, byte access and process I/O stay visible at the call sites. */
#include <netinet/in.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>
#include <unistd.h>

static int argument_count;
static char **arguments;

/* GNU process startup supplies these parameters to ELF init-array functions. */
__attribute__((constructor))
static void capture_arguments(int argc, char **argv, char **envp) {
    (void)envp;
    argument_count = argc;
    arguments = argv;
}

uint32_t suite_probe_first_argument_byte(void) {
    return argument_count > 1 && arguments[1][0] != '\0'
        ? (unsigned char)arguments[1][0] : 256;
}

void *suite_probe_allocate(uint64_t length) {
    return calloc((size_t)length, 1);
}

void suite_probe_store(void *buffer, uint64_t index, uint32_t value) {
    ((unsigned char *)buffer)[index] = (unsigned char)value;
}

uint32_t suite_probe_load(const void *buffer, uint64_t index) {
    return ((const unsigned char *)buffer)[index];
}

void suite_probe_release(void *buffer) {
    free(buffer);
}

uint32_t suite_probe_read_file_byte(void) {
    FILE *file = fopen("benchmarks/suite/probes/input.txt", "rb");
    if (file == NULL)
        return 256;
    int byte = fgetc(file);
    fclose(file);
    return byte == EOF ? 256 : (unsigned char)byte;
}

void suite_probe_write(const unsigned char *bytes, uint64_t length) {
    fwrite(bytes, 1, (size_t)length, stdout);
    fputc('\n', stdout);
    fflush(stdout);
}

/* Each call is one socket boundary operation. */
uint32_t suite_probe_listen_loopback(void) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0)
        return 0;
    struct sockaddr_in address = {
        .sin_family = AF_INET,
        .sin_addr = { .s_addr = htonl(INADDR_LOOPBACK) }
    };
    if (bind(fd, (const struct sockaddr *)&address, sizeof(address)) != 0 ||
        listen(fd, 1) != 0) {
        close(fd);
        return 0;
    }
    return (uint32_t)fd + 1;
}

uint32_t suite_probe_listener_port(uint32_t socket_id) {
    struct sockaddr_in address;
    socklen_t length = sizeof(address);
    if (getsockname((int)(socket_id - 1), (struct sockaddr *)&address, &length) != 0)
        return 0;
    return ntohs(address.sin_port);
}

int32_t suite_probe_close(uint32_t socket_id) {
    return close((int)(socket_id - 1));
}

uint32_t suite_probe_remainder(uint32_t dividend, uint32_t divisor) {
    return divisor == 0 ? 0 : dividend % divisor;
}
