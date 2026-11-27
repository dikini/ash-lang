#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int test_shared_xor(int accept, int payload, int flip, int mask);
extern int test_shared_and(int accept, int payload, int flip, int mask);

static int dispatch(unsigned input) {
    int accept = (input >> 3) & 1;
    int payload = (input >> 2) & 1;
    int flip = (input >> 1) & 1;
    int mask = input & 1;
    return input < 16 ? test_shared_xor(accept, payload, flip, mask)
                      : test_shared_and(accept, payload, flip, mask);
}

static uint64_t batches(const unsigned *inputs, size_t size, uint64_t rounds) {
    uint64_t sum = 0;
    for (uint64_t round = 0; round < rounds; ++round) {
        for (size_t i = 0; i < size; ++i) {
            sum += dispatch(inputs[i]);
        }
    }
    return sum;
}

static uint64_t now_ns(void) {
    struct timespec time;
    if (clock_gettime(CLOCK_MONOTONIC, &time) != 0) {
        exit(EXIT_FAILURE);
    }
    return (uint64_t)time.tv_sec * UINT64_C(1000000000) + (uint64_t)time.tv_nsec;
}

int main(int argc, char **argv) {
    static const char coding[] = "0123456789ABCDEFGHIJKLMNOPQRSTUV";
    unsigned inputs[32];
    if (argc != 4 || strlen(argv[2]) > 32 || strlen(argv[2]) != strlen(argv[3])) {
        return EXIT_FAILURE;
    }
    size_t size = strlen(argv[2]);
    unsigned expected = 0;
    for (size_t i = 0; i < size; ++i) {
        const char *digit = strchr(coding, argv[2][i]);
        if (!digit) {
            return EXIT_FAILURE;
        }
        inputs[i] = (unsigned)(digit - coding);
        const int bit = argv[3][i] - '0';
        if (dispatch(inputs[i]) != bit) {
            return EXIT_FAILURE;
        }
        expected += (unsigned)bit;
    }
    uint64_t rounds = strtoull(argv[1], NULL, 10);
    if (!rounds) {
        return EXIT_SUCCESS;
    }
    uint64_t warmup = rounds / 10 + 1;
    if (batches(inputs, size, warmup) != warmup * expected) {
        return EXIT_FAILURE;
    }
    uint64_t start = now_ns();
    uint64_t sum = batches(inputs, size, rounds);
    uint64_t elapsed = now_ns() - start;
    if (sum != rounds * expected) {
        return EXIT_FAILURE;
    }
    printf("%" PRIu64 "\n", elapsed);
}
