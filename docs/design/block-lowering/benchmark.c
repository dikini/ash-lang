#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// The adapter and worker are linked as separate objects without LTO.
extern int test_dispatch(int accept, int payload, int mask);

static int dispatch(unsigned input) {
    return test_dispatch(input >> 2, (input >> 1) & 1, input & 1);
}

static uint64_t batches(const unsigned inputs[8], uint64_t rounds) {
    uint64_t sum = 0;
    for (uint64_t round = 0; round < rounds; ++round) {
        for (size_t i = 0; i < 8; ++i) {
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

int main(int argc, char *argv[]) {
    if (argc != 4 || strlen(argv[2]) != 8 || strlen(argv[3]) != 8) {
        return EXIT_FAILURE;
    }
    const uint64_t rounds = strtoull(argv[1], NULL, 10);
    unsigned inputs[8];
    unsigned expected_sum = 0;
    for (size_t i = 0; i < 8; ++i) {
        inputs[i] = (unsigned)(argv[2][i] - '0');
        const int expected = argv[3][i] - '0';
        if (dispatch(inputs[i]) != expected) {
            return EXIT_FAILURE;
        }
        expected_sum += (unsigned)expected;
    }
    // Zero rounds is the checked one-shot run used for end-to-end timing.
    if (rounds == 0) {
        return EXIT_SUCCESS;
    }
    const uint64_t warmup = rounds / 10 + 1;
    if (batches(inputs, warmup) != warmup * expected_sum) {
        return EXIT_FAILURE;
    }
    const uint64_t start = now_ns();
    const uint64_t sum = batches(inputs, rounds);
    const uint64_t elapsed = now_ns() - start;
    if (sum != rounds * expected_sum) {
        return EXIT_FAILURE;
    }
    printf("%" PRIu64 "\n", elapsed);
}
