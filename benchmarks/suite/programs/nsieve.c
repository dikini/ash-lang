#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void sieve(size_t limit) {
    unsigned char *flags = malloc(limit);
    if (flags == NULL) {
        abort();
    }
    memset(flags, 1, limit);
    size_t count = 0;
    for (size_t i = 2; i < limit; ++i) {
        if (flags[i]) {
            ++count;
            for (size_t j = 2 * i; j < limit; j += i) {
                flags[j] = 0;
            }
        }
    }
    free(flags);
    printf("Primes up to %8zu %8zu\n", limit, count);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    char *end;
    const long exponent = strtol(argv[1], &end, 10);
    if (end == argv[1] || *end != '\0' || exponent < 2 || exponent > 12) {
        return 2;
    }
    for (long offset = 0; offset < 3; ++offset) {
        sieve((size_t)10000 << (exponent - offset));
    }
}
