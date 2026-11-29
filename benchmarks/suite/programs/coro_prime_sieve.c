#include <stdio.h>
#include <stdlib.h>

static int resume(int *next_candidate, const int *filters, size_t active) {
    for (;;) {
        const int candidate = (*next_candidate)++;
        size_t stage = 0;
        while (stage < active && candidate % filters[stage] != 0) {
            ++stage;
        }
        if (stage == active) {
            return candidate;
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    char *end;
    const long count = strtol(argv[1], &end, 10);
    if (end == argv[1] || *end != '\0' || count < 1 || count > 4000) {
        return 2;
    }
    const size_t limit = (size_t)count;
    int *filters = malloc(limit * sizeof(*filters));
    if (filters == NULL) {
        abort();
    }
    int next_candidate = 2;
    for (size_t active = 0; active < limit; ++active) {
        const int prime = resume(&next_candidate, filters, active);
        printf("%d\n", prime);
        filters[active] = prime;
    }
    free(filters);
}
