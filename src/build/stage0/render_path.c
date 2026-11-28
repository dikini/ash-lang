/* Invocation-local identities for the active result-rendering path. */
#include <stdint.h>
#include <stdlib.h>

struct AshRenderPath {
    const void **slots;
    size_t capacity;
    size_t count;
};

static size_t ash_render_hash(const void *identity) {
    uint64_t word = (uint64_t)(uintptr_t)identity;
    word ^= word >> 33;
    word *= UINT64_C(0xff51afd7ed558ccd);
    word ^= word >> 33;
    return (size_t)word;
}

static size_t ash_render_slot(const void **slots, size_t capacity, const void *identity) {
    size_t index = ash_render_hash(identity) & (capacity - 1);
    while (slots[index] && slots[index] != identity)
        index = (index + 1) & (capacity - 1);
    return index;
}

/* 0 means an ancestor is already active, 1 inserts, and a negative
   result requests a terminal capacity (-3) or storage (-2) failure. */
int32_t __ash_s0_render_enter(struct AshRenderPath *path, const void *identity) {
    size_t capacity = path->capacity;
    size_t index = 0;
    if (capacity) {
        index = ash_render_slot(path->slots, capacity, identity);
        if (path->slots[index])
            return 0;
    }
    if (path->count >= capacity / 2) {
        if (capacity > SIZE_MAX / (2 * sizeof(*path->slots)))
            return -3;
        size_t next = capacity ? capacity * 2 : 16;
        const void **slots = calloc(next, sizeof(*slots));
        if (!slots)
            return -2;
        for (size_t i = 0; i < capacity; ++i) {
            const void *existing = path->slots[i];
            if (existing)
                slots[ash_render_slot(slots, next, existing)] = existing;
        }
        free(path->slots);
        path->slots = slots;
        path->capacity = next;
        index = ash_render_slot(slots, next, identity);
    }
    path->slots[index] = identity;
    ++path->count;
    return 1;
}

void __ash_s0_render_leave(struct AshRenderPath *path, const void *identity) {
    size_t mask = path->capacity - 1;
    size_t hole = ash_render_slot(path->slots, path->capacity, identity);
    /* Keep a probe chain intact by shifting later keys into the gap. */
    for (size_t scan = (hole + 1) & mask; path->slots[scan]; scan = (scan + 1) & mask) {
        size_t home = ash_render_hash(path->slots[scan]) & mask;
        if (((hole - home) & mask) < ((scan - home) & mask)) {
            path->slots[hole] = path->slots[scan];
            hole = scan;
        }
    }
    path->slots[hole] = NULL;
    --path->count;
}
