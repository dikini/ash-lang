#include "coroutine-native-resource.h"
#include <assert.h>
#include <stddef.h>
#include <string.h>

typedef struct {
    void *authority;
    void *first;
    void *second;
} Packet;

static Packet start(void) {
    AshScopePair acquired = ash_coroutine_acquire();
    AshScopePair allocated = ash_coroutine_allocate(acquired.first);
    AshScopePair prefix = ash_coroutine_read(allocated.first, acquired.second);
    assert(prefix.second == NULL);
    void *authority = ash_coroutine_yield(prefix.first);
    assert(authority == allocated.first);
    return (Packet){authority, acquired.second, allocated.second};
}

static void enter(Packet *packet, int done) {
    AshScopePair result = ash_coroutine_read(packet->authority, packet->first);
    assert(result.first == packet->authority && result.second == NULL);
    packet->authority = done ? ash_coroutine_done(result.first) : ash_coroutine_yield(result.first);
}

static void finish(Packet *packet, int skip, int wrong) {
    if (!skip) {
        AshScopePair result = ash_coroutine_read(packet->authority, wrong ? packet->first : packet->second);
        assert(result.first == packet->authority && result.second == NULL);
    }
    ash_coroutine_release(packet->authority);
}

int main(int argc, char **argv) {
    const char *mode = argc == 2 ? argv[1] : "";
    Packet parent = start();
    Packet child = start();
    if (strcmp(mode, "cross-owner-view") == 0) {
        (void)ash_coroutine_read(parent.authority, child.first);
    }
    enter(strcmp(mode, "wrong-owner-entry") == 0 ? &child : &parent, 0);
    enter(&child, 0);
    enter(&child, strcmp(mode, "yield-instead-done") != 0);
    if (strcmp(mode, "resume-after-done") == 0) {
        enter(&child, 1);
    }
    if (strcmp(mode, "close-parent-first") == 0) {
        finish(&parent, 0, 0);
    }
    finish(&child, strcmp(mode, "skip-child-completion") == 0, strcmp(mode, "wrong-child-completion") == 0);
    if (strcmp(mode, "stale-child-read") == 0) {
        (void)ash_coroutine_read(child.authority, child.first);
    }
    if (strcmp(mode, "duplicate-child-release") == 0) {
        ash_coroutine_release(child.authority);
    }
    enter(&parent, 1);
    finish(&parent, 0, 0);
    assert(ash_coroutine_completed() == NULL);
    return 0;
}
