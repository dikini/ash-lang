#include "scoped-native-resource.h"
#include <assert.h>
#include <stddef.h>

static void complete(void *authority, void *first, void *second, int run_action) {
    AshScopePair reply = ash_scope_read(authority, first);
    assert(reply.first == authority && reply.second == NULL);
    reply = ash_scope_read(reply.first, first);
    assert(reply.first == authority && reply.second == NULL);
    if (run_action) {
        reply = ash_scope_read(reply.first, second);
        assert(reply.first == authority && reply.second == NULL);
    }
    ash_scope_release(reply.first);
    /* The independent reply remains valid after native backing is released. */
    assert(reply.second == NULL);
}

int main(int argc, char **argv) {
    (void)argv;
    /* Same call site, independent acquisitions, including possible address reuse. */
    for (unsigned run = 0; run < 2; ++run) {
        AshScopePair first = ash_scope_acquire();
        AshScopePair second = ash_scope_allocate(first.first);
        assert(second.first == first.first && second.second != first.second);
        complete(second.first, first.second, second.second, argc == 1);
    }

    /* Releasing an inner owner leaves the independent outer allocation usable. */
    AshScopePair outer = ash_scope_acquire();
    AshScopePair outer_second = ash_scope_allocate(outer.first);
    AshScopePair inner = ash_scope_acquire();
    AshScopePair inner_second = ash_scope_allocate(inner.first);
    assert(outer.first != inner.first && outer.second != inner.second);
    complete(inner_second.first, inner.second, inner_second.second, 1);
    complete(outer_second.first, outer.second, outer_second.second, 1);
    assert(ash_scope_completed() == NULL);
    return 0;
}
