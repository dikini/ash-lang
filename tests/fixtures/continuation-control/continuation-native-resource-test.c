#include "continuation-native-resource.h"
#include <assert.h>
#include <stddef.h>
#include <string.h>

int main(int argc, char **argv) {
    int skip_pruned_action = argc == 2 && strcmp(argv[1], "skip-pruned-action") == 0;
    int wrong_completion = argc == 2 && strcmp(argv[1], "wrong-completion") == 0;
    int stale_read = argc == 2 && strcmp(argv[1], "stale-read") == 0;
    int duplicate_release = argc == 2 && strcmp(argv[1], "duplicate-release") == 0;
    for (unsigned generation = 1; generation <= 2; ++generation) {
        AshScopePair acquired = ash_control_acquire();
        AshScopePair allocated = ash_control_allocate(acquired.first);
        assert(allocated.first == acquired.first && allocated.second != acquired.second);
        AshScopePair prefix = ash_control_read(allocated.first, acquired.second);
        assert(prefix.second == NULL);
        void *authority = ash_control_yield(prefix.first);
        assert(authority == allocated.first);
        if (generation == 1) {
            authority = ash_control_read(authority, acquired.second).first;
            authority = ash_control_read(authority, acquired.second).first;
        }
        /* The second generation is pruned after its real executed prefix. */
        if (!(generation == 2 && skip_pruned_action)) {
            void *view = generation == 2 && wrong_completion ? acquired.second : allocated.second;
            AshScopePair completed = ash_control_read(authority, view);
            assert(completed.first == authority && completed.second == NULL);
        }
        authority = ash_control_finish_ticket(authority);
        ash_control_release(authority);
        if (generation == 1 && stale_read) {
            (void)ash_control_read(authority, acquired.second);
        }
        if (generation == 1 && duplicate_release) {
            ash_control_release(authority);
        }
    }
    assert(ash_control_completed() == NULL);
    return 0;
}
