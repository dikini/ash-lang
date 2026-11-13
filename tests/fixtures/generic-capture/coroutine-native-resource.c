/* Exact sequential coroutine observations; the backing is unchanged. */
#include "coroutine-native-resource.h"
#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

typedef enum { Acquire, Allocate, ReadFirst, Yield, Done, ReadSecond, Release } Event;
typedef struct {
    unsigned generation;
    Event event;
} Expected;

static const Expected expected[] = {
    {1, Acquire}, {1, Allocate}, {1, ReadFirst}, {1, Yield},
    {2, Acquire}, {2, Allocate}, {2, ReadFirst}, {2, Yield},
    {1, ReadFirst}, {1, Yield},
    {2, ReadFirst}, {2, Yield},
    {2, ReadFirst}, {2, Done}, {2, ReadSecond}, {2, Release},
    {1, ReadFirst}, {1, Done}, {1, ReadSecond}, {1, Release}
};

typedef struct {
    void *authority;
    void *first;
    void *second;
    unsigned generation;
    int active;
} Activation;

static Activation activations[2];
static unsigned issued;
static size_t cursor;

static void observe(unsigned generation, Event event) {
    assert(cursor < sizeof(expected) / sizeof(expected[0]));
    assert((expected[cursor].generation == generation) && "coroutine owner out of order");
    assert((expected[cursor].event == event) && "coroutine event missing or out of order");
    ++cursor;
}

static Activation *live(void *authority) {
    for (unsigned index = 0; index < issued; ++index) {
        if (activations[index].active && activations[index].authority == authority) {
            return &activations[index];
        }
    }
    assert(0 && "coroutine authority is not live");
    abort();
}

AshScopePair ash_coroutine_acquire(void) {
    assert(issued < 2);
    AshScopePair result = ash_scope_acquire();
    assert(result.first != NULL && result.second != NULL);
    unsigned generation = issued + 1;
    observe(generation, Acquire);
    activations[issued++] = (Activation){result.first, result.second, NULL, generation, 1};
    return result;
}

AshScopePair ash_coroutine_allocate(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Allocate);
    AshScopePair result = ash_scope_allocate(authority);
    assert(result.first == authority && result.second != NULL);
    assert(result.second != activation->first);
    activation->second = result.second;
    return result;
}

AshScopePair ash_coroutine_read(void *authority, void *view) {
    Activation *activation = live(authority);
    assert((view == activation->first || view == activation->second) && "view belongs to another coroutine");
    observe(activation->generation, view == activation->first ? ReadFirst : ReadSecond);
    AshScopePair result = ash_scope_read(authority, view);
    assert(result.first == authority && result.second == NULL);
    return result;
}

void *ash_coroutine_yield(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Yield);
    return authority;
}

void *ash_coroutine_done(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Done);
    return authority;
}

void ash_coroutine_release(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Release);
    ash_scope_release(authority);
    activation->active = 0;
}

void *ash_coroutine_completed(void) {
    assert(issued == 2 && cursor == sizeof(expected) / sizeof(expected[0]));
    for (unsigned index = 0; index < issued; ++index) {
        assert(!activations[index].active);
    }
    return NULL;
}
