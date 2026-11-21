/* Exact normal-return observations; the unchanged backing supplies native laws. */
#include "continuation-native-resource.h"
#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>

typedef enum { Acquire, Allocate, ReadFirst, Yield, ReadSecond, FinishTicket, Release } Event;
typedef struct {
    unsigned generation;
    Event event;
} Expected;

static const Expected expected[] = {
    {1, Acquire}, {1, Allocate}, {1, ReadFirst}, {1, Yield},
    {1, ReadFirst}, {1, ReadFirst}, {1, ReadSecond}, {1, FinishTicket}, {1, Release},
    {2, Acquire}, {2, Allocate}, {2, ReadFirst}, {2, Yield},
    {2, ReadSecond}, {2, FinishTicket}, {2, Release}
};

typedef struct {
    void *authority;
    void *first;
    void *second;
    FILE *ticket;
    unsigned generation;
    int active;
} Activation;

static Activation activations[2];
static unsigned issued;
static size_t cursor;

static void observe(unsigned generation, Event event) {
    assert(cursor < sizeof(expected) / sizeof(expected[0]));
    assert(expected[cursor].generation == generation);
    assert((expected[cursor].event == event) && "required control event missing or out of order");
    ++cursor;
}

static Activation *live(void *authority) {
    for (unsigned index = 0; index < issued; ++index) {
        if (activations[index].active && activations[index].authority == authority) {
            return &activations[index];
        }
    }
    assert(0 && "authority is not live");
    abort();
}

AshScopePair ash_control_acquire(void) {
    assert(issued < 2);
    AshScopePair result = ash_scope_acquire();
    assert(result.first != NULL && result.second != NULL);
    FILE *ticket = tmpfile();
    assert(ticket != NULL);
    int wrote = fputs("opened ticket\n", ticket);
    assert(wrote >= 0);
    unsigned generation = issued + 1;
    observe(generation, Acquire);
    activations[issued++] = (Activation){result.first, result.second, NULL, ticket, generation, 1};
    return result;
}

AshScopePair ash_control_allocate(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Allocate);
    AshScopePair result = ash_scope_allocate(authority);
    assert(result.first == authority && result.second != NULL);
    assert(result.second != activation->first);
    activation->second = result.second;
    return result;
}

AshScopePair ash_control_read(void *authority, void *view) {
    Activation *activation = live(authority);
    assert(view == activation->first || view == activation->second);
    observe(activation->generation, view == activation->first ? ReadFirst : ReadSecond);
    AshScopePair result = ash_scope_read(authority, view);
    assert(result.first == authority && result.second == NULL);
    return result;
}

void *ash_control_yield(void *authority) {
    Activation *activation = live(authority);
    observe(activation->generation, Yield);
    return authority;
}

void *ash_control_finish_ticket(void *authority) {
    Activation *activation = live(authority);
    assert(activation->ticket != NULL);
    observe(activation->generation, FinishTicket);
    int closed = fclose(activation->ticket);
    assert(closed == 0);
    activation->ticket = NULL;
    return authority;
}

void ash_control_release(void *authority) {
    Activation *activation = live(authority);
    assert(activation->ticket == NULL && "ticket must close before arena release");
    observe(activation->generation, Release);
    ash_scope_release(authority);
    activation->active = 0;
}

void *ash_control_completed(void) {
    assert(issued == 2 && cursor == sizeof(expected) / sizeof(expected[0]));
    for (unsigned index = 0; index < issued; ++index) {
        assert(!activations[index].active);
        assert(activations[index].ticket == NULL);
    }
    return NULL;
}
