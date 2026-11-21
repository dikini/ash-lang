/* Native assumptions exercised by the qualified-resource fixture, not proved by Ash. */
#include "scoped-native-resource.h"
#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

typedef struct Payload {
    struct Payload *next;
    unsigned value;
    unsigned reads;
} Payload;

typedef struct {
    Payload *payloads;
    unsigned count;
} Owner;

static unsigned acquired;
static unsigned released;
static unsigned completed;

AshScopePair ash_scope_acquire(void) {
    Owner *owner = malloc(sizeof(*owner));
    if (owner == NULL) {
        abort();
    }
    Payload *first = malloc(sizeof(*first));
    if (first == NULL) {
        free(owner);
        abort();
    }
    *first = (Payload){NULL, 10, 0};
    *owner = (Owner){first, 1};
    ++acquired;
    return (AshScopePair){owner, first};
}

AshScopePair ash_scope_allocate(void *authority) {
    Owner *owner = authority;
    assert(owner != NULL);
    Payload *next = malloc(sizeof(*next));
    if (next == NULL) {
        abort();
    }
    *next = (Payload){owner->payloads, 20, 0};
    owner->payloads = next;
    ++owner->count;
    return (AshScopePair){owner, next};
}

static Payload *owned_payload(void *authority, void *view) {
    Owner *owner = authority;
    assert(owner != NULL);
    Payload *payload = owner->payloads;
    while (payload != NULL && payload != view) {
        payload = payload->next;
    }
    assert(payload != NULL);
    return payload;
}

AshScopePair ash_scope_read(void *authority, void *view) {
    Payload *payload = owned_payload(authority, view);
    ++payload->value;
    ++payload->reads;
    /* NULL is an independent result; it contains no pointer into this owner. */
    return (AshScopePair){authority, NULL};
}

AshScopePair ash_scope_read_flag(void *authority, void *view) {
    /* The non-NULL flag is independent of the arena and never dereferenced. */
    static unsigned char set_marker;
    Payload *payload = owned_payload(authority, view);
    ++payload->reads;
    return (AshScopePair){authority, payload->value == 1 ? &set_marker : NULL};
}

void *ash_scope_set_flag(void *authority, void *view) {
    owned_payload(authority, view)->value = 1;
    return authority;
}

void ash_scope_release(void *authority) {
    Owner *owner = authority;
    assert(owner != NULL);
    Payload *second = owner->payloads;
    Payload *first = second->next;
    if (owner->count == 2 && second->reads == 1 && first->reads == 2) {
        ++completed;
    }
    Payload *payload = owner->payloads;
    while (payload != NULL) {
        Payload *next = payload->next;
        free(payload);
        payload = next;
    }
    free(owner);
    ++released;
}

void *ash_scope_completed(void) {
    /* The fixture must perform its real saved action before releasing each owner. */
    assert(acquired > 0 && acquired == released && released == completed);
    return NULL;
}
