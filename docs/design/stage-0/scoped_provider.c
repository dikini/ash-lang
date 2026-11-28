#include <stdio.h>
#include <stdlib.h>

struct Pair {
    void *first;
    void *second;
};

struct Resource {
    unsigned char value;
};

static struct Resource *owner;
static unsigned char reply;
static int phase;

struct Pair dn0072_acquire(void) {
    if (phase != 0) {
        abort();
    }
    owner = malloc(sizeof *owner);
    if (!owner) {
        abort();
    }
    owner->value = 1;
    phase = 1;
    fputs("acquire\n", stderr);
    return (struct Pair){owner, &owner->value};
}

struct Pair dn0072_read(void *authority, void *borrowed_view) {
    if (phase != 1 || authority != owner || borrowed_view != &owner->value) {
        abort();
    }
    reply = owner->value;
    phase = 2;
    fputs("read\n", stderr);
    return (struct Pair){owner, getenv("ASH_DN0072_READ_FAIL") ? NULL : &reply};
}

void dn0072_release(void *authority) {
    if (phase != 2 || authority != owner) {
        abort();
    }
    free(owner);
    owner = NULL;
    phase = 3;
    fputs("release\n", stderr);
}
