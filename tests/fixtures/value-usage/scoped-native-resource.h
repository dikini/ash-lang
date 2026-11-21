#ifndef ASH_SCOPED_NATIVE_RESOURCE_H
#define ASH_SCOPED_NATIVE_RESOURCE_H

typedef struct {
    void *first;
    void *second;
} AshScopePair;

AshScopePair ash_scope_acquire(void);
AshScopePair ash_scope_allocate(void *authority);
AshScopePair ash_scope_read(void *authority, void *view);
AshScopePair ash_scope_read_flag(void *authority, void *view);
void *ash_scope_set_flag(void *authority, void *view);
void ash_scope_release(void *authority);
void *ash_scope_completed(void);

#endif
