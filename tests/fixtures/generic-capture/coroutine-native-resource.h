#ifndef ASH_COROUTINE_NATIVE_RESOURCE_H
#define ASH_COROUTINE_NATIVE_RESOURCE_H

#include "scoped-native-resource.h"

AshScopePair ash_coroutine_acquire(void);
AshScopePair ash_coroutine_allocate(void *authority);
AshScopePair ash_coroutine_read(void *authority, void *view);
void *ash_coroutine_yield(void *authority);
void *ash_coroutine_done(void *authority);
void ash_coroutine_release(void *authority);
void *ash_coroutine_completed(void);

#endif
