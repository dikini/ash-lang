#ifndef ASH_CONTINUATION_NATIVE_RESOURCE_H
#define ASH_CONTINUATION_NATIVE_RESOURCE_H

#include "scoped-native-resource.h"

AshScopePair ash_control_acquire(void);
AshScopePair ash_control_allocate(void *authority);
AshScopePair ash_control_read(void *authority, void *view);
void *ash_control_yield(void *authority);
void *ash_control_finish_ticket(void *authority);
void ash_control_release(void *authority);
void *ash_control_completed(void);

#endif
