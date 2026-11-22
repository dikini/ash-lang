#include <errno.h>
#include <fenv.h>
#include <math.h>
#include <stdint.h>

#pragma STDC FENV_ACCESS ON

enum operation { ADD, SUB, MUL, DIV, ATAN2, SIN };
enum status { INVALID = 1, DIVIDE_BY_ZERO = 2, OVERFLOW = 4, UNDERFLOW = 8, INEXACT = 16 };

/* The Ash binding reads this on the same thread immediately after a call. */
static _Thread_local uint32_t pending_status = UINT32_MAX;

uint32_t ash_float_status_read(void)
{
    uint32_t status = pending_status;
    pending_status = UINT32_MAX;
    return status;
}

static void capture_status(const fenv_t *saved)
{
    int flags = fetestexcept(FE_ALL_EXCEPT);
    if (fesetenv(saved) == 0) {
        pending_status = ((flags & FE_INVALID) ? INVALID : 0)
            | ((flags & FE_DIVBYZERO) ? DIVIDE_BY_ZERO : 0)
            | ((flags & FE_OVERFLOW) ? OVERFLOW : 0)
            | ((flags & FE_UNDERFLOW) ? UNDERFLOW : 0)
            | ((flags & FE_INEXACT) ? INEXACT : 0);
    }
}

/* The format, operation sequence, and environment handling are identical. */
#define DEFINE_COMPUTE(width, type, sine, arctangent)                        \
    type ash_float_status_compute##width(uint32_t op, type left, type right)  \
    {                                                                       \
        fenv_t saved;                                                       \
        int saved_errno = errno;                                            \
        pending_status = UINT32_MAX;                                        \
        if (op > SIN || feholdexcept(&saved) != 0) {                          \
            errno = saved_errno;                                            \
            return 0;                                                       \
        }                                                                   \
        type result;                                                        \
        switch (op) {                                                       \
        case ADD: result = left + right; break;                               \
        case SUB: result = left - right; break;                               \
        case MUL: result = left * right; break;                               \
        case DIV: result = left / right; break;                               \
        case ATAN2: result = arctangent(left, right); break;                  \
        default: result = sine(left); break;                                  \
        }                                                                   \
        capture_status(&saved);                                             \
        errno = saved_errno;                                                \
        return result;                                                      \
    }

DEFINE_COMPUTE(32, float, sinf, atan2f)
DEFINE_COMPUTE(64, double, sin, atan2)
