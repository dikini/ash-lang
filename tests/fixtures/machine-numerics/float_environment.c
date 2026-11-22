#include <errno.h>
#include <fenv.h>

#pragma STDC FENV_ACCESS ON

void seed_environment(void)
{
    fesetround(FE_UPWARD);
    feclearexcept(FE_ALL_EXCEPT);
    feraiseexcept(FE_DIVBYZERO);
    errno = ERANGE;
}

int check_environment(void)
{
    return errno == ERANGE
        && fegetround() == FE_UPWARD
        && fetestexcept(FE_ALL_EXCEPT) == FE_DIVBYZERO;
}
