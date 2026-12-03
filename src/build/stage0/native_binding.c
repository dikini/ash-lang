/* Explicit shared provider resolution for GNU x86-64. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <dlfcn.h>
#include <link.h>

void *__ash_s0_open_provider(const char *path) {
    return dlopen(path, RTLD_NOW | RTLD_LOCAL);
}

void *__ash_s0_find_provider_symbol(void *handle, const char *name) {
    struct link_map *provider;
    void *owner;
    Dl_info info;
    void *address = dlsym(handle, name);
    /* A handle lookup can also find a dependency's export. */
    if (!address || dlinfo(handle, RTLD_DI_LINKMAP, &provider) != 0 ||
        !dladdr1(address, &info, &owner, RTLD_DL_LINKMAP) || owner != provider)
        return 0;
    return address;
}
