/* Standalone C11 runtime for Stage-1 Ash LLVM IR executables (TASK-0116, AD-0018). */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
#include <locale.h>
#include <math.h>
#include <setjmp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* --- Packed constructor tag helper (matches stage1/src/emit/ir.ash) --- */
#define ASH_CTOR_TAG(mid, nom, ctor) \
    (((int64_t)(mid) * INT64_C(1000000000)) + ((int64_t)(nom) * INT64_C(10000)) + (int64_t)(ctor))

/* --- Value representation --- */
typedef enum {
    ASH_UNIT = 0,
    ASH_BOOL = 1,
    ASH_INT = 2,
    ASH_FLOAT = 3,
    ASH_BYTES = 4,
    ASH_STRING = 5,
    ASH_CTOR = 6,
    ASH_TUPLE = 7,
    ASH_CLOSURE = 8,
    ASH_CELL = 9,
    ASH_SCALAR = 10,
    ASH_ADDR = 11
} AshTag;

typedef struct AshVal AshVal;
typedef AshVal *(*AshFn)(AshVal *env, AshVal *arg);

typedef struct {
    uint8_t *data;
    size_t used;
    size_t cap;
} AshBytesBuf;

typedef struct {
    const uint8_t *ptr;
    size_t len;
} AshBytesSlice;

struct AshVal {
    uint32_t tag;
    uint32_t sub; /* bool val, scalar kind, or has_payload for ctor */
    union {
        int64_t i64;
        uint64_t u64;
        struct { uint64_t lo, hi; } wide_int;
        struct { const uint32_t *data; size_t count; } big_int;
        void *ptr;
        struct {
            const uint8_t *data;
            size_t len;
            AshBytesBuf *buf; /* non-NULL if backed by growable buffer */
        } bytes;
        struct {
            int64_t cid;
            AshVal *payload;
        } ctor;
        struct {
            size_t len;
            AshVal **elems;
        } tuple;
        struct {
            AshFn fn;
            AshVal *env;
            int64_t ctor_tag; /* non-zero if constructor function */
        } closure;
        struct {
            AshVal *val;
        } cell;
    } u;
};

typedef struct {
    int64_t tag;
    const char *name;
    uint32_t is_newtype;
} AshCtorMeta;

/* --- Fast 4 MB bump arena allocator (for raw immutable bytes) --- */
#define ASH_ARENA_CHUNK (4u * 1024u * 1024u)

typedef struct AshArena {
    struct AshArena *next;
    size_t used;
    size_t cap;
    uint8_t data[];
} AshArena;

static AshArena *g_arena = NULL;
static int g_argc = 0;
static char **g_argv = NULL;

/* --- Temporary Stage-1 bootstrap mark-and-sweep GC (TASK-0117) ---
 * NOTE: This is NOT Ash's memory model. Long-term Ash uses lexically scoped
 * regions/arenas with GC and reference counting strictly opt-in. This minimal
 * zero-dependency collector exists solely so Stage-1's bootstrap binaries
 * (`ash2`/`ash3`) can self-host inside host RAM before region/arena lowering
 * is implemented in a later stage.
 */
extern char __bss_start[];
extern char _end[];

#define ASH_VAL_SLAB_CAP 65536u /* 64K * 32B = 2 MB per slab */
#define ASH_TUP4_SLAB_CAP 65536u /* 64K * 32B = 2 MB per slab */
#define ASH_GC_MIN_THRESHOLD (128u * 1024u * 1024u)

typedef struct AshValSlab {
    struct AshValSlab *next;
    AshVal vals[ASH_VAL_SLAB_CAP];
    uint8_t mark[ASH_VAL_SLAB_CAP];
} AshValSlab;

typedef struct AshTup4Slab {
    struct AshTup4Slab *next;
    AshVal *elems[ASH_TUP4_SLAB_CAP][4];
    uint8_t mark[ASH_TUP4_SLAB_CAP];
} AshTup4Slab;

typedef struct {
    uintptr_t base;
    uintptr_t end;
    void *slab;
} AshSlabEntry;

typedef struct AshLargeTup {
    struct AshLargeTup *next;
    size_t len;
    uint8_t mark;
    AshVal *elems[];
} AshLargeTup;

typedef struct AshFreeNode {
    struct AshFreeNode *next;
} AshFreeNode;

static void *g_stack_base = NULL;
static AshValSlab *g_val_slabs = NULL;
static AshSlabEntry *g_val_idx = NULL;
static size_t g_val_idx_len = 0;
static size_t g_val_idx_cap = 0;
static uintptr_t g_val_min = UINTPTR_MAX;
static uintptr_t g_val_max = 0;

static AshTup4Slab *g_tup4_slabs = NULL;
static AshSlabEntry *g_tup4_idx = NULL;
static size_t g_tup4_idx_len = 0;
static size_t g_tup4_idx_cap = 0;

static AshLargeTup *g_large_tups = NULL;
static AshFreeNode *g_val_free = NULL;
static AshFreeNode *g_tup4_free = NULL;
static size_t g_gc_bytes_since = 0;
static size_t g_gc_threshold = ASH_GC_MIN_THRESHOLD;
static size_t g_gc_collections = 0;
static size_t g_gc_live_bytes = 0;
static size_t g_gc_in_progress = 0;
static AshVal **g_mark_stack = NULL;
static size_t g_mark_sp = 0;
static size_t g_mark_cap = 0;

static void ash_slab_idx_insert(AshSlabEntry **arr, size_t *len, size_t *cap, uintptr_t base, uintptr_t end, void *slab) {
    if (*len >= *cap) {
        size_t ncap = *cap == 0 ? 64u : *cap * 2u;
        AshSlabEntry *na = (AshSlabEntry *)realloc(*arr, ncap * sizeof(AshSlabEntry));
        if (na == NULL) {
            fprintf(stderr, "ash1_rt: out of memory in GC slab index\n");
            exit(1);
        }
        *arr = na;
        *cap = ncap;
    }
    size_t pos = *len;
    while (pos > 0 && (*arr)[pos - 1].base > base) {
        (*arr)[pos] = (*arr)[pos - 1];
        pos--;
    }
    (*arr)[pos].base = base;
    (*arr)[pos].end = end;
    (*arr)[pos].slab = slab;
    *len += 1;
}

static void *ash_slab_idx_find(const AshSlabEntry *arr, size_t len, uintptr_t p) {
    size_t lo = 0;
    size_t hi = len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        if (p < arr[mid].base) {
            hi = mid;
        } else if (p >= arr[mid].end) {
            lo = mid + 1u;
        } else {
            return arr[mid].slab;
        }
    }
    return NULL;
}

/* Singleton immediates */
static AshVal g_unit = { ASH_UNIT, 0, { .i64 = 0 } };
static AshVal g_true = { ASH_BOOL, 1, { .i64 = 1 } };
static AshVal g_false = { ASH_BOOL, 0, { .i64 = 0 } };
static AshVal g_empty_bytes = { ASH_BYTES, 0, { .bytes = { (const uint8_t *)"", 0, NULL } } };
static AshVal g_empty_string = { ASH_STRING, 0, { .bytes = { (const uint8_t *)"", 0, NULL } } };

static void *ash_arena_alloc(size_t size) {
    size = (size + 7u) & ~(size_t)7u;
    if (size == 0) {
        size = 8;
    }
    if (g_arena == NULL || g_arena->used + size > g_arena->cap) {
        size_t cap = size > ASH_ARENA_CHUNK ? size : ASH_ARENA_CHUNK;
        AshArena *chunk = (AshArena *)malloc(sizeof(AshArena) + cap);
        if (chunk == NULL) {
            fprintf(stderr, "ash1_rt: out of memory\n");
            exit(1);
        }
        chunk->next = g_arena;
        chunk->used = 0;
        chunk->cap = cap;
        g_arena = chunk;
    }
    void *ptr = g_arena->data + g_arena->used;
    g_arena->used += size;
    return ptr;
}

static void ash_mark_push(AshVal *v) {
    if (v == NULL) return;
    if (g_mark_sp >= g_mark_cap) {
        size_t ncap = g_mark_cap == 0 ? 16384u : g_mark_cap * 2u;
        AshVal **ns = (AshVal **)realloc(g_mark_stack, ncap * sizeof(AshVal *));
        if (ns == NULL) {
            fprintf(stderr, "ash1_rt: out of memory in GC mark stack\n");
            exit(1);
        }
        g_mark_stack = ns;
        g_mark_cap = ncap;
    }
    g_mark_stack[g_mark_sp++] = v;
}

static void ash_gc_mark_ptr(uintptr_t p) {
    if (p < g_val_min || p >= g_val_max || (p & 7u) != 0) return;
    AshValSlab *s = (AshValSlab *)ash_slab_idx_find(g_val_idx, g_val_idx_len, p);
    if (s == NULL) return;
    uintptr_t base = (uintptr_t)&s->vals[0];
    size_t off = p - base;
    if ((off % sizeof(AshVal)) == 0) {
        size_t idx = off / sizeof(AshVal);
        if (!s->mark[idx]) {
            s->mark[idx] = 1;
            ash_mark_push(&s->vals[idx]);
        }
    }
}

static void ash_gc_mark_tup_elems(AshVal **elems, size_t len) {
    if (elems == NULL || len == 0) return;
    uintptr_t p = (uintptr_t)elems;
    if (len <= 4u) {
        AshTup4Slab *s = (AshTup4Slab *)ash_slab_idx_find(g_tup4_idx, g_tup4_idx_len, p);
        if (s != NULL) {
            size_t off = p - (uintptr_t)&s->elems[0];
            s->mark[off / sizeof(s->elems[0])] = 1;
        }
    } else {
        AshLargeTup *lt = (AshLargeTup *)((uint8_t *)elems - offsetof(AshLargeTup, elems));
        lt->mark = 1;
    }
}

static void ash_gc_drain(void) {
    while (g_mark_sp > 0) {
        AshVal *v = g_mark_stack[--g_mark_sp];
        switch ((AshTag)v->tag) {
            case ASH_CTOR:
                if (v->sub != 0) ash_gc_mark_ptr((uintptr_t)v->u.ctor.payload);
                break;
            case ASH_TUPLE: {
                size_t len = v->u.tuple.len;
                AshVal **elems = v->u.tuple.elems;
                if (elems != NULL && len > 0) {
                    ash_gc_mark_tup_elems(elems, len);
                    for (size_t i = 0; i < len; i++) {
                        ash_gc_mark_ptr((uintptr_t)elems[i]);
                    }
                }
                break;
            }
            case ASH_CLOSURE:
                ash_gc_mark_ptr((uintptr_t)v->u.closure.env);
                break;
            case ASH_CELL:
                ash_gc_mark_ptr((uintptr_t)v->u.cell.val);
                break;
            default:
                break;
        }
    }
}

static void ash_gc_scan_range(const void *lo, const void *hi) {
    uintptr_t cur = ((uintptr_t)lo + 7u) & ~(uintptr_t)7u;
    uintptr_t end = (uintptr_t)hi & ~(uintptr_t)7u;
    while (cur < end) {
        uintptr_t word;
        memcpy(&word, (const void *)cur, sizeof(word));
        ash_gc_mark_ptr(word);
        cur += sizeof(uintptr_t);
    }
}

__attribute__((noinline))
static void ash_gc_collect(void) {
    if (g_gc_in_progress || g_stack_base == NULL) return;
    g_gc_in_progress = 1;

    /* Clear free-list heads before scanning .bss so dead free-list nodes are not traced as roots. */
    g_val_free = NULL;
    g_tup4_free = NULL;

    /* Spill all callee-saved registers (including unmangled %rbp, which glibc setjmp PTR_MANGLEs). */
    __builtin_unwind_init();
    jmp_buf regs;
    memset(&regs, 0, sizeof(regs));
    (void)setjmp(regs);
    volatile uintptr_t sp = (uintptr_t)&regs;
    uintptr_t base = (uintptr_t)g_stack_base;
    if (sp < base) {
        ash_gc_scan_range((const void *)sp, (const void *)base);
    } else {
        ash_gc_scan_range((const void *)base, (const void *)sp);
    }
    ash_gc_scan_range((const void *)__bss_start, (const void *)_end);
    ash_gc_drain();

    size_t live = 0;
    g_val_free = NULL;
    for (AshValSlab *s = g_val_slabs; s != NULL; s = s->next) {
        for (size_t i = 0; i < ASH_VAL_SLAB_CAP; i++) {
            if (s->mark[i]) {
                s->mark[i] = 0;
                live += sizeof(AshVal);
            } else {
                AshFreeNode *fn = (AshFreeNode *)&s->vals[i];
                fn->next = g_val_free;
                g_val_free = fn;
            }
        }
    }

    g_tup4_free = NULL;
    for (AshTup4Slab *s = g_tup4_slabs; s != NULL; s = s->next) {
        for (size_t i = 0; i < ASH_TUP4_SLAB_CAP; i++) {
            if (s->mark[i]) {
                s->mark[i] = 0;
                live += sizeof(s->elems[0]);
            } else {
                AshFreeNode *fn = (AshFreeNode *)&s->elems[i];
                fn->next = g_tup4_free;
                g_tup4_free = fn;
            }
        }
    }

    AshLargeTup **pp = &g_large_tups;
    while (*pp != NULL) {
        AshLargeTup *lt = *pp;
        if (lt->mark) {
            lt->mark = 0;
            live += sizeof(AshLargeTup) + lt->len * sizeof(AshVal *);
            pp = &lt->next;
        } else {
            *pp = lt->next;
            free(lt);
        }
    }

    g_gc_live_bytes = live;
    g_gc_bytes_since = 0;
    size_t next_th = live * 2u;
    if (next_th < ASH_GC_MIN_THRESHOLD) next_th = ASH_GC_MIN_THRESHOLD;
    g_gc_threshold = next_th;
    g_gc_collections++;
    g_gc_in_progress = 0;
}

static AshVal *ash_alloc_val(AshTag tag) {
    if (g_val_free == NULL) {
        if (g_gc_bytes_since >= g_gc_threshold) {
            ash_gc_collect();
        }
        if (g_val_free == NULL) {
            AshValSlab *s = (AshValSlab *)calloc(1, sizeof(AshValSlab));
            if (s == NULL) {
                fprintf(stderr, "ash1_rt: out of memory allocating AshValSlab\n");
                exit(1);
            }
            s->next = g_val_slabs;
            g_val_slabs = s;
            uintptr_t base = (uintptr_t)&s->vals[0];
            uintptr_t end = base + sizeof(s->vals);
            if (base < g_val_min) g_val_min = base;
            if (end > g_val_max) g_val_max = end;
            ash_slab_idx_insert(&g_val_idx, &g_val_idx_len, &g_val_idx_cap, base, end, s);
            for (size_t i = 0; i < ASH_VAL_SLAB_CAP; i++) {
                AshFreeNode *fn = (AshFreeNode *)&s->vals[i];
                fn->next = g_val_free;
                g_val_free = fn;
            }
        }
    }
    AshVal *v = (AshVal *)g_val_free;
    g_val_free = g_val_free->next;
    g_gc_bytes_since += sizeof(AshVal);
    v->tag = (uint32_t)tag;
    v->sub = 0;
    return v;
}

static AshVal **ash_alloc_tup_elems(size_t len) {
    if (len == 0) return NULL;
    if (len <= 4u) {
        if (g_tup4_free == NULL) {
            if (g_gc_bytes_since >= g_gc_threshold) {
                ash_gc_collect();
            }
            if (g_tup4_free == NULL) {
                AshTup4Slab *s = (AshTup4Slab *)calloc(1, sizeof(AshTup4Slab));
                if (s == NULL) {
                    fprintf(stderr, "ash1_rt: out of memory allocating AshTup4Slab\n");
                    exit(1);
                }
                s->next = g_tup4_slabs;
                g_tup4_slabs = s;
                uintptr_t base = (uintptr_t)&s->elems[0];
                uintptr_t end = base + sizeof(s->elems);
                ash_slab_idx_insert(&g_tup4_idx, &g_tup4_idx_len, &g_tup4_idx_cap, base, end, s);
                for (size_t i = 0; i < ASH_TUP4_SLAB_CAP; i++) {
                    AshFreeNode *fn = (AshFreeNode *)&s->elems[i];
                    fn->next = g_tup4_free;
                    g_tup4_free = fn;
                }
            }
        }
        AshVal **e = (AshVal **)g_tup4_free;
        g_tup4_free = g_tup4_free->next;
        memset(e, 0, len * sizeof(AshVal *));
        g_gc_bytes_since += sizeof(AshVal *) * 4u;
        return e;
    }
    size_t bytes = sizeof(AshLargeTup) + len * sizeof(AshVal *);
    AshLargeTup *lt = (AshLargeTup *)calloc(1, bytes);
    if (lt == NULL) {
        fprintf(stderr, "ash1_rt: out of memory allocating large tuple\n");
        exit(1);
    }
    lt->len = len;
    lt->mark = 0;
    lt->next = g_large_tups;
    g_large_tups = lt;
    g_gc_bytes_since += bytes;
    return lt->elems;
}

/* --- Small-value and immutable-singleton caches --- */
#define ASH_SMALL_INT_MIN (-1)
#define ASH_SMALL_INT_MAX 4096
static AshVal g_small_ints[ASH_SMALL_INT_MAX - ASH_SMALL_INT_MIN + 1];
static bool g_small_ints_init = false;

static void ash_init_small_ints(void) {
    if (g_small_ints_init) return;
    for (int64_t i = ASH_SMALL_INT_MIN; i <= ASH_SMALL_INT_MAX; i++) {
        AshVal *v = &g_small_ints[i - ASH_SMALL_INT_MIN];
        v->tag = ASH_INT;
        v->sub = 0;
        v->u.i64 = i;
    }
    g_small_ints_init = true;
}

#define ASH_CTOR0_CACHE_SIZE 1024u
static AshVal g_ctor0_cache[ASH_CTOR0_CACHE_SIZE];
static bool g_ctor0_used[ASH_CTOR0_CACHE_SIZE];

#define ASH_CLOSURE_CACHE_SIZE 1024u
static AshVal g_closure_cache[ASH_CLOSURE_CACHE_SIZE];
static bool g_closure_used[ASH_CLOSURE_CACHE_SIZE];

/* --- Native exit, chunked file append, and argv access --- */
void ash_stage1_exit(int32_t code) {
    if (getenv("ASH1_RT_STATS") != NULL) {
        fprintf(stderr, "rt_stats: gc_collections=%zu gc_live_MB=%.1f gc_threshold_MB=%.1f\n",
                g_gc_collections,
                (double)g_gc_live_bytes / 1048576.0,
                (double)g_gc_threshold / 1048576.0);
    }
    exit((int)code);
}

int32_t ash_stage1_append_file(const uint8_t *path, size_t path_len, const uint8_t *data, size_t data_len) {
    char *cpath = (char *)malloc(path_len + 1);
    if (cpath == NULL) return -1;
    if (path_len > 0) {
        memcpy(cpath, path, path_len);
    }
    cpath[path_len] = '\0';
    int fd = open(cpath, O_WRONLY | O_CREAT | O_APPEND, 0644);
    free(cpath);
    if (fd < 0) return (int32_t)errno;
    size_t off = 0;
    while (off < data_len) {
        ssize_t n = write(fd, data + off, data_len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            int e = errno;
            close(fd);
            return (int32_t)e;
        }
        off += (size_t)n;
    }
    close(fd);
    return 0;
}

int ash_rt_argc(void) {
    return g_argc;
}

char **ash_rt_argv(void) {
    return g_argv;
}

/* --- Core value constructors --- */
AshVal *ash_rt_unit(void) {
    return &g_unit;
}

AshVal *ash_rt_bool(int32_t b) {
    return b ? &g_true : &g_false;
}

AshVal *ash_rt_int(int64_t n) {
    if (n >= ASH_SMALL_INT_MIN && n <= ASH_SMALL_INT_MAX) {
        if (!g_small_ints_init) ash_init_small_ints();
        return &g_small_ints[n - ASH_SMALL_INT_MIN];
    }
    AshVal *v = ash_alloc_val(ASH_INT);
    v->u.i64 = n;
    return v;
}

/* Small and signed-wide integers are inline. Larger values use immutable
 * little-endian uint32_t limbs with their sign encoded by the subtag. */
typedef __int128 AshWide;
typedef unsigned __int128 AshUWide;
#define ASH_INT_BIG_POS 2u
#define ASH_INT_BIG_NEG 3u
#define ASH_WIDE_BOUND ((AshUWide)1 << 127)

static bool ash_int_is_big(const AshVal *v) {
    return v->sub >= ASH_INT_BIG_POS;
}

static AshWide ash_int_inline(const AshVal *v) {
    if (v->sub == 0) return v->u.i64;
    return (AshWide)(((AshUWide)v->u.wide_int.hi << 64) | v->u.wide_int.lo);
}

/* Range checks for machine scalars and byte indexes need only distinguish
 * inline values from out-of-range magnitudes. Never use this for arithmetic. */
static AshWide ash_int_for_range(const AshVal *v) {
    if (!ash_int_is_big(v)) return ash_int_inline(v);
    return v->sub == ASH_INT_BIG_NEG ? (AshWide)ASH_WIDE_BOUND : (AshWide)(ASH_WIDE_BOUND - 1);
}

static AshVal *ash_int_wide(AshWide n) {
    if (n >= INT64_MIN && n <= INT64_MAX) return ash_rt_int((int64_t)n);
    AshVal *v = ash_alloc_val(ASH_INT);
    v->sub = 1;
    v->u.wide_int.lo = (uint64_t)n;
    v->u.wide_int.hi = (uint64_t)((AshUWide)n >> 64);
    return v;
}

typedef struct {
    const uint32_t *data;
    size_t count;
    bool negative;
    uint32_t small[4];
} AshIntDigits;

static size_t ash_digits_trim(const uint32_t *data, size_t count) {
    while (count && data[count - 1] == 0) --count;
    return count;
}

static void ash_int_digits(const AshVal *v, AshIntDigits *out) {
    if (ash_int_is_big(v)) {
        out->data = v->u.big_int.data;
        out->count = v->u.big_int.count;
        out->negative = v->sub == ASH_INT_BIG_NEG;
        return;
    }
    AshWide value = ash_int_inline(v);
    AshUWide magnitude = (AshUWide)value;
    out->negative = value < 0;
    if (out->negative) magnitude = 0 - magnitude;
    for (size_t i = 0; i < 4; ++i) {
        out->small[i] = (uint32_t)magnitude;
        magnitude >>= 32;
    }
    out->data = out->small;
    out->count = ash_digits_trim(out->small, 4);
}

static uint32_t *ash_int_scratch(size_t count) {
    uint32_t *data = calloc(count ? count : 1, sizeof *data);
    if (data == NULL) {
        fprintf(stderr, "ash1_rt: out of memory allocating integer limbs\n");
        exit(1);
    }
    return data;
}

static AshVal *ash_int_publish(const uint32_t *data, size_t count, bool negative) {
    count = ash_digits_trim(data, count);
    if (count <= 4) {
        AshUWide magnitude = 0;
        for (size_t i = count; i > 0; --i) magnitude = (magnitude << 32) | data[i - 1];
        if (magnitude < ASH_WIDE_BOUND || (negative && magnitude == ASH_WIDE_BOUND)) {
            return ash_int_wide((AshWide)(negative ? 0 - magnitude : magnitude));
        }
    }
    uint32_t *copy = ash_arena_alloc(count * sizeof *copy);
    memcpy(copy, data, count * sizeof *copy);
    AshVal *v = ash_alloc_val(ASH_INT);
    v->sub = negative ? ASH_INT_BIG_NEG : ASH_INT_BIG_POS;
    v->u.big_int.data = copy;
    v->u.big_int.count = count;
    return v;
}

static int ash_digits_compare(const uint32_t *a, size_t an, const uint32_t *b, size_t bn) {
    if (an != bn) return an < bn ? -1 : 1;
    for (size_t i = an; i > 0; --i) {
        if (a[i - 1] != b[i - 1]) return a[i - 1] < b[i - 1] ? -1 : 1;
    }
    return 0;
}

static uint64_t ash_digit_at(const AshIntDigits *a, size_t i) {
    return i < a->count ? a->data[i] : 0;
}

/* Adapt the Stage-0 sign/magnitude operations to Stage-1's immutable arena. */
static AshVal *ash_int_add(AshVal *a, AshVal *b) {
    AshWide sum;
    if (!ash_int_is_big(a) && !ash_int_is_big(b) &&
        !__builtin_add_overflow(ash_int_inline(a), ash_int_inline(b), &sum)) {
        return ash_int_wide(sum);
    }
    AshIntDigits x, y;
    ash_int_digits(a, &x);
    ash_int_digits(b, &y);
    size_t count = x.count > y.count ? x.count : y.count;
    uint32_t *out = ash_int_scratch(count + 1);
    bool negative = x.negative;
    if (x.negative == y.negative) {
        uint64_t carry = 0;
        for (size_t i = 0; i < count; ++i) {
            uint64_t total = ash_digit_at(&x, i) + ash_digit_at(&y, i) + carry;
            out[i] = (uint32_t)total;
            carry = total >> 32;
        }
        out[count++] = (uint32_t)carry;
    } else {
        const AshIntDigits *larger = &x, *smaller = &y;
        if (ash_digits_compare(x.data, x.count, y.data, y.count) < 0) {
            larger = &y;
            smaller = &x;
        }
        negative = larger->negative;
        uint64_t borrow = 0;
        for (size_t i = 0; i < count; ++i) {
            uint64_t minuend = ash_digit_at(larger, i);
            uint64_t subtrahend = ash_digit_at(smaller, i) + borrow;
            out[i] = (uint32_t)(minuend - subtrahend);
            borrow = minuend < subtrahend;
        }
    }
    AshVal *result = ash_int_publish(out, count, negative);
    free(out);
    return result;
}

static AshVal *ash_int_mul(AshVal *a, AshVal *b) {
    AshWide product;
    if (!ash_int_is_big(a) && !ash_int_is_big(b) &&
        !__builtin_mul_overflow(ash_int_inline(a), ash_int_inline(b), &product)) {
        return ash_int_wide(product);
    }
    AshIntDigits x, y;
    ash_int_digits(a, &x);
    ash_int_digits(b, &y);
    if (!x.count || !y.count) return ash_rt_int(0);
    size_t count = x.count + y.count;
    uint32_t *out = ash_int_scratch(count);
    for (size_t i = 0; i < x.count; ++i) {
        uint64_t carry = 0;
        for (size_t j = 0; j < y.count; ++j) {
            uint64_t total = (uint64_t)x.data[i] * y.data[j] + out[i + j] + carry;
            out[i + j] = (uint32_t)total;
            carry = total >> 32;
        }
        out[i + y.count] = (uint32_t)carry;
    }
    AshVal *result = ash_int_publish(out, count, x.negative != y.negative);
    free(out);
    return result;
}

static bool ash_int_equal(const AshVal *a, const AshVal *b) {
    if (!ash_int_is_big(a) && !ash_int_is_big(b)) return ash_int_inline(a) == ash_int_inline(b);
    if (a->sub != b->sub || a->u.big_int.count != b->u.big_int.count) return false;
    return ash_digits_compare(a->u.big_int.data, a->u.big_int.count,
                              b->u.big_int.data, b->u.big_int.count) == 0;
}

static AshVal *ash_int_div(AshVal *a, AshVal *b) {
    if (!ash_int_is_big(b) && ash_int_inline(b) == 0) {
        fprintf(stderr, "ash1_rt: division by zero\n");
        exit(1);
    }
    if (!ash_int_is_big(a) && !ash_int_is_big(b)) {
        AshWide x = ash_int_inline(a), y = ash_int_inline(b);
        if ((AshUWide)x != ASH_WIDE_BOUND || y != -1) return ash_int_wide(x / y);
    }
    AshIntDigits x, y;
    ash_int_digits(a, &x);
    ash_int_digits(b, &y);
    if (ash_digits_compare(x.data, x.count, y.data, y.count) < 0) return ash_rt_int(0);
    uint32_t *quotient = ash_int_scratch(x.count);
    uint32_t *remainder = ash_int_scratch(y.count + 1);
    size_t remainder_count = 0;
    /* Binary long division, consuming the numerator's limbs most-significant first. */
    for (size_t i = x.count; i > 0; --i) {
        for (unsigned bit = 32; bit > 0; --bit) {
            uint64_t carry = (x.data[i - 1] >> (bit - 1)) & 1u;
            for (size_t j = 0; j < remainder_count; ++j) {
                uint64_t value = ((uint64_t)remainder[j] << 1) | carry;
                remainder[j] = (uint32_t)value;
                carry = value >> 32;
            }
            if (carry) remainder[remainder_count++] = (uint32_t)carry;
            if (ash_digits_compare(remainder, remainder_count, y.data, y.count) >= 0) {
                uint64_t borrow = 0;
                for (size_t j = 0; j < remainder_count; ++j) {
                    uint64_t minuend = remainder[j];
                    uint64_t subtrahend = ash_digit_at(&y, j) + borrow;
                    remainder[j] = (uint32_t)(minuend - subtrahend);
                    borrow = minuend < subtrahend;
                }
                remainder_count = ash_digits_trim(remainder, remainder_count);
                quotient[i - 1] |= UINT32_C(1) << (bit - 1);
            }
        }
    }
    AshVal *result = ash_int_publish(quotient, x.count, x.negative != y.negative);
    free(remainder);
    free(quotient);
    return result;
}

AshVal *ash_rt_int_decimal(const uint8_t *text, int64_t len) {
    AshUWide acc = 0;
    int64_t index = 0;
    for (; index < len; ++index) {
        unsigned digit = (unsigned)(text[index] - '0');
        if (acc > (ASH_WIDE_BOUND - 1 - digit) / 10) break;
        acc = acc * 10 + digit;
    }
    if (index == len) return ash_int_wide((AshWide)acc);
    /* Decimal has fewer than four bits per digit. The prefix occupies at
     * most four limbs and all remaining digits fit in this allocation. */
    size_t capacity = (size_t)len / 8 + 1;
    uint32_t *data = ash_int_scratch(capacity);
    size_t count = 0;
    while (acc) {
        data[count++] = (uint32_t)acc;
        acc >>= 32;
    }
    for (; index < len; ++index) {
        uint64_t carry = (unsigned)(text[index] - '0');
        for (size_t i = 0; i < count; ++i) {
            uint64_t value = (uint64_t)data[i] * 10 + carry;
            data[i] = (uint32_t)value;
            carry = value >> 32;
        }
        if (carry) data[count++] = (uint32_t)carry;
    }
    AshVal *result = ash_int_publish(data, count, false);
    free(data);
    return result;
}

AshVal *ash_rt_float_bits(uint32_t kind, uint64_t bits) {
    AshVal *v = ash_alloc_val(ASH_FLOAT);
    v->sub = kind;
    v->u.u64 = bits;
    return v;
}

AshVal *ash_rt_box_f32(float value) {
    uint32_t bits;
    memcpy(&bits, &value, sizeof bits);
    return ash_rt_float_bits(11, bits);
}

AshVal *ash_rt_box_f64(double value) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof bits);
    return ash_rt_float_bits(12, bits);
}

AshVal *ash_rt_string(const uint8_t *data, int64_t len) {
    if (len <= 0) {
        return &g_empty_string;
    }
    AshVal *v = ash_alloc_val(ASH_STRING);
    v->u.bytes.data = data;
    v->u.bytes.len = (size_t)len;
    v->u.bytes.buf = NULL;
    return v;
}

AshVal *ash_rt_bytes_from_slice(AshBytesSlice s) {
    if (s.len == 0 || s.ptr == NULL) {
        return &g_empty_bytes;
    }
    uint8_t *copy = (uint8_t *)ash_arena_alloc(s.len);
    memcpy(copy, s.ptr, s.len);
    AshVal *v = ash_alloc_val(ASH_BYTES);
    v->u.bytes.data = copy;
    v->u.bytes.len = s.len;
    v->u.bytes.buf = NULL;
    return v;
}

const uint8_t *ash_rt_bytes_ptr(AshVal *v) {
    if (v->tag == ASH_BYTES || v->tag == ASH_STRING) {
        return v->u.bytes.data;
    }
    return NULL;
}

AshVal *ash_rt_ctor0(int64_t cid) {
    size_t slot = ((uint64_t)cid * UINT64_C(2654435761)) & (ASH_CTOR0_CACHE_SIZE - 1u);
    if (g_ctor0_used[slot] && g_ctor0_cache[slot].u.ctor.cid == cid) {
        return &g_ctor0_cache[slot];
    }
    if (!g_ctor0_used[slot]) {
        AshVal *v = &g_ctor0_cache[slot];
        v->tag = ASH_CTOR;
        v->sub = 0;
        v->u.ctor.cid = cid;
        v->u.ctor.payload = NULL;
        g_ctor0_used[slot] = true;
        return v;
    }
    AshVal *v = ash_alloc_val(ASH_CTOR);
    v->sub = 0;
    v->u.ctor.cid = cid;
    v->u.ctor.payload = NULL;
    return v;
}

AshVal *ash_rt_ctor1(int64_t cid, AshVal *payload) {
    AshVal *v = ash_alloc_val(ASH_CTOR);
    v->sub = 1;
    v->u.ctor.cid = cid;
    v->u.ctor.payload = payload;
    return v;
}

static AshVal *ash_ctor_apply_trampoline(AshVal *env, AshVal *arg) {
    return ash_rt_ctor1(env->u.i64, arg);
}

AshVal *ash_rt_ctor_fn(int64_t cid) {
    AshVal *tag_env = ash_rt_int(cid);
    AshVal *v = ash_alloc_val(ASH_CLOSURE);
    v->u.closure.fn = ash_ctor_apply_trampoline;
    v->u.closure.env = tag_env;
    v->u.closure.ctor_tag = cid;
    return v;
}

AshVal *ash_rt_tuple_new(int64_t len) {
    AshVal *v = ash_alloc_val(ASH_TUPLE);
    v->u.tuple.len = (size_t)len;
    v->u.tuple.elems = NULL;
    v->u.tuple.elems = ash_alloc_tup_elems((size_t)len);
    return v;
}

void ash_rt_tuple_set(AshVal *t, int64_t idx, AshVal *val) {
    t->u.tuple.elems[(size_t)idx] = val;
}

AshVal *ash_rt_tuple_get(AshVal *t, int64_t idx) {
    return t->u.tuple.elems[(size_t)idx];
}

AshVal *ash_rt_closure(AshFn fn, AshVal *env) {
    if (env == NULL) {
        size_t slot = ((uintptr_t)fn >> 4) & (ASH_CLOSURE_CACHE_SIZE - 1u);
        if (g_closure_used[slot] && g_closure_cache[slot].u.closure.fn == fn) {
            return &g_closure_cache[slot];
        }
        if (!g_closure_used[slot]) {
            AshVal *v = &g_closure_cache[slot];
            v->tag = ASH_CLOSURE;
            v->sub = 0;
            v->u.closure.fn = fn;
            v->u.closure.env = NULL;
            v->u.closure.ctor_tag = 0;
            g_closure_used[slot] = true;
            return v;
        }
    }
    AshVal *v = ash_alloc_val(ASH_CLOSURE);
    v->u.closure.fn = fn;
    v->u.closure.env = env;
    v->u.closure.ctor_tag = 0;
    return v;
}

AshVal *ash_rt_env_new(int64_t len) {
    return ash_rt_tuple_new(len);
}

void ash_rt_env_set(AshVal *env, int64_t idx, AshVal *val) {
    ash_rt_tuple_set(env, idx, val);
}

AshVal *ash_rt_env_get(AshVal *env, int64_t idx) {
    return ash_rt_tuple_get(env, idx);
}

AshVal *ash_rt_cell_new(void) {
    AshVal *v = ash_alloc_val(ASH_CELL);
    v->u.cell.val = &g_unit;
    return v;
}

void ash_rt_cell_set(AshVal *cell, AshVal *val) {
    cell->u.cell.val = val;
}

AshVal *ash_rt_cell_get(AshVal *cell) {
    return cell->u.cell.val;
}

/* --- Scalar & foreign address boxing/unboxing --- */
AshVal *ash_rt_scalar_i64(uint32_t kind, int64_t val) {
    AshVal *v = ash_alloc_val(ASH_SCALAR);
    v->sub = kind;
    v->u.i64 = val;
    return v;
}

AshVal *ash_rt_scalar_u64(uint32_t kind, uint64_t val) {
    AshVal *v = ash_alloc_val(ASH_SCALAR);
    v->sub = kind;
    v->u.u64 = val;
    return v;
}

int64_t ash_rt_unbox_i64(AshVal *v) {
    return v->u.i64;
}

uint64_t ash_rt_unbox_u64(AshVal *v) {
    return v->u.u64;
}

int32_t ash_rt_unbox_i32(AshVal *v) {
    return (int32_t)v->u.i64;
}

int16_t ash_rt_unbox_i16(AshVal *v) {
    return (int16_t)v->u.i64;
}

int8_t ash_rt_unbox_i8(AshVal *v) {
    return (int8_t)v->u.i64;
}

double ash_rt_unbox_f64(AshVal *v) {
    double r;
    memcpy(&r, &v->u.u64, sizeof r);
    return r;
}

float ash_rt_unbox_f32(AshVal *v) {
    uint32_t bits = (uint32_t)v->u.u64;
    float r;
    memcpy(&r, &bits, sizeof r);
    return r;
}

AshVal *ash_rt_addr(void *p) {
    AshVal *v = ash_alloc_val(ASH_ADDR);
    v->u.ptr = p;
    return v;
}

void *ash_rt_unbox_addr(AshVal *v) {
    return v->u.ptr;
}

/* --- Pattern matching predicates --- */
int32_t ash_rt_is_bool(AshVal *v, int32_t expected) {
    return (v->tag == ASH_BOOL && (int32_t)v->sub == expected) ? 1 : 0;
}

int32_t ash_rt_is_ctor(AshVal *v, int64_t cid) {
    return (v->tag == ASH_CTOR && v->u.ctor.cid == cid) ? 1 : 0;
}

AshVal *ash_rt_ctor_payload(AshVal *v) {
    return v->u.ctor.payload;
}

int32_t ash_rt_is_tuple(AshVal *v, int64_t len) {
    return (v->tag == ASH_TUPLE && (int64_t)v->u.tuple.len == len) ? 1 : 0;
}

/* --- Application & panics --- */
AshVal *ash_rt_apply(AshVal *fn_val, AshVal *arg) {
    if (fn_val->tag != ASH_CLOSURE) {
        fprintf(stderr, "ash1_rt: attempted to call non-closure (tag=%u)\n", fn_val->tag);
        exit(1);
    }
    return fn_val->u.closure.fn(fn_val->u.closure.env, arg);
}

void ash_rt_panic_match(void) {
    fprintf(stderr, "ash1_rt: non-exhaustive pattern match\n");
    exit(1);
}

void ash_rt_panic_hole(void) {
    fprintf(stderr, "ash1_rt: reached typed hole at runtime\n");
    exit(1);
}

/* --- Structural equality & infix primitives --- */
static bool ash_val_equal(AshVal *a, AshVal *b) {
    if (a == b) {
        return true;
    }
    if (a->tag != b->tag) {
        return false;
    }
    switch ((AshTag)a->tag) {
        case ASH_UNIT:
            return true;
        case ASH_BOOL:
            return a->sub == b->sub;
        case ASH_INT:
            return ash_int_equal(a, b);
        case ASH_FLOAT:
            return a->sub == b->sub && a->u.u64 == b->u.u64;
        case ASH_SCALAR:
            return a->sub == b->sub && a->u.u64 == b->u.u64;
        case ASH_ADDR:
            return a->u.ptr == b->u.ptr;
        case ASH_BYTES:
        case ASH_STRING:
            if (a->u.bytes.len != b->u.bytes.len) {
                return false;
            }
            if (a->u.bytes.len == 0) {
                return true;
            }
            return memcmp(a->u.bytes.data, b->u.bytes.data, a->u.bytes.len) == 0;
        case ASH_CTOR:
            if (a->u.ctor.cid != b->u.ctor.cid || a->sub != b->sub) {
                return false;
            }
            if (!a->sub) {
                return true;
            }
            return ash_val_equal(a->u.ctor.payload, b->u.ctor.payload);
        case ASH_TUPLE:
            if (a->u.tuple.len != b->u.tuple.len) {
                return false;
            }
            for (size_t i = 0; i < a->u.tuple.len; i++) {
                if (!ash_val_equal(a->u.tuple.elems[i], b->u.tuple.elems[i])) {
                    return false;
                }
            }
            return true;
        default:
            return false;
    }
}

AshVal *ash_rt_infix_eq(AshVal *a, AshVal *b) {
    return ash_rt_bool(ash_val_equal(a, b) ? 1 : 0);
}

AshVal *ash_rt_infix_add(AshVal *a, AshVal *b) {
    return ash_int_add(a, b);
}

AshVal *ash_rt_infix_mul(AshVal *a, AshVal *b) {
    return ash_int_mul(a, b);
}

AshVal *ash_rt_infix_div(AshVal *a, AshVal *b) {
    return ash_int_div(a, b);
}

/* --- @builtin.integer (ModuleId 100) --- */
AshVal *ash_bi_100_1(AshVal *env, AshVal *arg) {
    (void)env;
    AshVal *quotient;
    uint32_t byte;
    if (!ash_int_is_big(arg)) {
        AshWide n = ash_int_inline(arg);
        if (n < 0) return ash_rt_ctor0(ASH_CTOR_TAG(100, 1, 1));
        quotient = ash_int_wide(n / 256);
        byte = (uint32_t)(n % 256);
    } else {
        if (arg->sub == ASH_INT_BIG_NEG) return ash_rt_ctor0(ASH_CTOR_TAG(100, 1, 1));
        AshIntDigits digits;
        ash_int_digits(arg, &digits);
        uint32_t *out = ash_int_scratch(digits.count);
        for (size_t i = 0; i < digits.count; ++i) {
            out[i] = digits.data[i] >> 8;
            if (i + 1 < digits.count) out[i] |= digits.data[i + 1] << 24;
        }
        byte = digits.data[0] & 255u;
        quotient = ash_int_publish(out, digits.count, false);
        free(out);
    }
    AshVal *pair = ash_rt_tuple_new(2);
    ash_rt_tuple_set(pair, 0, quotient);
    ash_rt_tuple_set(pair, 1, ash_rt_int(byte));
    return ash_rt_ctor1(ASH_CTOR_TAG(100, 1, 0), pair);
}

AshVal *ash_bi_100_2(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_infix_add(arg->u.tuple.elems[0], arg->u.tuple.elems[1]);
}

AshVal *ash_bi_100_3(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_infix_mul(arg->u.tuple.elems[0], arg->u.tuple.elems[1]);
}

AshVal *ash_bi_100_4(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(ash_int_equal(arg->u.tuple.elems[0], arg->u.tuple.elems[1]));
}

/* --- @builtin.bytes (ModuleId 101) --- */
AshVal *ash_bi_101_1(AshVal *env, AshVal *arg) {
    (void)env;
    (void)arg;
    return &g_empty_bytes;
}

AshVal *ash_bi_101_2(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int((int64_t)arg->u.bytes.len);
}

AshVal *ash_bi_101_3(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(ash_val_equal(arg->u.tuple.elems[0], arg->u.tuple.elems[1]) ? 1 : 0);
}

AshVal *ash_bi_101_4(AshVal *env, AshVal *arg) {
    (void)env;
    AshVal *bs = arg->u.tuple.elems[0];
    AshWide b = ash_int_for_range(arg->u.tuple.elems[1]);
    if (b < 0 || b > 255) {
        return ash_rt_ctor0(ASH_CTOR_TAG(101, 1, 1));
    }
    size_t len = bs->u.bytes.len;
    AshBytesBuf *buf = bs->u.bytes.buf;
    if (buf != NULL && buf->used == len && buf->used < buf->cap) {
        buf->data[buf->used] = (uint8_t)b;
        buf->used += 1;
        AshVal *out = ash_alloc_val(ASH_BYTES);
        out->u.bytes.data = buf->data;
        out->u.bytes.len = len + 1;
        out->u.bytes.buf = buf;
        return ash_rt_ctor1(ASH_CTOR_TAG(101, 1, 0), out);
    }
    size_t new_cap = len < 32 ? 64 : len * 2;
    if (new_cap < len + 1) {
        new_cap = len + 1;
    }
    AshBytesBuf *nbuf = (AshBytesBuf *)ash_arena_alloc(sizeof(AshBytesBuf));
    nbuf->data = (uint8_t *)malloc(new_cap);
    if (nbuf->data == NULL) {
        fprintf(stderr, "ash1_rt: out of memory in bytes.append_byte\n");
        exit(1);
    }
    if (len > 0) {
        memcpy(nbuf->data, bs->u.bytes.data, len);
    }
    nbuf->data[len] = (uint8_t)b;
    nbuf->used = len + 1;
    nbuf->cap = new_cap;
    AshVal *out = ash_alloc_val(ASH_BYTES);
    out->u.bytes.data = nbuf->data;
    out->u.bytes.len = len + 1;
    out->u.bytes.buf = nbuf;
    return ash_rt_ctor1(ASH_CTOR_TAG(101, 1, 0), out);
}

AshVal *ash_bi_101_5(AshVal *env, AshVal *arg) {
    (void)env;
    AshVal *bs = arg->u.tuple.elems[0];
    AshWide idx = ash_int_for_range(arg->u.tuple.elems[1]);
    if (idx < 0 || (AshUWide)idx >= bs->u.bytes.len) {
        return ash_rt_ctor0(ASH_CTOR_TAG(101, 2, 1));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(101, 2, 0), ash_rt_int((int64_t)bs->u.bytes.data[(size_t)idx]));
}

/* --- @builtin.string (ModuleId 102) --- */
static bool ash_valid_utf8(const uint8_t *s, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint8_t c = s[i];
        if (c <= 0x7F) {
            i += 1;
        } else if ((c & 0xE0) == 0xC0) {
            if (i + 1 >= len || (s[i + 1] & 0xC0) != 0x80) return false;
            uint32_t cp = ((uint32_t)(c & 0x1F) << 6) | (uint32_t)(s[i + 1] & 0x3F);
            if (cp < 0x80) return false;
            i += 2;
        } else if ((c & 0xF0) == 0xE0) {
            if (i + 2 >= len || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80) return false;
            uint32_t cp = ((uint32_t)(c & 0x0F) << 12) | ((uint32_t)(s[i + 1] & 0x3F) << 6) | (uint32_t)(s[i + 2] & 0x3F);
            if (cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF)) return false;
            i += 3;
        } else if ((c & 0xF8) == 0xF0) {
            if (i + 3 >= len || (s[i + 1] & 0xC0) != 0x80 || (s[i + 2] & 0xC0) != 0x80 || (s[i + 3] & 0xC0) != 0x80) return false;
            uint32_t cp = ((uint32_t)(c & 0x07) << 18) | ((uint32_t)(s[i + 1] & 0x3F) << 12) | ((uint32_t)(s[i + 2] & 0x3F) << 6) | (uint32_t)(s[i + 3] & 0x3F);
            if (cp < 0x10000 || cp > 0x10FFFF) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}

AshVal *ash_bi_102_1(AshVal *env, AshVal *arg) {
    (void)env;
    AshVal *out = ash_alloc_val(ASH_BYTES);
    out->u.bytes.data = arg->u.bytes.data;
    out->u.bytes.len = arg->u.bytes.len;
    out->u.bytes.buf = NULL;
    return out;
}

AshVal *ash_bi_102_2(AshVal *env, AshVal *arg) {
    (void)env;
    if (!ash_valid_utf8(arg->u.bytes.data, arg->u.bytes.len)) {
        return ash_rt_ctor0(ASH_CTOR_TAG(102, 1, 1));
    }
    AshVal *s = ash_alloc_val(ASH_STRING);
    s->u.bytes.data = arg->u.bytes.data;
    s->u.bytes.len = arg->u.bytes.len;
    s->u.bytes.buf = NULL;
    return ash_rt_ctor1(ASH_CTOR_TAG(102, 1, 0), s);
}

AshVal *ash_bi_102_3(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int((int64_t)arg->u.bytes.len);
}

AshVal *ash_bi_102_4(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(ash_val_equal(arg->u.tuple.elems[0], arg->u.tuple.elems[1]) ? 1 : 0);
}

/* --- @builtin.foreign (ModuleId 103) --- */
AshVal *ash_bi_103_1(AshVal *env, AshVal *arg) {
    (void)env;
    (void)arg;
    return ash_rt_addr(NULL);
}

AshVal *ash_bi_103_2(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.ptr == NULL ? 1 : 0);
}

AshVal *ash_bi_103_3(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.ptr == arg->u.tuple.elems[1]->u.ptr ? 1 : 0);
}

/* --- @builtin.machine (ModuleId 104) --- */
typedef struct AshI32Handler {
    jmp_buf env;
    struct AshI32Handler *prev;
} AshI32Handler;

static AshI32Handler *g_i32_handler = NULL;

static void ash_raise_i32_overflow(void) {
    if (g_i32_handler != NULL) {
        longjmp(g_i32_handler->env, 2);
    }
    fprintf(stderr, "ash1_rt: unhandled checked I32 overflow\n");
    exit(1);
}

AshVal *ash_bi_104_1(AshVal *env, AshVal *arg) {
    (void)env;
    AshWide n = ash_int_for_range(arg);
    if (n < INT32_MIN || n > INT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 16, 1));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 16, 0), ash_rt_scalar_i64(5, (int64_t)n));
}

AshVal *ash_bi_104_2(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int(arg->u.i64);
}

AshVal *ash_bi_104_3(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 + arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 17, 2));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 17, 0), ash_rt_scalar_i64(5, r));
}

AshVal *ash_bi_104_4(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 - arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 17, 2));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 17, 0), ash_rt_scalar_i64(5, r));
}

AshVal *ash_bi_104_5(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 * arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 17, 2));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 17, 0), ash_rt_scalar_i64(5, r));
}

AshVal *ash_bi_104_6(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.i64 == arg->u.tuple.elems[1]->u.i64);
}

AshVal *ash_bi_104_7(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 + arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) ash_raise_i32_overflow();
    return ash_rt_scalar_i64(5, r);
}

AshVal *ash_bi_104_8(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 - arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) ash_raise_i32_overflow();
    return ash_rt_scalar_i64(5, r);
}

AshVal *ash_bi_104_9(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t r = arg->u.tuple.elems[0]->u.i64 * arg->u.tuple.elems[1]->u.i64;
    if (r < INT32_MIN || r > INT32_MAX) ash_raise_i32_overflow();
    return ash_rt_scalar_i64(5, r);
}

AshVal *ash_bi_104_10(AshVal *env, AshVal *arg) {
    (void)env;
    AshI32Handler h;
    h.prev = g_i32_handler;
    g_i32_handler = &h;
    int failure = setjmp(h.env);
    if (failure == 0) {
        AshVal *res = ash_rt_apply(arg, &g_unit);
        g_i32_handler = h.prev;
        return ash_rt_ctor1(ASH_CTOR_TAG(104, 17, 0), res);
    } else {
        g_i32_handler = h.prev;
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 17, failure));
    }
}

/* U32 operations (11..23) */
AshVal *ash_bi_104_11(AshVal *env, AshVal *arg) {
    (void)env;
    AshWide n = ash_int_for_range(arg);
    if (n < 0 || n > (int64_t)UINT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 18, 1));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 18, 0), ash_rt_scalar_u64(6, (uint64_t)n));
}

AshVal *ash_bi_104_12(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int((int64_t)arg->u.u64);
}

AshVal *ash_bi_104_13(AshVal *env, AshVal *arg) {
    (void)env;
    uint64_t a = arg->u.tuple.elems[0]->u.u64;
    uint64_t b = arg->u.tuple.elems[1]->u.u64;
    if (b == 0) return ash_rt_ctor0(ASH_CTOR_TAG(104, 19, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, a / b));
}

AshVal *ash_bi_104_14(AshVal *env, AshVal *arg) {
    (void)env;
    uint64_t a = arg->u.tuple.elems[0]->u.u64;
    uint64_t b = arg->u.tuple.elems[1]->u.u64;
    if (b == 0) return ash_rt_ctor0(ASH_CTOR_TAG(104, 19, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, a % b));
}

AshVal *ash_bi_104_15(AshVal *env, AshVal *arg) {
    (void)env;
    uint32_t a = (uint32_t)arg->u.tuple.elems[0]->u.u64;
    uint32_t b = (uint32_t)arg->u.tuple.elems[1]->u.u64;
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, (uint64_t)(a + b)));
}

AshVal *ash_bi_104_16(AshVal *env, AshVal *arg) {
    (void)env;
    uint32_t a = (uint32_t)arg->u.tuple.elems[0]->u.u64;
    uint32_t b = (uint32_t)arg->u.tuple.elems[1]->u.u64;
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, (uint64_t)(a - b)));
}

AshVal *ash_bi_104_17(AshVal *env, AshVal *arg) {
    (void)env;
    uint32_t a = (uint32_t)arg->u.tuple.elems[0]->u.u64;
    uint32_t b = (uint32_t)arg->u.tuple.elems[1]->u.u64;
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, (uint64_t)(a * b)));
}

AshVal *ash_bi_104_18(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 == arg->u.tuple.elems[1]->u.u64);
}

AshVal *ash_bi_104_19(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 != arg->u.tuple.elems[1]->u.u64);
}

AshVal *ash_bi_104_20(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 < arg->u.tuple.elems[1]->u.u64);
}

AshVal *ash_bi_104_21(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 <= arg->u.tuple.elems[1]->u.u64);
}

AshVal *ash_bi_104_22(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 > arg->u.tuple.elems[1]->u.u64);
}

AshVal *ash_bi_104_23(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_scalar_i64(5, arg->u.tuple.elems[0]->u.u64 >= arg->u.tuple.elems[1]->u.u64);
}

/* Extra scalar conversions (24..45) */
static AshVal *ash_signed_from_int(AshWide n, int64_t lo, int64_t hi, uint32_t kind, int64_t conv_nom) {
    if (n < lo || n > hi) return ash_rt_ctor0(ASH_CTOR_TAG(104, conv_nom, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, conv_nom, 0), ash_rt_scalar_i64(kind, n));
}

static AshVal *ash_unsigned_from_int(AshWide n, uint64_t hi, uint32_t kind, int64_t conv_nom) {
    if (n < 0 || (AshUWide)n > hi) return ash_rt_ctor0(ASH_CTOR_TAG(104, conv_nom, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, conv_nom, 0), ash_rt_scalar_u64(kind, (uint64_t)n));
}

AshVal *ash_bi_104_24(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT8_MIN, INT8_MAX, 1, 20); }
AshVal *ash_bi_104_25(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_26(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(ash_int_for_range(a), UINT8_MAX, 2, 21); }
AshVal *ash_bi_104_27(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }
AshVal *ash_bi_104_28(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT16_MIN, INT16_MAX, 3, 22); }
AshVal *ash_bi_104_29(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_30(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(ash_int_for_range(a), UINT16_MAX, 4, 23); }
AshVal *ash_bi_104_31(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }
AshVal *ash_bi_104_32(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT64_MIN, INT64_MAX, 7, 24); }
AshVal *ash_bi_104_33(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_34(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(ash_int_for_range(a), UINT64_MAX, 8, 25); }
AshVal *ash_bi_104_35(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }
AshVal *ash_bi_104_36(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT64_MIN, INT64_MAX, 9, 26); }
AshVal *ash_bi_104_37(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_38(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(ash_int_for_range(a), UINT64_MAX, 10, 27); }
AshVal *ash_bi_104_39(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }
AshVal *ash_bi_104_40(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT8_MIN, INT8_MAX, 13, 28); }
AshVal *ash_bi_104_41(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_42(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(ash_int_for_range(a), INT64_MIN, INT64_MAX, 14, 29); }
AshVal *ash_bi_104_43(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_44(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(ash_int_for_range(a), UINT64_MAX, 15, 30); }
AshVal *ash_bi_104_45(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }

static AshVal *ash_machine_outcome(int nominal, int code, AshVal *payload) {
    if (code != 0) return ash_rt_ctor0(ASH_CTOR_TAG(104, nominal, code));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, nominal, 0), payload);
}

static AshVal *ash_machine_signed(AshVal *arg, uint32_t kind, int nominal, int op, bool checked) {
    AshWide a = arg->u.tuple.elems[0]->u.i64;
    AshWide b = arg->u.tuple.elems[1]->u.i64;
    AshWide low = kind == 5 ? INT32_MIN : INT64_MIN;
    AshWide high = kind == 5 ? INT32_MAX : INT64_MAX;
    AshWide r = 0;
    int failure = 0;
    switch (op) {
        case 0: r = a + b; break;
        case 1: r = a - b; break;
        case 2: r = a * b; break;
        case 3: case 4:
            if (b == 0) failure = 1;
            else if (a == low && b == -1) failure = 2;
            else r = op == 3 ? a / b : a % b;
            break;
        case 5: return ash_rt_scalar_i64(5, a == b);
        case 6: return ash_rt_scalar_i64(5, a != b);
        case 7: return ash_rt_scalar_i64(5, a < b);
        case 8: return ash_rt_scalar_i64(5, a <= b);
        case 9: return ash_rt_scalar_i64(5, a > b);
        case 10: return ash_rt_scalar_i64(5, a >= b);
    }
    if (r < low || r > high) failure = 2;
    if (failure != 0 && checked) {
        if (g_i32_handler != NULL) longjmp(g_i32_handler->env, failure);
        fprintf(stderr, "ash1_rt: unhandled checked I32 failure\n");
        exit(1);
    }
    if (failure != 0) return ash_machine_outcome(nominal, failure, NULL);
    AshVal *v = ash_rt_scalar_i64(kind, (int64_t)r);
    return checked ? v : ash_machine_outcome(nominal, 0, v);
}

static AshVal *ash_machine_unsigned(AshVal *arg, uint32_t kind, int nominal, int op) {
    uint64_t a = arg->u.tuple.elems[0]->u.u64;
    uint64_t b = arg->u.tuple.elems[1]->u.u64;
    uint64_t r = 0;
    switch (op) {
        case 0: r = a + b; break;
        case 1: r = a - b; break;
        case 2: r = a * b; break;
        case 3: case 4:
            if (b == 0) return ash_machine_outcome(nominal, 1, NULL);
            r = op == 3 ? a / b : a % b;
            break;
        case 5: return ash_rt_scalar_i64(5, a == b);
        case 6: return ash_rt_scalar_i64(5, a != b);
        case 7: return ash_rt_scalar_i64(5, a < b);
        case 8: return ash_rt_scalar_i64(5, a <= b);
        case 9: return ash_rt_scalar_i64(5, a > b);
        case 10: return ash_rt_scalar_i64(5, a >= b);
    }
    return ash_machine_outcome(nominal, 0, ash_rt_scalar_u64(kind, r));
}

#define ASH_MACHINE_SIGNED(id, kind, nominal, op, checked) \
    AshVal *ash_bi_104_##id(AshVal *e, AshVal *a) { (void)e; return ash_machine_signed(a, kind, nominal, op, checked); }
#define ASH_MACHINE_UNSIGNED(id, kind, nominal, op) \
    AshVal *ash_bi_104_##id(AshVal *e, AshVal *a) { (void)e; return ash_machine_unsigned(a, kind, nominal, op); }

ASH_MACHINE_SIGNED(46, 5, 17, 3, false)
ASH_MACHINE_SIGNED(47, 5, 17, 4, false)
ASH_MACHINE_SIGNED(48, 5, 17, 6, false)
ASH_MACHINE_SIGNED(49, 5, 17, 7, false)
ASH_MACHINE_SIGNED(50, 5, 17, 8, false)
ASH_MACHINE_SIGNED(51, 5, 17, 9, false)
ASH_MACHINE_SIGNED(52, 5, 17, 10, false)
ASH_MACHINE_SIGNED(53, 5, 17, 3, true)
ASH_MACHINE_SIGNED(54, 5, 17, 4, true)

static AshVal *ash_float_from_bits(AshVal *arg, uint32_t kind, int nominal, uint64_t maximum) {
    AshWide bits = ash_int_for_range(arg);
    if (bits < 0 || (AshUWide)bits > maximum) return ash_machine_outcome(nominal, 1, NULL);
    return ash_machine_outcome(nominal, 0, ash_rt_float_bits(kind, (uint64_t)bits));
}

AshVal *ash_bi_104_55(AshVal *e, AshVal *a) { (void)e; return ash_float_from_bits(a, 11, 31, UINT32_MAX); }
AshVal *ash_bi_104_56(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }
AshVal *ash_bi_104_57(AshVal *e, AshVal *a) { (void)e; return ash_float_from_bits(a, 12, 32, UINT64_MAX); }
AshVal *ash_bi_104_58(AshVal *e, AshVal *a) { (void)e; return ash_int_wide((AshWide)a->u.u64); }

ASH_MACHINE_SIGNED(59, 7, 33, 0, false)
ASH_MACHINE_SIGNED(60, 7, 33, 1, false)
ASH_MACHINE_SIGNED(61, 7, 33, 2, false)
ASH_MACHINE_SIGNED(62, 7, 33, 3, false)
ASH_MACHINE_SIGNED(63, 7, 33, 4, false)
ASH_MACHINE_SIGNED(64, 7, 33, 5, false)
ASH_MACHINE_SIGNED(65, 7, 33, 6, false)
ASH_MACHINE_SIGNED(66, 7, 33, 7, false)
ASH_MACHINE_SIGNED(67, 7, 33, 8, false)
ASH_MACHINE_SIGNED(68, 7, 33, 9, false)
ASH_MACHINE_SIGNED(69, 7, 33, 10, false)

ASH_MACHINE_UNSIGNED(70, 8, 34, 0)
ASH_MACHINE_UNSIGNED(71, 8, 34, 1)
ASH_MACHINE_UNSIGNED(72, 8, 34, 2)
ASH_MACHINE_UNSIGNED(73, 8, 34, 3)
ASH_MACHINE_UNSIGNED(74, 8, 34, 4)
ASH_MACHINE_UNSIGNED(75, 8, 34, 5)
ASH_MACHINE_UNSIGNED(76, 8, 34, 6)
ASH_MACHINE_UNSIGNED(77, 8, 34, 7)
ASH_MACHINE_UNSIGNED(78, 8, 34, 8)
ASH_MACHINE_UNSIGNED(79, 8, 34, 9)
ASH_MACHINE_UNSIGNED(80, 8, 34, 10)

ASH_MACHINE_SIGNED(81, 14, 35, 0, false)
ASH_MACHINE_SIGNED(82, 14, 35, 1, false)
ASH_MACHINE_SIGNED(83, 14, 35, 2, false)
ASH_MACHINE_SIGNED(84, 14, 35, 3, false)
ASH_MACHINE_SIGNED(85, 14, 35, 4, false)
ASH_MACHINE_SIGNED(86, 14, 35, 5, false)
ASH_MACHINE_SIGNED(87, 14, 35, 6, false)
ASH_MACHINE_SIGNED(88, 14, 35, 7, false)
ASH_MACHINE_SIGNED(89, 14, 35, 8, false)
ASH_MACHINE_SIGNED(90, 14, 35, 9, false)
ASH_MACHINE_SIGNED(91, 14, 35, 10, false)

ASH_MACHINE_UNSIGNED(92, 15, 36, 0)
ASH_MACHINE_UNSIGNED(93, 15, 36, 1)
ASH_MACHINE_UNSIGNED(94, 15, 36, 2)
ASH_MACHINE_UNSIGNED(95, 15, 36, 3)
ASH_MACHINE_UNSIGNED(96, 15, 36, 4)
ASH_MACHINE_UNSIGNED(97, 15, 36, 5)
ASH_MACHINE_UNSIGNED(98, 15, 36, 6)
ASH_MACHINE_UNSIGNED(99, 15, 36, 7)
ASH_MACHINE_UNSIGNED(100, 15, 36, 8)
ASH_MACHINE_UNSIGNED(101, 15, 36, 9)
ASH_MACHINE_UNSIGNED(102, 15, 36, 10)

#undef ASH_MACHINE_SIGNED
#undef ASH_MACHINE_UNSIGNED

/* --- Standalone value formatting and entry driver --- */
static const AshCtorMeta *lookup_ctor_meta(int64_t cid, const AshCtorMeta *ctors, size_t count) {
    for (size_t i = 0; i < count; i++) {
        if (ctors[i].tag == cid) {
            return &ctors[i];
        }
    }
    return NULL;
}

static void print_escaped_string(const uint8_t *data, size_t len) {
    putchar('"');
    for (size_t i = 0; i < len; i++) {
        uint8_t c = data[i];
        if (c == '"') {
            fputs("\\\"", stdout);
        } else if (c == '\\') {
            fputs("\\\\", stdout);
        } else if (c == '\n') {
            fputs("\\n", stdout);
        } else if (c == '\r') {
            fputs("\\r", stdout);
        } else if (c == '\t') {
            fputs("\\t", stdout);
        } else if (c == '\0') {
            fputs("\\0", stdout);
        } else if (c < 0x20 || c == 0x7F) {
            printf("\\u{%x}", (unsigned)c);
        } else {
            putchar((int)c);
        }
    }
    putchar('"');
}

static AshVal *unwrap_newtype(AshVal *v, const AshCtorMeta *ctors, size_t count) {
    while (v != NULL && v->tag == ASH_CTOR && v->sub && v->u.ctor.payload != NULL) {
        const AshCtorMeta *meta = lookup_ctor_meta(v->u.ctor.cid, ctors, count);
        if (meta != NULL && meta->is_newtype) {
            v = v->u.ctor.payload;
        } else {
            break;
        }
    }
    return v;
}

static void print_wide(AshWide n) {
    char text[41];
    char *tail = text + sizeof text;
    *--tail = '\0';
    AshUWide amount = (AshUWide)n;
    if (n < 0) amount = 0 - amount;
    do {
        *--tail = (char)('0' + amount % 10);
        amount /= 10;
    } while (amount);
    if (n < 0) *--tail = '-';
    fputs(tail, stdout);
}

static void print_int(const AshVal *v) {
    if (!ash_int_is_big(v)) {
        print_wide(ash_int_inline(v));
        return;
    }
    AshIntDigits digits;
    ash_int_digits(v, &digits);
    uint32_t *scratch = ash_int_scratch(digits.count);
    memcpy(scratch, digits.data, digits.count * sizeof *scratch);
    /* A 32-bit binary limb has fewer than ten decimal digits. Two
     * base-1e9 groups per limb suffice for the decimal representation. */
    uint32_t *groups = ash_int_scratch(digits.count * 2);
    size_t count = digits.count, used = 0;
    while (count) {
        uint64_t remainder = 0;
        for (size_t i = count; i > 0; --i) {
            uint64_t amount = (remainder << 32) | scratch[i - 1];
            scratch[i - 1] = (uint32_t)(amount / UINT32_C(1000000000));
            remainder = amount % UINT32_C(1000000000);
        }
        groups[used++] = (uint32_t)remainder;
        count = ash_digits_trim(scratch, count);
    }
    if (digits.negative) putchar('-');
    printf("%" PRIu32, groups[--used]);
    while (used) printf("%09" PRIu32, groups[--used]);
    free(groups);
    free(scratch);
}

/* Rust's shortest display chooses the upper decimal on an exact midpoint.
 * libc rounds even. Test the midpoint from the exact binary significand.
 */
static bool ash_decimal_midpoint(uint64_t magnitude, unsigned mantissa, unsigned exp_bits,
                             int decimal_power) {
    uint64_t significand = magnitude & ((UINT64_C(1) << mantissa) - 1);
    int exponent = (int)(magnitude >> mantissa);
    if (exponent != 0)
        significand |= UINT64_C(1) << mantissa;
    else
        exponent = 1;
    exponent -= ((1 << (exp_bits - 1)) - 1) + (int)mantissa;
    if (exponent + (int)__builtin_ctzll(significand) != decimal_power - 1)
        return false;
    for (int i = 0; i < decimal_power; ++i) {
        if (significand % 5 != 0)
            return false;
        significand /= 5;
    }
    return true;
}

static bool ash_matches_float(const char *decimal, double value, bool binary32) {
    double parsed = binary32 ? strtof(decimal, NULL) : strtod(decimal, NULL);
    return parsed == value;
}

/* Move to the adjacent decimal at the same significant-digit count. */
static bool ash_adjacent_decimal(const char *decimal, int step, char *output, size_t capacity) {
    const char *exp = strchr(decimal, 'e');
    unsigned precision = 0;
    uint64_t coefficient = 0;
    uint64_t limit = 1;
    for (const char *digit = decimal; digit < exp; ++digit) {
        if (*digit != '.') {
            coefficient = 10 * coefficient + (unsigned)(*digit - '0');
            limit *= 10;
            ++precision;
        }
    }
    int exponent = (int)strtol(exp + 1, NULL, 10);
    if (step > 0) {
        if (++coefficient == limit) {
            coefficient /= 10;
            ++exponent;
        }
    } else if (--coefficient < limit / 10) {
        coefficient = limit - 1;
        --exponent;
    }
    char digits[18];
    int count = snprintf(digits, sizeof digits, "%" PRIu64, coefficient);
    if (count != (int)precision)
        return false;
    int written = precision == 1
        ? snprintf(output, capacity, "%ce%d", digits[0], exponent)
        : snprintf(output, capacity, "%c.%se%d", digits[0], digits + 1, exponent);
    return written >= 0 && (size_t)written < capacity;
}

static int ash_write_float(FILE *stream, uint64_t bits, bool binary32) {
    unsigned mantissa = binary32 ? 23 : 52;
    unsigned exponent_bits = binary32 ? 8 : 11;
    bool negative = (bits >> (mantissa + exponent_bits)) != 0;
    uint64_t fraction_mask = (UINT64_C(1) << mantissa) - 1;
    uint64_t exponent_mask = (UINT64_C(1) << exponent_bits) - 1;
    uint64_t magnitude = bits & ((UINT64_C(1) << (mantissa + exponent_bits)) - 1);
    if ((magnitude >> mantissa) == exponent_mask) {
        const char *value = (magnitude & fraction_mask) ? "NaN" : (negative ? "-inf" : "inf");
        return fputs(value, stream) >= 0;
    }
    if (magnitude == 0)
        return fputs(negative ? "-0.0" : "0.0", stream) >= 0;

    double value;
    if (binary32) {
        uint32_t narrow = (uint32_t)magnitude;
        float input;
        memcpy(&input, &narrow, sizeof input);
        value = input;
    } else {
        memcpy(&value, &magnitude, sizeof value);
    }
    char buffer[32];
    unsigned maximum = binary32 ? 9 : 17;
    unsigned precision = 1;
    for (; precision <= maximum; ++precision) {
        int written = snprintf(buffer, sizeof buffer, "%.*e", (int)precision - 1, value);
        if (written < 0 || (size_t)written >= sizeof buffer)
            return 0;
        char neighbor[sizeof buffer];
        if (ash_matches_float(buffer, value, binary32)) {
            int exponent = (int)strtol(strchr(buffer, 'e') + 1, NULL, 10);
            if (ash_decimal_midpoint(magnitude, mantissa, exponent_bits, exponent - (int)precision + 1)
                && strtold(buffer, NULL) < (long double)value
                && ash_adjacent_decimal(buffer, 1, neighbor, sizeof neighbor)
                && ash_matches_float(neighbor, value, binary32))
                memcpy(buffer, neighbor, sizeof buffer);
            break;
        }
        /* Near a binary power the rounding interval can be asymmetric.
         * The closest decimal can miss its shorter side.
         */
        if ((ash_adjacent_decimal(buffer, 1, neighbor, sizeof neighbor)
             && ash_matches_float(neighbor, value, binary32))
            || (ash_adjacent_decimal(buffer, -1, neighbor, sizeof neighbor)
                && ash_matches_float(neighbor, value, binary32))) {
            memcpy(buffer, neighbor, sizeof buffer);
            break;
        }
    }
    if (precision > maximum)
        return 0;

    char *exp = strchr(buffer, 'e');
    int exponent = (int)strtol(exp + 1, NULL, 10);
    if (negative && fputc('-', stream) == EOF)
        return 0;
    if (value < (binary32 ? (double)1e-4f : 1e-4) || value >= (binary32 ? (double)1e16f : 1e16)) {
        *exp = '\0';
        return fprintf(stream, "%se%d", buffer, exponent) >= 0;
    }

    char digits[17];
    int count = 0;
    for (char *cursor = buffer; cursor < exp; ++cursor) {
        if (*cursor != '.')
            digits[count++] = *cursor;
    }
    int decimal = exponent + 1;
    if (decimal <= 0) {
        if (fputs("0.", stream) < 0)
            return 0;
        for (int zero = decimal; zero < 0; ++zero) {
            if (fputc('0', stream) == EOF)
                return 0;
        }
    }
    for (int i = 0; i < count || i < decimal; ++i) {
        if (i == decimal && decimal > 0 && fputc('.', stream) == EOF)
            return 0;
        if (fputc(i < count ? digits[i] : '0', stream) == EOF)
            return 0;
    }
    return decimal < count || fputs(".0", stream) >= 0;
}

/* Match the Stage-0 scalar observation and restore the caller's environment. */
static void print_float(AshVal *v) {
    int previous_errno = errno;
    locale_t numeric = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
    if (numeric == (locale_t)0) {
        fputs("ash1_rt: could not create numeric locale\n", stderr);
        exit(1);
    }
    locale_t previous = uselocale(numeric);
    if (previous == (locale_t)0) {
        freelocale(numeric);
        fputs("ash1_rt: could not use numeric locale\n", stderr);
        exit(1);
    }
    unsigned int simd;
    unsigned char x87[28];
    unsigned short control;
    __asm__ volatile("stmxcsr %0" : "=m"(simd));
    __asm__ volatile("fnstenv %0" : "=m"(x87));
    memcpy(&control, x87, sizeof control);
    unsigned int nearest = (simd & ~0xe040U) | 0x1f80U;
    unsigned short nearest_x87 = (unsigned short)((control & ~0x0f00U) | 0x033fU);
    __asm__ volatile("ldmxcsr %0" :: "m"(nearest) : "memory");
    __asm__ volatile("fldcw %0" :: "m"(nearest_x87) : "memory");
    int written = ash_write_float(stdout, v->u.u64, v->sub == 11);
    __asm__ volatile("fldenv %0" :: "m"(x87) : "memory");
    __asm__ volatile("ldmxcsr %0" :: "m"(simd) : "memory");
    uselocale(previous);
    freelocale(numeric);
    errno = previous_errno;
    if (!written) {
        fputs("ash1_rt: could not write floating-point result\n", stderr);
        exit(1);
    }
}

static void print_val(AshVal *v, const AshCtorMeta *ctors, size_t count) {
    switch ((AshTag)v->tag) {
        case ASH_UNIT:
            fputs("()", stdout);
            break;
        case ASH_BOOL:
            fputs(v->sub ? "true" : "false", stdout);
            break;
        case ASH_INT:
            print_int(v);
            break;
        case ASH_FLOAT:
            print_float(v);
            break;
        case ASH_STRING:
            print_escaped_string(v->u.bytes.data, v->u.bytes.len);
            break;
        case ASH_BYTES:
            putchar('[');
            for (size_t i = 0; i < v->u.bytes.len; i++) {
                if (i > 0) fputs(", ", stdout);
                printf("%u", (unsigned)v->u.bytes.data[i]);
            }
            putchar(']');
            break;
        case ASH_SCALAR:
            if (v->sub == 2 || v->sub == 4 || v->sub == 6 || v->sub == 8 || v->sub == 10 || v->sub == 15) {
                printf("%" PRIu64, v->u.u64);
            } else {
                printf("%" PRId64, v->u.i64);
            }
            break;
        case ASH_ADDR:
            fputs("<address>", stdout);
            break;
        case ASH_TUPLE:
            putchar('(');
            for (size_t i = 0; i < v->u.tuple.len; i++) {
                if (i > 0) fputs(", ", stdout);
                print_val(v->u.tuple.elems[i], ctors, count);
            }
            putchar(')');
            break;
        case ASH_CTOR: {
            const AshCtorMeta *meta = lookup_ctor_meta(v->u.ctor.cid, ctors, count);
            if (meta != NULL && meta->is_newtype && v->sub && v->u.ctor.payload != NULL) {
                print_val(v->u.ctor.payload, ctors, count);
                break;
            }
            const char *name = (meta != NULL && meta->name != NULL) ? meta->name : "<ctor>";
            fputs(name, stdout);
            if (v->sub && v->u.ctor.payload != NULL) {
                AshVal *unwrapped = unwrap_newtype(v->u.ctor.payload, ctors, count);
                if (unwrapped->tag == ASH_TUPLE) {
                    print_val(unwrapped, ctors, count);
                } else {
                    putchar('(');
                    print_val(v->u.ctor.payload, ctors, count);
                    putchar(')');
                }
            }
            break;
        }
        case ASH_CLOSURE:
            fputs("<function>", stdout);
            break;
        case ASH_CELL:
            print_val(v->u.cell.val, ctors, count);
            break;
    }
}

int ash_rt_run_main(
    int argc,
    char **argv,
    AshVal *(*entry)(void),
    const AshCtorMeta *ctors,
    size_t ctor_count,
    const char *result_ty
) {
    g_argc = argc;
    g_argv = argv;
    g_stack_base = __builtin_frame_address(0);
    AshVal *res = entry();
    print_val(res, ctors, ctor_count);
    printf(" : %s\n", result_ty);
    fflush(stdout);
    return 0;
}
