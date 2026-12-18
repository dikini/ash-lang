/* Standalone C11 runtime for Stage-1 Ash LLVM IR executables (TASK-0116, AD-0018). */
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <limits.h>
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
        double f64;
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

/* --- Fast 4 MB bump arena allocator --- */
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

static AshVal *ash_alloc_val(AshTag tag) {
    AshVal *v = (AshVal *)ash_arena_alloc(sizeof(AshVal));
    memset(v, 0, sizeof(AshVal));
    v->tag = (uint32_t)tag;
    return v;
}

/* --- Native exit, chunked file append, and argv access --- */
void ash_stage1_exit(int32_t code) {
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
    AshVal *v = ash_alloc_val(ASH_INT);
    v->u.i64 = n;
    return v;
}

AshVal *ash_rt_float(double d) {
    AshVal *v = ash_alloc_val(ASH_FLOAT);
    v->u.f64 = d;
    return v;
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
    v->u.tuple.elems = (AshVal **)ash_arena_alloc((size_t)len * sizeof(AshVal *));
    return v;
}

void ash_rt_tuple_set(AshVal *t, int64_t idx, AshVal *val) {
    t->u.tuple.elems[(size_t)idx] = val;
}

AshVal *ash_rt_tuple_get(AshVal *t, int64_t idx) {
    return t->u.tuple.elems[(size_t)idx];
}

AshVal *ash_rt_closure(AshFn fn, AshVal *env) {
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
    return v->u.f64;
}

float ash_rt_unbox_f32(AshVal *v) {
    return (float)v->u.f64;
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
            return a->u.i64 == b->u.i64;
        case ASH_FLOAT:
            return a->u.f64 == b->u.f64;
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
    return ash_rt_int((int64_t)((uint64_t)a->u.i64 + (uint64_t)b->u.i64));
}

AshVal *ash_rt_infix_mul(AshVal *a, AshVal *b) {
    return ash_rt_int((int64_t)((uint64_t)a->u.i64 * (uint64_t)b->u.i64));
}

AshVal *ash_rt_infix_div(AshVal *a, AshVal *b) {
    if (b->u.i64 == 0) {
        fprintf(stderr, "ash1_rt: division by zero\n");
        exit(1);
    }
    if (a->u.i64 == INT64_MIN && b->u.i64 == -1) {
        fprintf(stderr, "ash1_rt: signed division overflow\n");
        exit(1);
    }
    return ash_rt_int(a->u.i64 / b->u.i64);
}

/* --- @builtin.integer (ModuleId 100) --- */
AshVal *ash_bi_100_1(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t n = arg->u.i64;
    if (n < 0) {
        return ash_rt_ctor0(ASH_CTOR_TAG(100, 1, 1));
    }
    AshVal *pair = ash_rt_tuple_new(2);
    ash_rt_tuple_set(pair, 0, ash_rt_int(n / 256));
    ash_rt_tuple_set(pair, 1, ash_rt_int(n % 256));
    return ash_rt_ctor1(ASH_CTOR_TAG(100, 1, 0), pair);
}

AshVal *ash_bi_100_2(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int((int64_t)((uint64_t)arg->u.tuple.elems[0]->u.i64 + (uint64_t)arg->u.tuple.elems[1]->u.i64));
}

AshVal *ash_bi_100_3(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_int((int64_t)((uint64_t)arg->u.tuple.elems[0]->u.i64 * (uint64_t)arg->u.tuple.elems[1]->u.i64));
}

AshVal *ash_bi_100_4(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.i64 == arg->u.tuple.elems[1]->u.i64 ? 1 : 0);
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
    int64_t b = arg->u.tuple.elems[1]->u.i64;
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
    int64_t idx = arg->u.tuple.elems[1]->u.i64;
    if (idx < 0 || (size_t)idx >= bs->u.bytes.len) {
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
        longjmp(g_i32_handler->env, 1);
    }
    fprintf(stderr, "ash1_rt: unhandled checked I32 overflow\n");
    exit(1);
}

AshVal *ash_bi_104_1(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t n = arg->u.i64;
    if (n < INT32_MIN || n > INT32_MAX) {
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 16, 1));
    }
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 16, 0), ash_rt_scalar_i64(5, n));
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
    return ash_rt_bool(arg->u.tuple.elems[0]->u.i64 == arg->u.tuple.elems[1]->u.i64 ? 1 : 0);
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
    if (setjmp(h.env) == 0) {
        AshVal *res = ash_rt_apply(arg, &g_unit);
        g_i32_handler = h.prev;
        return ash_rt_ctor1(ASH_CTOR_TAG(104, 17, 0), res);
    } else {
        g_i32_handler = h.prev;
        return ash_rt_ctor0(ASH_CTOR_TAG(104, 17, 2));
    }
}

/* U32 operations (11..23) */
AshVal *ash_bi_104_11(AshVal *env, AshVal *arg) {
    (void)env;
    int64_t n = arg->u.i64;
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
    uint64_t r = arg->u.tuple.elems[0]->u.u64 + arg->u.tuple.elems[1]->u.u64;
    if (r > UINT32_MAX) return ash_rt_ctor0(ASH_CTOR_TAG(104, 19, 2));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, r));
}

AshVal *ash_bi_104_16(AshVal *env, AshVal *arg) {
    (void)env;
    uint64_t a = arg->u.tuple.elems[0]->u.u64;
    uint64_t b = arg->u.tuple.elems[1]->u.u64;
    if (a < b) return ash_rt_ctor0(ASH_CTOR_TAG(104, 19, 2));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, a - b));
}

AshVal *ash_bi_104_17(AshVal *env, AshVal *arg) {
    (void)env;
    uint64_t r = arg->u.tuple.elems[0]->u.u64 * arg->u.tuple.elems[1]->u.u64;
    if (r > UINT32_MAX) return ash_rt_ctor0(ASH_CTOR_TAG(104, 19, 2));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, 19, 0), ash_rt_scalar_u64(6, r));
}

AshVal *ash_bi_104_18(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 == arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

AshVal *ash_bi_104_19(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 != arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

AshVal *ash_bi_104_20(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 < arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

AshVal *ash_bi_104_21(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 <= arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

AshVal *ash_bi_104_22(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 > arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

AshVal *ash_bi_104_23(AshVal *env, AshVal *arg) {
    (void)env;
    return ash_rt_bool(arg->u.tuple.elems[0]->u.u64 >= arg->u.tuple.elems[1]->u.u64 ? 1 : 0);
}

/* Extra scalar conversions (24..45) */
static AshVal *ash_signed_from_int(int64_t n, int64_t lo, int64_t hi, uint32_t kind, int64_t conv_nom) {
    if (n < lo || n > hi) return ash_rt_ctor0(ASH_CTOR_TAG(104, conv_nom, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, conv_nom, 0), ash_rt_scalar_i64(kind, n));
}

static AshVal *ash_unsigned_from_int(int64_t n, uint64_t hi, uint32_t kind, int64_t conv_nom) {
    if (n < 0 || (uint64_t)n > hi) return ash_rt_ctor0(ASH_CTOR_TAG(104, conv_nom, 1));
    return ash_rt_ctor1(ASH_CTOR_TAG(104, conv_nom, 0), ash_rt_scalar_u64(kind, (uint64_t)n));
}

AshVal *ash_bi_104_24(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT8_MIN, INT8_MAX, 1, 20); }
AshVal *ash_bi_104_25(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_26(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(a->u.i64, UINT8_MAX, 2, 21); }
AshVal *ash_bi_104_27(AshVal *e, AshVal *a) { (void)e; return ash_rt_int((int64_t)a->u.u64); }
AshVal *ash_bi_104_28(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT16_MIN, INT16_MAX, 3, 22); }
AshVal *ash_bi_104_29(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_30(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(a->u.i64, UINT16_MAX, 4, 23); }
AshVal *ash_bi_104_31(AshVal *e, AshVal *a) { (void)e; return ash_rt_int((int64_t)a->u.u64); }
AshVal *ash_bi_104_32(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT64_MIN, INT64_MAX, 7, 24); }
AshVal *ash_bi_104_33(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_34(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(a->u.i64, UINT64_MAX, 8, 25); }
AshVal *ash_bi_104_35(AshVal *e, AshVal *a) { (void)e; return ash_rt_int((int64_t)a->u.u64); }
AshVal *ash_bi_104_36(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT64_MIN, INT64_MAX, 9, 26); }
AshVal *ash_bi_104_37(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_38(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(a->u.i64, UINT64_MAX, 10, 27); }
AshVal *ash_bi_104_39(AshVal *e, AshVal *a) { (void)e; return ash_rt_int((int64_t)a->u.u64); }
AshVal *ash_bi_104_40(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT8_MIN, INT8_MAX, 13, 28); }
AshVal *ash_bi_104_41(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_42(AshVal *e, AshVal *a) { (void)e; return ash_signed_from_int(a->u.i64, INT64_MIN, INT64_MAX, 14, 29); }
AshVal *ash_bi_104_43(AshVal *e, AshVal *a) { (void)e; return ash_rt_int(a->u.i64); }
AshVal *ash_bi_104_44(AshVal *e, AshVal *a) { (void)e; return ash_unsigned_from_int(a->u.i64, UINT64_MAX, 15, 30); }
AshVal *ash_bi_104_45(AshVal *e, AshVal *a) { (void)e; return ash_rt_int((int64_t)a->u.u64); }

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

static void print_val(AshVal *v, const AshCtorMeta *ctors, size_t count) {
    switch ((AshTag)v->tag) {
        case ASH_UNIT:
            fputs("()", stdout);
            break;
        case ASH_BOOL:
            fputs(v->sub ? "true" : "false", stdout);
            break;
        case ASH_INT:
            printf("%" PRId64, v->u.i64);
            break;
        case ASH_FLOAT:
            printf("%g", v->u.f64);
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
    AshVal *res = entry();
    print_val(res, ctors, ctor_count);
    printf(" : %s\n", result_ty);
    fflush(stdout);
    return 0;
}
