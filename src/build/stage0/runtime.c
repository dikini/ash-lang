/* Invocation ownership, startup options and allocation-independent diagnostics. */
#include <errno.h>
#include <signal.h>
#include <sys/syscall.h>
#include <unistd.h>

struct AshMessages {
    const char *reasons[ASH_REASON_COUNT];
    const char *phases[ASH_PHASE_COUNT];
    const char *resources[ASH_RESOURCE_COUNT];
    const char *cleanup[ASH_CLEANUP_COUNT];
    const char *labels[7];
    const char *usage[3];
    const char *output[3];
};

static const char ash_schema_version[];
static const char *const ash_reasons[ASH_REASON_COUNT];
static const char *const ash_phases[ASH_PHASE_COUNT];
static const char *const ash_resources[ASH_RESOURCE_COUNT];
static const char *const ash_cleanup[ASH_CLEANUP_COUNT];
static const struct AshMessages ash_messages[2];

void __ash_s0_failure(struct AshInvocation *ctx, enum AshReason reason,
                      struct AshResourceFailure details) {
    if (!ctx->reason) {
        ctx->reason = reason;
        ctx->primary = details;
    } else if (details.cause && details.phase == ASH_TEARDOWN && !ctx->teardown.cause) {
        ctx->teardown = details;
    }
}

void __ash_s0_record_failure(struct AshInvocation *ctx, uint32_t reason) {
    __ash_s0_failure(ctx, reason, (struct AshResourceFailure){0});
}

void __ash_s0_record_work(struct AshInvocation *ctx, size_t requested,
                          size_t available, uint32_t phase) {
    __ash_s0_failure(ctx, phase == ASH_ACCESS ? ASH_ENVIRONMENT : ASH_WORK,
                     (struct AshResourceFailure){
        ASH_WORK, phase, ASH_WORK_UNITS, true, true, requested, available
    });
}

bool __ash_s0_charge(struct AshInvocation *ctx, size_t work) {
    if (ctx->work < work) {
        __ash_s0_record_work(ctx, work, ctx->work, ASH_EVALUATION);
        return false;
    }
    ctx->work -= work;
    return true;
}

void __ash_s0_record_reservation(struct AshInvocation *ctx, uint32_t site,
                                 size_t requested, uint32_t forced) {
    enum AshReason reason = ASH_HEAP;
    enum AshReason cause = ASH_STORAGE;
    enum AshPhase phase = ASH_EVALUATION;
    enum AshResource resource = ASH_HEAP_CELLS;
    switch (site) {
    case ASH_RECORD:
        break;
    case ASH_NULLARY:
        if (forced)
            reason = ASH_STORAGE;
        break;
    case ASH_NATIVE_PAIR:
        if (forced)
            reason = ASH_STORAGE;
        phase = ASH_ACCESS;
        resource = ASH_RESULT_CELLS;
        break;
    case ASH_PACKED:
        if (forced)
            cause = ASH_ALLOCATOR;
        resource = ASH_PACKED_BYTES;
        break;
    case ASH_CAPTURE_RECORD:
        reason = ASH_ENVIRONMENT;
        phase = ASH_CAPTURE;
        resource = ASH_ENVIRONMENT_BINDINGS;
        break;
    case ASH_RECURSIVE_GROUP:
        resource = ASH_ENVIRONMENT_BINDINGS;
        break;
    case ASH_RESULT:
        if (forced)
            cause = ASH_ALLOCATOR;
        resource = ASH_RESULT_CELLS;
        break;
    case ASH_BYTE_LOOKUP:
        reason = ASH_STORAGE;
        resource = ASH_RESULT_CELLS;
        break;
    }
    __ash_s0_failure(ctx, reason, (struct AshResourceFailure){
        cause, phase, resource, true, false, requested, 0
    });
}

void __ash_s0_record_control(struct AshInvocation *ctx, uint32_t capacity) {
    enum AshReason cause = capacity ? ASH_CAPACITY : ASH_STORAGE;
    __ash_s0_failure(ctx, ASH_CONTROL, (struct AshResourceFailure){
        cause, ASH_CAPTURE, ASH_FRAMES, true, capacity != 0, 1, 0
    });
}

void __ash_s0_record_integer(struct AshInvocation *ctx, uint32_t reason) {
    __ash_s0_failure(ctx, reason, (struct AshResourceFailure){
        reason, ASH_EVALUATION, ASH_HEAP_CELLS, false, false, 0, 0
    });
}

void __ash_s0_record_observation(struct AshInvocation *ctx, uint32_t cause) {
    __ash_s0_failure(ctx, ASH_HEAP, (struct AshResourceFailure){
        cause, ASH_EVALUATION, ASH_RESULT_CELLS, false, false, 0, 0
    });
}

/* Return the next valid scalar and advance only after complete validation. */
bool __ash_s0_utf8_next(const uint8_t **cursor, const uint8_t *end, uint32_t *scalar) {
    const uint8_t *bytes = *cursor;
    uint8_t first = bytes[0];
    if (first < 0x80) {
        *scalar = first;
        *cursor = bytes + 1;
        return true;
    }
    unsigned count;
    uint32_t minimum;
    uint32_t value;
    if (first >= 0xc2 && first <= 0xdf) {
        count = 2;
        minimum = 0x80;
        value = first & 0x1f;
    } else if (first >= 0xe0 && first <= 0xef) {
        count = 3;
        minimum = 0x800;
        value = first & 0x0f;
    } else if (first >= 0xf0 && first <= 0xf4) {
        count = 4;
        minimum = 0x10000;
        value = first & 0x07;
    } else {
        return false;
    }
    if ((size_t)(end - bytes) < count)
        return false;
    for (unsigned index = 1; index < count; ++index) {
        if ((bytes[index] & 0xc0) != 0x80)
            return false;
        value = (value << 6) | (bytes[index] & 0x3f);
    }
    if (value < minimum || value > 0x10ffff || (value >= 0xd800 && value <= 0xdfff))
        return false;
    *scalar = value;
    *cursor = bytes + count;
    return true;
}

/* Keep startup and reporting independent of ordinary native linker inputs. */
static const char *ash_after_prefix(const char *text, const char *prefix) {
    while (*prefix && *text == *prefix) {
        ++text;
        ++prefix;
    }
    return *prefix ? NULL : text;
}

static bool ash_equals(const char *text, const char *expected) {
    const char *rest = ash_after_prefix(text, expected);
    return rest && !*rest;
}

const char *__ash_s0_string_end(const char *text) {
    /* Keep Clang from replacing this scan with an interposable strlen. */
    while (*(const volatile char *)text)
        ++text;
    return text;
}

static bool ash_alpha(unsigned char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

static bool ash_digit(unsigned char c) {
    return c >= '0' && c <= '9';
}

/* The supported parent is bg. Check script, region and variant shapes before
   accepting it, as Locale::from_name does after stripping the POSIX suffix. */
static bool ash_bulgarian(const char *name) {
    const char *end = name;
    while (*end && *end != '.' && *end != '@')
        ++end;
    size_t length = (size_t)(end - name);
    if (length < 2 || (name[0] != 'b' && name[0] != 'B')
        || (name[1] != 'g' && name[1] != 'G'))
        return false;
    const char *part = name + 2;
    bool script_allowed = true;
    bool region_allowed = true;
    while (part != end) {
        if (*part != '-' && *part != '_')
            return false;
        const char *start = ++part;
        bool alpha = true, numeric = true, ascii = true, tail_alphanumeric = true;
        while (part != end && *part != '-' && *part != '_') {
            alpha &= ash_alpha(*part);
            numeric &= ash_digit(*part);
            ascii &= (unsigned char)*part < 128;
            if (part != start)
                tail_alphanumeric &= ash_alpha(*part) || ash_digit(*part);
            ++part;
        }
        size_t size = (size_t)(part - start);
        if (script_allowed && size == 4 && alpha) {
            script_allowed = false;
            continue;
        }
        bool region = region_allowed && ((size == 2 && alpha) || (size == 3 && numeric));
        /* Keep four-byte variant acceptance in step with unic-langid. */
        bool variant = ascii && ((size == 4 && (ash_digit(*start) || tail_alphanumeric))
            || (size >= 5 && size <= 8 && (ash_alpha(*start) || ash_digit(*start)) && tail_alphanumeric));
        if (!region && !variant)
            return false;
        script_allowed = region_allowed = false;
    }
    const uint8_t *suffix = (const uint8_t *)end;
    const uint8_t *last = (const uint8_t *)__ash_s0_string_end(end);
    while (suffix != last) {
        uint32_t scalar;
        if (!__ash_s0_utf8_next(&suffix, last, &scalar))
            return false;
    }
    return true;
}

struct AshOptions {
    enum AshFormat format;
    bool bulgarian;
    bool invalid;
};

static const char *ash_environment_locale(char **environment) {
    const char *variables[] = {"LC_ALL=", "LC_MESSAGES=", "LANG="};
    for (size_t index = 0; index < sizeof variables / sizeof *variables; ++index) {
        for (char **entry = environment; *entry; ++entry) {
            const char *value = ash_after_prefix(*entry, variables[index]);
            if (value) {
                if (*value)
                    return value;
                break;
            }
        }
    }
    return "";
}

static struct AshOptions ash_options(int argc, char **argv, char **environment) {
    struct AshOptions options = {0};
    unsigned formats = 0, locales = 0;
    bool operand = false;
    const char *locale = NULL;
    for (int index = 1; index < argc; ++index) {
        const char *argument = argv[index];
        bool format = ash_equals(argument, "--message-format");
        if (operand || (!format && !ash_equals(argument, "--locale"))) {
            options.invalid = true;
            operand |= !ash_after_prefix(argument, "--");
            continue;
        }
        if (format)
            ++formats;
        else
            ++locales;
        if (index + 1 == argc || ash_after_prefix(argv[index + 1], "--")) {
            options.invalid = true;
            continue;
        }
        const char *value = argv[++index];
        if (!format)
            locale = value;
        else if (ash_equals(value, "human"))
            options.format = ASH_HUMAN;
        else if (ash_equals(value, "short"))
            options.format = ASH_SHORT;
        else if (ash_equals(value, "json"))
            options.format = ASH_JSON;
        else
            options.invalid = true;
    }
    options.invalid |= formats > 1 || locales > 1;
    if (formats != 1)
        options.format = ASH_HUMAN;
    if (locales != 1 || !locale)
        locale = ash_environment_locale(environment);
    options.bulgarian = ash_bulgarian(locale);
    return options;
}

/* The standalone target uses the Linux x86-64 kernel ABI. Direct calls
   preserve native imports named write or sigaction for checked source calls. */
static long ash_syscall(long number, uintptr_t first, uintptr_t second,
                        uintptr_t third, uintptr_t fourth) {
    register uintptr_t r10 __asm__("r10") = fourth;
    __asm__ volatile ("syscall" : "+a"(number)
                      : "D"(first), "S"(second), "d"(third), "r"(r10)
                      : "rcx", "r11", "cc", "memory");
    return number;
}

static void ash_ignore_sigpipe(void) {
    /* Linux x86-64's rt_sigaction layout and eight-byte kernel signal set. */
    struct {
        void (*handler)(int);
        unsigned long flags;
        void (*restorer)(void);
        unsigned long mask;
    } action = {.handler = SIG_IGN};
    ash_syscall(SYS_rt_sigaction, SIGPIPE, (uintptr_t)&action, 0, sizeof action.mask);
}

/* Report writes stop on every error. Result writes retry EINTR, as the
   source CLI's write_all does. Neither uses a stdio buffer or formatter. */
static bool ash_write(int fd, const char *bytes, size_t length) {
    while (length) {
        long written = ash_syscall(SYS_write, (uintptr_t)fd, (uintptr_t)bytes, length, 0);
        if (written == -EINTR && fd == STDOUT_FILENO)
            continue;
        if (written <= 0)
            return false;
        bytes += written;
        length -= (size_t)written;
    }
    return true;
}

static bool ash_text(int fd, const char *text) {
    return ash_write(fd, text, (size_t)(__ash_s0_string_end(text) - text));
}

char *__ash_s0_unsigned_decimal(char *end, size_t value) {
    char *first = end;
    do {
        *--first = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    return first;
}

static bool ash_decimal(int fd, size_t value) {
    char digits[3 * sizeof value];
    char *end = digits + sizeof digits;
    char *first = __ash_s0_unsigned_decimal(end, value);
    return ash_write(fd, first, (size_t)(end - first));
}

static bool ash_error(const char *text) {
    return ash_text(STDERR_FILENO, text);
}

static bool ash_json_string(const char *text) {
    if (!ash_error("\""))
        return false;
    const char *start = text;
    for (; *text; ++text) {
        unsigned char byte = (unsigned char)*text;
        if (byte >= 32 && byte != '"' && byte != '\\')
            continue;
        if (!ash_write(STDERR_FILENO, start, (size_t)(text - start)))
            return false;
        if (byte < 32) {
            const char hex[] = "0123456789abcdef";
            char escape[] = {'\\', 'u', '0', '0', hex[byte >> 4], hex[byte & 15]};
            if (!ash_write(STDERR_FILENO, escape, sizeof escape))
                return false;
        } else {
            char escape[] = {'\\', *text};
            if (!ash_write(STDERR_FILENO, escape, sizeof escape))
                return false;
        }
        start = text + 1;
    }
    return ash_write(STDERR_FILENO, start, (size_t)(text - start)) && ash_error("\"");
}

static bool ash_json_key(const char *prefix, const char *name, const char *kind) {
    return ash_error(",{\"name\":\"") && ash_error(prefix) && ash_error(name)
        && ash_error("\",\"kind\":") && ash_json_string(kind) && ash_error(",\"value\":");
}

static bool ash_json_fact(const char *prefix, const char *name, const char *kind, const char *value) {
    return ash_json_key(prefix, name, kind) && ash_json_string(value) && ash_error("}");
}

static bool ash_json_details(const struct AshResourceFailure *failure, const char *prefix) {
    if (!failure->cause)
        return true;
    return ash_json_fact(prefix, "cause", "reason", ash_reasons[failure->cause])
        && ash_json_fact(prefix, "phase", "runtime-phase", ash_phases[failure->phase])
        && ash_json_fact(prefix, "resource", "runtime-resource", ash_resources[failure->resource])
        && (failure->cause != ASH_STORAGE
            || ash_json_fact(prefix, "underlying_cause", "resource-cause", "undetermined"))
        && (!failure->has_requested || (ash_json_key(prefix, "requested", "integer")
            && ash_decimal(STDERR_FILENO, failure->requested) && ash_error("}")))
        && (!failure->has_available || (ash_json_key(prefix, "available", "integer")
            && ash_decimal(STDERR_FILENO, failure->available) && ash_error("}")));
}

static bool ash_json(const struct AshInvocation *ctx, enum AshCleanup cleanup) {
    return ash_error("{\"schema_version\":") && ash_error(ash_schema_version)
        && ash_error(",\"reason\":") && ash_json_string(ash_reasons[ctx->reason])
        && ash_error(",\"responsibility\":\"runtime\",\"labels\":[],\"facts\":["
                     "{\"name\":\"cleanup\",\"kind\":\"cleanup-status\",\"value\":")
        && ash_json_string(ash_cleanup[cleanup]) && ash_error("}")
        && ash_json_details(&ctx->primary, "") && ash_json_details(&ctx->teardown, "teardown_")
        && ash_error("]}\n");
}

static bool ash_reason(const struct AshMessages *messages, enum AshReason reason) {
    return ash_error(messages->reasons[reason]) && ash_error(" [")
        && ash_error(ash_reasons[reason]) && ash_error("]");
}

static bool ash_label(const char *separator, const char *label) {
    return ash_error(separator) && ash_error(label) && ash_error(": ");
}

static bool ash_details(const struct AshMessages *messages, const char *separator,
                        const struct AshResourceFailure *failure) {
    return ash_label(separator, messages->labels[1]) && ash_error(messages->phases[failure->phase])
        && ash_label(separator, messages->labels[2]) && ash_error(messages->resources[failure->resource])
        && (!failure->has_requested || (ash_label(separator, messages->labels[3])
            && ash_decimal(STDERR_FILENO, failure->requested)))
        && (!failure->has_available || (ash_label(separator, messages->labels[4])
            && ash_decimal(STDERR_FILENO, failure->available)));
}

static bool ash_human(const struct AshInvocation *ctx, const struct AshMessages *messages,
                      const char *separator, enum AshCleanup cleanup) {
    return ash_reason(messages, ctx->reason)
        && (!ctx->primary.cause || ((ctx->primary.cause == ctx->reason
            || (ash_label(separator, messages->labels[0]) && ash_reason(messages, ctx->primary.cause)))
            && ash_details(messages, separator, &ctx->primary)))
        && (!ctx->teardown.cause || (ash_label(separator, messages->labels[5])
            && ash_reason(messages, ctx->teardown.cause)
            && ash_details(messages, separator, &ctx->teardown)))
        && ash_label(separator, messages->labels[6]) && ash_error(messages->cleanup[cleanup])
        && ash_error("\n");
}

void __ash_s0_scalar_output(struct AshOutput *output, const char *text) {
    output->text = text;
    output->length = (size_t)(__ash_s0_string_end(text) - text);
    output->suffix = "";
}

static void ash_release(struct AshAllocation *allocation) {
    while (allocation) {
        struct AshAllocation *next = allocation->next;
        free(allocation);
        allocation = next;
    }
}

static void ash_release_output(struct AshOutput *output) {
    if (output->owned)
        free(output->owned);
}

static enum AshCleanup ash_cleanup_status(const struct AshInvocation *ctx) {
    if (ctx->teardown.cause || (ctx->primary.cause && ctx->primary.phase == ASH_TEARDOWN))
        return ASH_INCOMPLETE;
    return ctx->primary.cause ? ASH_COMPLETE : ASH_UNKNOWN;
}

int32_t __ash_s0_start(int argc, char **argv, char **environment, AshRun run,
                       size_t work, uint32_t counts) {
    /* Match the source CLI: a closed pipe is an I/O failure, including on stderr. */
    ash_ignore_sigpipe();
    struct AshOptions options = ash_options(argc, argv, environment);
    const struct AshMessages *messages = &ash_messages[options.bulgarian];
    if (options.invalid) {
        ash_error(messages->usage[options.format]);
        return 2;
    }
    struct AshInvocation ctx = {.work = work};
    struct AshOutput output = {0};
    bool ready = run(&ctx, &output);
    ash_release(ctx.head);
    if (!ready || ctx.reason) {
        ash_release_output(&output);
        if (!ctx.reason)
            ctx.reason = ASH_INVALID;
        enum AshCleanup cleanup = ash_cleanup_status(&ctx);
        if (options.format == ASH_JSON || !messages->reasons[ASH_WORK])
            ash_json(&ctx, cleanup);
        else
            ash_human(&ctx, messages, options.format == ASH_SHORT ? "; " : "\n", cleanup);
        return 2;
    }
    /* A provider can have written through libc stdout. Publish after its
       buffered output so that direct result writes preserve that order. */
    bool written = fflush(stdout) == 0
        && ash_write(STDOUT_FILENO, output.text, output.length)
        && ash_text(STDOUT_FILENO, output.suffix);
    ash_release_output(&output);
    if (counts && written)
        written = ash_text(STDOUT_FILENO, "backing reservations ")
            && ash_decimal(STDOUT_FILENO, ctx.reservations) && ash_text(STDOUT_FILENO, "\n");
    if (!written) {
        ash_error(messages->output[options.format]);
        return 2;
    }
    return 0;
}
