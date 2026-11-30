/* Packed data helpers, compiled with the standalone integer support. */

struct Packed {
    size_t len;
    uint8_t bytes[];
};

extern void *__ash_s0_packed_reserve(void *invocation, uint64_t bytes, uint64_t work,
                                    int forced);

struct Packed *__ash_s0_packed_copy(void *invocation, const struct Packed *source,
                                     Word suffix, int forced) {
    size_t len = source->len + (suffix != 0);
    /* Every admitted length fits the immediate positive Int representation. */
    if (len >= (UINT64_C(1) << 62)) {
        ash_failure(invocation, ASH_HEAP, (struct AshResourceFailure){
            ASH_CAPACITY, ASH_EVALUATION, ASH_PACKED_BYTES, true, true,
            len, (UINT64_C(1) << 62) - 1
        });
        return NULL;
    }
    struct Packed *copy = __ash_s0_packed_reserve(
        invocation, sizeof(*copy) + len, len + 1, forced);
    if (copy == NULL)
        return NULL;
    copy->len = len;
    memcpy(copy->bytes, source->bytes, source->len);
    if (suffix != 0)
        copy->bytes[source->len] = (uint8_t)unpack_small(suffix);
    return copy;
}

/* Status 0 is terminal exhaustion. Ordinary false/true use 1 and 2. */
uint8_t __ash_s0_packed_utf8(void *invocation, const struct Packed *source) {
    if (!__ash_s0_charge(invocation, source->len))
        return 0;
    const uint8_t *cursor = source->bytes;
    const uint8_t *end = cursor + source->len;
    while (cursor < end) {
        uint32_t scalar;
        if (!utf8_next(&cursor, end, &scalar))
            return 1;
    }
    return 2;
}

uint8_t __ash_s0_packed_equal(void *invocation, const struct Packed *left,
                             const struct Packed *right) {
    size_t shared = left->len < right->len ? left->len : right->len;
    if (!__ash_s0_charge(invocation, shared))
        return 0;
    return 1 + (left->len == right->len && memcmp(left->bytes, right->bytes, shared) == 0);
}

uint8_t __ash_s0_packed_appendable(void *invocation, Word value) {
    if (!small(value))
        return __ash_s0_charge(invocation, magnitude_bytes(value)) ? 1 : 0;
    return 1 + ((uint64_t)unpack_small(value) <= UINT8_MAX);
}

uint8_t __ash_s0_packed_contains(void *invocation, const struct Packed *source, Word value) {
    size_t width = magnitude_bytes(value);
    if (!__ash_s0_charge(invocation, width + 3))
        return 0;
    return 1 + (small(value) && (uint64_t)unpack_small(value) < source->len);
}

Word __ash_s0_packed_byte(const struct Packed *source, Word index) {
    return pack_small(source->bytes[unpack_small(index)]);
}

/* The compiler derives these intervals from its Core observation formatter. */
extern const uint32_t __ash_s0_escape_ranges[][2];
extern const uint64_t __ash_s0_escape_range_count;

static bool escape_scalar(uint32_t scalar) {
    size_t low = 0;
    size_t high = __ash_s0_escape_range_count;
    while (low < high) {
        size_t mid = low + (high - low) / 2;
        if (scalar < __ash_s0_escape_ranges[mid][0])
            high = mid;
        else if (scalar > __ash_s0_escape_ranges[mid][1])
            low = mid + 1;
        else
            return true;
    }
    return false;
}

int __ash_s0_packed_write(void *invocation, const struct Packed *source, FILE *stream,
                          int text) {
    if (!__ash_s0_charge(invocation, source->len))
        return -1;
    if (!text) {
        if (fputc('[', stream) == EOF)
            return 0;
        for (size_t i = 0; i < source->len; ++i)
            if (fprintf(stream, "%s%u", i == 0 ? "" : ", ", (unsigned)source->bytes[i]) < 0)
                return 0;
        return fputc(']', stream) != EOF;
    }
    if (fputc('"', stream) == EOF)
        return 0;
    const uint8_t *cursor = source->bytes;
    const uint8_t *end = cursor + source->len;
    while (cursor < end) {
        const uint8_t *first = cursor;
        uint32_t scalar;
        if (!utf8_next(&cursor, end, &scalar))
            return 0;
        const char *escape = NULL;
        switch (scalar) {
            case 0: escape = "\\0"; break;
            case '\n': escape = "\\n"; break;
            case '\r': escape = "\\r"; break;
            case '\t': escape = "\\t"; break;
            case '\\': escape = "\\\\"; break;
            case '"': escape = "\\\""; break;
        }
        if (escape != NULL) {
            if (fputs(escape, stream) < 0)
                return 0;
        } else if ((scalar < 32 || scalar >= 127) && escape_scalar(scalar)) {
            if (fprintf(stream, "\\u{%" PRIx32 "}", scalar) < 0)
                return 0;
        } else if (fwrite(first, 1, (size_t)(cursor - first), stream) != (size_t)(cursor - first)) {
            return 0;
        }
    }
    return fputc('"', stream) != EOF;
}
