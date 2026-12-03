/* Exact Int operations for the GNU x86-64 standalone ABI. */

#include <string.h>
#include <inttypes.h>

struct Integer {
    size_t count;
    bool negative;
    uint32_t digits[];
};

typedef AshWord Word;

void *__ash_s0_reserve_backing(struct AshInvocation *ctx, size_t bytes, size_t work,
                               bool forced, uint32_t site, size_t requested) {
    uint32_t phase = site == ASH_NATIVE_PAIR ? ASH_ACCESS
        : (site == ASH_CAPTURE_RECORD ? ASH_CAPTURE : ASH_EVALUATION);
    if (ctx->work < work) {
        __ash_s0_record_work(ctx, work, ctx->work, phase);
        return NULL;
    }
    ctx->work -= work;
    if (!forced) {
        struct AshAllocation *node = malloc(bytes + sizeof *node);
        if (node) {
            node->next = ctx->head;
            ctx->head = node;
            ctx->reservations += 1;
            return node + 1;
        }
    }
    __ash_s0_record_reservation(ctx, site, requested, forced ? 1U : 0U);
    return NULL;
}

static void *integer_reserve(void *invocation, size_t bytes, size_t magnitude) {
    if (bytes > SIZE_MAX - sizeof(struct AshAllocation)) {
        __ash_s0_record_integer(invocation, ASH_CAPACITY);
        return NULL;
    }
    return __ash_s0_reserve_backing(invocation, bytes, 0, false, ASH_PACKED, magnitude);
}

static bool small(Word word) {
    return ash_small(word);
}

static int64_t unpack_small(Word word) {
    return ash_unpack_small(word);
}

static Word pack_small(int64_t number) {
    return ash_pack_small(number);
}

static bool fits_small(__int128 number) {
    const __int128 boundary = (__int128)1 << 62;
    return number >= -boundary && number < boundary;
}

void __ash_s0_integer_borrow_digits(Word word, struct AshDigits *view) {
    if (small(word)) {
        int64_t number = unpack_small(word);
        uint64_t magnitude = number < 0 ? -(uint64_t)number : (uint64_t)number;
        view->inline_digits[0] = (uint32_t)magnitude;
        view->inline_digits[1] = (uint32_t)(magnitude >> 32);
        view->data = view->inline_digits;
        view->count = view->inline_digits[1] ? 2 : (magnitude ? 1 : 0);
        view->negative = number < 0;
    } else {
        const struct Integer *integer = (const void *)(uintptr_t)word;
        view->data = integer->digits;
        view->count = integer->count;
        view->negative = integer->negative;
    }
}

static void borrow_digits(Word word, struct AshDigits *view) {
    __ash_s0_integer_borrow_digits(word, view);
}

static void size_overflow(void *invocation) {
    __ash_s0_record_integer(invocation, ASH_CAPACITY);
}

static size_t byte_width(uint64_t nonzero) {
    return (64U - (unsigned)__builtin_clzll(nonzero) + 7U) / 8U;
}

size_t __ash_s0_integer_magnitude_bytes(Word word) {
    if (small(word)) {
        int64_t value = unpack_small(word);
        uint64_t magnitude = value < 0 ? -(uint64_t)value : (uint64_t)value;
        return magnitude == 0 ? 0 : byte_width(magnitude);
    }
    const struct Integer *integer = (const void *)(uintptr_t)word;
    return (integer->count - 1) * sizeof(uint32_t)
        + byte_width(integer->digits[integer->count - 1]);
}

static size_t magnitude_bytes(Word word) {
    return __ash_s0_integer_magnitude_bytes(word);
}

static bool charge_binary(void *invocation, Word left, Word right, char op) {
    size_t a = magnitude_bytes(left), b = magnitude_bytes(right), work;
    if (op == '+') {
        if (__builtin_add_overflow(a, b, &work)) {
            size_overflow(invocation);
            return false;
        }
    } else if (op == '*') {
        if (__builtin_mul_overflow(a, b, &work)) {
            size_overflow(invocation);
            return false;
        }
    } else {
        work = a > b ? a : b;
    }
    return __ash_s0_charge(invocation, work == SIZE_MAX ? work : work + 1);
}

Word __ash_s0_integer_publish(void *invocation, const uint32_t *digits, size_t count,
                              bool negative, size_t header_work) {
    while (count != 0 && digits[count - 1] == 0) {
        --count;
    }
    if (count <= 2) {
        uint64_t magnitude = count ? digits[0] : 0;
        if (count == 2) {
            magnitude |= (uint64_t)digits[1] << 32;
        }
        const uint64_t limit = UINT64_C(1) << 62;
        if (magnitude < limit || (negative && magnitude == limit)) {
            return pack_small(negative ? -(int64_t)magnitude : (int64_t)magnitude);
        }
    }

    size_t payload, bytes;
    if (__builtin_mul_overflow(count, sizeof *digits, &payload)
        || __builtin_add_overflow(sizeof(struct Integer), payload, &bytes)) {
        size_overflow(invocation);
        return 0;
    }
    size_t magnitude = (count - 1) * sizeof(uint32_t) + byte_width(digits[count - 1]);
    if (!__ash_s0_charge(invocation, magnitude + header_work)) {
        return 0;
    }
    struct Integer *integer = integer_reserve(invocation, bytes, magnitude);
    if (!integer) {
        return 0;
    }
    integer->count = count;
    integer->negative = negative;
    memcpy(integer->digits, digits, payload);
    return (Word)(uintptr_t)integer;
}

static Word publish(void *invocation, const uint32_t *digits, size_t count, bool negative,
                    size_t header_work) {
    return __ash_s0_integer_publish(invocation, digits, count, negative, header_work);
}

Word __ash_s0_integer_literal(void *invocation, const uint32_t *digits, size_t count, int negative) {
    if (!__ash_s0_charge(invocation, count)) {
        return 0;
    }
    return publish(invocation, digits, count, negative != 0, 0);
}

static int compare_magnitude(const struct AshDigits *left, const struct AshDigits *right) {
    if (left->count != right->count) {
        return left->count < right->count ? -1 : 1;
    }
    for (size_t i = left->count; i != 0; --i) {
        if (left->data[i - 1] != right->data[i - 1]) {
            return left->data[i - 1] < right->data[i - 1] ? -1 : 1;
        }
    }
    return 0;
}

static uint32_t *scratch(void *invocation, size_t count) {
    size_t size;
    if (__builtin_mul_overflow(count, sizeof(uint32_t), &size)) {
        size_overflow(invocation);
        return NULL;
    }
    uint32_t *digits = malloc(size);
    if (!digits) {
        __ash_s0_record_integer(invocation, ASH_STORAGE);
    }
    return digits;
}

static uint64_t limb(const struct AshDigits *view, size_t position) {
    return position < view->count ? view->data[position] : 0;
}

Word __ash_s0_integer_add(void *invocation, Word left, Word right) {
    if (!charge_binary(invocation, left, right, '+')) {
        return 0;
    }
    if (small(left) && small(right)) {
        __int128 sum = (__int128)unpack_small(left) + unpack_small(right);
        if (fits_small(sum)) {
            return pack_small((int64_t)sum);
        }
    }

    struct AshDigits a, b;
    borrow_digits(left, &a);
    borrow_digits(right, &b);
    size_t length = a.count > b.count ? a.count : b.count;
    size_t capacity;
    if (__builtin_add_overflow(length, 1, &capacity)) {
        size_overflow(invocation);
        return 0;
    }
    uint32_t inline_output[3];
    uint32_t *output = capacity <= 3 ? inline_output : scratch(invocation, capacity);
    if (!output) {
        return 0;
    }

    bool negative = a.negative;
    if (a.negative == b.negative) {
        uint64_t carry = 0;
        for (size_t i = 0; i < length; ++i) {
            uint64_t sum = limb(&a, i) + limb(&b, i) + carry;
            output[i] = (uint32_t)sum;
            carry = sum >> 32;
        }
        output[length++] = (uint32_t)carry;
    } else {
        const struct AshDigits *larger = &a, *smaller = &b;
        if (compare_magnitude(&a, &b) < 0) {
            larger = &b;
            smaller = &a;
        }
        negative = larger->negative;
        uint64_t borrow = 0;
        for (size_t i = 0; i < length; ++i) {
            uint64_t minuend = limb(larger, i);
            uint64_t subtrahend = limb(smaller, i) + borrow;
            output[i] = (uint32_t)(minuend - subtrahend);
            borrow = minuend < subtrahend;
        }
    }
    Word result = publish(invocation, output, length, negative, 0);
    if (output != inline_output) {
        free(output);
    }
    return result;
}

Word __ash_s0_integer_multiply(void *invocation, Word left, Word right) {
    if (!charge_binary(invocation, left, right, '*')) {
        return 0;
    }
    if (small(left) && small(right)) {
        __int128 product = (__int128)unpack_small(left) * unpack_small(right);
        if (fits_small(product)) {
            return pack_small((int64_t)product);
        }
    }

    struct AshDigits a, b;
    borrow_digits(left, &a);
    borrow_digits(right, &b);
    if (a.count == 0 || b.count == 0) {
        return pack_small(0);
    }
    size_t capacity;
    if (__builtin_add_overflow(a.count, b.count, &capacity)) {
        size_overflow(invocation);
        return 0;
    }
    uint32_t inline_output[4];
    uint32_t *output = capacity <= 4 ? inline_output : scratch(invocation, capacity);
    if (!output) {
        return 0;
    }
    memset(output, 0, capacity * sizeof *output);
    for (size_t i = 0; i < a.count; ++i) {
        uint64_t carry = 0;
        for (size_t j = 0; j < b.count; ++j) {
            uint64_t product = (uint64_t)a.data[i] * b.data[j] + output[i + j] + carry;
            output[i + j] = (uint32_t)product;
            carry = product >> 32;
        }
        output[i + b.count] = (uint32_t)carry;
    }
    Word result = publish(invocation, output, capacity, a.negative != b.negative, 0);
    if (output != inline_output) {
        free(output);
    }
    return result;
}

int __ash_s0_integer_equal(void *invocation, Word left, Word right) {
    if (!charge_binary(invocation, left, right, '=')) {
        return -1;
    }
    if (left == right) {
        return 1;
    }
    if (small(left) || small(right)) {
        return 0;
    }
    struct AshDigits a, b;
    borrow_digits(left, &a);
    borrow_digits(right, &b);
    if (a.negative != b.negative || a.count != b.count) {
        return 0;
    }
    return compare_magnitude(&a, &b) == 0;
}

/* A tagged -1 denotes a negative operand. Zero denotes runtime refusal. */
Word __ash_s0_integer_split256(void *invocation, Word value) {
    size_t width = magnitude_bytes(value);
    size_t work = width > (SIZE_MAX - 1) / 2 ? SIZE_MAX : 2 * width + 1;
    if (!__ash_s0_charge(invocation, work)) {
        return 0;
    }
    if (small(value)) {
        int64_t number = unpack_small(value);
        return pack_small(number < 0 ? -1 : number >> 8);
    }
    struct AshDigits digits;
    borrow_digits(value, &digits);
    if (digits.negative) {
        return pack_small(-1);
    }

    uint32_t inline_output[2];
    uint32_t *output = digits.count <= 2 ? inline_output : scratch(invocation, digits.count);
    if (!output) {
        return 0;
    }
    for (size_t index = 0; index < digits.count; ++index) {
        uint32_t next = (uint32_t)limb(&digits, index + 1);
        output[index] = (digits.data[index] >> 8) | (next << 24);
    }
    Word quotient = publish(invocation, output, digits.count, false, 1);
    if (output != inline_output) {
        free(output);
    }
    return quotient;
}

Word __ash_s0_integer_low_byte(Word value) {
    if (small(value)) {
        return pack_small(unpack_small(value) & UINT8_MAX);
    }
    const struct Integer *integer = (const void *)(uintptr_t)value;
    return pack_small(integer->digits[0] & UINT8_MAX);
}

/* Format a large value for either observation path before publication. */
static char *large_integer_text(void *invocation, Word value, char **owned) {
    struct AshDigits view;
    borrow_digits(value, &view);
    size_t places, work;
    if (__builtin_mul_overflow(view.count, 10, &places)
        || __builtin_add_overflow(places, 2, &places)
        || __builtin_mul_overflow(places, view.count, &work)) {
        size_overflow(invocation);
        return NULL;
    }
    if (!__ash_s0_charge(invocation, work)) {
        return NULL;
    }
    uint32_t *digits = scratch(invocation, view.count);
    if (!digits) {
        return NULL;
    }
    char *text = malloc(places);
    if (!text) {
        free(digits);
        __ash_s0_record_integer(invocation, ASH_STORAGE);
        return NULL;
    }
    memcpy(digits, view.data, view.count * sizeof *digits);
    size_t count = view.count;
    char *end = text + places;
    *--end = '\0';
    while (count != 0) {
        uint64_t remainder = 0;
        for (size_t i = count; i != 0; --i) {
            uint64_t current = (remainder << 32) | digits[i - 1];
            digits[i - 1] = (uint32_t)(current / 10);
            remainder = current % 10;
        }
        *--end = '0' + (char)remainder;
        if (digits[count - 1] == 0) {
            --count;
        }
    }
    if (view.negative) {
        *--end = '-';
    }
    free(digits);
    *owned = text;
    return end;
}

/* Positive means written, zero means stream failure, negative means refusal. */
int __ash_s0_integer_write(void *invocation, FILE *stream, Word value) {
    if (small(value))
        return fprintf(stream, "%" PRId64, unpack_small(value)) >= 0;
    char *owned;
    const char *text = large_integer_text(invocation, value, &owned);
    if (!text)
        return -1;
    int written = fputs(text, stream) >= 0;
    free(owned);
    return written;
}

bool __ash_s0_integer_output(void *invocation, struct AshOutput *output, Word value) {
    const char *first, *end;
    if (small(value)) {
        int64_t number = unpack_small(value);
        char *limit = output->inline_integer + sizeof output->inline_integer;
        char *digits = __ash_s0_unsigned_decimal(
            limit, number < 0 ? (uint64_t)-number : (uint64_t)number);
        if (number < 0)
            *--digits = '-';
        first = digits;
        end = limit;
    } else {
        first = large_integer_text(invocation, value, &output->owned);
        if (!first)
            return false;
        end = __ash_s0_string_end(first);
    }
    output->text = first;
    output->length = (size_t)(end - first);
    output->suffix = " : Int\n";
    return true;
}
