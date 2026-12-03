/* Scalar boundaries use exact bit lanes. Arithmetic itself is emitted in LLVM. */

#include <inttypes.h>
#include <locale.h>
#include <string.h>

typedef AshWord Word;

struct ScalarResult {
    Word bits;
    Word tag;
};

struct ScalarResult __ash_s0_scalar_construct(Word integer, int width, int is_signed) {
    struct AshDigits digits;
    __ash_s0_integer_borrow_digits(integer, &digits);
    if (digits.count > 2)
        return (struct ScalarResult){0, 1};

    Word magnitude = digits.count == 0 ? 0 : digits.data[0];
    if (digits.count == 2)
        magnitude |= (Word)digits.data[1] << 32;

    if (is_signed) {
        Word boundary = UINT64_C(1) << (width - 1);
        if (magnitude > boundary || (!digits.negative && magnitude == boundary))
            return (struct ScalarResult){0, 1};
    } else if (digits.negative || (width < 64 && magnitude >= (UINT64_C(1) << width))) {
        return (struct ScalarResult){0, 1};
    }
    return (struct ScalarResult){digits.negative ? -magnitude : magnitude, 0};
}

Word __ash_s0_scalar_inspect(void *invocation, Word bits, int is_signed) {
    bool negative = is_signed && (bits >> 63) != 0;
    Word magnitude = negative ? -bits : bits;
    uint32_t digits[2] = {(uint32_t)magnitude, (uint32_t)(magnitude >> 32)};
    return __ash_s0_integer_publish(invocation, digits, 2, negative, 0);
}

/* Rust's shortest display chooses the upper decimal on an exact midpoint.
 * libc rounds even. Test the midpoint from the exact binary significand.
 */
static bool decimal_midpoint(Word magnitude, unsigned mantissa, unsigned exp_bits,
                             int decimal_power) {
    Word significand = magnitude & ((UINT64_C(1) << mantissa) - 1);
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

static bool matches_float(const char *decimal, double value, bool binary32) {
    double parsed = binary32 ? strtof(decimal, NULL) : strtod(decimal, NULL);
    return parsed == value;
}

/* Move to the adjacent decimal at the same significant-digit count. */
static bool adjacent_decimal(const char *decimal, int step, char *output, size_t capacity) {
    const char *exp = strchr(decimal, 'e');
    unsigned precision = 0;
    Word coefficient = 0;
    Word limit = 1;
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

static int write_float(FILE *stream, Word bits, bool binary32) {
    unsigned mantissa = binary32 ? 23 : 52;
    unsigned exponent_bits = binary32 ? 8 : 11;
    bool negative = (bits >> (mantissa + exponent_bits)) != 0;
    Word fraction_mask = (UINT64_C(1) << mantissa) - 1;
    Word exponent_mask = (UINT64_C(1) << exponent_bits) - 1;
    Word magnitude = bits & ((UINT64_C(1) << (mantissa + exponent_bits)) - 1);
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
        if (matches_float(buffer, value, binary32)) {
            int exponent = (int)strtol(strchr(buffer, 'e') + 1, NULL, 10);
            if (decimal_midpoint(magnitude, mantissa, exponent_bits, exponent - (int)precision + 1)
                && strtold(buffer, NULL) < (long double)value
                && adjacent_decimal(buffer, 1, neighbor, sizeof neighbor)
                && matches_float(neighbor, value, binary32))
                memcpy(buffer, neighbor, sizeof buffer);
            break;
        }
        /* Near a binary power the rounding interval can be asymmetric.
         * The closest decimal can miss its shorter side.
         */
        if ((adjacent_decimal(buffer, 1, neighbor, sizeof neighbor)
             && matches_float(neighbor, value, binary32))
            || (adjacent_decimal(buffer, -1, neighbor, sizeof neighbor)
                && matches_float(neighbor, value, binary32))) {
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

int __ash_s0_scalar_write(FILE *stream, Word bits, int width, int is_signed, int floating) {
    if (floating) {
        /* Decimal rounding is independent of the program's C environment. */
        locale_t numeric = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
        if (numeric == (locale_t)0)
            return 0;
        locale_t previous = uselocale(numeric);
        if (previous == (locale_t)0) {
            freelocale(numeric);
            return 0;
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
        int written = write_float(stream, bits, width == 32);
        __asm__ volatile("fldenv %0" :: "m"(x87) : "memory");
        __asm__ volatile("ldmxcsr %0" :: "m"(simd) : "memory");
        uselocale(previous);
        freelocale(numeric);
        return written;
    }
    if (is_signed)
        return fprintf(stream, "%" PRId64, (int64_t)bits) >= 0;
    return fprintf(stream, "%" PRIu64, bits) >= 0;
}
