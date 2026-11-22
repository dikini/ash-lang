#include <inttypes.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

_Static_assert(_Generic((int32_t)0, int: 1, default: 0), "int32_t is int");
_Static_assert(_Generic((int8_t)0, signed char: 1, default: 0), "int8_t is signed char");
_Static_assert(_Generic((uint8_t)0, unsigned char: 1, default: 0), "uint8_t is unsigned char");
_Static_assert(_Generic((int16_t)0, short: 1, default: 0), "int16_t is short");
_Static_assert(_Generic((uint16_t)0, unsigned short: 1, default: 0), "uint16_t is unsigned short");
_Static_assert(_Generic((uint32_t)0, unsigned int: 1, default: 0), "uint32_t is unsigned int");
_Static_assert(_Generic((int64_t)0, long: 1, default: 0), "int64_t is long");
_Static_assert(_Generic((uint64_t)0, unsigned long: 1, default: 0), "uint64_t is unsigned long");
_Static_assert(_Generic((intptr_t)0, long: 1, default: 0), "intptr_t is long");
_Static_assert(_Generic((uintptr_t)0, unsigned long: 1, default: 0), "uintptr_t is unsigned long");
_Static_assert(_Generic((ptrdiff_t)0, long: 1, default: 0), "ptrdiff_t is long");
_Static_assert(_Generic((size_t)0, unsigned long: 1, default: 0), "size_t is unsigned long");
_Static_assert((char)-1 < 0, "plain char is signed");
_Static_assert(sizeof(long) == sizeof(long long) && sizeof(long) == 8, "LP64");
_Static_assert(sizeof(float) == 4 && sizeof(double) == 8, "binary format sizes");

long echo_long(long value) { return value; }
long long invert_long_long(long long value) { return -value; }
uint64_t echo_u64(uint64_t value) { return value; }
int32_t mixed(int32_t count, double first, float second) {
    return count + (int32_t)first + (int32_t)second;
}
double echo_double(double value) { return value; }
size_t echo_size(size_t value) { return value; }
int16_t short_minimum(void) { return INT16_MIN; }
int8_t char_minimum(void) { return INT8_MIN; }
int32_t extend_signed(int8_t byte, int16_t word) { return byte + word; }
uint32_t extend_unsigned(uint8_t byte, uint16_t word) { return byte + word; }

#ifdef REFERENCE
static uint32_t bits32(float value) {
    uint32_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

static uint64_t bits64(double value) {
    uint64_t bits;
    memcpy(&bits, &value, sizeof(bits));
    return bits;
}

int main(void) {
    const uint64_t nan_bits = UINT64_C(0x7ff8000000000042);
    double nan_value;
    memcpy(&nan_value, &nan_bits, sizeof(nan_value));
    printf("(%" PRId32 ", %ld, %lld, %" PRIu64 ", %" PRIu64
           ", %" PRIu32 ", %" PRIu64 ", %" PRIu64 ", %" PRIu32 ", %" PRIu64
           ", %zu, %" PRId32 ", %" PRIu32 ", %" PRId32 ")\n",
           mixed(40, 1.0, 1.0f), echo_long(3000000000L),
           invert_long_long(3000000001LL), echo_u64(UINT64_MAX),
           bits64(echo_double(nan_value)), bits32(sinf(-0.0f)), bits64(sin(-0.0)),
           bits64(atan2(-0.0, -1.0)), bits32(sinf(1.0f)), bits64(sin(1.0000000000000002)),
           echo_size(SIZE_MAX - 1), extend_signed(char_minimum(), short_minimum()),
           extend_unsigned(UINT8_MAX, UINT16_MAX), mixed(40, 1.0, 1.0f) + 40);
    return 0;
}
#endif
