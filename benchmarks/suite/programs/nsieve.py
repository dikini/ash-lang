import sys


def sieve(limit):
    flags = bytearray(b"\x01") * limit
    count = 0
    for i in range(2, limit):
        if flags[i]:
            count += 1
            for j in range(2 * i, limit, i):
                flags[j] = 0
    del flags
    print(f"Primes up to {limit:8} {count:8}")


if __name__ == "__main__":
    if len(sys.argv) != 2 or not 2 <= (exponent := int(sys.argv[1])) <= 12:
        raise SystemExit("expected exponent 2–12")
    for offset in range(3):
        sieve(10000 << (exponent - offset))
