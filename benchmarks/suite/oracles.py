"""Independent prime oracles for the retained reference cases."""

import json
from math import isqrt
from pathlib import Path


def primes_below(limit):
    """An odd-only sieve whose first strike is p²."""
    flags = bytearray(b"\x01") * (limit // 2)
    flags[0] = 0
    for prime in range(3, isqrt(limit) + 1, 2):
        if flags[prime // 2]:
            start = (prime * prime) // 2
            count = max(0, (len(flags) - 1 - start) // prime + 1)
            flags[start::prime] = b"\0" * count
    return flags


def nsieve_answer(exponent):
    lines = []
    for offset in range(3):
        limit = 10_000 << (exponent - offset)
        count = 1 + sum(primes_below(limit))
        lines.append(f"Primes up to {limit:8} {count:8}\n")
    return "".join(lines)


def prime_lines(count):
    flags = primes_below(40_000)
    primes = [2, *(2 * index + 1 for index, flag in enumerate(flags) if flag)]
    if count > len(primes):
        raise ValueError(f"no retained oracle for {count} primes")
    return "".join(f"{prime}\n" for prime in primes[:count])


if __name__ == "__main__":
    expected = json.loads(Path(__file__).with_name("nsieve-oracles.json").read_text())
    for exponent, answer in expected.items():
        if nsieve_answer(int(exponent)) != answer:
            raise SystemExit(f"Incorrect nsieve oracle at exponent {exponent}")
    print("Verified nsieve oracles")
