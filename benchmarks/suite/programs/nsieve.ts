declare const process: { argv: string[] };

function sieve(limit: number): number {
    const flags = new Uint8Array(limit).fill(1);
    let count = 0;
    for (let i = 2; i < limit; ++i) {
        if (flags[i]) {
            ++count;
            for (let j = 2 * i; j < limit; j += i) {
                flags[j] = 0;
            }
        }
    }
    return count;
}

const exponent = Number(process.argv[2]);
if (process.argv.length !== 3 || !Number.isInteger(exponent) || exponent < 2 || exponent > 12) {
    throw new Error("expected exponent 2–12");
}
for (let offset = 0; offset < 3; ++offset) {
    const limit = 10000 << (exponent - offset);
    const count = sieve(limit);
    console.log(`Primes up to ${String(limit).padStart(8)} ${String(count).padStart(8)}`);
}
