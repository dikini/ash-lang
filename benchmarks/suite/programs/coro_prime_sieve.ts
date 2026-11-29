declare const process: { argv: string[]; stdout: { write(text: string): boolean } };

type Producer = { nextCandidate: number };

function resume(producer: Producer, filters: Int32Array, active: number): number {
    for (;;) {
        const candidate = producer.nextCandidate++;
        let stage = 0;
        while (stage < active && candidate % filters[stage] !== 0) {
            ++stage;
        }
        if (stage === active) {
            return candidate;
        }
    }
}

const count = Number(process.argv[2]);
if (process.argv.length !== 3 || !Number.isInteger(count) || count < 1 || count > 4000) {
    throw new Error("expected a prime count between 1 and 4000");
}
const producer: Producer = { nextCandidate: 2 };
const filters = new Int32Array(count);
let output = "";
for (let active = 0; active < count; ++active) {
    const prime = resume(producer, filters, active);
    output += `${prime}\n`;
    filters[active] = prime;
}
process.stdout.write(output);
