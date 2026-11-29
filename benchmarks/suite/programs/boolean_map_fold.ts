type Flags = [boolean, Flags] | null;

function append(left: Flags, right: Flags): Flags {
    if (left === null) {
        return right;
    }
    const [value, rest] = left;
    return [value, append(rest, right)];
}

function mapList(f: (value: boolean) => boolean, values: Flags): Flags {
    if (values === null) {
        return null;
    }
    const [value, rest] = values;
    return [f(value), mapList(f, rest)];
}

function fold(f: (total: boolean, value: boolean) => boolean, total: boolean, values: Flags): boolean {
    if (values === null) {
        return total;
    }
    const [value, rest] = values;
    return fold(f, f(total, value), rest);
}

const pair: Flags = [true, [false, null]];
const four = append(pair, pair);
const eight = append(four, four);
const sixteen = append(eight, eight);
const thirtyTwo = append(sixteen, sixteen);
const sixtyFour = append(thirtyTwo, thirtyTwo);
const oneTwentyEight = append(sixtyFour, sixtyFour);
const twoFiftySix = append(oneTwentyEight, oneTwentyEight);
const tail = append(oneTwentyEight, sixteen);
const values = append(twoFiftySix, tail);
const transformed = mapList(value => !value, values);
console.log(fold((total, value) => total !== value, false, transformed));
