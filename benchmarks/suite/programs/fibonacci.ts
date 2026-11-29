function fibonacci(n: number, end: number): number {
    if (n === end) {
        return 0;
    }
    if (n + 1 === end) {
        return 1;
    }
    return fibonacci(n + 1, end) + fibonacci(n + 2, end);
}

console.log(fibonacci(0, 22));
