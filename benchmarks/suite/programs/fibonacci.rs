fn fibonacci(n: i32, end: i32) -> i32 {
    if n == end {
        return 0;
    }
    if n + 1 == end {
        return 1;
    }
    fibonacci(n + 1, end) + fibonacci(n + 2, end)
}

fn main() {
    println!("{}", fibonacci(0, 22));
}
