fn sieve(limit: usize) {
    let mut flags = vec![1_u8; limit];
    let mut count = 0;
    for i in 2..limit {
        if flags[i] != 0 {
            count += 1;
            for j in (2 * i..limit).step_by(i) {
                flags[j] = 0;
            }
        }
    }
    drop(flags);
    println!("Primes up to {limit:8} {count:8}");
}

fn main() {
    let mut args = std::env::args().skip(1);
    let exponent: u32 = args
        .next()
        .expect("exponent")
        .parse()
        .expect("integer exponent");
    assert!(args.next().is_none() && (2..=12).contains(&exponent));
    for offset in 0..3 {
        sieve(10000 << (exponent - offset));
    }
}
