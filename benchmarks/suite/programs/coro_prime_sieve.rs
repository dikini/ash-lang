use std::io::{self, BufWriter, Write};

fn resume(next_candidate: &mut i32, filters: &[i32]) -> i32 {
    loop {
        let candidate = *next_candidate;
        *next_candidate += 1;
        let mut stage = 0;
        while stage < filters.len() && candidate % filters[stage] != 0 {
            stage += 1;
        }
        if stage == filters.len() {
            return candidate;
        }
    }
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let count: usize = args.next().expect("count").parse().expect("integer count");
    assert!(args.next().is_none() && (1..=4000).contains(&count));
    let mut filters = Vec::with_capacity(count);
    let mut next_candidate = 2;
    let mut output = BufWriter::new(io::stdout().lock());
    for _ in 0..count {
        let prime = resume(&mut next_candidate, &filters);
        writeln!(output, "{prime}")?;
        filters.push(prime);
    }
    output.flush()
}
