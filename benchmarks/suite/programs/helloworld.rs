fn main() {
    if let Some(name) = std::env::args().nth(1) {
        println!("Hello world {name}!");
    } else {
        println!("Hello world QwQ!");
    }
}
