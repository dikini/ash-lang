import @builtin.foreign as F

pub foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Make : Unit -> F.Address { name "fixture_make" callable make }
    symbol Fail : Unit -> F.Address { name "fixture_fail" callable fail }
    symbol Echo : F.Address -> F.Address { name "fixture_echo" callable echo }
    symbol Release : F.Address -> Unit { name "fixture_release" callable release }
    symbol Pair : (F.Address, Bytes) -> F.Address { name "fixture_pair" callable pair }
    symbol EchoBytes : Bytes -> F.Address { name "fixture_echo_bytes" callable echo_bytes }
}
