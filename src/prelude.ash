no prelude
import @builtin.integer as Integer

pub interface Add<A> {
    add : (A, A) -> A
}

pub interface Mul<A> {
    mul : (A, A) -> A
}

pub interface Equal<A> {
    equal : (A, A) -> Bool
}

pub impl Add<Int> {
    add pair = Integer.add pair
}

pub impl Mul<Int> {
    mul pair = Integer.mul pair
}

pub impl Equal<Int> {
    equal pair = Integer.equal pair
}

pub syntax infix (addition) $left:expr + $right:expr => {
    add($left, $right)
}
pub syntax infix (multiplication) $left:expr * $right:expr => {
    mul($left, $right)
}
pub syntax infix (equality) $left:expr == $right:expr => {
    equal($left, $right)
}
