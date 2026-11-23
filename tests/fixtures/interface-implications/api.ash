pub interface Size<A> {
    size : A -> Int
}

pub interface Label<A> {
    label : A -> String
}

pub interface Measure<A> implies Size<A>, Label<A> {
    measure : A -> Int
}

pub impl Size<Int> {
    size value = value + 1
}

pub impl Label<Int> {
    label _ = "integer"
}

pub impl Measure<Int> {
    measure value = value
}

pub use_measure : A -> (Int, Int, String) where Measure<A>
use_measure value = (measure value, size value, label value)

pub use_measure_and_size : A -> Int where Measure<A>, Size<A>
use_measure_and_size value = measure value + size value
