pub syntax add_boolean $value:expr => {
    add_int $value true
}

pub syntax add_one $value:expr => {
    $value + 1
}

pub syntax identity $value:expr => {
    $value
}

add_int : Int -> Int -> Int
add_int left right = left + right
