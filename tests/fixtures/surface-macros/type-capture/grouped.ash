pub syntax bracketed ($annotation:type) of { $value:expr } then $extra:expr => {
    let value : $annotation = $value
    value + $extra
}
