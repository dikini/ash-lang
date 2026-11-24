pub syntax operand_first (with) $effect:type using $runner:expr $body:block => {
    handle ($effect) using ($runner) {
        $body
    }
}
