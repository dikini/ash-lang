import @std.effects.exception (Exception, Outcome, impl IException, syntax catch)

wrap<R : EffectRow> : (Unit -> Int ! {| R}) -> Outcome<Int, Int> ! {| R}
wrap action = (match true {
    true => action ()
    false => perform Exception<Int>.raise (0)
}) catch

value : Unit -> Int
value () = 42

main : Unit -> Outcome<Int, Int>
main () = wrap value
