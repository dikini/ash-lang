import @builtin.compiler.syntax as Syntax

next : Int -> (Int, Syntax.ExpressionFragment)
next state = (state + 1, syntax { 42 })

pub syntax declaration: (capture_step) $( $name:ident ),+ => {
    $(
        pub $name : Unit -> Int
        $name () = $number
    )+
} with {
    $number from 0 step next
}
