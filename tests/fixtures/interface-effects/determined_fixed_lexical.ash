import fixed_choice (choose)
import @std.effects.exception (Exception, IException, raise)

interface Convert<From, To> where From -> To {
    convert : From -> To
}

newtype Alt = Alt(Int)

impl IException<Alt -> Int, Alt, Int> {
    raise (catch, value) = catch value
}

integer : Int -> Int
integer value = value

alternative : Alt -> Int
alternative (Alt(value)) = value

run<E> : (E -> Int) -> ((E -> Int, Alt -> Int, Int -> Int) -> Int) -> Int
run catch body = body (catch, alternative, integer)

main : Unit -> Int
main () = {
    newtype Seed = Seed(Unit)
    newtype Token = Token(Int)

    with Convert<Seed, Token> {
        convert _ = Token(1)
    }
    with IException<Token -> Int, Token, Int> {
        raise (catch, value) = catch value
    }
    let on_token : Token -> Int = fn (_) {
        41
    }
    handle (Exception<Token>, Exception<Alt>) using (run on_token) {
        choose (true, convert (Seed(())), Alt(42))
    }
}
