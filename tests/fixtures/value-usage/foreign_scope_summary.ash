import @builtin.foreign as F
pub foreign linear type Authority<S: Scope> : F.Address @ {S}
main : Unit -> Int
main () = 42
