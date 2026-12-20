//! Check actual scoped native address-pair declarations and call marshaling.
import emit_llvm (emit_src, contains)

main : Unit -> Bool
main () = {
    let fgn_src = "no prelude\nimport @builtin.foreign as F\nforeign linear type Authority<S: Scope> : F.Address @ {S}\nforeign type View<S: Scope> : F.Address @ {S}\nforeign library Demo {\n    profile \"x86_64-unknown-linux-gnu\"\n    symbol Acquire<S: Scope> : Unit -> (Authority<S>, View<S>) state {S: Unissued -> Live} {\n        name \"demo_acquire\"\n        callable acquire\n    }\n    symbol Release<S: Scope> : Authority<S> -> Unit state {S: Live -> Closed} {\n        name \"demo_release\"\n        callable release\n    }\n}\nmain : Unit -> Unit\nmain () = scope<S> {\n    let (owner, view) : (Authority<S>, View<S>) = acquire(())\n    release(owner)\n}\n"
    let fgn_ir = emit_src(fgn_src)
    match (contains((fgn_ir, "declare { ptr, ptr } @demo_acquire()")), contains((fgn_ir, "call { ptr, ptr } @demo_acquire()")), contains((fgn_ir, "extractvalue { ptr, ptr }"))) {
        (true, true, true) => true
        _ => false
    }
}
