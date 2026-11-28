use super::*;

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn parameterized_observation_matches_core() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-{}", std::process::id())),
            PathBuf::from,
        )
        .join("generic-observation");
    fs::create_dir_all(&directory).unwrap();

    let entry = directory.join("generic.ash");
    fs::write(
        &entry,
        r#"type Wrap<A> = Wrapped(A)
type Nest<A> = Tip(A)
    | More(Nest<Wrap<A>>)

type Swap<A, B> = Item(A)
    | Flip(Swap<B, A>)

type Lift<F : Type -> Type, A> = Lifted(F<A>)
type Pair<A, B> = Pair((A, B))
type Holder<F : Type -> Type> = Hold(F<Bool>)
type Outer<A> = Outer(Holder<Pair<A>>)
type Recursive<F : Type -> Type, A> = Inner(Recursive<Pair<A>, Bool>)
    | Payload(F<Int>)

main : Unit -> (Nest<Int>, Wrap<(Int, Bool)>, Swap<Bool, Int>, Lift<Wrap, Int>, Outer<Int>, Recursive<Wrap, Int>)
main () = (More(More(Tip(Wrapped(Wrapped(42))))), Wrapped((1, true)), Flip(Item(5)), Lifted(Wrapped(9)), Outer(Hold(Pair((42, true)))), Inner(Payload(Pair((42, 3)))))
"#,
    )
    .unwrap();
    let compiled = compile(entry);
    let observed = crate::driver::execute(&compiled).unwrap();
    let expected = "(More(More(Tip(Wrapped(Wrapped(42))))), Wrapped(1, true), Flip(Item(5)), Lifted(Wrapped(9)), Outer(Hold(Pair(42, true))), Inner(Payload(Pair(42, 3))))";
    assert_eq!(observed.value_display(), expected);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute_display(&graph).unwrap(), expected);
    let binary = publish(&compiled, directory.join("generic"), &[]);
    let output = command(Command::new(binary).env_clear());
    assert_eq!(
        output.stdout,
        format!("{expected} : {}\n", observed.type_display()).as_bytes()
    );
    assert!(output.stderr.is_empty());
}
