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

    let generic = r#"type Wrap<A> = Wrapped(A)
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
"#;
    let expanding_constructor = r#"type Wrap<A> = Wrapped(A)
type Lift<F : Type -> Type, A> = Lifted(F<A>)
type Grow<F : Type -> Type> = Leaf(F<Int>)
    | More(Grow<Lift<F>>)

main : Unit -> Grow<Wrap>
main () = More(Leaf(Lifted(Wrapped(42))))
"#;
    let base_constructor = r#"type Wrap<A> = Wrap(A)
type H<F : Type -> Type, A> = Leaf(F<A>)
    | More(H<H<F>, A>)

main : Unit -> H<Wrap, Int>
main () = Leaf(Wrap(42))
"#;
    let representations = r#"type Wrap<A> = Wrap(A)
type Hold<F : Type -> Type> = Hold(F<Bool>)
type Higher<F : (Type -> Type) -> Type, G : Type -> Type> = Higher(F<G>)
newtype PairView<F : Type -> Type, A> = PairView((F<A>, Bool))
type Observe<F : Type -> Type> = Obs(F<Int>)
main : Unit -> (Higher<Hold, Wrap>, Observe<PairView<Wrap>>)
main () = (Higher(Hold(Wrap(true))), Obs(PairView((Wrap(42), true))))
"#;
    let opaque_phantom = r#"foreign type Opaque : Int
type Phantom<A> = Here
main : Unit -> Phantom<Opaque>
main () = Here
"#;
    let opaque_uninhabited = r#"foreign type Opaque : Int
type Choice = Here
    | Later(Opaque)
main : Unit -> Choice
main () = Here
"#;
    let deep = r#"type Wrap<A> = Wrapped(A)
type Chain<F : Type -> Type> = Done
    | Link(F<Chain<F>>)

build : (Int, Chain<Wrap>) -> Chain<Wrap>
build (n, tail) = match n == 250 {
    true => tail
    false => build(n + 1, Link(Wrapped(tail)))
}

main : Unit -> Chain<Wrap>
main () = build(0, Done)
"#;
    let deep_expected = format!("{}Done{}", "Link(Wrapped(".repeat(250), "))".repeat(250));
    for (name, source, expected) in [
        (
            "generic",
            generic,
            "(More(More(Tip(Wrapped(Wrapped(42))))), Wrapped(1, true), Flip(Item(5)), Lifted(Wrapped(9)), Outer(Hold(Pair(42, true))), Inner(Payload(Pair(42, 3))))",
        ),
        (
            "expanding-constructor",
            expanding_constructor,
            "More(Leaf(Lifted(Wrapped(42))))",
        ),
        ("base-constructor", base_constructor, "Leaf(Wrap(42))"),
        (
            "higher-kind-newtype-representation",
            representations,
            "(Higher(Hold(Wrap(true))), Obs(Wrap(42), true))",
        ),
        ("opaque-phantom", opaque_phantom, "Here"),
        ("opaque-uninhabited", opaque_uninhabited, "Here"),
        ("deep-higher-kind", deep, deep_expected.as_str()),
    ] {
        let entry = directory.join(format!("{name}.ash"));
        fs::write(&entry, source).unwrap();
        let compiled = compile(entry);
        let observed = crate::driver::execute(&compiled).unwrap();
        assert_eq!(observed.value_display(), expected, "{name}");
        let (core, _) = compiled.effect_build_input().unwrap();
        let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(
            execute::execute_display(&graph).unwrap(),
            expected,
            "{name}"
        );
        let binary = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(binary).env_clear());
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", observed.type_display()).as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");
    }
}
