//! End-to-end observations for the accepted interface-evidence increment.

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{RunConfiguration, run_path},
    module::ModuleRoots,
    types::Type,
};

static TEMP_IDS: AtomicU64 = AtomicU64::new(0);

struct TempTree(PathBuf);

impl TempTree {
    fn create() -> Self {
        loop {
            let id = TEMP_IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-interface-corpus-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("corpus fixture directory should be creatable: {error}"),
            }
        }
    }

    fn write(&self, relative: &str, text: &str) -> PathBuf {
        let path = self.0.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("corpus fixture parent should be creatable");
        }
        fs::write(&path, text).expect("corpus fixture should be writable");
        path
    }
}

impl Drop for TempTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn observe(entry: &Path, value: &str, ty: Type) {
    let observation = run_path(RunConfiguration {
        entry: entry.to_path_buf(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .expect("the interface corpus program should run");

    assert_eq!(observation.value_display(), value);
    assert_eq!(observation.type_display(), ty.to_string());
    assert_eq!(observation.ty(), &ty);
}

#[test]
fn local_equal_int_observes_true() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n\n",
            "main : Unit -> Bool\n",
            "main () = equal(1, 1)\n",
        ),
    );

    observe(&entry, "true", Type::Bool);
}

#[test]
fn cross_module_constrained_equal_observes_true() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import equality as Equality\n",
            "import equality (impl Equal)\n\n",
            "main : Unit -> Bool\n",
            "main () = Equality.same((1, 1))\n",
        ),
    );
    tree.write(
        "equality.ash",
        concat!(
            "pub interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "pub impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n\n",
            "pub same : (A, A) -> Bool where Equal<A>\n",
            "same pair = equal pair\n",
        ),
    );

    observe(&entry, "true", Type::Bool);
}

#[test]
fn qualified_and_targeted_names_share_explicitly_selected_evidence() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import equality as Complete\n",
            "import equality (equal, impl Equal)\n\n",
            "main : Unit -> (Bool, Bool)\n",
            "main () = (Complete.equal(1, 1), equal(1, 1))\n",
        ),
    );
    tree.write(
        "equality.ash",
        concat!(
            "pub interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "pub impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n",
        ),
    );

    observe(
        &entry,
        "(true, true)",
        Type::Tuple(vec![Type::Bool, Type::Bool].into_boxed_slice()),
    );
}

#[test]
fn one_method_occurrence_does_not_retain_unused_same_typed_evidence() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface Select<A> {\n",
            "first : A -> A\n",
            "second : A -> A\n",
            "}\n\n",
            "impl Select<Int> {\n",
            "first value = value\n\n",
            "second value = 0\n",
            "}\n\n",
            "main : Unit -> Int\n",
            "main () = first 42\n",
        ),
    );

    observe(&entry, "42", Type::Int);
}

#[test]
fn generic_option_evidence_observes_true() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "type Option<A> =\n",
            "None\n",
            "| Some(A)\n\n",
            "interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n\n",
            "impl Equal<Option<A>> where Equal<A> {\n",
            "equal (None, None) = true\n",
            "equal (Some(left), Some(right)) = equal(left, right)\n",
            "equal _ = false\n",
            "}\n\n",
            "main : Unit -> Bool\n",
            "main () = equal(Some(1), Some(1))\n",
        ),
    );

    observe(&entry, "true", Type::Bool);
}

#[test]
fn hidden_carrier_composes_to_forty_two() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import carrier as Carrier\n",
            "import carrier (impl Transform)\n\n",
            "main : Unit -> Int\n",
            "main () = Carrier.read(Carrier.transform(Carrier.make(42)))\n",
        ),
    );
    tree.write(
        "carrier.ash",
        concat!(
            "type Hidden = Hidden(Int)\n\n",
            "pub interface Transform<A> {\n",
            "transform : A -> A\n",
            "}\n\n",
            "pub impl Transform<Hidden> {\n",
            "transform value = value\n",
            "}\n\n",
            "pub make : Int -> Hidden\n",
            "make value = Hidden(value)\n\n",
            "pub read : Hidden -> Int\n",
            "read (Hidden value) = value\n",
        ),
    );

    observe(&entry, "42", Type::Int);
}

#[test]
fn opaque_carrier_uses_public_operations() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "import token as Token\n",
            "import token (impl Equal)\n\n",
            "main : Unit -> Bool\n",
            "main () = Token.equal(Token.make(42), Token.make(42))\n",
        ),
    );
    tree.write(
        "token.ash",
        concat!(
            "pub opaque type Token = Token(Int)\n\n",
            "pub interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "pub impl Equal<Token> {\n",
            "equal (Token(left), Token(right)) = left == right\n",
            "}\n\n",
            "pub make : Int -> Token\n",
            "make value = Token(value)\n",
        ),
    );

    observe(&entry, "true", Type::Bool);
}

#[test]
fn recursive_impl_method_computes_forty_two() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "type Step =\n",
            "End\n",
            "| More(Step)\n\n",
            "interface Countdown<A> {\n",
            "countdown : A -> Int\n",
            "}\n\n",
            "impl Countdown<Step> {\n",
            "countdown End = 42\n",
            "countdown (More rest) = countdown rest\n",
            "}\n\n",
            "main : Unit -> Int\n",
            "main () = countdown(More End)\n",
        ),
    );

    observe(&entry, "42", Type::Int);
}

#[test]
fn mutual_impl_methods_compute_forty_two() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "type Step =\n",
            "End\n",
            "| More(Step)\n\n",
            "interface Countdown<A> {\n",
            "first : A -> Int\n",
            "second : A -> Int\n",
            "}\n\n",
            "impl Countdown<Step> {\n",
            "first End = 42\n",
            "first (More rest) = second rest\n",
            "second value = first value\n",
            "}\n\n",
            "main : Unit -> Int\n",
            "main () = first(More End)\n",
        ),
    );

    observe(&entry, "42", Type::Int);
}

#[test]
fn higher_order_abstract_evidence_observes_true() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n\n",
            "same : A -> ((A -> Bool) @ {support(A)}) where Equal<A>\n",
            "same left = fn(right) {\n",
            "equal(left, right)\n",
            "}\n\n",
            "main : Unit -> Bool\n",
            "main () = same 1 1\n",
        ),
    );

    observe(&entry, "true", Type::Bool);
}

#[test]
fn equational_and_operational_constraints_agree() {
    let tree = TempTree::create();
    let entry = tree.write(
        "entry.ash",
        concat!(
            "interface Equal<A> {\n",
            "equal : (A, A) -> Bool\n",
            "}\n\n",
            "impl Equal<Int> {\n",
            "equal (left, right) = left == right\n",
            "}\n\n",
            "same_equational : (A, A) -> Bool where Equal<A>\n",
            "same_equational pair = equal pair\n\n",
            "fn same_operational(pair : (A, A)) -> Bool where Equal<A> {\n",
            "equal pair\n",
            "}\n\n",
            "main : Unit -> (Bool, Bool)\n",
            "main () = (same_equational (1, 1), same_operational((1, 1)))\n",
        ),
    );

    observe(
        &entry,
        "(true, true)",
        Type::Tuple(vec![Type::Bool, Type::Bool].into_boxed_slice()),
    );
}
