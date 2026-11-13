//! General nominal usage through the public source pipeline.

use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{RunConfiguration, compile_path, execute},
    module::ModuleRoots,
};

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("ash-value-usage-{}-{id}", std::process::id()));
        fs::create_dir(&root).unwrap();
        Self(root)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0.join(name), text).unwrap();
    }

    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
        }
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn imported_linear_state_threads_successors_through_an_interface() {
    let fixture = Fixture::new();
    fixture.write("state.ash", include_str!("fixtures/value-usage/state.ash"));
    fixture.write("entry.ash", include_str!("fixtures/value-usage/entry.ash"));
    let program =
        compile_path(fixture.configuration()).expect("the linear successor program checks");
    assert_eq!(execute(&program).unwrap().value_display(), "21");
}

#[test]
fn linear_state_cannot_be_used_twice() {
    let fixture = Fixture::new();
    fixture.write("entry.ash", concat!(
        "linear type Ticket = Ticket(Int)\n",
        "consume : Ticket -> Int\nconsume ticket = match ticket {\n    Ticket(n) => n\n}\n",
        "main : Unit -> Int\nmain () = {\n    let ticket = Ticket(10)\n    consume(ticket) + consume(ticket)\n}\n",
    ));
    let failure =
        compile_path(fixture.configuration()).expect_err("a linear binding cannot duplicate");
    assert!(format!("{failure:?}").contains("Usage"), "{failure:?}");
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "usage must reject before publication"
    );
}

fn rejects_usage(source: &str) {
    let fixture = Fixture::new();
    fixture.write("entry.ash", source);
    let failure =
        compile_path(fixture.configuration()).expect_err("the usage contract must reject");
    assert!(format!("{failure:?}").contains("Usage"), "{failure:?}");
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none(),
        "usage must reject before publication"
    );
}

#[test]
fn normal_paths_enforce_drop_copy_capture_and_instantiation() {
    for source in [
        "linear type T = T(Int)\nmain : Unit -> Int\nmain () = {\n let value = T(1)\n 0\n }\n",
        "linear type T = T(Int)\nf : (T, Bool) -> Int\nf (value, flag) = match flag {\n true => match value {\n T(n) => n\n }\n false => 0\n }\nmain : Unit -> Int\nmain () = f(T(1), true)\n",
        "affine type T = T(Int)\nuse : T -> Int\nuse value = match value {\n T(n) => n\n }\nmain : Unit -> Int\nmain () = {\n let value = T(1)\n use(value) + use(value)\n }\n",
        "linear type T = T(Int)\ntype Wrapper = Wrapper(T)\nmain : Unit -> Int\nmain () = 0\n",
        "linear type T = T(Int)\nuse : T -> Int\nuse value = match value {\n T(n) => n\n }\nmain : Unit -> Int\nmain () = {\n let value = T(1)\n let callback : Unit -> Int = fn(ignored) {\n use(value)\n }\n callback(())\n }\n",
        "linear type T = T(Int)\nidentity<A> : A -> A\nidentity value = value\nmain : Unit -> Int\nmain () = match identity(T(1)) {\n T(n) => n\n }\n",
        "linear newtype T = T(Int)\nmain : Unit -> Int\nmain () = {\n let value = T(1)\n match (value, ()) {\n (_, ()) => 0\n }\n }\n",
        "linear type T = T(Int)\ntype Box<A> = Box(A)\nignore<A> : (A, Unit) -> Int\nignore (value, ignored) = 0\nmain : Unit -> Int\nmain () = ignore(Box(T(1)), ())\n",
        "linear type T = T(Int)\ntype Box<A> = Box(A)\neffect E<A> {\nask : Unit -> Unit\n}\nignore : (Unit -> Int ! {E<Box<T>>}) -> Int\nignore callback = 1\nmain : Unit -> Int\nmain () = 0\n",
        "linear type T = T(Int)\ninterface Finish<A> {\nfinish : A -> Unit\n}\nimpl Finish<T> {\nfinish value = match value {\nT(n) => ()\n}\n}\nmain : Unit -> Int\nmain () = 0\n",
        "import @builtin.regions as Region\nlinear type T = T(Int)\nmain : Unit -> Int\nmain () = region<R> r {\nusing r {\nmatch T(1) {\nT(n) => n\n}\n}\n}\n",
    ] {
        rejects_usage(source);
    }
}

#[test]
fn affine_drop_linear_branch_and_explicit_newtype_settlement_work() {
    for (source, answer) in [
        (
            "affine type T = T(Int)\nmain : Unit -> Int\nmain () = {\n let unused = T(1)\n 3\n }\n",
            "3",
        ),
        (
            "linear type T = T(Int)\nf : (T, Bool) -> Int\nf (value, flag) = match flag {\n true => match value {\n T(n) => n\n }\n false => match value {\n T(n) => n + 1\n }\n }\nmain : Unit -> Int\nmain () = f(T(4), false)\n",
            "5",
        ),
        (
            "linear newtype T = T(Int)\nmain : Unit -> Int\nmain () = match T(7) {\n T(n) => n\n }\n",
            "7",
        ),
    ] {
        let fixture = Fixture::new();
        fixture.write("entry.ash", source);
        let program =
            compile_path(fixture.configuration()).expect("one use on every normal path checks");
        assert_eq!(execute(&program).unwrap().value_display(), answer);
    }
}

#[test]
fn legacy_handler_in_an_imported_unrestricted_helper_is_fenced() {
    let fixture = Fixture::new();
    fixture.write("helper.ash", "effect Ask {\n ask : Unit -> Int\n }\npub run : Unit -> Int\nrun () = handle (perform Ask.ask ()) with Ask {\n ask ignored => {\n let dropped = discard\n 4\n }\n }\n");
    fixture.write("entry.ash", "import helper (run)\nlinear type T = T(Int)\nmain : Unit -> Int\nmain () = {\n let value = T(1)\n let answer = run(())\n match value {\n T(n) => n + answer\n }\n }\n");
    let failure = compile_path(fixture.configuration())
        .expect_err("latent imported control cannot cross restricted state");
    assert!(format!("{failure:?}").contains("Usage"), "{failure:?}");
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .independent_core
            .is_none(),
        "source composition must precede independent Core"
    );
}

#[test]
fn opaque_import_demands_reject_before_module_publication() {
    for expression in [
        "0",
        "{\nlet done = settle(value)\nlet twice = settle(value)\n0\n}",
    ] {
        let fixture = Fixture::new();
        fixture.write("state.ash", include_str!("fixtures/value-usage/state.ash"));
        fixture.write("entry.ash", &format!("import state (start, settle)\nmain : Unit -> Int\nmain () = {{\nlet value = start(())\n{expression}\n}}\n"));
        let error = compile_path(fixture.configuration()).unwrap_err();
        assert!(format!("{error:?}").contains("Usage"), "{error:?}");
        assert!(
            error
                .compilation_work()
                .unwrap()
                .final_elaboration
                .is_none()
        );
    }
}

#[test]
fn contextual_modifier_names_remain_ordinary_functions() {
    let fixture = Fixture::new();
    fixture.write("entry.ash", "linear : Int -> Int\nlinear value = value + 1\naffine : Int -> Int\naffine value = linear(value)\nmain : Unit -> Int\nmain () = affine(20)\n");
    let checked = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&checked).unwrap().value_display(), "21");
}

#[test]
fn explicit_owner_access_successors_use_ordinary_nominal_functions() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        r#"linear type Owner = Owner(Int)
linear type Access = Access(Int)
open : Owner -> Access
open owner = match owner {
    Owner(n) => Access(n)
}
read : Access -> (Access, Int)
read access = match access {
    Access(n) => (Access(n), n)
}
close : Access -> Owner
close access = match access {
    Access(n) => Owner(n)
}
settle : Owner -> Unit
settle owner = match owner {
    Owner(n) => ()
}
main : Unit -> Int
main () = {
    let access = open(Owner(21))
    let (next, answer) = read(access)
    let owner = close(next)
    let done = settle(owner)
    answer
}
"#,
    );
    let checked = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&checked).unwrap().value_display(), "21");
}

#[test]
fn unrestricted_resource_interface_actuals_keep_existing_admission() {
    let fixture = Fixture::new();
    fixture.write(
        "entry.ash",
        r#"import @builtin.generic_cell as Cell
interface Observe<A> {
    observe : A -> Int
}
impl<R> Observe<Cell.Cell<R,Int>> {
    observe value = 21
}
main : Unit -> Int
main () = 21
"#,
    );
    let checked = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&checked).unwrap().value_display(), "21");
}
