use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{PipelineFailure, RunConfiguration, compile_path, execute},
    lexer::lex,
    module::ModuleRoots,
    parser::{parse, project_module},
    source::SourceFile,
};

static IDS: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new(source: &str) -> Self {
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-foreign-template-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => {
                    fs::write(path.join("entry.ash"), source).unwrap();
                    return Self(path);
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("foreign template fixture: {error}"),
            }
        }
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
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixed_template() -> &'static str {
    let forms = include_str!("../docs/design/macros/fixtures/declarations/forms.ash");
    let start = forms
        .find("pub syntax declaration: (make_foreign)")
        .unwrap();
    let end = forms[start..]
        .find("\npub syntax declaration: (make_identity)")
        .unwrap();
    &forms[start..start + end]
}

fn entry(template: &str) -> String {
    format!("import @builtin.foreign as F\n\n{template}\nmain : Unit -> Int\nmain () = 42\n")
}

fn admits_template(template: &str) {
    let fixture = Fixture::new(&entry(template));
    let program = compile_path(fixture.configuration()).expect("template should be admitted");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn fixed_public_foreign_template_is_admitted() {
    admits_template(fixed_template());
}

#[test]
fn nonpublic_foreign_template_is_admitted() {
    let template = fixed_template().replacen("pub foreign library $L", "foreign library $L", 1);
    assert_ne!(template, fixed_template());
    admits_template(&template);
}

#[test]
fn library_placeholder_is_admitted_with_literal_symbol() {
    for visibility in ["", "pub "] {
        let template = fixed_template().replacen(
            "pub foreign library $L",
            &format!("{visibility}foreign library $L"),
            1,
        );
        admits_template(&template.replacen("symbol $S :", "symbol Make :", 1));
    }
}

#[test]
fn symbol_placeholder_is_admitted_with_literal_library() {
    for visibility in ["", "pub "] {
        let template = fixed_template().replacen(
            "pub foreign library $L",
            &format!("{visibility}foreign library $L"),
            1,
        );
        admits_template(&template.replacen("library $L {", "library Fixture {", 1));
    }
}

#[test]
fn lowercase_foreign_names_remain_invalid() {
    for visibility in ["", "pub "] {
        for (library, symbol) in [("lower", "Make"), ("Fixture", "lower")] {
            let text = format!(
                "{visibility}foreign library {library} {{\n    profile \"x86_64-unknown-linux-gnu\"\n    symbol {symbol} : Unit -> Unit {{ name \"fixture_make\" }}\n}}\n"
            );
            let source = SourceFile::new("lowercase.ash", text).unwrap();
            let tree = parse(lex(&source).unwrap());
            assert!(!tree.parse_diagnostics().is_empty());
            assert!(project_module(&source, &tree).is_err());
        }

        let template = fixed_template().replacen(
            "pub foreign library $L",
            &format!("{visibility}foreign library $L"),
            1,
        );
        for invalid in [
            template.replacen("library $L {", "library lower {", 1),
            template.replacen("symbol $S :", "symbol lower :", 1),
        ] {
            let fixture = Fixture::new(&entry(&invalid));
            let failure =
                compile_path(fixture.configuration()).expect_err("lowercase foreign name");
            assert!(matches!(
                failure.pipeline_failure(),
                Some(PipelineFailure::Syntax(_))
            ));
        }
    }
}

// Declaration invocations are selected through an explicit syntax import.
fn expanded_fixture(source: &str, name: &str) -> Fixture {
    let start = source.find("pub syntax declaration:").unwrap();
    let end = start + source[start..].find("\n}\n").unwrap() + 3;
    let entry = format!(
        "import forms (syntax {name})\n{}{}",
        &source[..start],
        &source[end..]
    );
    let fixture = Fixture::new(&entry);
    fs::write(fixture.0.join("forms.ash"), &source[start..end]).unwrap();
    fixture
}

const QUALIFIED_MACRO_MODULE: &str = r#"import @builtin.foreign as F
pub foreign linear type Authority<S: Scope> : F.Address @ {S}
linear type Ticket = Ticket
pub syntax declaration: (make_identity) $name:ident for $T:type => {
    pub $name : $T -> $T
    $name value = value
}
make_identity answer for Int
pub keep<A> : A -> ((Unit -> A) @ {support(A)})
keep value = fn(()) {
    value
}
main : Unit -> Int
main () = {
    let ticket = Ticket
    let spent = match ticket {
        Ticket => 0
    }
    keep(answer(42))(()) + spent
}
"#;

fn refuses_runtime_syntax_host(failure: &ash::driver::FileFailure) {
    let Some(PipelineFailure::Typing(ash::elaborate::TypeError::Source(diagnostic))) =
        failure.pipeline_failure()
    else {
        panic!("expected Source host-profile refusal: {failure:?}");
    };
    assert_eq!(diagnostic.reason, ash::elaborate::TypeReason::ValueUsage);
    let span = diagnostic.primary.span();
    let source = failure
        .sources()
        .iter()
        .find(|source| source.id() == span.source())
        .unwrap();
    assert_eq!(source.display_path(), "@builtin.compiler.syntax");
    assert_eq!(
        &source.text()[span.range().start() as usize..span.range().end() as usize],
        "perform Ops.capture value"
    );
    let work = failure.compilation_work().unwrap();
    assert!(work.source_checking.unwrap().completed);
    assert!(!work.final_elaboration.unwrap().completed);
    assert!(work.independent_core.is_none());
}

#[test]
fn bare_foreign_scope_summary_retains_its_representation_dependency() {
    let fixture = Fixture::new(include_str!(
        "fixtures/value-usage/foreign_scope_summary.ash"
    ));
    let program = compile_path(fixture.configuration())
        .expect("a foreign Scope representation must retain its own hidden dependency");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn private_factory_foreign_scope_summary_retains_its_representation_dependency() {
    let fixture = Fixture::new(
        "import @builtin.foreign as F\npub foreign linear type Authority<S: Scope> : F.Address @ {S}\nkeep<A> : A -> ((Unit -> A) @ {support(A)})\nkeep value = fn(()) {\n    value\n}\nmain : Unit -> Int\nmain () = 42\n",
    );
    let program = compile_path(fixture.configuration())
        .expect("foreign summary dependencies cannot depend on private factory visibility");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn opaque_import_foreign_scope_summary_retains_its_representation_dependency() {
    let fixture = Fixture::new(
        "import provider as P\nprobe<S: Scope> : P.Authority<S> -> P.Authority<S>\nprobe value = value\nmain : Unit -> Int\nmain () = 42\n",
    );
    fs::write(
        fixture.0.join("provider.ash"),
        "import @builtin.foreign as F\npub foreign linear type Authority<S: Scope> : F.Address @ {S}\n",
    )
    .unwrap();
    let program = compile_path(fixture.configuration())
        .expect("an opaque import must carry its defining hidden representation facts");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn public_factory_keeps_the_qualified_foreign_scope_no_macro_baseline() {
    // Public terms can also retain Address. The bare/private controls above
    // require the representation itself to supply that dependency root.
    let start = QUALIFIED_MACRO_MODULE
        .find("pub syntax declaration:")
        .unwrap();
    let end = start + QUALIFIED_MACRO_MODULE[start..].find("\n}\n").unwrap() + 3;
    let source = format!(
        "{}{}",
        &QUALIFIED_MACRO_MODULE[..start],
        &QUALIFIED_MACRO_MODULE[end..]
    )
    .replace(
        "make_identity answer for Int",
        "answer : Int -> Int\nanswer value = value",
    );
    let fixture = Fixture::new(&source);
    let program = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn opaque_newtype_summary_retains_the_same_representation_dependency() {
    for declaration in [
        "pub newtype Shell = Shell(F.Address)",
        "pub opaque newtype Shell = Shell(F.Address)",
        "pub opaque newtype Shell = Shell(Int)",
    ] {
        let fixture = Fixture::new(&format!(
            "import @builtin.foreign as F\n{declaration}\nmain : Unit -> Int\nmain () = 42\n"
        ));
        let program = compile_path(fixture.configuration()).unwrap();
        assert_eq!(execute(&program).unwrap().value_display(), "42");
    }
}

#[test]
fn foreign_erasure_authentication_retains_the_macro_coordinate_context_boundary() {
    let fixture = expanded_fixture(QUALIFIED_MACRO_MODULE, "make_identity");
    let failure = compile_path(fixture.configuration())
        .expect_err("raw coordinate reconstruction has no selected syntax context");
    let Some(PipelineFailure::Typing(ash::elaborate::TypeError::Source(diagnostic))) =
        failure.pipeline_failure()
    else {
        panic!("{failure:?}")
    };
    assert_eq!(diagnostic.reason, ash::elaborate::TypeReason::ValueUsage);
    let span = diagnostic.primary.span();
    let source = failure
        .sources()
        .iter()
        .find(|source| source.id() == span.source())
        .unwrap();
    assert_eq!(
        &source.text()[span.range().start() as usize..span.range().end() as usize],
        "pub foreign linear type Authority<S: Scope> : F.Address @ {S}"
    );
    assert!(
        !failure
            .compilation_work()
            .unwrap()
            .source_checking
            .unwrap()
            .completed
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none()
    );
    // Keep the exact import and foreign declaration; replacing only invocation
    // syntax admits the source coordinates and reaches the separate host limit.
    let entry = fs::read_to_string(fixture.0.join("entry.ash"))
        .unwrap()
        .replace(
            "make_identity answer for Int",
            "answer : Int -> Int\nanswer value = value",
        );
    fs::write(fixture.0.join("entry.ash"), entry).unwrap();
    let failure = compile_path(fixture.configuration())
        .expect_err("private Syntax host is still in the runtime graph");
    refuses_runtime_syntax_host(&failure);
}

#[test]
fn declaration_expansion_does_not_erase_a_written_empty_capture_bound() {
    let source = QUALIFIED_MACRO_MODULE
        .replace(
            "pub foreign linear type Authority<S: Scope> : F.Address @ {S}\n",
            "",
        )
        .replace("A -> ((Unit -> A) @ {support(A)})", "A -> (Unit -> A)");
    let fixture = expanded_fixture(&source, "make_identity");
    let failure = compile_path(fixture.configuration())
        .expect_err("macro expansion cannot widen a written empty support bound");
    assert!(
        matches!(
            failure.pipeline_failure(),
            Some(PipelineFailure::Typing(ash::elaborate::TypeError::Source(diagnostic)))
                if diagnostic.reason == ash::elaborate::TypeReason::ValueUsage
        ),
        "{failure:?}"
    );
    let Some(PipelineFailure::Typing(ash::elaborate::TypeError::Source(diagnostic))) =
        failure.pipeline_failure()
    else {
        unreachable!()
    };
    let span = diagnostic.primary.span();
    let source = failure
        .sources()
        .iter()
        .find(|source| source.id() == span.source())
        .unwrap();
    assert!(source.display_path().ends_with("entry.ash"));
    assert!(
        (source.text().find("keep<A>").unwrap()..source.text().find("\nmain :").unwrap())
            .contains(&(span.range().start() as usize))
    );
    assert!(
        failure
            .compilation_work()
            .unwrap()
            .final_elaboration
            .is_none()
    );
}

#[test]
fn generated_two_formal_tie_keeps_foreign_ordering_and_reaches_independent_core() {
    let fixture = expanded_fixture(
        r#"import @builtin.foreign as F
foreign library Native {
    profile "x86_64-unknown-linux-gnu"
    symbol Idle : Unit -> Unit { name "fixture_idle" }
}
pub syntax declaration: (emit) $name:ident => {
    pub $name<A, B> : (A, B) -> A
    $name (left, right) = left
}
emit pick
main : Unit -> Int
main () = pick((42, true))
"#,
        "emit",
    );
    let program = compile_path(fixture.configuration()).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "42");
}

#[test]
fn generated_two_formal_capture_contract_reaches_the_runtime_host_boundary() {
    let fixture = expanded_fixture(
        r#"import @builtin.foreign as F
foreign library Native {
    profile "x86_64-unknown-linux-gnu"
    symbol Idle : Unit -> Unit { name "fixture_idle" }
}
pub syntax declaration: (emit) $name:ident => {
    pub $name<A, B> : (A, B) -> ((Unit -> A) @ {support(A)})
    $name (left, right) = fn(()) {
        left
    }
}
emit recall
main : Unit -> Int
main () = recall((42, true))(())
"#,
        "emit",
    );
    let failure = compile_path(fixture.configuration())
        .expect_err("checked generic macro output retains the private runtime host boundary");
    refuses_runtime_syntax_host(&failure);
}

#[test]
fn generated_scope_input_and_support_projection_reach_the_runtime_host_boundary() {
    let fixture = expanded_fixture(
        r#"pub syntax declaration: (emit) $name:ident => {
    pub $name<S : Scope, A> : (Unit @ {S}, A) -> ((Unit -> A) @ {support(A)})
    $name (witness, value) = fn(()) {
        value
    }
}
emit recall
main : Unit -> Int
main () = 42
"#,
        "emit",
    );
    let failure = compile_path(fixture.configuration()).expect_err(
        "generated Scope and Type metadata pass Source checking before the host boundary",
    );
    refuses_runtime_syntax_host(&failure);
}
