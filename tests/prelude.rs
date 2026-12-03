use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{FileFailure, Observation, RunConfiguration, run_path},
    module::ModuleRoots,
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Tree(PathBuf);

impl Tree {
    fn new() -> Self {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("ash-prelude-{}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) {
        fs::write(self.0.join(name), source).unwrap();
    }

    fn run(&self, source: &str) -> Result<Observation, FileFailure> {
        self.write("main.ash", source);
        run_path(RunConfiguration {
            entry: self.0.join("main.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn implicit_and_explicit_preludes_use_the_same_operators() {
    let tree = Tree::new();
    let body =
        "main : Unit -> (Bool, Int)\nmain () = (2 + 3 * 4 == 14, 9223372036854775808 * 2 + 1)\n";
    let imports = "import @ash.prelude (syntax addition, syntax multiplication, syntax equality, impl Add, impl Mul, impl Equal)\n";
    for header in [
        String::new(),
        imports.into(),
        format!("no prelude\n{imports}"),
    ] {
        let result = tree.run(&format!("{header}{body}")).unwrap();
        assert_eq!(result.value_display(), "(true, 18446744073709551617)");
        assert_eq!(result.type_display(), "(Bool, Int)");
    }
}

#[test]
fn opted_out_modules_select_syntax_and_evidence_independently() {
    let tree = Tree::new();
    tree.write("plain.ash", "no prelude\nimport @ash.prelude (syntax addition, impl Add)\npub answer : Unit -> Int\nanswer () = 40 + 1\n");
    tree.write(
        "defaults.ash",
        "pub double : Int -> Int\ndouble value = 2 * value\n",
    );
    let entry = "import plain as Plain\nimport defaults as Defaults\nmain : Unit -> Int\nmain () = Defaults.double(Plain.answer(())) + 1\n";
    assert_eq!(tree.run(entry).unwrap().value_display(), "83");
    assert_eq!(
        tree.run(&format!("no prelude\n{entry}"))
            .unwrap_err()
            .reason_code(),
        "parse.missing-operator-syntax"
    );
    let missing =
        "no prelude\nimport @ash.prelude (syntax addition)\nmain : Unit -> Int\nmain () = 1 + 2\n";
    assert!(tree.run(missing).unwrap_err().is_source_rejection());
}

#[test]
fn operators_use_generic_and_caller_defined_evidence_without_importing_method_names() {
    let tree = Tree::new();
    let source = "import @ash.prelude (Add, add as add_box)\n\
        type Box = Box(Int)\n\
        impl Add<Box> {\n    add_box (Box(left), Box(right)) = Box(left + right)\n}\n\
        combine<A> : (A, A) -> A where Add<A>\ncombine (left, right) = left + right\n\
        add : Int -> Int\nadd value = value * 2\n\
        main : Unit -> (Box, Int)\nmain () = (combine(Box(20), Box(22)), add(21))\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "(Box(42), 42)");
}

#[test]
fn selected_operator_is_hygienic_across_a_template_and_its_splice() {
    let tree = Tree::new();
    tree.write(
        "alternate.ash",
        "no prelude\npub syntax infix (choose_left) $left:expr + $right:expr => {\n    $left\n}\n",
    );
    tree.write(
        "macros.ash",
        "pub syntax combine $operand:expr => {\n    (20 + 22, $operand)\n}\n",
    );
    let source = "no prelude\nimport alternate (syntax choose_left)\nimport macros (syntax combine)\nimport @ash.prelude (impl Add)\nmain : Unit -> (Int, Int)\nmain () = combine (40 + 2)\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "(42, 40)");
    let without_evidence = source.replace("import @ash.prelude (impl Add)\n", "");
    assert!(
        tree.run(&without_evidence)
            .unwrap_err()
            .is_source_rejection()
    );
}

#[test]
fn distinct_operator_bindings_conflict_even_when_unused() {
    let tree = Tree::new();
    tree.write(
        "alternate.ash",
        "no prelude\npub syntax infix (choose_left) $left:expr + $right:expr => {\n    $left\n}\n",
    );
    let explicit = "import @ash.prelude (syntax addition)\n";
    let alternate = "import alternate (syntax choose_left)\n";
    for imports in [
        alternate.into(),
        format!("{explicit}{alternate}"),
        format!("{alternate}{explicit}"),
    ] {
        let failure = tree
            .run(&format!("{imports}main : Unit -> Int\nmain () = 42\n"))
            .unwrap_err();
        assert_eq!(failure.reason_code(), "resolve.import-conflict");
    }
}

#[test]
fn duplicate_written_operator_selectors_conflict() {
    let tree = Tree::new();
    let source = "import @ash.prelude (syntax addition)\nimport @ash.prelude (syntax addition as other)\nmain : Unit -> Int\nmain () = 42\n";
    let failure = tree.run(source).unwrap_err();
    assert_eq!(failure.reason_code(), "resolve.import-conflict");
}

#[test]
fn equality_chains_keep_the_parser_diagnostic() {
    let tree = Tree::new();
    let failure = tree
        .run("main : Unit -> Bool\nmain () = 1 == 1 == 1\n")
        .unwrap_err();
    assert_eq!(failure.reason_code(), "parse.repeated-equality");
}

#[test]
fn quotations_keep_literal_and_spliced_operator_bindings() {
    let tree = Tree::new();
    tree.write(
        "alternate.ash",
        "no prelude\npub syntax infix (choose_left) $left:expr + $right:expr => {\n    $left\n}\n",
    );
    tree.write("quoted.ash", r#"import @builtin.compiler.syntax as Syntax
pub syntax combine $operand:expr => using combine_body

combine_body : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
combine_body input = {
    let origin = Syntax.invocation_origin(input)
    match Syntax.capture(input, 0) {
        Syntax.Captured(Syntax.ExpressionCapture(operand)) => {
            let fragment = syntax { (20 + 22, $operand) }
            Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.ExpressionNode(fragment, origin), Syntax.NoNodes)))
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("missing operand", origin, Syntax.NoOrigins))
    }
}
"#);
    let source = "no prelude\nimport alternate (syntax choose_left)\nimport quoted (syntax combine)\nimport @ash.prelude (impl Add)\nmain : Unit -> (Int, Int)\nmain () = combine (40 + 2)\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "(42, 40)");
}

#[test]
fn one_prelude_is_checked_across_explicit_and_implicit_routes() {
    let tree = Tree::new();
    tree.write(
        "sibling.ash",
        "pub answer : Int -> Int\nanswer x = x * 21\n",
    );
    let source = "import sibling as Sibling\nimport @ash.prelude (syntax addition, impl Add)\nmain : Unit -> Int\nmain () = Sibling.answer(2) + true\n";
    let failure = tree.run(source).unwrap_err();
    assert!(failure.is_source_rejection());
    assert_eq!(
        failure
            .sources()
            .iter()
            .filter(|source| source.display_path() == "@ash.prelude")
            .count(),
        1
    );
    assert_eq!(
        failure
            .sources()
            .iter()
            .filter(|source| source.display_path() == "@builtin.integer")
            .count(),
        1
    );
}

#[test]
fn custom_infix_declarations_keep_fixed_grouping() {
    let tree = Tree::new();
    tree.write("alternate.ash", "no prelude\npub syntax infix (difference) $left:expr + $right:expr => {\n    match $left {\n        true => $right\n        false => true\n    }\n}\n");
    let source = "no prelude\nimport alternate (syntax difference)\nmain : Unit -> Bool\nmain () = false + true + false\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "false");
}

#[test]
fn infix_templates_accept_operands_containing_a_quote() {
    let tree = Tree::new();
    let source = "import @builtin.compiler.syntax as Syntax\nignore : Syntax.ExpressionFragment -> Int\nignore fragment = 41\nunreached : Unit -> Int\nunreached () = ignore(syntax { 9 }) + 1\nmain : Unit -> Int\nmain () = 42\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "42");
    tree.write("alternate.ash", "no prelude\npub syntax infix (choose_right) $left:expr + $right:expr => {\n    $right\n}\n");
    let source = "no prelude\nimport alternate (syntax choose_right)\nmain : Unit -> Int\nmain () = (syntax { 9 }) + 42\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "42");
}

#[test]
fn executable_quote_escapes_require_selected_operators() {
    let tree = Tree::new();
    let source = "no prelude\nimport @builtin.compiler.syntax as Syntax\nquoted : Unit -> Syntax.ExpressionFragment\nquoted () = syntax { ${match 1 == 2 {\n    true => syntax { 42 }\n    false => syntax { 0 }\n}} }\nmain : Unit -> Int\nmain () = 42\n";
    assert_eq!(
        tree.run(source).unwrap_err().reason_code(),
        "parse.missing-operator-syntax"
    );
}

#[test]
fn an_infix_splice_in_a_declaration_template_keeps_the_operand() {
    let tree = Tree::new();
    tree.write("forms.ash", "pub syntax declaration: (emit) $name:ident yields $body:expr => {\n    $name : Unit -> Int\n    $name () = $body + 1\n}\n");
    let source = "import forms (syntax emit)\nemit answer yields 41\nmain : Unit -> Int\nmain () = answer(())\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "42");
}

#[test]
fn declaration_generator_seed_can_use_standard_arithmetic() {
    let tree = Tree::new();
    tree.write(
        "forms.ash",
        r#"import @builtin.compiler.syntax as Syntax

next : Int -> (Int, Syntax.ExpressionFragment)
next state = (state, syntax { 42 })

pub syntax declaration: (capture_step) $( $name:ident ),+ => {
    $(
        pub $name : Unit -> Int
        $name () = $number
    )+
} with {
    $number from 0 + 1 step next
}
"#,
    );
    let source = "import forms (syntax capture_step)\ncapture_step answer\nmain : Unit -> Int\nmain () = answer(())\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "42");
    let opted_out = format!("no prelude\nimport @ash.prelude (impl Add)\n{source}");
    assert_eq!(tree.run(&opted_out).unwrap().value_display(), "42");
}

#[test]
fn standard_arithmetic_in_inferred_closures_can_capture_an_unrestricted_tuple() {
    let tree = Tree::new();
    let source = "main : Unit -> (Int, (Int, Int))\nmain () = {\n    let tuple = (1, 2)\n    let calculate = fn(ignored) {\n        (40 + 2, tuple)\n    }\n    calculate(())\n}\n";
    assert_eq!(tree.run(source).unwrap().value_display(), "(42, (1, 2))");
}
