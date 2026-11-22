//! End-to-end coverage for imported loose infix syntax.
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ash::{
    driver::{FileFailure, Observation, RunConfiguration, run_path},
    module::ModuleRoots,
};

const PAIR: &str = "pub syntax infix (pair) $left:expr !!! $right:expr => {
    ($left, $right)
}
";
const PIPE: &str = "pub syntax infix (pipe) $value:expr |> $function:expr => {
    $function $value
}
";
const BOTH: &str = "import pairs (syntax pair)\nimport pipes (syntax pipe)\n";
static NEXT: AtomicU64 = AtomicU64::new(0);

struct Tree(PathBuf);

impl Tree {
    fn new() -> Self {
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("ash-operand-first-{}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let tree = Self(path);
        tree.write("pairs", PAIR);
        tree.write("pipes", PIPE);
        tree
    }

    fn write(&self, module: &str, source: &str) {
        fs::write(self.0.join(format!("{module}.ash")), source).unwrap();
    }

    fn run(&self, source: &str) -> Result<Observation, FileFailure> {
        self.write("main", source);
        run_path(RunConfiguration {
            entry: self.0.join("main.ash"),
            roots: ModuleRoots::empty(),
        })
    }
}

impl Drop for Tree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn loose_macros_use_the_existing_expression_grouping() {
    let tree = Tree::new();
    let body = "double : Int -> Int\ndouble x = x * 2\n\
        main : Unit -> ((Int, Int), (Bool, Bool), Int, (Int, Int))\n\
        main () = (double 2 + 1 !!! double 4, 1 == 1 !!! 2 == 3, (1 + 2) |> double, (1 |> double) !!! 4)\n";
    assert_eq!(
        tree.run(&format!("{BOTH}{body}")).unwrap().value_display(),
        "((5, 8), (true, false), 6, (2, 4))"
    );
}

#[test]
fn loose_chains_at_the_same_tier_require_parentheses() {
    let tree = Tree::new();
    for expr in [
        "1 !!! 2 !!! 3",
        "1 |> identity |> identity",
        "1 !!! 2 |> identity",
        "1 |> identity !!! 3",
        "1 !!! 2 + 3 !!! 4",
    ] {
        let input = format!(
            "{BOTH}identity : Int -> Int\nidentity x = x\nmain : Unit -> Int\nmain () = {expr}\n"
        );
        let failure = tree.run(&input).unwrap_err();
        assert_eq!(failure.reason_code(), "parse.non-associative", "{expr}");
    }
    let body = "main : Unit -> (((Int, Int), Int), (Int, (Int, Int)))\n\
        main () = ((1 !!! 2) !!! 3, 1 !!! (2 !!! 3))\n";
    assert_eq!(
        tree.run(&format!("{BOTH}{body}")).unwrap().value_display(),
        "(((1, 2), 3), (1, (2, 3)))"
    );
}

#[test]
fn imports_select_only_the_complete_operator_and_conflict_before_use() {
    let tree = Tree::new();
    tree.write("other", &PAIR.replace("(pair)", "(other)"));
    let base = "main : Unit -> Int\nmain () = ";
    for imports in [
        "import pairs (syntax pair)\nimport other (syntax other)\n",
        "import other (syntax other)\nimport pairs (syntax pair)\n",
    ] {
        assert_eq!(
            tree.run(&format!("{imports}{base}42\n"))
                .unwrap_err()
                .reason_code(),
            "resolve.import-conflict"
        );
    }
    for imports in ["", "import pairs as Pairs\n"] {
        assert_eq!(
            tree.run(&format!("{imports}{base}1 !!! 2\n"))
                .unwrap_err()
                .reason_code(),
            "parse.missing-operator-syntax"
        );
    }
    let failure = tree.run(&format!("{BOTH}{base}1 !!!\n")).unwrap_err();
    assert_eq!(failure.reason_code(), "parse.expected-operand");
    for wrong in ["! ! !", "!!!!", "| >"] {
        let failure = tree.run(&format!("{BOTH}{base}1 {wrong} 2\n")).unwrap_err();
        assert!(failure.is_source_rejection(), "{wrong}");
    }
}

#[test]
fn named_matcher_literals_stop_captures_at_their_own_level() {
    let tree = Tree::new();
    tree.write(
        "named",
        "pub syntax boundary $left:expr !!! $right:expr => {\n    ($left, $right)\n}\n",
    );
    let input = "import pairs (syntax pair)\nimport named (syntax boundary)\n\
        main : Unit -> ((Int, Int), (Int, (Int, Int)), ((Int, Int), Int))\n\
        main () = (boundary 1 !!! 2, boundary 1 !!! 2 !!! 3, boundary (1 !!! 2) !!! 3)\n";
    assert_eq!(
        tree.run(input).unwrap().value_display(),
        "((1, 2), (1, (2, 3)), ((1, 2), 3))"
    );

    tree.write(
        "named",
        "pub syntax spaced $left:expr ! ! ! $right:expr => {\n    ($left, $right)\n}\n",
    );
    let input = "import pairs (syntax pair)\nimport named (syntax spaced)\n\
        main : Unit -> (Int, Int)\nmain () = spaced 1 ! ! ! 2\n";
    assert_eq!(tree.run(input).unwrap().value_display(), "(1, 2)");
    assert!(
        tree.run(&input.replace("! ! !", "!!!"))
            .unwrap_err()
            .is_source_rejection()
    );
}

#[test]
fn infix_templates_keep_the_definition_binding_and_splices_keep_the_caller_binding() {
    let tree = Tree::new();
    tree.write(
        "other",
        "pub syntax infix (other) $left:expr !!! $right:expr => {\n    ($right, $left)\n}\n",
    );
    tree.write(
        "templates",
        "import other (syntax other)\n\
         pub syntax combine $operand:expr => {\n    (20 !!! 22, $operand)\n}\n",
    );
    let input = "import pairs (syntax pair)\nimport templates (syntax combine)\n\
        main : Unit -> ((Int, Int), (Int, Int))\nmain () = combine (40 !!! 2)\n";
    assert_eq!(
        tree.run(input).unwrap().value_display(),
        "((22, 20), (40, 2))"
    );
    tree.write(
        "templates",
        "pub syntax combine $operand:expr => {\n    (20 !!! 22, $operand)\n}\n",
    );
    assert_eq!(
        tree.run(input).unwrap_err().reason_code(),
        "parse.missing-operator-syntax"
    );
}

#[test]
fn a_matcher_literal_cannot_acquire_infix_authority_when_reassembled() {
    let tree = Tree::new();
    tree.write(
        "named",
        "pub syntax boundary $left:expr !!! $right:expr => {\n    ($right, $left)\n}\n",
    );
    tree.write(
        "transform",
        r#"import @builtin.compiler.syntax as Syntax

pub syntax strip $value:expr => using strip_body

strip_body : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
strip_body input = {
    let origin = Syntax.invocation_origin(input)
    match Syntax.capture(input, 0) {
        Syntax.Captured(Syntax.ExpressionCapture(value)) => match Syntax.expression_syntax(value) {
            Syntax.Syntax(Syntax.MoreNodes(Syntax.IdentifierNode(name, name_origin), rest)) => Syntax.Expanded(Syntax.Syntax(rest))
            _ => Syntax.Rejected(Syntax.MacroDiagnostic("missing name", origin, Syntax.NoOrigins))
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("missing operand", origin, Syntax.NoOrigins))
    }
}
"#,
    );
    let input = "import pairs (syntax pair)\nimport named (syntax boundary)\nimport transform (syntax strip)\n\
        main : Unit -> (Int, Int)\nmain () = strip boundary 1 !!! 2\n";
    assert_eq!(
        tree.run(input).unwrap_err().reason_code(),
        "parse.missing-operator-syntax"
    );
}

#[test]
fn transform_using_a_quote_keeps_the_definition_binding_and_preserves_capture_order() {
    let tree = Tree::new();
    tree.write(
        "transform",
        r#"import pairs (syntax pair)
import @builtin.compiler.syntax as Syntax

pub syntax infix (collect) $left:expr |> $right:expr => using collect_body

collect_body : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
collect_body input = {
    let origin = Syntax.invocation_origin(input)
    match (Syntax.capture(input, 0), Syntax.capture(input, 1)) {
        (Syntax.Captured(Syntax.ExpressionCapture(left)), Syntax.Captured(Syntax.ExpressionCapture(right))) => {
            let fragment = syntax { $left !!! $right }
            Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.ExpressionNode(fragment, origin), Syntax.NoNodes)))
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("missing operand", origin, Syntax.NoOrigins))
    }
}
"#,
    );
    let input = "import transform (syntax collect)\nmain : Unit -> (Int, Int)\nmain () = 20 + 2 |> 40 + 2\n";
    assert_eq!(tree.run(input).unwrap().value_display(), "(22, 42)");
}

#[test]
fn make_token_uses_the_transformers_selected_infix_binding() {
    let tree = Tree::new();
    tree.write(
        "other",
        "pub syntax infix (other) $left:expr !!! $right:expr => {\n    ($right, $left)\n}\n",
    );
    let transformer = r#"import @builtin.compiler.syntax as Syntax

pub syntax emit $left:expr comma $right:expr => using expand

expand : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
expand input = {
    let origin = Syntax.invocation_origin(input)
    match (Syntax.capture(input, 0), Syntax.make_token(Syntax.TripleBang, "!!!"), Syntax.capture(input, 1)) {
        (Syntax.Captured(Syntax.ExpressionCapture(left)), Syntax.MadeToken(op), Syntax.Captured(Syntax.ExpressionCapture(right))) => {
            let rhs = Syntax.MoreNodes(Syntax.ExpressionNode(right, origin), Syntax.NoNodes)
            let tail = Syntax.MoreNodes(Syntax.TokenNode(op, origin), rhs)
            Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.ExpressionNode(left, origin), tail)))
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("missing operand or token", origin, Syntax.NoOrigins))
    }
}
"#;
    let input = "import pairs (syntax pair)\nimport forms (syntax emit)\n\
        main : Unit -> (Int, Int)\nmain () = emit 1 comma 2\n";
    tree.write(
        "forms",
        &format!("import other (syntax other)\n{transformer}"),
    );
    assert_eq!(tree.run(input).unwrap().value_display(), "(2, 1)");
    tree.write("forms", transformer);
    assert_eq!(
        tree.run(input).unwrap_err().reason_code(),
        "parse.missing-operator-syntax"
    );
}

#[test]
fn slash_is_import_selected_and_groups_at_the_multiplicative_tier() {
    let tree = Tree::new();
    tree.write(
        "slash",
        "pub syntax infix (slash) $left:expr / $right:expr => {\n    $left * 10 + $right\n}\n",
    );
    let body = "main : Unit -> (Int, Int, Int)\nmain () = (1 / 2 / 3, 1 + 2 / 3, 2 * 3 / 4)\n";
    let result = tree
        .run(&format!("import slash (syntax slash)\n{body}"))
        .unwrap();
    assert_eq!(result.value_display(), "(123, 24, 64)");
    assert_eq!(
        tree.run(body).unwrap_err().reason_code(),
        "parse.missing-operator-syntax"
    );
}
