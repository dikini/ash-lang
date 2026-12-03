use ash::{
    driver::{RunConfiguration, run_path},
    module::ModuleRoots,
};
use std::{
    fs,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_SOURCE: AtomicU64 = AtomicU64::new(0);

fn run_result(source: &str) -> Result<ash::driver::Observation, ash::driver::FileFailure> {
    let path = std::env::temp_dir().join(format!(
        "ash-region-runtime-{}-{}.ash",
        std::process::id(),
        NEXT_SOURCE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&path, source).unwrap();
    let result = run_path(RunConfiguration {
        entry: path.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    });
    fs::remove_file(path).unwrap();
    result
}

fn run(source: &str) -> String {
    run_result(source)
        .unwrap_or_else(|failure| panic!("{failure:?}"))
        .value_display()
        .to_owned()
}

#[test]
fn tuple_created_in_a_block_preserves_its_fields() {
    assert_eq!(
        run(
            "main : Unit -> Int\nmain () = {\nlet pair = (20, 22)\nmatch pair {\n(left, right) => match (left + right) == 42 {\ntrue => 42\nfalse => 0\n}\n}\n}\n"
        ),
        "42"
    );
}

#[test]
fn ordinary_construction_uses_managed_backing() {
    assert_eq!(
        run("main : Unit -> Int\nmain () = match (20, 22) {\n(left, right) => left + right\n}\n"),
        "42"
    );
}

#[test]
fn ordinary_closures_survive_their_creation_block() {
    for body in ["42", "captured"] {
        let source = format!(
            "main : Unit -> Int\nmain () = {{\nlet escaped : Unit -> Int = {{\nlet captured = 42\nlet function : Unit -> Int = fn(ignored) {{\n{body}\n}}\nfunction\n}}\nescaped ()\n}}\n"
        );
        assert_eq!(run(&source), "42");
    }
}

#[test]
fn tuple_returned_from_a_nested_block_remains_readable() {
    assert_eq!(
        run(concat!(
            "main : Unit -> Int\nmain () = {\n",
            "let kept = {\nlet local = (1, 2)\n",
            "let total = match local {\n(a, b) => match (a + b) == 42 {\ntrue => 42\nfalse => 0\n}\n}\n",
            "(20, 22)\n}\n",
            "match kept {\n(a, b) => match (a + b) == 42 {\ntrue => 42\nfalse => 0\n}\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn managed_backing_survives_returned_tuple_observation() {
    assert_eq!(
        run("main : Unit -> (Int, Int)\nmain () = {\nlet pair = {\n(20, 22)\n}\npair\n}\n"),
        "(20, 22)"
    );
}

#[test]
fn nominal_records_survive_their_creation_block() {
    for (expression, expected) in [("Empty", "Empty"), ("Full 42", "Full(42)")] {
        let source = format!(
            "type Item =\nEmpty\n| Full(Int)\nmain : Unit -> Item\nmain () = {{\nlet value = {{\n{expression}\n}}\nvalue\n}}\n"
        );
        assert_eq!(run(&source), expected);
    }
}

#[test]
fn constructor_alias_result_survives_a_nested_block() {
    assert_eq!(
        run(concat!(
            "type Item = Full(Int)\nmain : Unit -> Int\nmain () = {\n",
            "let construct = Full\nlet kept = {\nconstruct 42\n}\n",
            "match kept {\nFull(value) => value\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn higher_order_constructor_result_survives_a_nested_block() {
    assert_eq!(
        run(concat!(
            "type Item = Full(Int)\napply : (Int -> Item, Int) -> Item\n",
            "apply (construct, value) = construct value\nmain : Unit -> Int\n",
            "main () = {\nlet kept = {\napply (Full, 42)\n}\n",
            "match kept {\nFull(value) => value\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn nominal_tags_are_distinct_from_tuple_constructor_functions() {
    assert_eq!(
        run("type Item = Full(Int)\nmain : Unit -> (Int -> Item, Int)\nmain () = (Full, 42)\n"),
        "(<function>, 42)"
    );
    assert_eq!(
        run(
            "type Tree =\nLeaf(Int)\n| Wrap(Tree)\nmain : Unit -> Tree\nmain () = Wrap (Leaf 42)\n"
        ),
        "Wrap(Leaf(42))"
    );
    assert_eq!(
        run(
            "type Tree =\nLeaf(Int)\n| Wrap(Tree)\nmain : Unit -> Int\nmain () = {\nmatch Wrap (Leaf 42) {\nWrap(Leaf(value)) => value\n_ => 0\n}\n}\n"
        ),
        "42"
    );
}

#[test]
fn generic_nullary_and_payload_constructors_keep_their_instantiated_types() {
    assert_eq!(
        run(concat!(
            "type Option<A> =\nNone\n| Some(A)\nmain : Unit -> Int\nmain () = {\n",
            "let empty : Option<Int> = None\nlet make = Some\nmatch (empty, make 42) {\n",
            "(None, Some(value)) => value\n_ => 0\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn managed_backing_survives_returned_string_and_byte_observation() {
    for (ty, expression, expected) in [
        (
            "String",
            "\"region bytes\"",
            format!("{:?}", "region bytes"),
        ),
        (
            "Bytes",
            "Text.to_utf8 \"region bytes\"",
            format!("{:?}", b"region bytes"),
        ),
    ] {
        let source = format!(
            "import @builtin.string as Text\nmain : Unit -> {ty}\nmain () = {{\nlet value = {{\n{expression}\n}}\nvalue\n}}\n"
        );
        assert_eq!(run(&source), expected);
    }
}

#[test]
fn string_and_byte_copies_survive_a_nested_block() {
    assert_eq!(
        run(concat!(
            "import @builtin.string as Text\nimport @builtin.bytes as B\n",
            "make : Unit -> String\nmake () = \"region bytes\"\n",
            "main : Unit -> Int\nmain () = {\n",
            "let kept = {\nmake ()\n}\n",
            "B.length (Text.to_utf8 kept)\n}\n"
        )),
        "12"
    );
}

#[test]
fn integer_immediate_literal_survives_a_block() {
    assert_eq!(run("main : Unit -> Int\nmain () = {\n42\n}\n"), "42");
}

#[test]
fn integer_large_literal_survives_a_block() {
    assert_eq!(
        run("main : Unit -> Int\nmain () = {\n340282366920938463463374607431768211456\n}\n"),
        "340282366920938463463374607431768211456"
    );
}

#[test]
fn integer_arithmetic_result_survives_a_nested_block() {
    assert_eq!(
        run("main : Unit -> Int\nmain () = {\nlet value = {\n20 + 22\n}\nvalue\n}\n"),
        "42"
    );
}

#[test]
fn integer_split_quotient_survives_a_block() {
    assert_eq!(
        run(concat!(
            "import @builtin.integer as I\n",
            "main : Unit -> Int\nmain () = {\n",
            "match I.split_base256 257 {\n",
            "I.Parts((q, r)) => q\nI.Negative => 0\n}\n}\n",
        )),
        "1"
    );
}

#[test]
fn integer_managed_backing_preserves_large_literal_and_overflow_results() {
    let expected = "340282366920938463463374607431768211456";
    assert_eq!(
        run("main : Unit -> Int\nmain () = 340282366920938463463374607431768211456\n"),
        expected
    );
    assert_eq!(
        run("main : Unit -> Int\nmain () = 9223372036854775808 * 9223372036854775808 * 4\n"),
        expected
    );
    assert_eq!(
        run("main : Unit -> Int\nmain () = 340282366920938463463374607431768211456 + 1\n"),
        "340282366920938463463374607431768211457"
    );
}

#[test]
fn integer_known_call_and_projection_preserve_immediate_independence() {
    assert_eq!(
        run(
            "identity : Int -> Int\nidentity value = value\nmain : Unit -> Int\nmain () = {\nmatch (42, 0) {\n(value, ignored) => identity value\n}\n}\n"
        ),
        "42"
    );
}

#[test]
fn integer_imported_calls_preserve_immediate_and_large_results() {
    let directory = std::env::temp_dir().join(format!(
        "ash-int-summary-{}-{}",
        std::process::id(),
        NEXT_SOURCE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&directory).unwrap();
    fs::write(directory.join("values.ash"), "pub identity : Int -> Int\nidentity value = value\npub large : Unit -> Int\nlarge () = 340282366920938463463374607431768211456\n").unwrap();
    for (body, expected) in [
        ("Values.identity 42", "42"),
        ("Values.large ()", "340282366920938463463374607431768211456"),
    ] {
        let entry = directory.join("entry.ash");
        fs::write(
            &entry,
            format!("import values as Values\nmain : Unit -> Int\nmain () = {{\n{body}\n}}\n"),
        )
        .unwrap();
        let result = run_path(RunConfiguration {
            entry,
            roots: ModuleRoots::empty(),
            cache_dir: None,
        });
        assert_eq!(result.unwrap().value_display(), expected);
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn polymorphic_closure_views_keep_independent_type_instantiations() {
    assert_eq!(
        run(concat!(
            "main : Unit -> Int\nmain () = {\n",
            "let identity = fn(value) {\nvalue\n}\n",
            "let integer = identity 42\nlet boolean = identity true\n",
            "match boolean {\ntrue => integer\nfalse => 0\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn polymorphic_closure_aliases_forward_without_changing_sibling_views() {
    assert_eq!(
        run(concat!(
            "main : Unit -> Int\nmain () = {\n",
            "let identity = fn(value) {\nvalue\n}\nlet forwarded = identity\n",
            "let answer = forwarded 42\n",
            "match identity true {\ntrue => answer\nfalse => 0\n}\n}\n",
        )),
        "42"
    );
}

#[test]
fn polymorphic_closure_views_survive_their_creation_block() {
    assert_eq!(
        run(concat!(
            "main : Unit -> Int\nmain () = {\nlet escaped = {\n",
            "let identity = fn(value) {\nvalue\n}\nidentity\n}\n",
            "escaped 42\n}\n",
        )),
        "42"
    );
}

#[test]
fn closure_body_constructs_a_tuple_returned_from_a_nested_block() {
    assert_eq!(
        run(concat!(
            "main : Unit -> Int\nmain () = {\n",
            "let make : Unit -> (Int, Int) = fn(ignored) {\n(20, 22)\n}\n",
            "let pair = {\nmake ()\n}\n",
            "match pair {\n(left, right) => left + right\n}\n}\n",
        )),
        "42"
    );
}

const SCORE_CAPTURE_DECLARATIONS: &str = concat!(
    "type Option<A> =\nNone\n| Some(A)\n",
    "interface Score<A> {\nscore<X> : (A, X) -> Int\n}\n",
    "impl Score<Int> {\nscore (value, ignored) = value\n}\n",
    "impl Score<Option<A>> where Score<A> {\nscore (None, ignored) = 4\n",
    "score (Some(value), ignored) = {\nlet empty : Option<A> = None\n",
    "score((empty, ignored)) * 10 + score((value, ignored))\n}\n}\n",
);

const SCORE_CAPTURE_MAIN: &str = concat!(
    "main : Unit -> Bool\nmain () = {\n",
    "let escaped : Unit -> Int = {\n",
    "let selected : (Option<Int>, Bool) -> Int = score\n",
    "let wrapper : Unit -> Int = fn(ignored) {\n",
    "selected((Some(2), true))\n}\nwrapper\n}\n(escaped ()) == 42\n}\n",
);

#[test]
fn selected_polymorphic_method_capture_survives_a_nested_block() {
    let source = format!("{SCORE_CAPTURE_DECLARATIONS}{SCORE_CAPTURE_MAIN}");
    assert_eq!(run(&source), "true");
}

fn run_imported_score(
    source: &str,
    through_facade: bool,
) -> Result<ash::driver::Observation, ash::driver::FileFailure> {
    let directory = std::env::temp_dir().join(format!(
        "ash-region-method-{}-{}",
        std::process::id(),
        NEXT_SOURCE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&directory).unwrap();
    let declarations = SCORE_CAPTURE_DECLARATIONS
        .replace("type Option", "pub type Option")
        .replace("interface Score", "pub interface Score")
        .replace("impl Score", "pub impl Score");
    fs::write(directory.join("methods.ash"), declarations).unwrap();
    let entry = directory.join("entry.ash");
    let imports = if through_facade {
        fs::write(
            directory.join("facade.ash"),
            concat!(
                "pub import methods (Option, None, Some)\n",
                "import methods (Score, score)\nimport methods (impl Score)\n",
                "pub pick : Unit -> ((Option<Int>, Bool) -> Int)\npick () = score\n",
            ),
        )
        .unwrap();
        "import facade (Option, None, Some, pick)\n"
    } else {
        "import methods (Option, None, Some, Score, score)\nimport methods (impl Score)\n"
    };
    fs::write(&entry, format!("{imports}{source}")).unwrap();
    let result = run_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    });
    fs::remove_dir_all(directory).unwrap();
    result
}

#[test]
fn imported_selected_method_capture_survives_a_nested_block() {
    assert_eq!(
        run_imported_score(SCORE_CAPTURE_MAIN, false)
            .unwrap()
            .value_display(),
        "true"
    );
}

#[test]
fn transitive_selected_method_capture_survives_a_nested_block() {
    let source = SCORE_CAPTURE_MAIN.replace("= score\n", "= pick(())\n");
    assert_eq!(
        run_imported_score(&source, true).unwrap().value_display(),
        "true"
    );
}
