use ash::{
    lexer::lex,
    parser::{ConcreteTree, Event, ProjectionError, parse, project_module},
    source::SourceFile,
};

fn assert_syntax_rejection(text: &str) {
    let (source, tree) = parse_source(text);
    assert!(
        !tree.parse_diagnostics().is_empty(),
        "excluded syntax must produce a parser-owned diagnostic"
    );
    assert_eq!(
        project_module(&source, &tree),
        Err(ProjectionError::RecoveryNodesPresent),
        "parser recovery must prevent semantic projection"
    );
}

#[test]
fn evidence_is_not_a_module_declaration() {
    assert_syntax_rejection("with Read<Int> {\n    read value = value\n}\n");
}

#[test]
fn evidence_has_no_visibility_modifier() {
    assert_syntax_rejection(
        "main : Unit -> Int\nmain () = {\n    pub with Read<Int> {\n        read value = value\n    }\n    42\n}\n",
    );
}

#[test]
fn evidence_has_no_head_parameter_list() {
    assert_syntax_rejection(
        "main : Unit -> Int\nmain () = {\n    with<A> Read<A> {\n        read ignored = 42\n    }\n    42\n}\n",
    );
}

#[test]
fn evidence_has_no_prerequisite_clause() {
    assert_syntax_rejection(
        "main : Unit -> Int\nmain () = {\n    with Read<Int> where Read<Int> {\n        read value = value\n    }\n    42\n}\n",
    );
}

#[test]
fn evidence_cannot_occupy_a_recursive_group_member() {
    assert_syntax_rejection(
        "main : Unit -> Int\nmain () = {\n    let rec first : Unit -> Int = fn(ignored) {\n        42\n    }\n    and with Read<Int> {\n        read value = value\n    }\n    first()\n}\n",
    );
}

fn parse_source(text: &str) -> (SourceFile, ConcreteTree) {
    let source = SourceFile::new("scoped-evidence-syntax.ash", text)
        .expect("scoped evidence syntax source should fit");
    let lexed = lex(&source).expect("scoped evidence syntax should lex");
    assert!(lexed.diagnostics.is_empty(), "{:?}", lexed.diagnostics);
    let tree = parse(lexed);
    assert_eq!(tree.resource_failure(), None);
    assert!(
        tree.root().is_some(),
        "parsing should retain a concrete root"
    );
    let consumed = tree
        .events()
        .iter()
        .filter_map(|event| match event {
            Event::Token(index) => Some(*index),
            Event::Start(_) | Event::Finish | Event::Missing { .. } | Event::Error(_) => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(consumed, (0..tree.tokens().len()).collect::<Vec<_>>());
    (source, tree)
}
