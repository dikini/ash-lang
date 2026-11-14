use ash::{
    lexer::lex,
    parser::{parse, project_module},
    source::SourceFile,
};

fn parses(expression: &str) -> bool {
    let source = SourceFile::new(
        "native-buffer-syntax.ash",
        format!("main : Unit -> Int\nmain () = {expression}\n"),
    )
    .unwrap();
    let tree = parse(lex(&source).unwrap());
    tree.lexical_diagnostics().is_empty()
        && tree.parse_diagnostics().is_empty()
        && project_module(&source, &tree).is_ok()
}

#[test]
fn native_buffer_remains_contextual() {
    assert!(parses("{\nlet native_buffer = 42\nnative_buffer\n}"));
}
