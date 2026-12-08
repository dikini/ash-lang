//! Pure tests for recovery-rejecting CST projection boundary (AD-0005, AD-0006).
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.cst as C
import @stage1.parse.parser (parse)
import @stage1.surface.project (ProjectionOutcome, ProjectionFailed, ProjectionResourceFailure, ProjectionLexDiagnostics, ProjectionParseDiagnostics, ProjectionMissingRoot, ProjectionRecoveryNode, project)

both : (Bool, Bool) -> Bool
both (true, true) = true
both _ = false

project_src : String -> ProjectionOutcome
project_src src = project(parse(lex_string(src)))

test_rejects_lex_diagnostics : Unit -> Bool
test_rejects_lex_diagnostics () = match project_src("x = \r1\n") {
    ProjectionFailed(ProjectionLexDiagnostics(_)) => true
    _ => false
}

test_rejects_parse_diagnostics : Unit -> Bool
test_rejects_parse_diagnostics () = match project_src("main : Int\nmain =\n") {
    ProjectionFailed(ProjectionParseDiagnostics(_)) => true
    _ => false
}

test_rejects_resource_failure : Unit -> Bool
test_rejects_resource_failure () = {
    let p = C.Parsed(Nil, Nil, Nil, Some(C.StructuralDepth(128)), None)
    match project(p) {
        ProjectionFailed(ProjectionResourceFailure(_)) => true
        _ => false
    }
}

test_rejects_missing_root : Unit -> Bool
test_rejects_missing_root () = {
    let p = C.Parsed(Nil, Nil, Nil, None, None)
    match project(p) {
        ProjectionFailed(ProjectionMissingRoot) => true
        _ => false
    }
}

test_rejects_error_node : Unit -> Bool
test_rejects_error_node () = {
    let err_child = C.Node(C.ConcreteNode(C.Error, Nil))
    let root = C.ConcreteNode(C.Module, Cons(err_child, Nil))
    let p = C.Parsed(Nil, Nil, Nil, None, Some(root))
    match project(p) {
        ProjectionFailed(ProjectionRecoveryNode(_, _)) => true
        _ => false
    }
}

test_rejects_missing_placeholder : Unit -> Bool
test_rejects_missing_placeholder () = {
    let miss = C.Missing(C.ExpectExpression, ByteSpan(0, 1))
    let root = C.ConcreteNode(C.Module, Cons(miss, Nil))
    let p = C.Parsed(Nil, Nil, Nil, None, Some(root))
    match project(p) {
        ProjectionFailed(ProjectionRecoveryNode(_, _)) => true
        _ => false
    }
}

test_rejects_error_element : Unit -> Bool
test_rejects_error_element () = {
    let elem = C.ErrorElement("parse.unexpected-token")
    let root = C.ConcreteNode(C.Module, Cons(elem, Nil))
    let p = C.Parsed(Nil, Nil, Nil, None, Some(root))
    match project(p) {
        ProjectionFailed(ProjectionRecoveryNode(_, _)) => true
        _ => false
    }
}

main : Unit -> Bool
main () = {
    let ok = true
    let ok = both((ok, test_rejects_lex_diagnostics ()))
    let ok = both((ok, test_rejects_parse_diagnostics ()))
    let ok = both((ok, test_rejects_resource_failure ()))
    let ok = both((ok, test_rejects_missing_root ()))
    let ok = both((ok, test_rejects_error_node ()))
    let ok = both((ok, test_rejects_missing_placeholder ()))
    let ok = both((ok, test_rejects_error_element ()))
    ok
}
