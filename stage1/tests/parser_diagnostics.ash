//! Structured diagnostic facts survive the compact differential JSON boundary.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.lex.lexer (lex_string)
import @stage1.parse.cst as C
import @stage1.parse.parser (parse)
import parser_cases (all)

same_span : (ByteSpan, ByteSpan) -> Bool
same_span (ByteSpan(a, b), ByteSpan(c, d)) = all((I.equal((a, c)), I.equal((b, d))))

operand : C.ParseDiagnostic -> Bool
operand (C.ParseDiagnostic(reason, primary, expected, found, related, context)) = {
    let ok = S.equal((reason, "parse.expected-operand"))
    let ok = all((ok, same_span((primary, ByteSpan(31, 32)))))
    let ok = all((ok, match expected {
        Some(C.ExpectOperand) => true
        _ => false
    }))
    let ok = all((ok, match found {
        Some(T.LineEnd) => true
        _ => false
    }))
    let ok = all((ok, match related {
        Cons(sp, Nil) => same_span((sp, ByteSpan(32, 33)))
        _ => false
    }))
    all((ok, match context {
        Cons(C.Synchronization(boundary, sp), Nil) => all((S.equal((boundary, "logical-line-end")), same_span((sp, ByteSpan(32, 33)))))
        _ => false
    }))
}
main : Unit -> Bool
main () = {
    let C.Parsed(_, _, diags, _, _) = parse(lex_string("main : Unit -> Int\nmain () = 1 +\n"))
    let ok = match diags {
        Cons(diag, Nil) => operand(diag)
        _ => false
    }
    let C.Parsed(_, lexical, diags, _, _) = parse(lex_string("main : Unit -> Int\nmain () = 1 &\n"))
    let lexical_ok = match lexical {
        Cons(T.LexDiagnostic(T.UnknownCharacter, _), Nil) => true
        _ => false
    }
    let parse_ok = match diags {
        Nil => true
        _ => false
    }
    all((ok, all((lexical_ok, parse_ok))))
}
