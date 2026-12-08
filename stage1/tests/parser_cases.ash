//! Pure grammar, recovery, precedence and complete-token regression cases.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.data.list (List, Nil, Cons, length, append)
import @stage1.source (ByteSpan)
import @stage1.lex.lexer (lex_string)
import @stage1.parse.parser (parse)
import @stage1.parse.cst as C

pub all : (Bool, Bool) -> Bool
all (true, b) = b
all (false, _) = false

walk : (List<C.ConcreteElement>, Int) -> (Int, Bool)
walk (Nil, next) = (next, true)
walk (Cons(child, rest), next) = match child {
    C.Node(C.ConcreteNode(_, children)) => walk((append((children, rest)), next))
    C.TokenIndex(index) => {
        let (end, ok) = walk((rest, I.add((next, 1))))
        (end, all((ok, I.equal((index, next)))))
    }
    _ => walk((rest, next))
}
count : List<C.ConcreteElement> -> Int
count Nil = 0
count (Cons(child, rest)) = match child {
    C.Node(C.ConcreteNode(_, children)) => I.add((1, count(append((children, rest)))))
    _ => count(rest)
}
diags_equal : (List<C.ParseDiagnostic>, List<C.ParseDiagnostic>) -> Bool
diags_equal (Nil, Nil) = true
diags_equal (Cons(C.ParseDiagnostic(a, sa, _, _, _, _), ra), Cons(C.ParseDiagnostic(b, sb, _, _, _, _), rb)) = {
    let ByteSpan(as_, ae) = sa
    let ByteSpan(bs, be) = sb
    all((S.equal((a, b)), all((I.equal((as_, bs)), all((I.equal((ae, be)), diags_equal((ra, rb))))))))
}
diags_equal _ = false

pub check : (String, Int, List<C.ParseDiagnostic>) -> Bool
check (source, nodes, expected_diags) = {
    let C.Parsed(tokens, lexical, diags, failure, root) = parse(lex_string(source))
    match (lexical, failure, root) {
        (Nil, None, Some(C.ConcreteNode(C.Module, children))) => {
            let (retained, ordered) = walk((children, 0))
            all((ordered, all((I.equal((retained, length(tokens))), all((I.equal((I.add((1, count(children))), nodes)), diags_equal((diags, expected_diags))))))))
        }
        _ => false
    }
}
pub case_0 : Unit -> Bool
case_0 () = check(("", 1, Nil))

pub case_1 : Unit -> Bool
case_1 () = check(("type Box<A> = Box(A)\nnewtype Id = Id(Int)\nindex event Open\n", 12, Nil))

pub case_2 : Unit -> Bool
case_2 () = check(("main : Unit -> Int\nmain () = f 1 + 2 * 3\n", 19, Nil))

pub case_3 : Unit -> Bool
case_3 () = check(("f : Int -> Bool -> Unit\nf x y = ()\n", 18, Nil))

pub case_4 : Unit -> Bool
case_4 () = check(("type Tree = Leaf(Int)\n    | Fork(Tree, Tree)\nf : Tree -> Int\nf (Leaf x) = x\nf (Fork(a, b)) = 0\n", 36, Nil))

pub case_5 : Unit -> Bool
case_5 () = check(("main : Unit -> Int\nmain () = {\n    let x = 1\n    x\n}\n", 18, Nil))

pub case_6 : Unit -> Bool
case_6 () = check(("f : Bool -> Int\nf x = match x {\n    true => 1\n    false => 2\n}\n", 22, Nil))

pub case_7 : Unit -> Bool
case_7 () = check(("interface AskOps<A> {\n    ask : Unit -> A\n}\neffect Ask handler<H, R> uses AskOps<Int>\n", 14, Nil))

pub case_8 : Unit -> Bool
case_8 () = check(("main : Unit -> Int\nmain () = handle (Ask) using (runner) {\n    perform Ask.ask ()\n}\n", 22, Nil))

pub case_9 : Unit -> Bool
case_9 () = check(("main : Unit -> Int\nmain () = (1\n", 15, Cons(C.ParseDiagnostic("parse.unclosed-group", ByteSpan(29, 30), None, None, Nil, Nil), Nil)))

pub case_10 : Unit -> Bool
case_10 () = check(("main : Unit -> Int\nmain () = 1 +\n", 14, Cons(C.ParseDiagnostic("parse.expected-operand", ByteSpan(31, 32), None, None, Nil, Nil), Nil)))

pub case_11 : Unit -> Bool
case_11 () = check(("main : Unit -> Bool\nmain () = 1 == 2 == 3\n", 17, Cons(C.ParseDiagnostic("parse.repeated-equality", ByteSpan(37, 39), None, None, Nil, Nil), Nil)))

pub case_12 : Unit -> Bool
case_12 () = check(("fn identity<a>(x : Int) -> Int {\n    x\n}\n", 15, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(12, 13), None, None, Nil, Nil), Nil)))

pub case_13 : Unit -> Bool
case_13 () = check(("pub syntax bracketed ($annotation:type) of { $value:expr } then $extra:expr => {\n    $value\n}\n", 9, Nil))

pub case_14 : Unit -> Bool
case_14 () = check(("pub syntax declaration: (emit) $name:ident => {\n    pub $name : Unit -> Int\n    $name () = 42\n}\n", 4, Nil))

pub case_15 : Unit -> Bool
case_15 () = check(("main : Unit -> Unit\nmain () = syntax { $value + ${42} }\n", 20, Nil))

pub less_equal : Unit -> Bool
less_equal () = check(("law Small(x : Int) = x <= 3\n", 9, Nil))

pub proposition_match : Unit -> Bool
proposition_match () = check(("law Choice(x : Bool) = match x {\n    true => true and false\n    false => true\n}\n", 21, Nil))

pub public_import : Unit -> Bool
public_import () = check(("pub import @std.core.option as O\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(28, 30), None, None, Nil, Nil), Nil)))

pub bad_index : Unit -> Bool
bad_index () = check(("index banana X\n", 2, Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(0, 5), None, None, Nil, Nil), Nil)))

pub private_syntax : Unit -> Bool
private_syntax () = check(("syntax foo $x:expr => using f\n", 2, Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(0, 6), None, None, Nil, Nil), Nil)))

pub extra_newtype : Unit -> Bool
extra_newtype () = check(("newtype X = X(Int, Bool)\n", 6, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(17, 18), None, None, Nil, Nil), Nil)))

pub empty_newtype : Unit -> Bool
empty_newtype () = check(("newtype X = X\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(13, 14), None, None, Nil, Nil), Nil)))

pub integer_type : Unit -> Bool
integer_type () = check(("main : 1 -> Int\nmain x = 1\n", 12, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(7, 8), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(7, 8), None, None, Nil, Nil), Nil))))

pub bad_interface : Unit -> Bool
bad_interface () = check(("interface Bad<A> {\n    (wrong)\n}\n", 5, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(23, 24), None, None, Nil, Nil), Nil)))

pub ordinary_escape : Unit -> Bool
ordinary_escape () = check(("main : Unit -> Int\nmain () = (${1})\n", 15, Cons(C.ParseDiagnostic("parse.expected-operand", ByteSpan(30, 31), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.unclosed-group", ByteSpan(29, 30), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(30, 31), None, None, Nil, Nil), Nil)))))

pub ordinary_splice : Unit -> Bool
ordinary_splice () = check(("main : Unit -> Int\nmain () = ($x)\n", 15, Cons(C.ParseDiagnostic("parse.expected-operand", ByteSpan(30, 31), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.unclosed-group", ByteSpan(29, 30), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(30, 31), None, None, Nil, Nil), Nil)))))

pub mismatched_template : Unit -> Bool
mismatched_template () = check(("pub syntax foo $x:expr => { ) }\n", 5, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(28, 29), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(28, 29), None, None, Nil, Nil), Nil))))

pub duplicate_capture : Unit -> Bool
duplicate_capture () = check(("pub syntax dup $x:ident then $x:expr => using f\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(30, 31), None, None, Nil, Nil), Nil)))

pub nonexpr_matcher : Unit -> Bool
nonexpr_matcher () = check(("pub syntax bad ($x:ident) => using f\n", 5, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(26, 28), None, None, Nil, Nil), Nil)))

pub bad_module_path : Unit -> Bool
bad_module_path () = check(("import @builtin+compiler+syntax as S\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(15, 16), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(15, 16), None, None, Nil, Nil), Nil)))))))

pub empty_generators : Unit -> Bool
empty_generators () = check(("pub syntax declaration: (make) $x:ident => {} with {}\n", 5, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(52, 53), None, None, Nil, Nil), Nil)))

pub bad_infix_capture : Unit -> Bool
bad_infix_capture () = check(("pub syntax infix (bad) $x:ident banana $y:type => using f\n", 6, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(26, 31), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.unexpected-token", ByteSpan(26, 31), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(26, 31), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 38), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 38), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 38), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 38), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 38), None, None, Nil, Nil), Nil))))))))))

pub underscore_syntax : Unit -> Bool
underscore_syntax () = check(("pub syntax _foo $x:expr => using f\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(11, 15), None, None, Nil, Nil), Nil)))

pub suffix_ident : Unit -> Bool
suffix_ident () = check(("pub syntax suffix (bad) $x:ident => using f\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(27, 32), None, None, Nil, Nil), Nil)))

pub operand_expr : Unit -> Bool
operand_expr () = check(("pub syntax operand_first (bad) $x:expr => using f\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(39, 41), None, None, Nil, Nil), Nil)))

pub derive_type : Unit -> Bool
derive_type () = check(("pub syntax derive: (bad) $x:type => using f\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(28, 32), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(28, 32), None, None, Nil, Nil), Nil))))

pub punctuation_capture : Unit -> Bool
punctuation_capture () = check(("pub syntax declaration: (emit) $,:ident => using f\n", 3, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 33), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 33), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(32, 33), None, None, Nil, Nil), Nil)))))

pub uppercase_quote : Unit -> Bool
uppercase_quote () = check(("main : Unit -> Unit\nmain () = syntax { $Foo }\n", 18, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(40, 43), None, None, Nil, Nil), Nil)))

pub repeat_follow : Unit -> Bool
repeat_follow () = check(("pub syntax declaration: (emit) $( item )* item => {}\n", 5, Cons(C.ParseDiagnostic("parse.matcher-repetition-ambiguous", ByteSpan(42, 46), None, None, Nil, Nil), Nil)))

pub nullable_repeat : Unit -> Bool
nullable_repeat () = check(("pub syntax declaration: (emit) $( $(item)? )* => {}\n", 6, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(46, 48), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.matcher-repetition-ambiguous", ByteSpan(31, 32), None, None, Nil, Nil), Nil))))

pub empty_driver : Unit -> Bool
empty_driver () = check(("pub syntax foo $(item)+ => using f\n", 4, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(24, 26), None, None, Nil, Nil), Nil)))

pub optional_separator : Unit -> Bool
optional_separator () = check(("pub syntax foo $( $x:ident ),? then $y:expr => using f\n", 6, Cons(C.ParseDiagnostic("parse.expected-form", ByteSpan(29, 30), None, None, Nil, Nil), Cons(C.ParseDiagnostic("parse.matcher-repetition-ambiguous", ByteSpan(31, 35), None, None, Nil, Nil), Nil))))

pub nested_generator : Unit -> Bool
nested_generator () = check(("import @builtin.compiler.syntax as Syntax\nnext : Int -> (Int, Syntax.ExpressionFragment)\nnext state = (state + 1, syntax { 42 })\npub syntax declaration: (capture_step) $( $name:ident ),+ => {\n    $(\n        pub $name : Unit -> Int\n        $name () = $number\n    )+ with {\n        $number from 0 step next\n    }\n}\n", 39, Nil))
