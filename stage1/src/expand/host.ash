//! Argument and result bridge for the compile-time Syntax services.
import @builtin.integer as I
import @builtin.string as S
import @std.core.option (Option, None, Some)
import @std.core.ord (Ordering, Lt, compare_int, sub_int)
import @std.data.list (List, Nil, Cons, append, reverse)
import @stage1.source (ByteSpan)
import @stage1.lex.token as T
import @stage1.lex.lexer (lex_string)
import @stage1.parse.cst as C
import @stage1.parse.parser as P
import @stage1.surface.ast as A
import @stage1.surface.project (project_declaration_fragment)
import @stage1.resolve.ids as ID
import @stage1.eval.value as V
import @stage1.expand.syntax_env as SE
import @stage1.expand.host_tokens as HT

/// Captures in first-name order, retaining the nested shape of repetitions.
pub type Capture =
    CapturedExpression(List<A.SurfaceToken>, ByteSpan)
    | CapturedIdentifier(A.SpannedName)
    | CapturedType(List<A.SurfaceToken>, ByteSpan)
    | CapturedPattern(List<A.SurfaceToken>, ByteSpan)
    | CapturedDeclaration(List<A.SurfaceToken>, ByteSpan)
    | CapturedRepeat(List<Capture>)

pub type HostResult =
    HostExpanded(List<A.SurfaceToken>)
    | HostRejected(String, ByteSpan)
    | HostAuthoredRejection(String, ByteSpan, Bool, List<ByteSpan>)

pub type ServiceOutcome =
    ServiceOk(V.RuntimeValue)
    | ServiceFailed(String)

tagged : (Int, Int, Option<V.RuntimeValue>) -> V.RuntimeValue
tagged (family, ordinal, payload) = V.VConstructor(ctor((family, ordinal)), payload)

ctor : (Int, Int) -> ID.ConstructorId
ctor ids = ID.syntax_constructor(ids)

tag0 : (Int, Int) -> V.RuntimeValue
tag0 (family, ordinal) = tagged((family, ordinal, None))

tag1 : (Int, Int, V.RuntimeValue) -> V.RuntimeValue
tag1 (family, ordinal, value) = tagged((family, ordinal, Some(value)))

tag2 : (Int, Int, V.RuntimeValue, V.RuntimeValue) -> V.RuntimeValue
tag2 (family, ordinal, a, b) = tag1((family, ordinal, V.VTuple(Cons(a, Cons(b, Nil)))))

tag_is : (ID.ConstructorId, Int, Int) -> Bool
tag_is (found, family, ordinal) = ID.constructor_id_equal((found, ctor((family, ordinal))))

ordinal_of : (ID.ConstructorId, Int) -> Option<Int>
ordinal_of (cid, family) = {
    let ID.ConstructorId(nominal, ordinal) = cid
    let ID.ConstructorId(target, _) = ctor((family, ordinal))
    match ID.nominal_id_equal((nominal, target)) {
        true => Some(ordinal)
        false => None
    }
}

/// Creates the fresh invocation input. The evaluator exposes no source constructors for handles.
pub make_input : (List<Capture>, ByteSpan, ByteSpan, A.SyntaxContext, SE.MatcherEnv, A.SyntaxContext) -> V.RuntimeValue
make_input (cs, invocation, definition, context, matchers, caller) = V.VSyntaxInput(encode_capture_list(cs), invocation, definition, context, matchers, caller)

encode_capture_list : List<Capture> -> List<V.RuntimeValue>
encode_capture_list captures = match captures {
    Nil => Nil
    Cons(c, rest) => Cons(encode_capture(c), encode_capture_list(rest))
}

encode_capture : Capture -> V.RuntimeValue
encode_capture cap = match cap {
    CapturedExpression(tokens, sp) => tag1((15, 0, V.VSyntaxFragment(0, tokens, sp, V.FragmentRaw)))
    CapturedIdentifier(name) => {
        let A.SpannedName(_, sp, _) = name
        tag2((15, 1, V.VSyntaxIdentifier(name), span_origin(sp)))
    }
    CapturedType(tokens, sp) => tag1((15, 2, V.VSyntaxFragment(1, tokens, sp, V.FragmentRaw)))
    CapturedPattern(tokens, sp) => tag1((15, 3, V.VSyntaxFragment(2, tokens, sp, V.FragmentRaw)))
    CapturedDeclaration(tokens, sp) => tag1((15, 4, V.VSyntaxFragment(3, tokens, sp, V.FragmentRaw)))
    CapturedRepeat(items) => tag1((15, 5, encode_repeat(items)))
}

encode_repeat : List<Capture> -> V.RuntimeValue
encode_repeat captures = match captures {
    Nil => tag0((24, 0))
    Cons(c, rest) => tag2((24, 1, encode_capture(c), encode_repeat(rest)))
}

binary_args : V.RuntimeValue -> Option<(V.RuntimeValue, V.RuntimeValue)>
binary_args V.VTuple(Cons(a, Cons(b, Nil))) = Some((a, b))
binary_args _ = None

triple_args : V.RuntimeValue -> Option<(V.RuntimeValue, V.RuntimeValue, V.RuntimeValue)>
triple_args V.VTuple(Cons(a, Cons(b, Cons(c, Nil)))) = Some((a, b, c))
triple_args _ = None

bad_argument : Unit -> ServiceOutcome
bad_argument () = ServiceFailed("syntax.invalid-handle")

capture : V.RuntimeValue -> ServiceOutcome
capture arg = match binary_args(arg) {
    Some((input, index)) => capture_at((input, index))
    None => bad_argument ()
}

capture_at : (V.RuntimeValue, V.RuntimeValue) -> ServiceOutcome
capture_at (input, index) = match input {
    V.VSyntaxInput(items, _, _, _, _, _) => match index {
        V.VInt(i) => match compare_int((i, 0)) {
            Lt => ServiceOk(tag0((16, 1)))
            _ => ServiceOk(find_capture((items, i)))
        }
        _ => bad_argument ()
    }
    _ => bad_argument ()
}

find_capture : (List<V.RuntimeValue>, Int) -> V.RuntimeValue
find_capture (items, idx) = match items {
    Nil => tag0((16, 1))
    Cons(item, rest) => match I.equal((idx, 0)) {
        true => tag1((16, 0, item))
        false => find_capture((rest, sub_int((idx, 1))))
    }
}

read_origin : (V.RuntimeValue, Bool) -> ServiceOutcome
read_origin (input, definition) = match input {
    V.VSyntaxInput(_, inv, def, _, _, _) => match definition {
        true => ServiceOk(V.VSyntaxOrigin(V.SyntaxOrigin(def, V.DefinitionOrigin, Nil, 1, 1)))
        false => ServiceOk(span_origin(inv))
    }
    _ => bad_argument ()
}

read_token_kind : V.RuntimeValue -> ServiceOutcome
read_token_kind arg = match arg {
    V.VSyntaxToken(token, _) => {
        let A.SurfaceToken(kind, _, _) = token
        match HT.token_ordinal(kind) {
            Some(ordinal) => ServiceOk(tag0((19, ordinal)))
            None => bad_argument ()
        }
    }
    _ => bad_argument ()
}

read_token_spelling : V.RuntimeValue -> ServiceOutcome
read_token_spelling V.VSyntaxToken(_, spelling) = ServiceOk(V.VString(spelling))
read_token_spelling _ = bad_argument ()

read_identifier_spelling : V.RuntimeValue -> ServiceOutcome
read_identifier_spelling V.VSyntaxIdentifier(A.SpannedName(spelling, _, _)) = ServiceOk(V.VString(spelling))
read_identifier_spelling _ = bad_argument ()

make_token : V.RuntimeValue -> ServiceOutcome
make_token arg = match binary_args(arg) {
    Some((kind, text)) => construct_token((kind, text))
    None => bad_argument ()
}

construct_token : (V.RuntimeValue, V.RuntimeValue) -> ServiceOutcome
construct_token (kind, text) = match kind {
    V.VConstructor(cid, None) => match ordinal_of((cid, 19)) {
        Some(ordinal) => construct_token_spelling((ordinal, text))
        None => bad_argument ()
    }
    _ => bad_argument ()
}

construct_token_spelling : (Int, V.RuntimeValue) -> ServiceOutcome
construct_token_spelling (ordinal, text) = match text {
    V.VString(spelling) => match spelling_fits(spelling) {
        true => construct_checked_token((ordinal, spelling))
        false => ServiceFailed("syntax.expansion-resource")
    }
    _ => bad_argument ()
}

spelling_fits : String -> Bool
spelling_fits spelling = match compare_int((S.byte_length(spelling), 16385)) {
    Lt => true
    _ => false
}

construct_checked_token : (Int, String) -> ServiceOutcome
construct_checked_token (ordinal, spelling) = match HT.validated_kind((ordinal, spelling)) {
    Some(kind) => {
        let token = A.SurfaceToken(kind, ByteSpan(0, 0), A.SourceContext)
        ServiceOk(tag1((20, 0, V.VSyntaxToken(token, spelling))))
    }
    None => ServiceOk(tag0((20, 1)))
}

read_fragment : (V.RuntimeValue, Int) -> ServiceOutcome
read_fragment (arg, category) = match arg {
    V.VSyntaxFragment(actual, tokens, _, protected) => match I.equal((actual, category)) {
        true => match protected {
            V.FragmentChecked(tree) => ServiceOk(tree)
            _ => expose_capture((tokens, 16384))
        }
        false => bad_argument ()
    }
    _ => bad_argument ()
}

// A template's splice boundary admits the capture at its original category.
// Accessing the entire forwarded capture exposes the caller's own structure.
expose_capture : (List<A.SurfaceToken>, Int) -> ServiceOutcome
expose_capture (tokens, fuel) = match tokens {
    Cons(A.SurfaceToken(kind, _, ctx), rest) => match ctx {
        A.DefinitionContext(_, _, _) => {
            let weight = protected_start_weight(kind)
            match I.equal((weight, 1)) {
                true => expose_forwarded_capture((tokens, rest, fuel))
                false => expose_tokens((tokens, Nil, Nil, fuel))
            }
        }
        _ => expose_tokens((tokens, Nil, Nil, fuel))
    }
    _ => expose_tokens((tokens, Nil, Nil, fuel))
}

expose_forwarded_capture : (List<A.SurfaceToken>, List<A.SurfaceToken>, Int) -> ServiceOutcome
expose_forwarded_capture (tokens, rest, fuel) = match take_protected((rest, Nil, 0, fuel)) {
    Some((contents, Nil, left)) => expose_capture((contents, left))
    _ => expose_tokens((tokens, Nil, Nil, fuel))
}

type Delimiter = Parens
    | Braces

type ExposureGroup = ExposureGroup(Delimiter, ByteSpan, List<V.RuntimeValue>)

expose_tokens : (List<A.SurfaceToken>, List<V.RuntimeValue>, List<ExposureGroup>, Int) -> ServiceOutcome
expose_tokens (tokens, current, groups, fuel) = match tokens {
    Nil => match groups {
        Nil => ServiceOk(tag1((10, 0, pack_nodes(current))))
        _ => ServiceFailed("syntax.invalid-handle")
    }
    Cons(token, rest) => match I.equal((fuel, 0)) {
        true => ServiceFailed("syntax.expansion-resource")
        false => expose_step((token, rest, current, groups, sub_int((fuel, 1))))
    }
}

expose_step : (A.SurfaceToken, List<A.SurfaceToken>, List<V.RuntimeValue>, List<ExposureGroup>, Int) -> ServiceOutcome
expose_step (token, rest, current, groups, fuel) = {
    let A.SurfaceToken(kind, span, _) = token
    match kind {
        T.LeftParen => expose_tokens((rest, Nil, Cons(ExposureGroup(Parens, span, current), groups), fuel))
        T.LeftBrace => expose_tokens((rest, Nil, Cons(ExposureGroup(Braces, span, current), groups), fuel))
        T.RightParen => finish_exposure((Parens, span, rest, current, groups, fuel))
        T.RightBrace => finish_exposure((Braces, span, rest, current, groups, fuel))
        T.ProtectedExpressionStart => expose_protected((0, span, rest, current, groups, fuel))
        T.ProtectedTypeStart => expose_protected((1, span, rest, current, groups, fuel))
        T.ProtectedPatternStart => expose_protected((2, span, rest, current, groups, fuel))
        T.ProtectedDeclarationStart => expose_protected((3, span, rest, current, groups, fuel))
        T.ProtectedEnd => bad_argument ()
        _ => expose_tokens((rest, Cons(expose_token(token), current), groups, fuel))
    }
}

expose_protected : (Int, ByteSpan, List<A.SurfaceToken>, List<V.RuntimeValue>, List<ExposureGroup>, Int) -> ServiceOutcome
expose_protected (category, span, rest, current, groups, fuel) = match take_protected((rest, Nil, 0, fuel)) {
    None => bad_argument ()
    Some((contents, remaining, left)) => {
        let fragment = V.VSyntaxFragment(category, contents, span, V.FragmentRaw)
        let node = tag2((12, I.add((3, category)), fragment, span_origin(span)))
        expose_tokens((remaining, Cons(node, current), groups, left))
    }
}

take_protected : (List<A.SurfaceToken>, List<A.SurfaceToken>, Int, Int) -> Option<(List<A.SurfaceToken>, List<A.SurfaceToken>, Int)>
take_protected (tokens, acc, depth, fuel) = match tokens {
    Nil => None
    Cons(token, more) => match I.equal((fuel, 0)) {
        true => None
        false => take_protected_step((token, more, acc, depth, sub_int((fuel, 1))))
    }
}

take_protected_step : (A.SurfaceToken, List<A.SurfaceToken>, List<A.SurfaceToken>, Int, Int) -> Option<(List<A.SurfaceToken>, List<A.SurfaceToken>, Int)>
take_protected_step (token, rest, acc, depth, fuel) = {
    let A.SurfaceToken(kind, _, _) = token
    match kind {
        T.ProtectedEnd => match I.equal((depth, 0)) {
            true => Some((reverse(acc), rest, fuel))
            false => take_protected((rest, Cons(token, acc), sub_int((depth, 1)), fuel))
        }
        _ => take_protected((rest, Cons(token, acc), I.add((depth, protected_start_weight(kind))), fuel))
    }
}

protected_start_weight : T.TokenKind -> Int
protected_start_weight T.ProtectedExpressionStart = 1
protected_start_weight T.ProtectedTypeStart = 1
protected_start_weight T.ProtectedPatternStart = 1
protected_start_weight T.ProtectedDeclarationStart = 1
protected_start_weight _ = 0

exposure_delimiter_matches : (Delimiter, Delimiter) -> Bool
exposure_delimiter_matches (Parens, Parens) = true
exposure_delimiter_matches (Braces, Braces) = true
exposure_delimiter_matches _ = false

finish_exposure : (Delimiter, ByteSpan, List<A.SurfaceToken>, List<V.RuntimeValue>, List<ExposureGroup>, Int) -> ServiceOutcome
finish_exposure (closing, end, rest, current, groups, fuel) = match groups {
    Nil => ServiceFailed("syntax.invalid-handle")
    Cons(group, outside) => {
        let ExposureGroup(opening, start, previous) = group
        match exposure_delimiter_matches((opening, closing)) {
            false => ServiceFailed("syntax.invalid-handle")
            true => {
                let node = exposed_group_node((opening, current, start, end))
                expose_tokens((rest, Cons(node, previous), outside, fuel))
            }
        }
    }
}

exposed_group_node : (Delimiter, List<V.RuntimeValue>, ByteSpan, ByteSpan) -> V.RuntimeValue
exposed_group_node (delimiter, current, start, end) = {
    let ByteSpan(lo, _) = start
    let ByteSpan(_, hi) = end
    let ordinal = match delimiter {
        Parens => 0
        Braces => 1
    }
    let kind = tag0((13, ordinal))
    let tree = tag1((10, 0, pack_nodes(current)))
    let origin = span_origin(ByteSpan(lo, hi))
    let payload = V.VTuple(Cons(kind, Cons(tree, Cons(origin, Nil))))
    tag1((12, 2, payload))
}

pack_nodes : List<V.RuntimeValue> -> V.RuntimeValue
pack_nodes nodes = pack_nodes_acc((nodes, tag0((11, 0))))

pack_nodes_acc : (List<V.RuntimeValue>, V.RuntimeValue) -> V.RuntimeValue
pack_nodes_acc (nodes, rest) = match nodes {
    Nil => rest
    Cons(first, more) => pack_nodes_acc((more, tag2((11, 1, first, rest))))
}

expose_token : A.SurfaceToken -> V.RuntimeValue
expose_token token = {
    let A.SurfaceToken(kind, sp, ctx) = token
    let origin = span_origin(sp)
    match kind {
        T.Identifier(name) => tag2((12, 1, V.VSyntaxIdentifier(A.SpannedName(name, sp, ctx)), origin))
        T.UpperIdentifier(name) => tag2((12, 1, V.VSyntaxIdentifier(A.SpannedName(name, sp, ctx)), origin))
        _ => tag2((12, 0, V.VSyntaxToken(token, exposed_spelling((kind, sp, ctx))), origin))
    }
}

exposed_spelling : (T.TokenKind, ByteSpan, A.SyntaxContext) -> String
exposed_spelling (kind, ByteSpan(lo, hi), ctx) = match kind {
    T.LineEnd => match ctx {
        A.SourceContext => match I.equal((I.add((lo, 2)), hi)) {
            true => "\r\n"
            false => "\n"
        }
        _ => "\n"
    }
    _ => HT.token_spelling(kind)
}

identifier : (Int, V.RuntimeValue, Int) -> ServiceOutcome
identifier (mode, arg, step) = match triple_args(arg) {
    Some((input, text, origin)) => identifier_input((mode, input, text, origin, step))
    None => bad_argument ()
}

identifier_input : (Int, V.RuntimeValue, V.RuntimeValue, V.RuntimeValue, Int) -> ServiceOutcome
identifier_input (mode, input, text, origin, step) = match input {
    V.VSyntaxInput(_, _, _, context, _, caller) => identifier_text((context, name_context((mode, context, caller, step)), text, origin))
    _ => bad_argument ()
}

name_context : (Int, A.SyntaxContext, A.SyntaxContext, Int) -> A.SyntaxContext
name_context (mode, context, caller, step) = match I.equal((mode, 16)) {
    true => A.FreshContext(I.add((I.mul((context_mark(context), 1000000000)), step)), None)
    false => match I.equal((mode, 17)) {
        true => context
        false => generated_caller_context(caller)
    }
}

generated_caller_context : A.SyntaxContext -> A.SyntaxContext
generated_caller_context A.SourceContext = A.CallerContext(None)
generated_caller_context context = context

context_mark : A.SyntaxContext -> Int
context_mark (A.DefinitionContext(_, mark, _)) = mark
context_mark (A.FreshContext(mark, _)) = mark
context_mark A.SourceContext = 0
context_mark (A.CallerContext(_)) = 0

context_owner : A.SyntaxContext -> Option<Int>
context_owner (A.DefinitionContext(owner, _, _)) = Some(owner)
context_owner _ = None

identifier_text : (A.SyntaxContext, A.SyntaxContext, V.RuntimeValue, V.RuntimeValue) -> ServiceOutcome
identifier_text (def_context, context, text, origin) = match text {
    V.VString(spelling) => match spelling_fits(spelling) {
        true => construct_checked_identifier((def_context, context, spelling, origin))
        false => ServiceFailed("syntax.expansion-resource")
    }
    _ => bad_argument ()
}

origin_diagnostic_owner : (A.SyntaxContext, ByteSpan, V.SyntaxOriginKind) -> Option<(Int, ByteSpan)>
origin_diagnostic_owner (def_context, span, kind) = match kind {
    V.DefinitionOrigin => match context_owner(def_context) {
        Some(owner) => Some((owner, span))
        None => None
    }
    V.CallerOrigin => None
}

construct_checked_identifier : (A.SyntaxContext, A.SyntaxContext, String, V.RuntimeValue) -> ServiceOutcome
construct_checked_identifier (def_context, context, spelling, origin) = match origin {
    V.VSyntaxOrigin(V.SyntaxOrigin(span, kind, _, _, _)) => match HT.is_identifier(spelling) {
        true => {
            let diag_origin = origin_diagnostic_owner((def_context, span, kind))
            ServiceOk(tag1((18, 0, V.VSyntaxIdentifier(A.SpannedName(spelling, span, A.context_with_origin((context, diag_origin)))))))
        }
        false => ServiceOk(tag0((18, 1)))
    }
    _ => bad_argument ()
}

combine_origins : V.RuntimeValue -> ServiceOutcome
combine_origins arg = match binary_args(arg) {
    Some((input, origins)) => match input {
        V.VSyntaxInput(_, _, _, _, _, _) => combine_origin_list(origins)
        _ => bad_argument ()
    }
    None => bad_argument ()
}

span_origin : ByteSpan -> V.RuntimeValue
span_origin span = V.VSyntaxOrigin(V.SyntaxOrigin(span, V.CallerOrigin, Nil, 1, 1))

combine_origin_list : V.RuntimeValue -> ServiceOutcome
combine_origin_list origins = match read_origins((origins, Nil, 4096)) {
    Some(Nil) => ServiceOk(tag0((17, 1)))
    Some(Cons(first, rest)) => {
        let V.SyntaxOrigin(span, kind, _, _, _) = first
        combined_origin((span, kind, Cons(first, rest)))
    }
    None => bad_argument ()
}

combined_origin : (ByteSpan, V.SyntaxOriginKind, List<V.SyntaxOrigin>) -> ServiceOutcome
combined_origin (primary, kind, causes) = match origin_budget((causes, 1, 1)) {
    Some((size, depth)) => ServiceOk(tag1((17, 0, V.VSyntaxOrigin(V.SyntaxOrigin(primary, kind, causes, size, depth)))))
    None => ServiceFailed("runtime.resource-capacity")
}

origin_budget : (List<V.SyntaxOrigin>, Int, Int) -> Option<(Int, Int)>
origin_budget (causes, size, depth) = match causes {
    Nil => Some((size, depth))
    Cons(cause, rest) => {
        let V.SyntaxOrigin(_, _, _, weight, tall) = cause
        let next_size = I.add((size, weight))
        let next_depth = match compare_int((tall, depth)) {
            Lt => depth
            _ => I.add((tall, 1))
        }
        match (compare_int((next_size, 131073)), compare_int((next_depth, 129))) {
            (Lt, Lt) => origin_budget((rest, next_size, next_depth))
            _ => None
        }
    }
}

read_origins : (V.RuntimeValue, List<V.SyntaxOrigin>, Int) -> Option<List<V.SyntaxOrigin>>
read_origins (origins, acc, fuel) = match I.equal((fuel, 0)) {
    true => None
    false => read_origins_step((origins, acc, sub_int((fuel, 1))))
}

read_origins_step : (V.RuntimeValue, List<V.SyntaxOrigin>, Int) -> Option<List<V.SyntaxOrigin>>
read_origins_step (origins, acc, fuel) = match origins {
    V.VConstructor(cid, None) => match tag_is((cid, 14, 0)) {
        true => Some(reverse(acc))
        false => None
    }
    V.VConstructor(cid, Some(pair)) => match tag_is((cid, 14, 1)) {
        true => match binary_args(pair) {
            Some((V.VSyntaxOrigin(origin), rest)) => read_origins((rest, Cons(origin, acc), fuel))
            _ => None
        }
        false => None
    }
    _ => None
}

// Walk syntax output with an explicit work list and one shared node/token budget.
type OutputWork =
    WorkSyntax(V.RuntimeValue, A.SyntaxContext, Int)
    | WorkNodes(V.RuntimeValue, A.SyntaxContext, Int)
    | WorkNode(V.RuntimeValue, A.SyntaxContext, Int)
    | WorkTokens(List<A.SurfaceToken>)
    | WorkToken(A.SurfaceToken)

type Flattened = Flat(List<A.SurfaceToken>)
    | FlatFailure(String)

flatten_syntax : (V.RuntimeValue, A.SyntaxContext) -> Flattened
flatten_syntax (tree, context) = flatten_output((Cons(WorkSyntax(tree, context, 0), Nil), Nil, 16384))

flatten_output : (List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_output (work, acc, fuel) = match work {
    Nil => Flat(reverse(acc))
    Cons(item, rest) => match I.equal((fuel, 0)) {
        true => FlatFailure("syntax.expansion-resource")
        false => flatten_step((item, rest, acc, sub_int((fuel, 1))))
    }
}

flatten_step : (OutputWork, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_step (item, rest, acc, fuel) = match item {
    WorkToken(token) => flatten_output((rest, Cons(token, acc), fuel))
    WorkTokens(tokens) => match tokens {
        Nil => flatten_output((rest, acc, fuel))
        Cons(first, more) => flatten_output((Cons(WorkTokens(more), rest), Cons(first, acc), fuel))
    }
    WorkSyntax(tree, context, depth) => flatten_wrapper((tree, context, depth, rest, acc, fuel))
    WorkNodes(nodes, context, depth) => flatten_nodes((nodes, context, depth, rest, acc, fuel))
    WorkNode(node, context, depth) => flatten_node((node, context, depth, rest, acc, fuel))
}

invalid_output : Unit -> Flattened
invalid_output () = FlatFailure("syntax.invalid-output")

flatten_wrapper : (V.RuntimeValue, A.SyntaxContext, Int, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_wrapper (tree, context, depth, rest, acc, fuel) = match tree {
    V.VConstructor(cid, Some(nodes)) => match tag_is((cid, 10, 0)) {
        true => flatten_output((Cons(WorkNodes(nodes, context, depth), rest), acc, fuel))
        false => invalid_output ()
    }
    _ => invalid_output ()
}

flatten_nodes : (V.RuntimeValue, A.SyntaxContext, Int, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_nodes (nodes, context, depth, rest, acc, fuel) = match nodes {
    V.VConstructor(cid, None) => match tag_is((cid, 11, 0)) {
        true => flatten_output((rest, acc, fuel))
        false => invalid_output ()
    }
    V.VConstructor(cid, Some(pair)) => match tag_is((cid, 11, 1)) {
        true => match binary_args(pair) {
            Some((node, tail)) => flatten_output((Cons(WorkNode(node, context, depth), Cons(WorkNodes(tail, context, depth), rest)), acc, fuel))
            _ => invalid_output ()
        }
        false => invalid_output ()
    }
    _ => invalid_output ()
}

flatten_node : (V.RuntimeValue, A.SyntaxContext, Int, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_node (node, context, depth, rest, acc, fuel) = match node {
    V.VConstructor(cid, Some(payload)) => match ordinal_of((cid, 12)) {
        Some(ordinal) => flatten_node_ordinal((ordinal, payload, context, depth, rest, acc, fuel))
        None => invalid_output ()
    }
    _ => invalid_output ()
}

flatten_node_ordinal : (Int, V.RuntimeValue, A.SyntaxContext, Int, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_node_ordinal (ordinal, payload, context, depth, rest, acc, fuel) = match I.equal((ordinal, 2)) {
    true => flatten_group_node((payload, context, depth, rest, acc, fuel))
    false => match node_items((ordinal, payload, context)) {
        Some(items) => flatten_output((push_items((reverse(items), rest)), acc, fuel))
        None => invalid_output ()
    }
}

flatten_group_node : (V.RuntimeValue, A.SyntaxContext, Int, List<OutputWork>, List<A.SurfaceToken>, Int) -> Flattened
flatten_group_node (payload, context, depth, rest, acc, fuel) = {
    let next_depth = I.add((depth, 1))
    match compare_int((next_depth, 129)) {
        Lt => match explicit_group((payload, context, next_depth)) {
            Some(items) => flatten_output((push_items((reverse(items), rest)), acc, fuel))
            None => invalid_output ()
        }
        _ => FlatFailure("syntax.transformer-failed")
    }
}

push_items : (List<OutputWork>, List<OutputWork>) -> List<OutputWork>
push_items (items, rest) = match items {
    Nil => rest
    Cons(first, more) => push_items((more, Cons(first, rest)))
}

node_items : (Int, V.RuntimeValue, A.SyntaxContext) -> Option<List<OutputWork>>
node_items (ordinal, payload, context) = match binary_args(payload) {
    Some((value, V.VSyntaxOrigin(V.SyntaxOrigin(span, _, _, _, _)))) => node_pair((ordinal, value, span, context))
    _ => None
}

node_pair : (Int, V.RuntimeValue, ByteSpan, A.SyntaxContext) -> Option<List<OutputWork>>
node_pair (ordinal, value, span, context) = match value {
    V.VSyntaxToken(token, _) => match I.equal((ordinal, 0)) {
        true => single_work_token(token_with_origin((token, span, context)))
        false => None
    }
    V.VSyntaxIdentifier(name) => match I.equal((ordinal, 1)) {
        true => single_work_token(identifier_token(name))
        false => None
    }
    V.VSyntaxFragment(category, tokens, _, _) => fragment_items((ordinal, category, tokens, span))
    _ => None
}

token_with_origin : (A.SurfaceToken, ByteSpan, A.SyntaxContext) -> A.SurfaceToken
token_with_origin (token, span, context) = {
    let A.SurfaceToken(kind, ByteSpan(lo, hi), _) = token
    match (I.equal((lo, 0)), I.equal((hi, 0))) {
        (true, true) => A.SurfaceToken(kind, span, context)
        _ => token
    }
}

identifier_token : A.SpannedName -> A.SurfaceToken
identifier_token (A.SpannedName(name, span, context)) = A.SurfaceToken(HT.identifier_kind(name), span, context)

single_work_token : A.SurfaceToken -> Option<List<OutputWork>>
single_work_token token = Some(Cons(WorkToken(token), Nil))

fragment_items : (Int, Int, List<A.SurfaceToken>, ByteSpan) -> Option<List<OutputWork>>
fragment_items (ordinal, category, tokens, span) = match I.equal((ordinal, I.add((category, 3)))) {
    false => None
    true => {
        let open = WorkToken(A.SurfaceToken(fragment_start(category), span, A.SourceContext))
        let close = WorkToken(A.SurfaceToken(T.ProtectedEnd, span, A.SourceContext))
        Some(Cons(open, Cons(WorkTokens(tokens), Cons(close, Nil))))
    }
}

fragment_start : Int -> T.TokenKind
fragment_start category = match I.equal((category, 0)) {
    true => T.ProtectedExpressionStart
    false => match I.equal((category, 1)) {
        true => T.ProtectedTypeStart
        false => match I.equal((category, 2)) {
            true => T.ProtectedPatternStart
            false => T.ProtectedDeclarationStart
        }
    }
}

explicit_group : (V.RuntimeValue, A.SyntaxContext, Int) -> Option<List<OutputWork>>
explicit_group (arg, context, depth) = match triple_args(arg) {
    Some((V.VConstructor(cid, None), tree, V.VSyntaxOrigin(V.SyntaxOrigin(span, _, _, _, _)))) => match ordinal_of((cid, 13)) {
        Some(ordinal) => delimiter_items((ordinal, tree, span, context, depth))
        None => None
    }
    _ => None
}

delimiter_items : (Int, V.RuntimeValue, ByteSpan, A.SyntaxContext, Int) -> Option<List<OutputWork>>
delimiter_items (ordinal, tree, span, context, depth) = match I.equal((ordinal, 0)) {
    true => Some(group_items((false, WorkSyntax(tree, context, depth), span)))
    false => match I.equal((ordinal, 1)) {
        true => Some(group_items((true, WorkSyntax(tree, context, depth), span)))
        false => None
    }
}

group_items : (Bool, OutputWork, ByteSpan) -> List<OutputWork>
group_items (braces, item, span) = {
    let (left, right) = match braces {
        true => (T.LeftBrace, T.RightBrace)
        false => (T.LeftParen, T.RightParen)
    }
    let open = WorkToken(A.SurfaceToken(left, span, A.SourceContext))
    let close = WorkToken(A.SurfaceToken(right, span, A.SourceContext))
    Cons(open, Cons(item, Cons(close, Nil)))
}

lex_fragment : (List<A.SurfaceToken>, ByteSpan) -> T.Lexed
lex_fragment (tokens, span) = T.Lexed(reverse(lex_fragment_acc((tokens, Nil, span))), Nil)

lex_fragment_acc : (List<A.SurfaceToken>, List<T.Token>, ByteSpan) -> List<T.Token>
lex_fragment_acc (tokens, acc, span) = match tokens {
    Nil => Cons(T.Token(T.EndOfFile, span, T.PlainContext), acc)
    Cons(tok, rest) => {
        let A.SurfaceToken(kind, location, context) = tok
        let parsed = T.Token(kind, location, token_context(context))
        lex_fragment_acc((rest, Cons(parsed, acc), span))
    }
}

token_context : A.SyntaxContext -> T.TokenContext
token_context A.SourceContext = T.PlainContext
token_context (A.CallerContext(origin)) = T.CallerTokenContext(origin)
token_context (A.DefinitionContext(owner, mark, origin)) = T.DefinitionTokenContext(owner, mark, origin)
token_context (A.FreshContext(mark, origin)) = T.FreshTokenContext(mark, origin)

parse_fragment : (Int, V.RuntimeValue) -> ServiceOutcome
parse_fragment (category, arg) = match binary_args(arg) {
    Some((input, tree)) => parse_with_input((category, input, tree))
    None => bad_argument ()
}

parse_with_input : (Int, V.RuntimeValue, V.RuntimeValue) -> ServiceOutcome
parse_with_input (category, input, tree) = match input {
    V.VSyntaxInput(_, inv, definition, context, matchers, _) => match flatten_syntax((tree, context)) {
        Flat(tokens) => parse_complete_fragment((category, tokens, inv, definition, tree, matchers))
        FlatFailure(reason) => ServiceFailed(reason)
    }
    _ => bad_argument ()
}

fragment_diagnostic_span : (List<A.SurfaceToken>, ByteSpan, Option<T.TokenKind>) -> ByteSpan
fragment_diagnostic_span (tokens, primary, found) = match found {
    Some(T.EndOfFile) => final_token_span((tokens, primary))
    _ => primary
}

final_token_span : (List<A.SurfaceToken>, ByteSpan) -> ByteSpan
final_token_span (tokens, previous) = match tokens {
    Nil => previous
    Cons(A.SurfaceToken(_, span, _), rest) => final_token_span((rest, span))
}

parse_complete_fragment : (Int, List<A.SurfaceToken>, ByteSpan, ByteSpan, V.RuntimeValue, SE.MatcherEnv) -> ServiceOutcome
parse_complete_fragment (category, tokens, inv, definition, tree, matchers) = {
    let lexed = lex_fragment((tokens, inv))
    let parsed = parse_lexed_fragment((category, lexed, matchers))
    let C.Parsed(_, _, diags, resource, _) = parsed
    match resource {
        Some(_) => ServiceFailed("syntax.expansion-resource")
        None => finish_fragment_parse((category, tokens, inv, definition, diags, parsed, tree))
    }
}

parse_lexed_fragment : (Int, T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_lexed_fragment (category, lexed, matchers) = match I.equal((category, 0)) {
    true => P.parse_expression_fragment((lexed, matchers))
    false => parse_nonexpression_fragment((category, lexed, matchers))
}

parse_nonexpression_fragment : (Int, T.Lexed, SE.MatcherEnv) -> C.Parsed
parse_nonexpression_fragment (category, lexed, matchers) = match I.equal((category, 1)) {
    true => P.parse_type_fragment((lexed, matchers))
    false => match I.equal((category, 2)) {
        true => P.parse_pattern_fragment((lexed, matchers))
        false => P.parse_declaration_fragment((lexed, matchers))
    }
}

finish_fragment_parse : (Int, List<A.SurfaceToken>, ByteSpan, ByteSpan, List<C.ParseDiagnostic>, C.Parsed, V.RuntimeValue) -> ServiceOutcome
finish_fragment_parse (category, tokens, inv, definition, diags, parsed, tree) = match diags {
    Cons(first, _) => {
        let C.ParseDiagnostic(reason, primary, _, found, _, _) = first
        let origin = fragment_diagnostic_span((tokens, primary, found))
        rejected_parse((reason, origin))
    }
    Nil => match complete_fragment((category, parsed)) {
        false => rejected_parse(("parse.expected-form", definition))
        true => {
            let ordinal = match I.equal((category, 0)) {
                true => 0
                false => I.add((category, 1))
            }
            ServiceOk(tag1((21, ordinal, V.VSyntaxFragment(category, tokens, inv, V.FragmentChecked(tree)))))
        }
    }
}

complete_fragment : (Int, C.Parsed) -> Bool
complete_fragment (category, parsed) = match I.equal((category, 3)) {
    true => match project_declaration_fragment(parsed) {
        Some(decl) => ordinary_declaration(decl)
        None => false
    }
    false => {
        let C.Parsed(_, _, _, _, root) = parsed
        match root {
            None => false
            Some(_) => true
        }
    }
}

ordinary_declaration : A.Decl -> Bool
ordinary_declaration (A.DeclSyntax(_, _, _, _, _, _)) = false
ordinary_declaration (A.DeclSyntaxInvocation(_, _, _)) = false
ordinary_declaration _ = true

rejected_parse : (String, ByteSpan) -> ServiceOutcome
rejected_parse (reason, span) = ServiceOk(tag1((21, 1, V.VSyntaxParseFailure(reason, span))))

/// Decodes the canonical result without exposing opaque handles to expanded source.
pub decode_result : (V.RuntimeValue, ByteSpan, A.SyntaxContext) -> HostResult
decode_result (result, span, context) = match result {
    V.VConstructor(cid, Some(body)) => match ordinal_of((cid, 23)) {
        Some(ordinal) => decode_macro_body((ordinal, body, span, context))
        None => HostRejected("syntax.invalid-output", span)
    }
    _ => HostRejected("syntax.invalid-output", span)
}

decode_macro_body : (Int, V.RuntimeValue, ByteSpan, A.SyntaxContext) -> HostResult
decode_macro_body (ordinal, body, span, context) = match I.equal((ordinal, 0)) {
    true => match flatten_syntax((body, context)) {
        Flat(tokens) => HostExpanded(tokens)
        FlatFailure(reason) => HostRejected(reason, span)
    }
    false => match I.equal((ordinal, 1)) {
        true => decode_rejection((body, span))
        false => HostRejected("syntax.invalid-output", span)
    }
}

decode_rejection : (V.RuntimeValue, ByteSpan) -> HostResult
decode_rejection (body, span) = match body {
    V.VConstructor(cid, Some(payload)) => match tag_is((cid, 22, 1)) {
        true => match payload {
            V.VSyntaxParseFailure(reason, location) => HostRejected(reason, location)
            _ => HostRejected("syntax.invalid-output", span)
        }
        false => decode_authored_rejection((cid, payload, span))
    }
    _ => HostRejected("syntax.invalid-output", span)
}

decode_authored_rejection : (ID.ConstructorId, V.RuntimeValue, ByteSpan) -> HostResult
decode_authored_rejection (cid, payload, span) = match tag_is((cid, 22, 0)) {
    true => match triple_args(payload) {
        Some((V.VString(message), V.VSyntaxOrigin(V.SyntaxOrigin(origin, kind, causes, _, _)), related)) => decode_authored_origins((message, origin, kind, causes, related))
        _ => HostRejected("syntax.invalid-output", span)
    }
    false => HostRejected("syntax.invalid-output", span)
}

decode_authored_origins : (String, ByteSpan, V.SyntaxOriginKind, List<V.SyntaxOrigin>, V.RuntimeValue) -> HostResult
decode_authored_origins (message, primary, kind, causes, related) = match read_origins((related, Nil, 4096)) {
    Some(origins) => match origin_spans((Cons(causes, Cons(origins, Nil)), Nil, 4096)) {
        Some(selected) => HostAuthoredRejection(message, primary, origin_is_definition(kind), selected)
        None => HostRejected("syntax.expansion-resource", primary)
    }
    None => HostRejected("syntax.invalid-output", primary)
}

origin_is_definition : V.SyntaxOriginKind -> Bool
origin_is_definition V.DefinitionOrigin = true
origin_is_definition V.CallerOrigin = false

origin_spans : (List<List<V.SyntaxOrigin>>, List<ByteSpan>, Int) -> Option<List<ByteSpan>>
origin_spans (work, acc, fuel) = match work {
    Nil => Some(reverse(acc))
    Cons(Nil, more) => origin_spans((more, acc, fuel))
    Cons(Cons(origin, rest), more) => match I.equal((fuel, 0)) {
        true => None
        false => {
            let V.SyntaxOrigin(span, _, causes, _, _) = origin
            let left = sub_int((fuel, 1))
            match causes {
                Nil => origin_spans((Cons(rest, more), Cons(span, acc), left))
                Cons(_, _) => origin_spans((Cons(causes, Cons(rest, more)), acc, left))
            }
        }
    }
}

/// Executes only canonical compiler Syntax services.
pub apply_service : (Int, V.RuntimeValue, Int) -> ServiceOutcome
apply_service (operation, arg, step) = match I.equal((operation, 1)) {
    true => capture(arg)
    false => apply_metadata_service((operation, arg, step))
}

apply_metadata_service : (Int, V.RuntimeValue, Int) -> ServiceOutcome
apply_metadata_service (operation, arg, step) = match compare_int((operation, 7)) {
    Lt => read_metadata((operation, arg))
    _ => apply_fragment_service((operation, arg, step))
}

read_metadata : (Int, V.RuntimeValue) -> ServiceOutcome
read_metadata (operation, arg) = match I.equal((operation, 2)) {
    true => read_origin((arg, false))
    false => match I.equal((operation, 3)) {
        true => read_origin((arg, true))
        false => read_lexical_metadata((operation, arg))
    }
}

read_lexical_metadata : (Int, V.RuntimeValue) -> ServiceOutcome
read_lexical_metadata (operation, arg) = match I.equal((operation, 4)) {
    true => read_token_kind(arg)
    false => match I.equal((operation, 5)) {
        true => read_token_spelling(arg)
        false => read_identifier_spelling(arg)
    }
}

apply_fragment_service : (Int, V.RuntimeValue, Int) -> ServiceOutcome
apply_fragment_service (operation, arg, step) = match compare_int((operation, 11)) {
    Lt => read_fragment((arg, sub_int((operation, 7))))
    _ => apply_constructor_service((operation, arg, step))
}

apply_constructor_service : (Int, V.RuntimeValue, Int) -> ServiceOutcome
apply_constructor_service (operation, arg, step) = match I.equal((operation, 11)) {
    true => make_token(arg)
    false => match compare_int((operation, 16)) {
        Lt => parse_fragment((sub_int((operation, 12)), arg))
        _ => apply_identifier_service((operation, arg, step))
    }
}

apply_identifier_service : (Int, V.RuntimeValue, Int) -> ServiceOutcome
apply_identifier_service (operation, arg, step) = match compare_int((operation, 19)) {
    Lt => identifier((operation, arg, step))
    _ => combine_origins(arg)
}

/// Compiles the private quotation ABI only in an invocation-owned evaluator.
pub apply_quote : (Int, V.RuntimeValue, ByteSpan, Int) -> ServiceOutcome
apply_quote (ordinal, arg, span, mark) = match I.equal((ordinal, 20)) {
    true => quote_literal((arg, span, mark))
    false => match I.equal((ordinal, 21)) {
        true => quote_join((arg, span))
        false => quote_protect(arg)
    }
}

quote_literal : (V.RuntimeValue, ByteSpan, Int) -> ServiceOutcome
quote_literal (arg, span, mark) = match triple_args(arg) {
    Some((V.VString(tag), V.VString(payload), V.VInt(owner))) => match HT.quotation_kind((tag, payload)) {
        Some(T.EndOfFile) => quote_fragment((Nil, span, 0))
        Some(kind) => {
            let token = A.SurfaceToken(kind, span, A.DefinitionContext(owner, mark, None))
            quote_fragment((Cons(token, Nil), span, 1))
        }
        None => bad_argument ()
    }
    _ => bad_argument ()
}

quote_fragment : (List<A.SurfaceToken>, ByteSpan, Int) -> ServiceOutcome
quote_fragment (tokens, span, count) = ServiceOk(V.VSyntaxFragment(0, tokens, span, V.FragmentQuote(count)))

quote_join : (V.RuntimeValue, ByteSpan) -> ServiceOutcome
quote_join (arg, span) = match binary_args(arg) {
    Some((a, b)) => join_quoted_fragments((a, b, span))
    None => bad_argument ()
}

join_quoted_fragments : (V.RuntimeValue, V.RuntimeValue, ByteSpan) -> ServiceOutcome
join_quoted_fragments (first, second, span) = match first {
    V.VSyntaxFragment(_, left, _, V.FragmentQuote(n)) => join_right_fragment((left, n, second, span))
    _ => bad_argument ()
}

join_right_fragment : (List<A.SurfaceToken>, Int, V.RuntimeValue, ByteSpan) -> ServiceOutcome
join_right_fragment (left, n, second, span) = match second {
    V.VSyntaxFragment(_, right, _, V.FragmentQuote(m)) => {
        let size = I.add((n, m))
        match compare_int((size, 16385)) {
            Lt => quote_fragment((append((left, right)), span, size))
            _ => ServiceFailed("syntax.expansion-resource")
        }
    }
    _ => bad_argument ()
}

quote_protect : V.RuntimeValue -> ServiceOutcome
quote_protect arg = match arg {
    V.VSyntaxFragment(category, tokens, span, _) => match I.equal((category, 0)) {
        true => protect_quote_tokens((tokens, span))
        false => bad_argument ()
    }
    _ => bad_argument ()
}

protect_quote_tokens : (List<A.SurfaceToken>, ByteSpan) -> ServiceOutcome
protect_quote_tokens (tokens, span) = {
    let opening = A.SurfaceToken(T.ProtectedExpressionStart, span, A.SourceContext)
    let closing = A.SurfaceToken(T.ProtectedEnd, span, A.SourceContext)
    let size = quote_token_count((tokens, 2))
    match compare_int((size, 16385)) {
        Lt => quote_fragment((Cons(opening, append((tokens, Cons(closing, Nil)))), span, size))
        _ => ServiceFailed("syntax.expansion-resource")
    }
}

quote_token_count : (List<A.SurfaceToken>, Int) -> Int
quote_token_count (tokens, acc) = match tokens {
    Nil => acc
    Cons(_, rest) => match compare_int((acc, 16385)) {
        Lt => quote_token_count((rest, I.add((acc, 1))))
        _ => acc
    }
}
