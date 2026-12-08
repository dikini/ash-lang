//! Typed exception effect (`Exception<E>`, `IException`), `Outcome<T, E>`, `run_exception_to`, and `try`/`catch` syntax macros.

import @builtin.compiler.syntax as Syntax
import effect_syntax as Form

/// Handler interface for raising a typed exception value `E`.
pub interface IException<H, E, A> {
    raise : (H, E) -> A
}

/// Typed exception effect carrying payload `E`.
pub effect Exception<E> handler<H, A> uses IException<H, E, A>

/// Function-backed exception handler that invokes `on_error` on `raise`.
pub impl IException<E -> A, E, A> {
    raise (on_error, problem) = on_error problem
}

/// Result of running an exception-raising computation (`Ok(value)` or `Err(error)`).
pub type Outcome<T, E> = Ok(T)
    | Err(E)

/// Continuation runner that translates `Exception<E>` into an `Outcome<T, E>` passed to `finish`.
pub run_exception_to<T, E, A, R : EffectRow> : (Outcome<T, E> -> A) -> (
    (E -> A, T -> A) -> A ! {| R}
) -> A ! {| R}
run_exception_to finish body = {
    let on_error : E -> A = fn(problem) {
        finish (Err problem)
    }
    let on_success : T -> A = fn(value) {
        finish (Ok value)
    }
    body (on_error, on_success)
}

group_contract<T, E, Args, A, R : EffectRow> : (
    (Outcome<T, E> -> A) -> (Args -> A ! {| R}) -> A ! {| R}
) -> (Outcome<T, E> -> A) -> (Args -> A ! {| R}) -> A ! {| R}
group_contract runner = runner

map_failure<E, Tag, A> : (Tag -> A) -> (E -> Tag) -> E -> A
map_failure fail tag problem = fail (tag problem)

/// Surface `try ... catch ...` macro that handles `IException.raise` and returns `Outcome`.
pub syntax try $( $effect:type )? $body:block $( catch $problem:ident $( : $payload:type )? $recover:block )+ => using expand_try

type CatchForms = CatchForms(Form.Fragment, Form.Fragment, Form.Fragment)
    | MissingAnnotation(Syntax.Origin)

expand_try : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
expand_try input = {
    let origin = Syntax.invocation_origin input
    match (Syntax.capture(input, 0), Syntax.capture(input, 1), Syntax.capture(input, 2), Syntax.capture(input, 3), Syntax.capture(input, 4)) {
        (Syntax.Captured(Syntax.RepeatedCapture(keys)), Syntax.Captured(Syntax.ExpressionCapture(body)), Syntax.Captured(Syntax.RepeatedCapture(names)), Syntax.Captured(Syntax.RepeatedCapture(payloads)), Syntax.Captured(Syntax.RepeatedCapture(recoveries))) => {
            let grouped = match names {
                Syntax.MoreCaptures(_, Syntax.MoreCaptures(_, _)) => true
                _ => false
            }
            let identity = fn(value) {
                value
            }
            match catch_forms(names, payloads, recoveries, origin, grouped, identity) {
                CatchForms(predicates, slots, arms) => {
                    let selection = Form.Join(Form.Name "matching", Form.parentheses predicates)
                    let runner = match grouped {
                        true => group_runner slots
                        false => Form.Name "run_exception_to"
                    }
                    let handled = Form.handle(Form.key_list(keys, origin), selection, Form.Name "continuation", runner, Form.Kept(Syntax.ExpressionNode(body, origin)))
                    Form.expand(input, match_result(handled, arms))
                }
                MissingAnnotation(location) => Syntax.Rejected(Syntax.MacroDiagnostic("each of several catch clauses needs a payload annotation", location, Syntax.NoOrigins))
            }
        }
        _ => Syntax.Rejected(Syntax.MacroDiagnostic("malformed try expression", origin, Syntax.NoOrigins))
    }
}

catch_forms : (Syntax.Captures, Syntax.Captures, Syntax.Captures, Syntax.Origin, Bool, Form.Fragment -> Form.Fragment) -> CatchForms
catch_forms (Syntax.MoreCaptures(Syntax.IdentifierCapture(name, location), names), Syntax.MoreCaptures(Syntax.RepeatedCapture(payload), payloads), Syntax.MoreCaptures(Syntax.ExpressionCapture(recovery), recoveries), origin, grouped, wrap) = {
    let annotation = Form.annotation(payload, origin)
    match (grouped, annotation) {
        (true, Form.Empty) => MissingAnnotation location
        _ => {
            let owner = Form.Join(Form.Name "IException", Form.Punctuation(Syntax.Dot, "."))
            let predicate = Form.Join(owner, Form.Join(Form.Name "raise", annotation))
            let binder = Form.Kept(Syntax.IdentifierNode(name, location))
            let tagged = fn(value) {
                match (grouped, names) {
                    (true, Syntax.MoreCaptures(_, _)) => wrap (constructor("Ok", value))
                    _ => wrap value
                }
            }
            let arm = match_arm(constructor("Err", tagged binder), constructor("Err", Form.Kept(Syntax.ExpressionNode(recovery, origin))))
            let adapter = match grouped {
                true => callback(annotation, tagged (Form.Name "typed"))
                false => Form.Empty
            }
            match names {
                Syntax.NoCaptures => CatchForms(predicate, adapter, arm)
                _ => {
                    let wrap_rest = fn(value) {
                        wrap (constructor("Err", value))
                    }
                    match catch_forms(names, payloads, recoveries, origin, grouped, wrap_rest) {
                        CatchForms(rest, slots, arms) => CatchForms(
                            Form.Join(predicate, Form.Join(comma (), rest)),
                            Form.Join(adapter, Form.Join(comma (), slots)),
                            Form.Join(arm, arms)
                        )
                        MissingAnnotation(at) => MissingAnnotation at
                    }
                }
            }
        }
    }
}
catch_forms (_, _, _, origin, _, _) = MissingAnnotation origin

comma : Unit -> Form.Fragment
comma () = Form.Punctuation(Syntax.Comma, ",")

constructor : (String, Form.Fragment) -> Form.Fragment
constructor (name, argument) = Form.Join(Form.Name name, Form.parentheses argument)

block : Form.Fragment -> Form.Fragment
block contents = Form.braces (Form.Join(Form.line (), Form.Join(contents, Form.line ())))

anonymous : (Form.Fragment, Form.Fragment) -> Form.Fragment
anonymous (parameter, body) = Form.Join(Form.Punctuation(Syntax.Fn, "fn"), Form.Join(Form.parentheses parameter, block body))

callback : (Form.Fragment, Form.Fragment) -> Form.Fragment
callback (annotation, tagged) = {
    let binding = Form.Join(Form.Punctuation(Syntax.Let, "let"), Form.Join(Form.Name "typed", annotation))
    let initializer = Form.Join(Form.Punctuation(Syntax.Equal, "="), Form.Name "problem")
    let tag = anonymous(Form.Name "problem", Form.Join(binding, Form.Join(initializer, Form.Join(Form.line (), tagged))))
    Form.Join(Form.Name "map_failure", Form.Join(Form.Name "fail", Form.parentheses tag))
}

group_runner : Form.Fragment -> Form.Fragment
group_runner slots = {
    let args = Form.Join(slots, Form.Join(comma (), Form.Name "next"))
    let call = Form.Join(Form.Name "body", Form.parentheses args)
    let parameters = Form.Join(Form.Name "fail", Form.Join(comma (), Form.Name "next"))
    let run = Form.Join(Form.Name "run_exception_to", Form.Join(Form.Name "finish", Form.parentheses (anonymous(parameters, call))))
    let runner = anonymous(Form.Name "finish", anonymous(Form.Name "body", run))
    Form.Join(Form.Name "group_contract", Form.parentheses runner)
}

match_arm : (Form.Fragment, Form.Fragment) -> Form.Fragment
match_arm (pattern, value) = Form.Join(pattern, Form.Join(Form.Punctuation(Syntax.FatArrow, "=>"), Form.Join(value, Form.line ())))

match_result : (Form.Fragment, Form.Fragment) -> Form.Fragment
match_result (handled, arms) = {
    let binding = Form.Join(Form.Punctuation(Syntax.Let, "let"), Form.Join(Form.Name "raw", Form.Punctuation(Syntax.Equal, "=")))
    let success = constructor("Ok", Form.Name "value")
    let cases = Form.braces (Form.Join(Form.line (), Form.Join(match_arm(success, success), arms)))
    let result = Form.Join(Form.Punctuation(Syntax.Match, "match"), Form.Join(Form.Name "raw", cases))
    block (Form.Join(binding, Form.Join(handled, Form.Join(Form.line (), result))))
}

/// Suffix `catch` macro that captures `IException.raise` into `Outcome`, optionally mapping the error.
pub syntax suffix (catch) $body:expr $( $mapper:expr )? => {
    let raw = handle matching (IException.raise) using continuation (run_exception_to) {
        $body
    }
    match raw {
        Ok(value) => Ok value
        Err(problem) => Err ($( $mapper )* problem)
    }
}
