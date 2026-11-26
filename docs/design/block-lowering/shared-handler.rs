//! Follow-up fixture checks for the shared handler boundary.

use std::{env, path::Path};

use serde::Deserialize;

use super::*;
use crate::dn0071::{
    blocks::{CallArguments, SharedOp, SharedProgram},
    lower::verify_boolean_helper,
};
use crate::{
    dn0071::checks::compile_handler,
    driver::execute,
    eval::{TraceEvent, evaluate_effect},
};

#[derive(Deserialize)]
struct Case {
    op: SharedOp,
    inputs: [bool; 4],
    expected: bool,
    reply: Option<bool>,
}

struct Caller {
    request: NodeId,
    continuation: NodeId,
    finish: BinderId,
    mask: BinderId,
}

fn cases() -> Vec<Case> {
    serde_json::from_str(include_str!("shared-handler-cases.json")).unwrap()
}

fn check_routes(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
    fixed: &FixedSlot,
) -> Result<([Caller; 2], (NodeId, BinderId))> {
    let members = entry_members(core, module)?;
    let next_type = CoreType::function(CoreType::Bool, CoreType::Bool);
    let [xor, and] = ["dispatch_xor", "dispatch_and"].map(|op| -> Result<Caller> {
        let dispatch = named_worker(members, module, source, op)?;
        let dispatch = parameter_arm(core, function(core, dispatch.initializer())?)?;
        let [accept, payload, flip, mask] = bound_fields(dispatch.pattern(), [&CoreType::Bool; 4])?;
        let (runner_call, body) = apply(core, dispatch.body())?;
        let (runner, accept_arg) = apply(core, runner_call)?;
        expect_variables(core, [accept_arg], [accept])?;
        verify_runner(core, members, definition(core, members, runner)?)?;

        let arm = parameter_arm(core, function(core, body)?)?;
        let [installed, finish] = bound_fields(arm.pattern(), [&CoreType::Bool, &next_type])?;
        let (request, arguments) = apply(core, arm.body())?;
        expect_variables(core, [request], [fixed.entry])?;
        let [slot_arg, operands, continuation] = tuple(core, arguments)?;
        expect_variables(core, [slot_arg], [installed])?;
        expect_variables(core, tuple(core, operands)?, [payload, flip])?;
        Ok(Caller {
            request: arm.body(),
            continuation,
            finish,
            mask,
        })
    });

    // FixedSlot authenticates one exact published slot. Check the shared
    // entry's corresponding ordinary operands and implementation binder.
    let request = function(core, member(members, fixed.entry)?)?;
    let arm = parameter_arm(core, request)?;
    let [slot, operands, finish] = pattern_fields(arm.pattern())?;
    let slot = pattern_binder(slot, &CoreType::Bool)?;
    let operands = bound_fields(operands, [&CoreType::Bool; 2])?;
    let finish = pattern_binder(finish, &next_type)?;
    let (method, arguments) = apply(core, arm.body())?;
    let [handler, payload, continuation] = tuple(core, arguments)?;
    expect_variables(core, [method, handler], [fixed.method, slot])?;
    expect_variables(core, tuple(core, payload)?, operands)?;
    Ok(([xor?, and?], (continuation, finish)))
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn shared_fixture() {
    let entry = env::var_os("ASH_DN0071_ENTRY").expect("fixture path");
    let (compiled, fixed) = compile_handler(Path::new(&entry));
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    check_routes(core, source.0, &source.1, &fixed.unwrap()).expect("same checked slot and method");
    let cases = cases();
    assert_eq!(cases.len(), 32);
    for (i, case) in cases.iter().enumerate() {
        assert_eq!(case.op, SharedOp::BOTH[i / 16]);
        assert_eq!(case.inputs, [8, 4, 2, 1].map(|mask| i & mask != 0));
        let [accept, payload, flip, _] = case.inputs;
        assert_eq!(case.reply, accept.then_some(payload ^ flip));
    }
    let expected = cases
        .iter()
        .map(|case| case.expected.to_string())
        .collect::<Vec<_>>();
    assert_eq!(
        execute(&compiled).unwrap().value_display(),
        format!("({})", expected.join(", "))
    );
    println!("Both wrappers forward the same checked slot to the same method on 32 Core cases");
}

fn lower_shared(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
    fixed: &FixedSlot,
) -> Result<SharedProgram> {
    let (callers, forwarder) = check_routes(core, module, source, fixed)?;
    let members = entry_members(core, module)?;
    if variable(core, forwarder.0) != Ok(forwarder.1) {
        verify_forwarder(core, forwarder.0, forwarder.1)?;
    }

    let arm = parameter_arm(core, function(core, member(members, fixed.method)?)?)?;
    let [accept, operands, next] = pattern_fields(arm.pattern())?;
    let accept = pattern_binder(accept, &CoreType::Bool)?;
    let inputs = bound_fields(operands, [&CoreType::Bool; 2])?;
    let next = pattern_binder(next, &CoreType::function(CoreType::Bool, CoreType::Bool))?;
    let decision = arm.body();
    let PureExprKind::Computation(PureComputation::Match(branch)) = pure(core, decision)? else {
        return Err("expected shared handler decision");
    };
    expect_variables(core, [branch.scrutinee()], [accept])?;
    let [resume, decline] = branch.arms() else {
        return Err("expected shared resume and decline arms");
    };
    if !matches!(resume.pattern().kind, CorePatternKind::Boolean(true))
        || !matches!(decline.pattern().kind, CorePatternKind::Boolean(false))
    {
        return Err("expected shared resume and decline arms");
    }
    let (callee, reply) = apply(core, resume.body())?;
    expect_variables(core, [callee], [next])?;
    let (xor, arguments) = pair_call(core, reply)?;
    expect_variables(core, arguments, inputs)?;
    verify_xor(core, member(members, xor)?)?;
    let PureExprKind::Value(PureValue::Boolean(answer)) = pure(core, decline.body())? else {
        return Err("expected Boolean decline result");
    };

    let [xor, and] = callers;
    let (xor, after_xor) = lower_caller(core, members, xor, SharedOp::Xor)?;
    let (and, after_and) = lower_caller(core, members, and, SharedOp::And)?;
    Ok(SharedProgram {
        dispatch: [xor, and],
        success: Some([after_xor, after_and]),
        ask: Program {
            worker: Worker::SharedAsk,
            blocks: vec![
                Block {
                    parameters: vec![
                        (0, Type::Bool),
                        (1, Type::Bool),
                        (2, Type::Bool),
                        (3, Type::Closure),
                    ],
                    instructions: vec![],
                    exit: (
                        decision,
                        Exit::Branch {
                            condition: 0,
                            yes: Edge {
                                target: 1,
                                arguments: registers([1, 2, 3]),
                            },
                            no: Edge {
                                target: 2,
                                arguments: vec![],
                            },
                        },
                    ),
                },
                Block {
                    parameters: vec![(4, Type::Bool), (5, Type::Bool), (6, Type::Closure)],
                    instructions: vec![
                        (reply, SharedOp::Xor.update(4, 5, 7)),
                        (
                            resume.body(),
                            Instruction::CallClosure {
                                closure: 6,
                                argument: 7,
                                result: 8,
                            },
                        ),
                    ],
                    exit: (resume.body(), Exit::Return(8)),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![],
                    exit: (decline.body(), Exit::ReturnBool(answer.value())),
                },
            ],
        },
    })
}

fn registers<const N: usize>(registers: [u8; N]) -> Vec<Argument> {
    registers.map(Argument::Register).into()
}

fn lower_caller(
    core: &ValidatedEffectProgram,
    members: &[RecursiveBindingMember],
    caller: Caller,
    op: SharedOp,
) -> Result<(Program, Program)> {
    let success = function(core, caller.continuation)?;
    let reply = binding(core, success.body())?;
    expect_variables(core, [reply.initializer()], [success.parameter().id()])?;
    let (finish, update) = apply(core, reply.body())?;
    expect_variables(core, [finish], [caller.finish])?;
    let (helper, arguments) = pair_call(core, update)?;
    expect_variables(core, arguments, [reply.binder().id(), caller.mask])?;
    verify_boolean_helper(core, member(members, helper)?, |left, right| {
        op.evaluate(left, right)
    })
    .map_err(|_| "wrong shared continuation truth table")?;
    let shared = core.shared();
    let captures = shared
        .function_capture_binders(caller.continuation)
        .ok_or("missing shared continuation captures")?;
    if captures.len() != 3
        || ![caller.mask, caller.finish, helper]
            .iter()
            .all(|binder| captures.contains(binder))
    {
        return Err("unexpected shared continuation captures");
    }

    let success_worker = Worker::SharedAfter(op);
    Ok((
        Program {
            worker: Worker::SharedDispatch(op),
            blocks: vec![Block {
                parameters: vec![
                    (0, Type::Bool),
                    (1, Type::Bool),
                    (2, Type::Bool),
                    (3, Type::Bool),
                ],
                instructions: vec![
                    (
                        caller.continuation,
                        Instruction::MakeClosure {
                            code: success_worker,
                            capture: 3,
                            result: 4,
                        },
                    ),
                    (
                        caller.request,
                        Instruction::Call {
                            callee: Worker::SharedAsk,
                            arguments: CallArguments::Four([0, 1, 2, 4]),
                            result: 5,
                        },
                    ),
                ],
                exit: (caller.request, Exit::Return(5)),
            }],
        },
        Program {
            worker: success_worker,
            blocks: vec![Block {
                parameters: vec![(0, Type::Environment), (1, Type::Bool)],
                instructions: vec![
                    (
                        caller.continuation,
                        Instruction::LoadCapture {
                            environment: 0,
                            result: 2,
                        },
                    ),
                    (update, op.update(1, 2, 3)),
                ],
                exit: (update, Exit::Return(3)),
            }],
        },
    ))
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn shared_blocks() {
    check_shared_block_cases(&cases());
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn shared_done_true() {
    let mut cases = cases();
    for case in &mut cases {
        if !case.inputs[0] {
            case.expected = true;
        }
    }
    check_shared_block_cases(&cases);
}

fn check_shared_block_cases(cases: &[Case]) {
    let entry = env::var_os("ASH_DN0071_ENTRY").expect("fixture path");
    let entry = Path::new(&entry);
    let (compiled, fixed) = compile_handler(entry);
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    let mut program = lower_shared(core, source.0, &source.1, &fixed.unwrap())
        .expect("shared handler is admitted");
    let ordinary = program.validate(core).unwrap();
    let local_program = ordinary.local_success().expect("known shared continuation");
    let local = local_program.validate(core).unwrap();
    for (i, case) in cases.iter().enumerate() {
        let op = case.op;
        let path = entry.with_file_name(format!("shared-case-{i}.ash"));
        let (compiled, fixed) = compile_handler(&path);
        let (core, sources) = compiled.effect_build_input().unwrap();
        let source = sources.last().unwrap();
        let reference = lower_shared(core, source.0, &source.1, &fixed.unwrap()).unwrap();
        let success_site = reference.success.as_ref().unwrap()[op.index()].blocks[0]
            .exit
            .0;
        let evaluated = evaluate_effect(core).unwrap();
        let count = evaluated
            .trace
            .iter()
            .filter(|event| **event == TraceEvent::Enter(success_site))
            .count();
        assert_eq!(evaluated.value.to_string(), case.expected.to_string());
        assert_eq!(count, usize::from(case.reply.is_some()));
        for executable in [&ordinary, &local] {
            let mut replies = Vec::new();
            assert_eq!(
                executable.dispatch(op, case.inputs, |reply| replies.push(reply)),
                case.expected
            );
            assert_eq!(replies.len(), count);
            assert_eq!(replies.as_slice(), case.reply.as_slice());
        }
    }
    for (form, executable) in [("ordinary", &ordinary), ("local", &local)] {
        for observed in [false, true] {
            let suffix = if observed { ".observed" } else { "" };
            let (caller, method) = executable.emit_split(observed);
            std::fs::write(
                entry.with_extension(format!("{form}{suffix}.caller.ll")),
                caller,
            )
            .unwrap();
            std::fs::write(
                entry.with_extension(format!("{form}{suffix}.method.ll")),
                method,
            )
            .unwrap();
        }
    }
    check_controls(&program, cases, core);
    let mut malformed = local_program;
    let Exit::Step { done, .. } = &mut malformed.dispatch[0].blocks[0].exit.1 else {
        panic!("expected local step dispatch");
    };
    done.arguments[0] = Argument::ResumeReply;
    assert_eq!(
        malformed.validate(core).err(),
        Some("invalid step tag refinement")
    );

    let (
        _,
        Instruction::Call {
            arguments: CallArguments::Four(arguments),
            ..
        },
    ) = &mut program.dispatch[0].blocks[0].instructions[1]
    else {
        panic!("expected checked shared method call")
    };
    arguments[3] = arguments[0];
    assert_eq!(program.validate(core).err(), Some("direct call signature"));
    println!(
        "Shared ordinary and local blocks matched all 32 Core results, entry counts and pinned replies"
    );
}

fn check_controls(program: &SharedProgram, cases: &[Case], core: &ValidatedEffectProgram) {
    let mut escaping = program.clone();
    escaping.ask.worker = Worker::SharedReturningAsk;
    escaping.ask.blocks.truncate(1);
    escaping.ask.blocks[0].exit.1 = Exit::Return(3);
    for caller in &mut escaping.dispatch {
        let entry = &mut caller.blocks[0];
        let (site, Instruction::Call { callee, result, .. }) = &mut entry.instructions[1] else {
            panic!("expected ordinary shared call");
        };
        *callee = Worker::SharedReturningAsk;
        let invoke = (
            *site,
            Instruction::CallClosure {
                closure: *result,
                argument: 1,
                result: 6,
            },
        );
        entry.instructions.push(invoke);
        entry.exit.1 = Exit::Return(6);
    }
    let retained = escaping.validate(core).unwrap();
    assert!(retained.local_success().is_none());
    for case in cases {
        let [_, payload, _, mask] = case.inputs;
        let mut replies = Vec::new();
        assert_eq!(
            retained.dispatch(case.op, case.inputs, |reply| replies.push(reply)),
            case.op.evaluate(payload, mask)
        );
        assert_eq!(replies, [payload]);
    }

    for repeat in [false, true] {
        let mut other = program.clone();
        let resume = &mut other.ask.blocks[1];
        let (origin, update) = if repeat {
            (
                resume.exit.0,
                Instruction::CallClosure {
                    closure: 6,
                    argument: 7,
                    result: 9,
                },
            )
        } else {
            (
                resume.exit.0,
                Instruction::Xor {
                    left: 8,
                    right: 5,
                    result: 9,
                },
            )
        };
        resume.instructions.push((origin, update));
        resume.exit.1 = Exit::Return(9);
        let retained = other.validate(core).unwrap();
        assert!(retained.local_success().is_none());
        for case in cases {
            let [accept, _, flip, _] = case.inputs;
            let expected = case.expected ^ (accept && !repeat && flip);
            let mut replies = Vec::new();
            assert_eq!(
                retained.dispatch(case.op, case.inputs, |reply| replies.push(reply)),
                expected
            );
            let expected_replies: Vec<_> = case
                .reply
                .into_iter()
                .cycle()
                .take(usize::from(accept) * if repeat { 2 } else { 1 })
                .collect();
            assert_eq!(replies, expected_replies);
        }
    }
}

#[path = "shared-bench.rs"]
mod benchmark;
