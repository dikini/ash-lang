//! Recognize the fixed handler's ordinary Core calls. Specialize the known
//! runner and identity finish while retaining the method and resume calls.

use super::{
    CoreType, Result, entry_members, function, match_parameter, named_worker, pair_call,
    pattern_binder, pure, variable, verify_xor,
};
use crate::{
    core::{
        CoreMatchArm, CorePattern, CorePatternKind, NodeId, PureComputation, PureExprKind,
        PureValue, RecursiveBindingMember, ValidatedEffectProgram, binding::BindingNode,
        function::FunctionNode,
    },
    evidence_validation::ValidatedInterfaceProgram,
    module::ModuleId,
    resolved::{BinderId, EffectMethodMode},
    source::SourceFile,
    types::KindedArgument,
};

use super::super::blocks::{
    Argument, Block, CallArguments, Edge, Exit, HandlerProgram, Instruction, Program, Type, Worker,
};

pub(in crate::dn0071) struct FixedSlot {
    entry: BinderId,
    method: BinderId,
}

impl FixedSlot {
    pub(in crate::dn0071) fn from_linked(linked: &ValidatedInterfaceProgram) -> Result<Self> {
        let group = linked
            .groups()
            .iter()
            .find(|group| group.module() == linked.entry())
            .ok_or("missing checked handler module")?;
        let mut entries = group
            .schemes()
            .iter()
            .filter_map(|scheme| Some((scheme.binder, scheme.fixed_effects.as_deref()?)));
        let (entry, fixed) = entries.next().ok_or("missing checked fixed entry")?;
        let [slot] = fixed.slots.as_ref() else {
            return Err("unsupported fixed handler slot");
        };
        if entries.next().is_some()
            || !fixed.parameters.is_empty()
            || !slot.key.arguments().is_empty()
        {
            return Err("unsupported fixed handler slot");
        }
        let effect = linked
            .registry()
            .effect(slot.key.effect())
            .ok_or("missing fixed effect")?;
        let contract = effect
            .interface_contract
            .as_ref()
            .ok_or("expected interface-backed effect")?;
        let [(method, EffectMethodMode::Resumable)] = contract.methods.as_ref() else {
            return Err("expected one resumable method");
        };
        let [handler, answer] = &contract.installation_parameters;
        if effect.id.module() != group.module()
            || !effect.parameters.is_empty()
            || !matches!(contract.backing.arguments.as_ref(), [h, a]
                if h.ty == KindedArgument::TypeArg(CoreType::Variable(handler.id))
                    && a.ty == KindedArgument::TypeArg(CoreType::Variable(answer.id)))
        {
            return Err("unsupported fixed handler slot");
        }

        // A closed Bool/Bool installation has one local monomorphic method
        // target in this probe. Core must use that exact checked binder.
        let mut methods = group
            .implementation_facts()
            .iter()
            .filter(|implementation| {
                implementation.interface() == contract.backing.interface.id
                    && implementation.head_parameters.is_empty()
                    && implementation.prerequisites.is_empty()
                    && matches!(
                        implementation.arguments(),
                        [
                            KindedArgument::TypeArg(CoreType::Bool),
                            KindedArgument::TypeArg(CoreType::Bool),
                        ]
                    )
            })
            .flat_map(|implementation| implementation.methods.iter())
            .filter(|candidate| candidate.method == *method);
        let selected = methods.next().ok_or("missing checked handler method")?;
        if methods.next().is_some() {
            return Err("ambiguous checked handler method");
        }
        Ok(Self {
            entry,
            method: selected.binder,
        })
    }
}

pub(in crate::dn0071) fn lower_handler(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
    fixed: &FixedSlot,
) -> Result<HandlerProgram> {
    let members = entry_members(core, module)?;
    let dispatch = named_worker(members, module, source, "dispatch")?;
    let dispatch_arm = parameter_arm(core, function(core, dispatch.initializer())?)?;
    let [accept, payload, mask] = bound_fields(dispatch_arm.pattern(), [&CoreType::Bool; 3])?;
    let dispatch_body = dispatch_arm.body();
    let (runner_call, body) = apply(core, dispatch_body)?;
    let (runner, accept_arg) = apply(core, runner_call)?;
    expect_variables(core, [accept_arg], [accept])?;
    verify_runner(core, members, definition(core, members, runner)?)?;

    let arm = parameter_arm(core, function(core, body)?)?;
    let continuation_type = CoreType::function(CoreType::Bool, CoreType::Bool);
    let [installed, finish] = bound_fields(arm.pattern(), [&CoreType::Bool, &continuation_type])?;
    let (masked, arguments) = apply(core, arm.body())?;
    let [slot_arg, operands, passthrough] = tuple(core, arguments)?;
    expect_variables(core, [slot_arg], [installed])?;
    expect_variables(core, tuple(core, operands)?, [payload, mask])?;
    verify_forwarder(core, passthrough, finish)?;

    expect_variables(core, [masked], [fixed.entry])?;
    let masked = member(members, fixed.entry)?;
    let arm = parameter_arm(core, function(core, masked)?)?;
    // This checked entry has exactly one fixed slot before the source argument
    // and success function. Preserve that layout even if types are identical.
    let [slot, operands, finish] = pattern_fields(arm.pattern())?;
    let slot = pattern_binder(slot, &CoreType::Bool)?;
    let [payload, mask] = bound_fields(operands, [&CoreType::Bool; 2])?;
    let finish = pattern_binder(finish, &continuation_type)?;
    let finish_alias = binding(core, arm.body())?;
    verify_forwarder(core, finish_alias.initializer(), finish)?;

    let request = finish_alias.body();
    let (ask, arguments) = apply(core, request)?;
    let [handler_arg, payload_arg, after_ask] = tuple(core, arguments)?;
    expect_variables(core, [handler_arg, payload_arg], [slot, payload])?;
    expect_variables(core, [ask], [fixed.method])?;
    let ask = member(members, fixed.method)?;
    let (branch, invoke, decline) = verify_method_body(core, ask)?;
    let update = verify_success(core, members, after_ask, mask, finish_alias.binder().id())?;

    let transfer = |target| Edge {
        target,
        arguments: vec![Argument::Register(1), Argument::Register(2)],
    };
    Ok(HandlerProgram {
        dispatch: Program {
            worker: Worker::Dispatch,
            blocks: vec![Block {
                parameters: vec![(0, Type::Bool), (1, Type::Bool), (2, Type::Bool)],
                instructions: vec![
                    (
                        after_ask,
                        Instruction::MakeClosure {
                            code: Worker::AfterAsk,
                            capture: 2,
                            result: 3,
                        },
                    ),
                    (
                        request,
                        Instruction::Call {
                            callee: Worker::Ask,
                            arguments: CallArguments::Three([0, 1, 3]),
                            result: 4,
                        },
                    ),
                ],
                exit: (dispatch_body, Exit::Return(4)),
            }],
        },
        ask: Program {
            worker: Worker::Ask,
            blocks: vec![
                Block {
                    parameters: vec![(0, Type::Bool), (1, Type::Bool), (2, Type::Closure)],
                    instructions: vec![],
                    exit: (
                        branch,
                        Exit::Branch {
                            condition: 0,
                            yes: transfer(1),
                            no: Edge {
                                target: 2,
                                arguments: vec![],
                            },
                        },
                    ),
                },
                Block {
                    parameters: vec![(3, Type::Bool), (4, Type::Closure)],
                    instructions: vec![(
                        invoke,
                        Instruction::CallClosure {
                            closure: 4,
                            argument: 3,
                            result: 5,
                        },
                    )],
                    exit: (invoke, Exit::Return(5)),
                },
                Block {
                    parameters: vec![],
                    instructions: vec![],
                    exit: (decline.0, Exit::ReturnBool(decline.1)),
                },
            ],
        },
        after_ask: Program {
            worker: Worker::AfterAsk,
            blocks: vec![Block {
                parameters: vec![(0, Type::Environment), (1, Type::Bool)],
                instructions: vec![
                    (
                        after_ask,
                        Instruction::LoadCapture {
                            environment: 0,
                            result: 2,
                        },
                    ),
                    (
                        update,
                        Instruction::Xor {
                            left: 1,
                            right: 2,
                            result: 3,
                        },
                    ),
                ],
                exit: (update, Exit::Return(3)),
            }],
        },
    })
}

fn verify_runner(
    core: &ValidatedEffectProgram,
    members: &[RecursiveBindingMember],
    runner: NodeId,
) -> Result<()> {
    let runner = function(core, runner)?;
    let body_function = function(core, runner.body())?;
    let PureExprKind::Computation(PureComputation::Match(matcher)) =
        pure(core, body_function.body())?
    else {
        return Err("expected runner parameter match");
    };
    expect_variables(
        core,
        tuple(core, matcher.scrutinee())?,
        [runner.parameter().id(), body_function.parameter().id()],
    )?;
    let [arm] = matcher.arms() else {
        return Err("expected one runner arm");
    };
    let continuation = CoreType::function(CoreType::Bool, CoreType::Bool);
    let body_type = CoreType::function(
        CoreType::Tuple(Box::new([CoreType::Bool, continuation])),
        CoreType::Bool,
    );
    let [accept, body] = bound_fields(arm.pattern(), [&CoreType::Bool, &body_type])?;
    let (callee, arguments) = apply(core, arm.body())?;
    let [accept_arg, finish] = tuple(core, arguments)?;
    expect_variables(core, [callee, accept_arg], [body, accept])?;
    let finish = function(core, definition(core, members, finish)?)?;
    if variable(core, finish.body()) != Ok(finish.parameter().id()) {
        return Err("runner finish is not identity");
    }
    Ok(())
}

fn verify_forwarder(core: &ValidatedEffectProgram, node: NodeId, finish: BinderId) -> Result<()> {
    let forwarder = function(core, node)?;
    let (callee, argument) = apply(core, forwarder.body())?;
    expect_variables(
        core,
        [callee, argument],
        [finish, forwarder.parameter().id()],
    )
}

fn verify_method_body(
    core: &ValidatedEffectProgram,
    ask: NodeId,
) -> Result<(NodeId, NodeId, (NodeId, bool))> {
    let arm = parameter_arm(core, function(core, ask)?)?;
    let continuation = CoreType::function(CoreType::Bool, CoreType::Bool);
    let [accept, payload, next] = bound_fields(
        arm.pattern(),
        [&CoreType::Bool, &CoreType::Bool, &continuation],
    )?;
    let branch = arm.body();
    let PureExprKind::Computation(PureComputation::Match(matcher)) = pure(core, branch)? else {
        return Err("expected handler decision");
    };
    expect_variables(core, [matcher.scrutinee()], [accept])?;
    let [resume, decline] = matcher.arms() else {
        return Err("expected resume and decline arms");
    };
    if !matches!(resume.pattern().kind, CorePatternKind::Boolean(true))
        || !matches!(decline.pattern().kind, CorePatternKind::Boolean(false))
    {
        return Err("expected resume and decline arms");
    }
    let (callee, argument) = apply(core, resume.body())?;
    expect_variables(core, [callee, argument], [next, payload])?;
    let PureExprKind::Value(PureValue::Boolean(value)) = pure(core, decline.body())? else {
        return Err("expected Boolean decline result");
    };
    Ok((branch, resume.body(), (decline.body(), value.value())))
}

fn verify_success(
    core: &ValidatedEffectProgram,
    members: &[RecursiveBindingMember],
    continuation: NodeId,
    mask: BinderId,
    finish: BinderId,
) -> Result<NodeId> {
    let success = function(core, continuation)?;
    let reply = binding(core, success.body())?;
    expect_variables(core, [reply.initializer()], [success.parameter().id()])?;
    let (callee, update) = apply(core, reply.body())?;
    expect_variables(core, [callee], [finish])?;
    let (xor, arguments) = pair_call(core, update)?;
    expect_variables(core, arguments, [reply.binder().id(), mask])?;
    verify_xor(core, member(members, xor)?)?;
    let shared = core.shared();
    let captures = shared
        .function_capture_binders(continuation)
        .ok_or("missing success captures")?;
    if captures.len() != 3
        || ![mask, finish, xor]
            .iter()
            .all(|binder| captures.contains(binder))
    {
        return Err("unexpected success captures");
    }
    Ok(update)
}

fn definition(
    core: &ValidatedEffectProgram,
    members: &[RecursiveBindingMember],
    callee: NodeId,
) -> Result<NodeId> {
    member(members, variable(core, callee)?)
}

fn member(members: &[RecursiveBindingMember], binder: BinderId) -> Result<NodeId> {
    members
        .iter()
        .find(|member| member.binder().id() == binder)
        .map(RecursiveBindingMember::initializer)
        .ok_or("expected known local call target")
}

fn parameter_arm<'a>(
    core: &'a ValidatedEffectProgram,
    function: &FunctionNode,
) -> Result<&'a CoreMatchArm> {
    match match_parameter(core, function)?.arms() {
        [arm] => Ok(arm),
        _ => Err("expected one parameter arm"),
    }
}

fn apply(core: &ValidatedEffectProgram, id: NodeId) -> Result<(NodeId, NodeId)> {
    match pure(core, id)? {
        PureExprKind::Computation(PureComputation::Apply(call)) => {
            Ok((call.function(), call.argument()))
        }
        _ => Err("expected ordinary application"),
    }
}

fn binding(core: &ValidatedEffectProgram, id: NodeId) -> Result<&BindingNode> {
    match pure(core, id)? {
        PureExprKind::Computation(PureComputation::Bind(binding)) => Ok(binding),
        _ => Err("expected ordinary binding"),
    }
}

fn tuple<const N: usize>(core: &ValidatedEffectProgram, id: NodeId) -> Result<[NodeId; N]> {
    match pure(core, id)? {
        PureExprKind::Computation(PureComputation::Tuple(tuple)) => {
            tuple.elements().try_into().map_err(|_| "wrong tuple arity")
        }
        _ => Err("expected ordinary tuple"),
    }
}

fn pattern_fields<const N: usize>(pattern: &CorePattern) -> Result<&[CorePattern; N]> {
    match &pattern.kind {
        CorePatternKind::Tuple(fields) => fields
            .as_ref()
            .try_into()
            .map_err(|_| "wrong parameter arity"),
        _ => Err("expected tuple parameter"),
    }
}

fn bound_fields<const N: usize>(
    pattern: &CorePattern,
    types: [&CoreType; N],
) -> Result<[BinderId; N]> {
    let fields = pattern_fields::<N>(pattern)?;
    let mut binders = [BinderId::Generated(0); N];
    for ((binder, field), ty) in binders.iter_mut().zip(fields).zip(types) {
        *binder = pattern_binder(field, ty)?;
    }
    Ok(binders)
}

fn expect_variables<const N: usize>(
    core: &ValidatedEffectProgram,
    nodes: [NodeId; N],
    binders: [BinderId; N],
) -> Result<()> {
    if nodes.map(|node| variable(core, node)) != binders.map(Ok) {
        return Err("unexpected slot or argument binding");
    }
    Ok(())
}

#[path = "shared-handler.rs"]
mod shared;
