//! Select block operations from validated Core. Global and pattern
//! occurrences are compared by binder ID.

use super::blocks::{Argument, Block, CheckedOp, Edge, Exit, Instruction, Program, Type, Worker};
use crate::{
    core::{
        CorePattern, CorePatternKind, EffectExprKind, LoweredCall, MatchNode, NodeId,
        PureComputation, PureExprKind, PureValue, RecursiveBindingMember, ValidatedEffectProgram,
        function::FunctionNode, packed::Intrinsic,
    },
    machine_scalar::{MachineOperation, ScalarKind},
    module::ModuleId,
    resolved::BinderId,
    source::SourceFile,
    types::Type as CoreType,
};

type Result<T> = std::result::Result<T, &'static str>;

pub(super) fn lower_fold(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
) -> Result<Program> {
    let workers = entry_members(core, module)?;
    let fold = named_worker(workers, module, source, "fold")?;

    let function = function(core, fold.initializer())?;
    let matcher = match_parameter(core, function)?;
    let [empty, nonempty] = matcher.arms() else {
        return Err("expected two fold arms");
    };
    let [empty_acc, nil] = pair_pattern(empty.pattern())?;
    let [step_acc, cons] = pair_pattern(nonempty.pattern())?;
    let CorePatternKind::Constructor {
        constructor: nil_id,
        payload: None,
    } = &nil.kind
    else {
        return Err("expected nullary constructor arm");
    };
    let CorePatternKind::Constructor {
        constructor: cons_id,
        payload: Some(fields),
    } = &cons.kind
    else {
        return Err("expected payload constructor arm");
    };
    let owner = core
        .registry()
        .nominal(nil_id.owner())
        .ok_or("missing list type")?;
    if nil_id.owner() != cons_id.owner() || owner.constructors.len() != 2 {
        return Err("expected two constructors of the same list type");
    }
    let list = CoreType::Nominal(owner.id);
    if !matches!(function.parameter().ty(), CoreType::Tuple(types) if matches!(types.as_ref(), [CoreType::Bool, ty] if ty == &list))
        || core.node(function.body()).ok_or("missing fold match")?.ty != CoreType::Bool
    {
        return Err("expected (Bool, list) -> Bool");
    }

    if variable(core, empty.body())? != pattern_binder(empty_acc, &CoreType::Bool)? {
        return Err("empty arm must return the accumulator");
    }
    let [bit, rest] = pair_pattern(fields)?;
    let step_acc = pattern_binder(step_acc, &CoreType::Bool)?;
    let bit = pattern_binder(bit, &CoreType::Bool)?;
    let rest = pattern_binder(rest, &list)?;

    let backedge = nonempty.body();
    let (callee, [update, cursor]) = pair_call(core, backedge)?;
    if callee != fold.binder().id() || variable(core, cursor)? != rest {
        return Err("nonempty arm must tail-call fold on the rest");
    }
    let (helper, operands) = pair_call(core, update)?;
    if operands.map(|id| variable(core, id)) != [Ok(step_acc), Ok(bit)] {
        return Err("fold update must receive accumulator and bit in order");
    }
    let helper = workers
        .iter()
        .find(|member| helper.module() == Some(module) && member.binder().id() == helper)
        .ok_or("fold update must have a known local definition")?;
    verify_xor(core, helper.initializer())?;

    let jump = |target, args: &[u8]| Edge {
        target,
        arguments: args.iter().copied().map(Argument::Register).collect(),
    };
    Ok(Program {
        worker: Worker::Fold,
        blocks: vec![
            Block {
                parameters: vec![(0, Type::Bool), (1, Type::Flags)],
                instructions: vec![],
                exit: (fold.initializer(), Exit::Jump(jump(1, &[0, 1]))),
            },
            Block {
                parameters: vec![(2, Type::Bool), (3, Type::Flags)],
                instructions: vec![],
                exit: (
                    function.body(),
                    Exit::Switch {
                        list: 3,
                        empty: jump(3, &[2]),
                        cons: Edge {
                            target: 2,
                            arguments: vec![Argument::Register(2), Argument::NonEmpty(3)],
                        },
                    },
                ),
            },
            Block {
                parameters: vec![(4, Type::Bool), (5, Type::Cons)],
                instructions: vec![
                    (
                        function.body(),
                        Instruction::Fields {
                            cell: 5,
                            bit: 6,
                            rest: 7,
                        },
                    ),
                    (
                        update,
                        Instruction::Xor {
                            left: 4,
                            right: 6,
                            result: 8,
                        },
                    ),
                ],
                exit: (backedge, Exit::Jump(jump(1, &[8, 7]))),
            },
            Block {
                parameters: vec![(9, Type::Bool)],
                instructions: vec![],
                exit: (empty.body(), Exit::Return(9)),
            },
        ],
    })
}

fn named_worker<'a>(
    workers: &'a [RecursiveBindingMember],
    module: ModuleId,
    source: &SourceFile,
    name: &str,
) -> Result<&'a RecursiveBindingMember> {
    let mut entries = workers.iter().filter(|worker| {
        let span = worker.binder().origin().primary_span();
        let bytes = span.range();
        worker.binder().id().module() == Some(module)
            && span.source() == source.id()
            && source
                .text()
                .get(bytes.start() as usize..bytes.end() as usize)
                == Some(name)
    });
    let worker = entries.next().ok_or("missing worker definition")?;
    if entries.next().is_some() {
        return Err("ambiguous worker definition");
    }

    Ok(worker)
}

fn entry_members(
    core: &ValidatedEffectProgram,
    module: ModuleId,
) -> Result<&[RecursiveBindingMember]> {
    let mut current = core.root();
    while let PureExprKind::Computation(PureComputation::RecursiveBind(group)) =
        pure(core, current)?
    {
        if group
            .members()
            .iter()
            .any(|member| member.binder().id().module() == Some(module))
        {
            return Ok(group.members());
        }
        current = group.body();
    }
    Err("missing entry module group")
}

fn pure(core: &ValidatedEffectProgram, id: NodeId) -> Result<&PureExprKind> {
    let node = core.node(id).ok_or("missing Core node")?;
    if let EffectExprKind::Pure(kind) = &node.kind
        && node.effects().is_empty()
    {
        return Ok(kind);
    }
    Err("expected ordinary Core with an empty row")
}

fn function(core: &ValidatedEffectProgram, id: NodeId) -> Result<&FunctionNode> {
    match pure(core, id)? {
        PureExprKind::Value(PureValue::Function(function)) => Ok(function),
        _ => Err("expected function initializer"),
    }
}

fn match_parameter<'a>(
    core: &'a ValidatedEffectProgram,
    function: &FunctionNode,
) -> Result<&'a MatchNode> {
    if let PureExprKind::Computation(PureComputation::Match(matcher)) = pure(core, function.body())?
        && variable(core, matcher.scrutinee())? == function.parameter().id()
    {
        return Ok(matcher);
    }
    Err("expected parameter match")
}

fn pair_pattern(pattern: &CorePattern) -> Result<&[CorePattern; 2]> {
    match &pattern.kind {
        CorePatternKind::Tuple(elements) => elements
            .as_ref()
            .try_into()
            .map_err(|_| "expected pair pattern"),
        _ => Err("expected pair pattern"),
    }
}

fn pattern_binder(pattern: &CorePattern, ty: &CoreType) -> Result<BinderId> {
    match &pattern.kind {
        CorePatternKind::Binder(binder) if binder.ty() == ty => Ok(binder.id()),
        _ => Err("expected typed pattern binder"),
    }
}

fn variable(core: &ValidatedEffectProgram, id: NodeId) -> Result<BinderId> {
    match pure(core, id)? {
        PureExprKind::Variable(variable) => Ok(variable.binder()),
        _ => Err("expected variable"),
    }
}

fn pair_call(core: &ValidatedEffectProgram, id: NodeId) -> Result<(BinderId, [NodeId; 2])> {
    if let PureExprKind::Computation(PureComputation::Apply(call)) = pure(core, id)?
        && let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
            pure(core, call.argument())?
        && let &[left, right] = tuple.elements()
    {
        return Ok((variable(core, call.function())?, [left, right]));
    }
    Err("expected direct call on a pair")
}

fn verify_xor(core: &ValidatedEffectProgram, helper: NodeId) -> Result<()> {
    verify_boolean_helper(core, helper, |a, b| a ^ b).map_err(|_| "helper is not XOR")
}

fn verify_boolean_helper(
    core: &ValidatedEffectProgram,
    helper: NodeId,
    expected: impl Fn(bool, bool) -> bool,
) -> Result<()> {
    let matcher = match_parameter(core, function(core, helper)?)?;
    let [arm] = matcher.arms() else {
        return Err("expected one helper parameter arm");
    };
    let [left, right] = pair_pattern(arm.pattern())?;
    let left = pattern_binder(left, &CoreType::Bool)?;
    let right = pattern_binder(right, &CoreType::Bool)?;
    for a in [false, true] {
        for b in [false, true] {
            if boolean(core, arm.body(), &[(left, a), (right, b)], 8)? != expected(a, b) {
                return Err("wrong Boolean helper truth table");
            }
        }
    }
    Ok(())
}

fn boolean(
    core: &ValidatedEffectProgram,
    id: NodeId,
    values: &[(BinderId, bool); 2],
    depth: usize,
) -> Result<bool> {
    if depth == 0 {
        return Err("Boolean helper exceeds probe depth");
    }
    match pure(core, id)? {
        PureExprKind::Value(PureValue::Boolean(literal)) => Ok(literal.value()),
        PureExprKind::Variable(var) => values
            .iter()
            .find_map(|&(binder, value)| (var.binder() == binder).then_some(value))
            .ok_or("unexpected free variable in helper"),
        PureExprKind::Computation(PureComputation::Match(matcher)) => {
            let scrutinee = boolean(core, matcher.scrutinee(), values, depth - 1)?;
            let [first, second] = matcher.arms() else {
                return Err("expected two Boolean match arms");
            };
            let (CorePatternKind::Boolean(a), CorePatternKind::Boolean(b)) =
                (&first.pattern().kind, &second.pattern().kind)
            else {
                return Err("expected Boolean match patterns");
            };
            if a == b {
                return Err("expected disjoint Boolean match patterns");
            }
            let arm = if *a == scrutinee { first } else { second };
            boolean(core, arm.body(), values, depth - 1)
        }
        _ => Err("unsupported Boolean helper expression"),
    }
}

pub(super) struct ChainSites {
    pub add: NodeId,
    pub multiply_right: NodeId,
}

pub(super) fn lower_chain(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
) -> Result<(Program, ChainSites)> {
    lower_chain_worker(core, module, source, "chain", Worker::Chain)
}

pub(super) fn lower_byte_chain(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
) -> Result<Program> {
    lower_chain_worker(core, module, source, "chain_bytes", Worker::ByteChain)
        .map(|(program, _)| program)
}

fn lower_chain_worker(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
    name: &str,
    kind: Worker,
) -> Result<(Program, ChainSites)> {
    let members = entry_members(core, module)?;
    let chain = named_worker(members, module, source, name)?;
    let worker = function(core, chain.initializer())?;
    let [arm] = match_parameter(core, worker)?.arms() else {
        return Err("expected one chain parameter arm");
    };
    let handle_site = arm.body();
    let PureExprKind::Computation(PureComputation::Apply(handle)) = pure(core, handle_site)? else {
        return Err("expected canonical i32_handle");
    };
    let machine = checked_handler_module(core, handle.function())?;
    let (input_kind, input_type) = if kind == Worker::ByteChain {
        (ScalarKind::U8, Type::U8)
    } else {
        (ScalarKind::I32, Type::I32)
    };
    let scalar = input_kind.nominal(machine);
    let CorePatternKind::Tuple(fields) = &arm.pattern().kind else {
        return Err("expected three scalar parameters");
    };
    let [a, b, c] = fields.as_ref() else {
        return Err("expected three scalar parameters");
    };
    let [a, b, c] = [
        pattern_binder(a, &scalar)?,
        pattern_binder(b, &scalar)?,
        pattern_binder(c, &scalar)?,
    ];

    let thunk = function(core, handle.argument())?;
    let Some(EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Match(matcher)))) =
        core.node(thunk.body()).map(|node| &node.kind)
    else {
        return Err("expected a Unit wildcard thunk");
    };
    let [thunk_arm] = matcher.arms() else {
        return Err("expected a Unit wildcard thunk");
    };
    if *thunk.parameter().ty() != CoreType::Unit
        || variable(core, matcher.scrutinee())? != thunk.parameter().id()
        || !matches!(thunk_arm.pattern().kind, CorePatternKind::Wildcard)
    {
        return Err("expected a Unit wildcard thunk");
    }

    let multiply = thunk_arm.body();
    let [add, multiply_right] = checked_operands(core, multiply, machine, MachineOperation::Mul)?;
    let [add_left, add_right] = checked_operands(core, add, machine, MachineOperation::Add)?;
    let operands = [add_left, add_right, multiply_right];
    let mut before_add = Vec::new();
    let mut before_multiply = Vec::new();
    let (left, right, factor) = if kind == Worker::ByteChain {
        let widen = named_worker(members, module, source, "widen_byte")?;
        verify_byte_widening(core, machine, widen.initializer())?;
        for (operand, binder) in operands.into_iter().zip([a, b, c]) {
            let (callee, argument) = direct_call(core, operand)?;
            if callee != widen.binder().id() || variable(core, argument)? != binder {
                return Err("expected widened chain operands in order");
            }
        }
        before_add.extend([
            (add_left, Instruction::WidenByte { byte: 0, result: 6 }),
            (add_right, Instruction::WidenByte { byte: 1, result: 7 }),
        ]);
        before_multiply.push((
            multiply_right,
            Instruction::WidenByte { byte: 4, result: 8 },
        ));
        (6, 7, 8)
    } else {
        if operands.map(|node| variable(core, node)) != [Ok(a), Ok(b), Ok(c)] {
            return Err("expected chain operands in order");
        }
        (0, 1, 4)
    };

    let overflow = Edge {
        target: 3,
        arguments: vec![],
    };
    let blocks = vec![
        Block {
            parameters: vec![(0, input_type), (1, input_type), (2, input_type)],
            instructions: before_add,
            exit: (
                add,
                Exit::Checked {
                    operation: CheckedOp::Add,
                    left,
                    right,
                    success: Edge {
                        target: 1,
                        arguments: vec![Argument::CheckedResult, Argument::Register(2)],
                    },
                    failure: overflow.clone(),
                },
            ),
        },
        Block {
            parameters: vec![(3, Type::I32), (4, input_type)],
            instructions: before_multiply,
            exit: (
                multiply,
                Exit::Checked {
                    operation: CheckedOp::Multiply,
                    left: 3,
                    right: factor,
                    success: Edge {
                        target: 2,
                        arguments: vec![Argument::CheckedResult],
                    },
                    failure: overflow,
                },
            ),
        },
        Block {
            parameters: vec![(5, Type::I32)],
            instructions: vec![],
            exit: (multiply, Exit::Return(5)),
        },
        Block {
            parameters: vec![],
            instructions: vec![],
            exit: (handle_site, Exit::Overflow),
        },
    ];
    Ok((
        Program {
            worker: kind,
            blocks,
        },
        ChainSites {
            add,
            multiply_right,
        },
    ))
}

fn direct_call(core: &ValidatedEffectProgram, node: NodeId) -> Result<(BinderId, NodeId)> {
    match pure(core, node)? {
        PureExprKind::Computation(PureComputation::Apply(call)) => {
            Ok((variable(core, call.function())?, call.argument()))
        }
        _ => Err("expected direct scalar call"),
    }
}

fn machine_argument(
    core: &ValidatedEffectProgram,
    machine: ModuleId,
    node: NodeId,
    expected: Intrinsic,
) -> Result<NodeId> {
    let (callee, argument) = direct_call(core, node)?;
    let error = "expected canonical scalar conversion";
    let definition = entry_members(core, machine)?
        .iter()
        .find(|member| member.binder().id() == callee)
        .ok_or(error)?;
    if matches!(pure(core, definition.initializer())?,
        PureExprKind::Value(PureValue::Intrinsic(intrinsic))
        if intrinsic.module() == machine && intrinsic.authentic_module()
            && intrinsic.operation() == expected)
    {
        Ok(argument)
    } else {
        Err(error)
    }
}

fn verify_byte_widening(
    core: &ValidatedEffectProgram,
    machine: ModuleId,
    helper: NodeId,
) -> Result<()> {
    let error = "expected canonical U8 to I32 widening";
    let function = function(core, helper)?;
    if function.parameter().ty() != &ScalarKind::U8.nominal(machine) {
        return Err(error);
    }
    let byte = function.parameter().id();
    let PureExprKind::Computation(PureComputation::Match(conversion)) =
        pure(core, function.body())?
    else {
        return Err(error);
    };
    let integer = machine_argument(
        core,
        machine,
        conversion.scrutinee(),
        Intrinsic::Machine(ScalarKind::I32, MachineOperation::Construct),
    )?;
    let input = machine_argument(
        core,
        machine,
        integer,
        Intrinsic::Machine(ScalarKind::U8, MachineOperation::Inspect),
    )?;
    let [success, _] = conversion.arms() else {
        return Err(error);
    };
    let CorePatternKind::Constructor {
        constructor,
        payload: Some(payload),
    } = &success.pattern().kind
    else {
        return Err(error);
    };
    if variable(core, input)? != byte
        || Some(*constructor)
            != MachineOperation::Construct.result_constructor(ScalarKind::I32, machine, 0)
        || variable(core, success.body())?
            != pattern_binder(payload, &ScalarKind::I32.nominal(machine))?
    {
        return Err(error);
    }
    Ok(())
}

fn checked_handler_module(core: &ValidatedEffectProgram, callee: NodeId) -> Result<ModuleId> {
    let error = "expected canonical i32_handle";
    let binder = variable(core, callee)?;
    let module = binder
        .module()
        .filter(|module| module.is_builtin_machine())
        .ok_or(error)?;
    let definition = entry_members(core, module)?
        .iter()
        .find(|member| member.binder().id() == binder)
        .ok_or(error)?;
    match pure(core, definition.initializer())? {
        PureExprKind::Value(PureValue::Intrinsic(intrinsic))
            if intrinsic.module() == module
                && intrinsic.authentic_module()
                && intrinsic.operation()
                    == Intrinsic::Machine(ScalarKind::I32, MachineOperation::Handle) =>
        {
            Ok(module)
        }
        _ => Err(error),
    }
}

fn checked_operands(
    core: &ValidatedEffectProgram,
    site: NodeId,
    machine: ModuleId,
    expected: MachineOperation,
) -> Result<[NodeId; 2]> {
    // This is the same authenticated direct-call classification used by Core
    // evaluation. The retained application supplies its strict operand order.
    let error = if expected == MachineOperation::Add {
        "expected canonical checked add"
    } else {
        "expected canonical checked multiply"
    };
    if !matches!(core.shared().lowered_integer_call(site),
        Some(LoweredCall::CheckedI32 { module, kernel }) if module == machine && kernel == expected)
    {
        return Err(error);
    }
    let Some(EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(call)))) =
        core.node(site).map(|node| &node.kind)
    else {
        return Err(error);
    };
    let Some(EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(pair)))) =
        core.node(call.argument()).map(|node| &node.kind)
    else {
        return Err(error);
    };
    pair.elements().try_into().map_err(|_| error)
}

#[path = "handler.rs"]
pub(super) mod handler;
