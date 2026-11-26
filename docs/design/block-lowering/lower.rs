//! Recognize the bounded fold shape from checked Core before selecting block
//! instructions. Global and pattern occurrences are compared by binder ID.

use super::blocks::{Argument, Block, Edge, Exit, Instruction, Program, Type};
use crate::{
    core::{
        CorePattern, CorePatternKind, EffectExprKind, MatchNode, NodeId, PureComputation,
        PureExprKind, PureValue, RecursiveBindingMember, ValidatedEffectProgram,
        function::FunctionNode,
    },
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
    let mut entries = workers.iter().filter(|worker| {
        let span = worker.binder().origin().primary_span();
        let bytes = span.range();
        worker.binder().id().module() == Some(module)
            && span.source() == source.id()
            && source
                .text()
                .get(bytes.start() as usize..bytes.end() as usize)
                == Some("fold")
    });
    let fold = entries.next().ok_or("missing fold definition")?;
    if entries.next().is_some() {
        return Err("ambiguous fold definition");
    }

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
    let matcher = match_parameter(core, function(core, helper)?)?;
    let [arm] = matcher.arms() else {
        return Err("expected one helper parameter arm");
    };
    let [left, right] = pair_pattern(arm.pattern())?;
    let left = pattern_binder(left, &CoreType::Bool)?;
    let right = pattern_binder(right, &CoreType::Bool)?;
    for a in [false, true] {
        for b in [false, true] {
            if boolean(core, arm.body(), &[(left, a), (right, b)], 8)? != a ^ b {
                return Err("helper is not XOR");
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
