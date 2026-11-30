//! Transfer calls that only forward their result and propagate failures.

use crate::types::TypeWorkBudget;

use super::ir::{
    Arguments, BlockId, Callee, End, Failure, Function, Invoke, Program, Repr, StageResult,
};

pub fn lower(program: &mut Program, work: &mut TypeWorkBudget) -> StageResult<()> {
    for id in 0..program.functions.len() {
        let function = &program.functions[id];
        work.charge(function.blocks.len())
            .map_err(|()| Failure::Resource)?;
        let mut sites = Vec::new();
        for (site, block) in function.blocks.iter().enumerate() {
            if let Some(End::Invoke {
                operation: Invoke::Call { callee, arguments },
                success,
                failure,
            }) = block.end
                && propagates_failure(function, failure)
                && matches_signature(program, function, callee, arguments)
                && forwards_return(function, success, work)?
            {
                sites.push((site, callee, arguments, success, failure));
            }
        }
        if sites.is_empty() {
            continue;
        }
        let function = &mut program.functions[id];
        let mut incoming = incoming_edges(function);
        for (site, callee, arguments, success, failure) in sites {
            function.blocks[site].end = Some(match callee {
                Callee::Direct(target) if target == id => End::TailSelf { arguments, failure },
                _ => End::TailCall {
                    callee,
                    arguments,
                    failure,
                },
            });
            discard_dead_returns(function, success, &mut incoming);
        }
        validate(program, id, &incoming)?;
    }
    Ok(())
}

fn propagates_failure(function: &Function, failure: BlockId) -> bool {
    let block = &function.blocks[failure];
    block.parameter.is_none()
        && block.instructions.is_empty()
        && matches!(block.end, Some(End::Failure))
}

fn matches_signature(
    program: &Program,
    source: &Function,
    callee: Callee,
    arguments: Arguments,
) -> bool {
    match (callee, arguments) {
        (Callee::Direct(target), arguments) => {
            let target = &program.functions[target];
            target.capture_layout.is_none()
                && source.result == target.result
                && arguments
                    .registers()
                    .iter()
                    .map(|&reg| source.registers[reg])
                    .eq(target.parameters.iter().map(|&reg| target.registers[reg]))
        }
        (Callee::Closure(function), Arguments::Value(argument)) => matches!(
            program.types[source.registers[function]],
            Repr::Closure { domain, result }
                if domain == source.registers[argument] && result == source.result
        ),
        // A checked handler interprets arithmetic failure before returning.
        _ => false,
    }
}

fn forwards_return(
    function: &Function,
    mut block: BlockId,
    work: &mut TypeWorkBudget,
) -> StageResult<bool> {
    for _ in 0..function.blocks.len() {
        work.charge(1).map_err(|()| Failure::Resource)?;
        let next = &function.blocks[block];
        let Some(parameter) = next.parameter else {
            return Ok(false);
        };
        if !next.instructions.is_empty() || function.registers[parameter] != function.result {
            return Ok(false);
        }
        match next.end {
            Some(End::Jump {
                block: target,
                value,
            }) if value == parameter => block = target,
            Some(End::Return(value)) => return Ok(value == parameter),
            _ => return Ok(false),
        }
    }
    Ok(false)
}

fn incoming_edges(function: &Function) -> Vec<usize> {
    let mut incoming = vec![0; function.blocks.len()];
    for block in &function.blocks {
        match block.end.as_ref().expect("sealed block") {
            End::Branch { yes, no, .. } => {
                incoming[*yes] += 1;
                incoming[*no] += 1;
            }
            End::Jump { block, .. } => incoming[*block] += 1,
            End::Invoke {
                success, failure, ..
            } => {
                incoming[*success] += 1;
                incoming[*failure] += 1;
            }
            End::TailSelf { failure, .. } | End::TailCall { failure, .. } => {
                incoming[*failure] += 1
            }
            End::Return(_) | End::Failure | End::Unreachable => {}
        }
    }
    incoming
}

fn discard_dead_returns(function: &mut Function, mut block: BlockId, incoming: &mut [usize]) {
    loop {
        incoming[block] -= 1;
        if incoming[block] != 0 {
            break;
        }
        let dead = &mut function.blocks[block];
        dead.parameter = None;
        let Some(End::Jump { block: target, .. }) = dead.end.replace(End::Unreachable) else {
            break;
        };
        block = target;
    }
}

fn validate(program: &Program, id: usize, incoming: &[usize]) -> StageResult<()> {
    let function = &program.functions[id];
    for (block, &edges) in function.blocks.iter().zip(incoming) {
        if edges == 0 && block.parameter.is_some() {
            return Err(Failure::Invalid(
                "tail transfer left a block parameter without inputs",
            ));
        }
        let valid = match block.end {
            Some(End::TailSelf { arguments, failure }) => {
                matches_signature(program, function, Callee::Direct(id), arguments)
                    && propagates_failure(function, failure)
            }
            Some(End::TailCall {
                callee,
                arguments,
                failure,
            }) => {
                matches_signature(program, function, callee, arguments)
                    && propagates_failure(function, failure)
            }
            _ => true,
        };
        if !valid {
            return Err(Failure::Invalid(
                "tail transfer changed the call signature or failure path",
            ));
        }
    }
    Ok(())
}
