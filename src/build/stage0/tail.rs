//! Reuse the activation when a direct self-call only forwards its result.

use crate::types::TypeWorkBudget;

use super::ir::{BlockId, Callee, End, Failure, Function, Invoke, Program, StageResult};

pub fn lower(program: &mut Program, work: &mut TypeWorkBudget) -> StageResult<()> {
    for (id, function) in program.functions.iter_mut().enumerate() {
        if function.has_captures {
            continue;
        }
        work.charge(function.blocks.len())
            .map_err(|()| Failure::Resource)?;
        let mut sites = Vec::new();
        for (site, block) in function.blocks.iter().enumerate() {
            if let Some(End::Invoke {
                operation:
                    Invoke::Call {
                        callee: Callee::Direct(target),
                        arguments,
                    },
                success,
                failure,
            }) = block.end
                && target == id
                && forwards_return(function, success, work)?
            {
                sites.push((site, arguments, success, failure));
            }
        }
        if sites.is_empty() {
            continue;
        }
        let mut incoming = incoming_edges(function);
        for (site, arguments, success, failure) in sites {
            function.blocks[site].end = Some(End::TailSelf { arguments, failure });
            discard_dead_returns(function, success, &mut incoming);
        }
        validate(function, &incoming)?;
    }
    Ok(())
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
            End::TailSelf { failure, .. } => incoming[*failure] += 1,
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

fn validate(function: &Function, incoming: &[usize]) -> StageResult<()> {
    for (block, &edges) in function.blocks.iter().zip(incoming) {
        if edges == 0 && block.parameter.is_some() {
            return Err("tail transfer left a block parameter without inputs".into());
        }
        let Some(End::TailSelf { arguments, failure }) = block.end else {
            continue;
        };
        let failure = &function.blocks[failure];
        if function.has_captures
            || !arguments
                .registers()
                .iter()
                .map(|&reg| function.registers[reg])
                .eq(function
                    .parameters
                    .iter()
                    .map(|&reg| function.registers[reg]))
            || failure.parameter.is_some()
            || !failure.instructions.is_empty()
            || !matches!(failure.end, Some(End::Failure))
        {
            return Err("tail transfer changed the call signature or failure path".into());
        }
    }
    Ok(())
}
