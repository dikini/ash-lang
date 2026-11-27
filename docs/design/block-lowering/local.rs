//! Contify the bounded handler call graph. The method may decline or use its
//! continuation once in a tail call. Every other shape keeps the call graph.

use super::{
    Argument, Block, CallArguments, Edge, Exit, Instruction, Program, Type, ValidatedHandler,
    Worker,
};
use crate::core::NodeId;

impl ValidatedHandler<'_> {
    pub(in crate::dn0071) fn local_success(&self) -> Option<Program> {
        let [entry] = self.dispatch.0.blocks.as_slice() else {
            return None;
        };
        let [
            (
                _,
                Instruction::MakeClosure {
                    code: Worker::AfterAsk,
                    capture,
                    result: closure,
                },
            ),
            (
                _,
                Instruction::Call {
                    callee: Worker::Ask,
                    arguments: CallArguments::Three([accept, payload, next]),
                    result,
                },
            ),
        ] = entry.instructions.as_slice()
        else {
            return None;
        };
        if closure != next || !matches!(entry.exit.1, Exit::Return(value) if value == *result) {
            return None;
        }

        let (branch, decline) = tail_resume(self.ask.0)?;
        let (update, success_return) = success_body(self.after_ask.0)?;

        // The old entry is validated at (Bool, Bool, Bool). Remap its
        // registers by parameter position so we keep actual call operands.
        let input = |register| {
            entry
                .parameters
                .iter()
                .position(|&(param, _)| param == register)
                .and_then(|position| u8::try_from(position).ok())
        };
        let (accept, payload, capture) = (input(*accept)?, input(*payload)?, input(*capture)?);
        Some(Program {
            worker: Worker::LocalDispatch,
            blocks: vec![
                Block {
                    parameters: vec![(0, Type::Bool), (1, Type::Bool), (2, Type::Bool)],
                    instructions: vec![],
                    exit: (
                        branch,
                        Exit::Branch {
                            condition: accept,
                            yes: Edge {
                                target: 1,
                                arguments: vec![
                                    Argument::Register(payload),
                                    Argument::Register(capture),
                                ],
                            },
                            no: Edge {
                                target: 2,
                                arguments: vec![],
                            },
                        },
                    ),
                },
                Block {
                    parameters: vec![(3, Type::Bool), (4, Type::Bool)],
                    instructions: vec![(
                        update,
                        Instruction::Xor {
                            left: 3,
                            right: 4,
                            result: 5,
                        },
                    )],
                    exit: (success_return, Exit::Return(5)),
                },
                decline.clone(),
            ],
        })
    }
}

fn tail_resume(ask: &Program) -> Option<(NodeId, &Block)> {
    let [entry, _, _] = ask.blocks.as_slice() else {
        return None;
    };
    let [(accept, _), (payload, _), (next, _)] = *entry.parameters.as_slice() else {
        return None;
    };
    let (origin, Exit::Branch { condition, yes, no }) = &entry.exit else {
        return None;
    };
    if !entry.instructions.is_empty()
        || *condition != accept
        || !matches!(yes.arguments.as_slice(), [Argument::Register(reply), Argument::Register(closure)]
            if *reply == payload && *closure == next)
        || !no.arguments.is_empty()
    {
        return None;
    }

    let resume = ask.blocks.get(yes.target)?;
    let [(reply, _), (next, _)] = *resume.parameters.as_slice() else {
        return None;
    };
    let [
        (
            _,
            Instruction::CallClosure {
                closure,
                argument,
                result,
            },
        ),
    ] = resume.instructions.as_slice()
    else {
        return None;
    };
    if *closure != next
        || *argument != reply
        || !matches!(resume.exit.1, Exit::Return(value) if value == *result)
    {
        return None;
    }

    let decline = ask.blocks.get(no.target)?;
    if !decline.parameters.is_empty()
        || !decline.instructions.is_empty()
        || !matches!(decline.exit.1, Exit::ReturnBool(_))
    {
        return None;
    }
    Some((*origin, decline))
}

fn success_body(success: &Program) -> Option<(NodeId, NodeId)> {
    let [entry] = success.blocks.as_slice() else {
        return None;
    };
    let [(env, _), (reply, _)] = *entry.parameters.as_slice() else {
        return None;
    };
    let [
        (
            _,
            Instruction::LoadCapture {
                environment,
                result: capture,
            },
        ),
        (
            update,
            Instruction::Xor {
                left,
                right,
                result,
            },
        ),
    ] = entry.instructions.as_slice()
    else {
        return None;
    };
    if *environment != env
        || *left != reply
        || right != capture
        || !matches!(entry.exit.1, Exit::Return(value) if value == *result)
    {
        return None;
    }
    Some((*update, entry.exit.0))
}
