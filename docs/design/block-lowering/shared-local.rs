use super::*;

impl ValidatedShared<'_> {
    pub fn local_success(&self) -> Option<SharedProgram> {
        let ask = lower_step(self.ask.0)?;
        let success = self.success.as_ref()?;
        let [xor, and] = SharedOp::BOTH.map(|op| {
            let caller = self.dispatch[op.index()].0;
            let continuation = success[op.index()].0;
            lower_local(caller, continuation, op)
        });
        Some(SharedProgram {
            dispatch: [xor?, and?],
            ask,
            success: None,
        })
    }
}

fn lower_step(method: &Program) -> Option<Program> {
    if method.worker != Worker::SharedAsk {
        return None;
    }
    let [entry, _, _] = method.blocks.as_slice() else {
        return None;
    };
    let [(accept, _), (payload, _), (flip, _), (next, _)] = *entry.parameters.as_slice() else {
        return None;
    };
    let (decision, Exit::Branch { condition, yes, no }) = &entry.exit else {
        return None;
    };
    let [
        Argument::Register(pass_payload),
        Argument::Register(pass_flip),
        Argument::Register(pass_next),
    ] = yes.arguments.as_slice()
    else {
        return None;
    };
    if !entry.instructions.is_empty()
        || condition != &accept
        || *pass_payload != payload
        || *pass_flip != flip
        || *pass_next != next
        || !no.arguments.is_empty()
    {
        return None;
    }

    let resume = &method.blocks[yes.target];
    let [(p, _), (f, _), (k, _)] = *resume.parameters.as_slice() else {
        return None;
    };
    let [
        (
            reply_site,
            Instruction::Xor {
                left,
                right,
                result: reply,
            },
        ),
        (
            call_site,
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
    if *left != p
        || *right != f
        || *closure != k
        || reply != argument
        || !matches!(resume.exit.1, Exit::Return(reg) if reg == *result)
    {
        return None;
    }
    let decline = &method.blocks[no.target];
    let (decline_site, Exit::ReturnBool(answer)) = decline.exit else {
        return None;
    };
    if !decline.parameters.is_empty() || !decline.instructions.is_empty() {
        return None;
    }

    Some(Program {
        worker: Worker::SharedAskStep,
        blocks: vec![
            Block {
                parameters: entry.parameters[..3].to_vec(),
                instructions: vec![],
                exit: (
                    *decision,
                    Exit::Branch {
                        condition: accept,
                        yes: Edge {
                            target: 1,
                            arguments: yes.arguments[..2].to_vec(),
                        },
                        no: Edge {
                            target: 2,
                            arguments: vec![],
                        },
                    },
                ),
            },
            Block {
                parameters: resume.parameters[..2].to_vec(),
                instructions: vec![(*reply_site, resume.instructions[0].1)],
                exit: (*call_site, Exit::ReturnResume(*reply)),
            },
            Block {
                parameters: vec![],
                instructions: vec![],
                exit: (decline_site, Exit::ReturnDone(answer)),
            },
        ],
    })
}

fn lower_local(caller: &Program, continuation: &Program, op: SharedOp) -> Option<Program> {
    let [entry] = caller.blocks.as_slice() else {
        return None;
    };
    let [
        (
            _,
            Instruction::MakeClosure {
                code,
                capture,
                result: k,
            },
        ),
        (
            call_site,
            Instruction::Call {
                callee: Worker::SharedAsk,
                arguments: CallArguments::Four([accept, payload, flip, next]),
                result: step,
            },
        ),
    ] = entry.instructions.as_slice()
    else {
        return None;
    };
    if *code != continuation.worker
        || k != next
        || !matches!(entry.exit.1, Exit::Return(reg) if reg == *step)
    {
        return None;
    }

    let [success] = continuation.blocks.as_slice() else {
        return None;
    };
    let [(env, _), (reply, _)] = *success.parameters.as_slice() else {
        return None;
    };
    let [
        (
            _,
            Instruction::LoadCapture {
                environment,
                result: mask,
            },
        ),
        (update_site, update),
    ] = success.instructions.as_slice()
    else {
        return None;
    };
    let Exit::Return(answer) = success.exit.1 else {
        return None;
    };
    if *environment != env || *update != op.update(reply, *mask, answer) {
        return None;
    }

    let highest = entry
        .parameters
        .iter()
        .map(|&(reg, _)| reg)
        .max()?
        .max(*step);
    let last = highest.checked_add(4)?;
    let [reply, mask, answer, done] = [last - 3, last - 2, last - 1, last];
    Some(Program {
        worker: Worker::SharedLocal(op),
        blocks: vec![
            Block {
                parameters: entry.parameters.clone(),
                instructions: vec![(
                    *call_site,
                    Instruction::Call {
                        callee: Worker::SharedAskStep,
                        arguments: CallArguments::Three([*accept, *payload, *flip]),
                        result: *step,
                    },
                )],
                exit: (
                    *call_site,
                    Exit::Step {
                        step: *step,
                        resume: Edge {
                            target: 1,
                            arguments: vec![Argument::ResumeReply, Argument::Register(*capture)],
                        },
                        done: Edge {
                            target: 2,
                            arguments: vec![Argument::DoneAnswer],
                        },
                    },
                ),
            },
            Block {
                parameters: vec![(reply, Type::Bool), (mask, Type::Bool)],
                instructions: vec![(*update_site, op.update(reply, mask, answer))],
                exit: (success.exit.0, Exit::Return(answer)),
            },
            Block {
                parameters: vec![(done, Type::Bool)],
                instructions: vec![],
                exit: (entry.exit.0, Exit::Return(done)),
            },
        ],
    })
}
