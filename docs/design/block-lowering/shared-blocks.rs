//! Two ordinary dispatchers with one checked method.

use std::cell::RefCell;

use super::*;

#[path = "shared-local.rs"]
mod local;

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
pub(in crate::dn0071) enum SharedOp {
    Xor,
    And,
}

impl SharedOp {
    pub fn update(self, left: Register, right: Register, result: Register) -> Instruction {
        match self {
            Self::Xor => Instruction::Xor {
                left,
                right,
                result,
            },
            Self::And => Instruction::And {
                left,
                right,
                result,
            },
        }
    }

    pub fn evaluate(self, left: bool, right: bool) -> bool {
        match self {
            Self::Xor => left ^ right,
            Self::And => left & right,
        }
    }

    pub const BOTH: [Self; 2] = [Self::Xor, Self::And];

    pub fn index(self) -> usize {
        match self {
            Self::Xor => 0,
            Self::And => 1,
        }
    }
}

#[derive(Clone)]
pub(in crate::dn0071) struct SharedProgram {
    pub dispatch: [Program; 2],
    pub ask: Program,
    pub success: Option<[Program; 2]>,
}

pub(in crate::dn0071) struct ValidatedShared<'a> {
    dispatch: [Validated<'a>; 2],
    ask: Validated<'a>,
    success: Option<[Validated<'a>; 2]>,
}

impl SharedProgram {
    pub fn validate(
        &self,
        core: &ValidatedEffectProgram,
    ) -> Result<ValidatedShared<'_>, &'static str> {
        let [xor, and] = &self.dispatch;
        let success = match &self.success {
            Some([after_xor, after_and])
                if xor.worker == Worker::SharedDispatch(SharedOp::Xor)
                    && and.worker == Worker::SharedDispatch(SharedOp::And)
                    && matches!(
                        self.ask.worker,
                        Worker::SharedAsk | Worker::SharedReturningAsk
                    )
                    && after_xor.worker == Worker::SharedAfter(SharedOp::Xor)
                    && after_and.worker == Worker::SharedAfter(SharedOp::And) =>
            {
                Some([after_xor.validate(core)?, after_and.validate(core)?])
            }
            None if self.ask.worker == Worker::SharedAskStep
                && xor.worker == Worker::SharedLocal(SharedOp::Xor)
                && and.worker == Worker::SharedLocal(SharedOp::And) =>
            {
                None
            }
            _ => return Err("shared handler call targets"),
        };
        for caller in &self.dispatch {
            if caller.blocks.iter().flat_map(|block| &block.instructions).any(|(_, inst)| {
                matches!(inst, Instruction::Call { callee, .. } if *callee != self.ask.worker)
            }) {
                return Err("unbound shared method");
            }
        }
        Ok(ValidatedShared {
            dispatch: [xor.validate(core)?, and.validate(core)?],
            ask: self.ask.validate(core)?,
            success,
        })
    }
}

impl ValidatedShared<'_> {
    pub fn emit_split(&self, observed: bool) -> (String, String) {
        const TARGET: &str = "target triple = \"x86_64-pc-linux-gnu\"\n\n";
        let mut caller = String::from(TARGET);
        let mut method = String::from(TARGET);
        let worker = self.ask.0.worker;
        let parameters: Vec<_> = worker
            .parameter_types()
            .iter()
            .map(|ty| ty.llvm())
            .collect();
        writeln!(
            caller,
            "declare hidden {} @{}({})",
            worker.success_type().llvm(),
            worker.llvm_name(),
            parameters.join(", ")
        )
        .unwrap();
        if observed {
            caller.push_str("declare hidden void @shared_observe(i1)\n");
        }
        self.ask.emit_function(&mut method, false, None);
        if let Some(success) = &self.success {
            for function in success {
                let reply = function.0.blocks[0].parameters[1].0;
                function.emit_function(&mut caller, false, observed.then_some((0, reply)));
            }
        }
        for function in &self.dispatch {
            let reply = (observed && self.success.is_none()).then(|| local_reply_site(function.0));
            function.emit_function(&mut caller, false, reply);
        }
        (caller, method)
    }

    pub fn dispatch(&self, op: SharedOp, inputs: [bool; 4], mut observe: impl FnMut(bool)) -> bool {
        let observe = RefCell::new(&mut observe as &mut dyn FnMut(bool));
        self.call(
            self.dispatch[op.index()].0.worker,
            &inputs.map(Value::Bool),
            &observe,
        )
        .boolean()
    }

    fn call(
        &self,
        worker: Worker,
        arguments: &[Value],
        observe: &RefCell<&mut dyn FnMut(bool)>,
    ) -> Value {
        let function = match worker {
            Worker::SharedDispatch(op) | Worker::SharedLocal(op) => &self.dispatch[op.index()],
            Worker::SharedAsk | Worker::SharedReturningAsk | Worker::SharedAskStep => &self.ask,
            Worker::SharedAfter(op) => {
                observe.borrow_mut()(arguments[1].boolean());
                &self
                    .success
                    .as_ref()
                    .expect("validated ordinary continuation")[op.index()]
            }
            _ => unreachable!("validated shared target"),
        };
        function
            .run(
                &[],
                arguments,
                &mut |event| {
                    if let Event::Reply(reply) = event {
                        observe.borrow_mut()(reply);
                    }
                },
                Some(&mut |target, values| self.call(target, values, observe)),
            )
            .expect("shared worker returns a value")
    }
}

// Observed emission covers the generated shape, with one resume edge
// that exclusively enters a block carrying its refined reply.
fn local_reply_site(program: &Program) -> (usize, Register) {
    let Exit::Step { resume, .. } = &program.blocks[0].exit.1 else {
        panic!("observed local entry must switch on Step");
    };
    assert!(
        program.blocks[1..]
            .iter()
            .all(|block| !matches!(block.exit.1, Exit::Step { .. })),
        "observed local dispatch has exactly one Step"
    );
    let incoming = program
        .blocks
        .iter()
        .flat_map(|block| block.exit.1.edges().into_iter().flatten())
        .filter(|(edge, _)| edge.target == resume.target)
        .count();
    assert_eq!(
        incoming, 1,
        "observed success block belongs to the resume edge"
    );
    let mut projections = resume
        .arguments
        .iter()
        .enumerate()
        .filter_map(|(i, arg)| matches!(arg, Argument::ResumeReply).then_some(i));
    let reply = projections
        .next()
        .expect("observed resume edge carries its reply");
    assert!(
        projections.next().is_none(),
        "observed resume edge carries one reply"
    );
    (
        resume.target,
        program.blocks[resume.target].parameters[reply].0,
    )
}
