//! Two ordinary dispatchers with one checked method.

use super::*;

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
    pub success: [Program; 2],
}

pub(in crate::dn0071) struct ValidatedShared<'a> {
    dispatch: [Validated<'a>; 2],
    ask: Validated<'a>,
    success: [Validated<'a>; 2],
}

impl SharedProgram {
    pub fn validate(
        &self,
        core: &ValidatedEffectProgram,
    ) -> Result<ValidatedShared<'_>, &'static str> {
        let [xor, and] = &self.dispatch;
        let [after_xor, after_and] = &self.success;
        if xor.worker != Worker::SharedDispatch(SharedOp::Xor)
            || and.worker != Worker::SharedDispatch(SharedOp::And)
            || self.ask.worker != Worker::SharedAsk
            || after_xor.worker != Worker::SharedAfter(SharedOp::Xor)
            || after_and.worker != Worker::SharedAfter(SharedOp::And)
        {
            return Err("shared handler call targets");
        }
        Ok(ValidatedShared {
            dispatch: [xor.validate(core)?, and.validate(core)?],
            ask: self.ask.validate(core)?,
            success: [after_xor.validate(core)?, after_and.validate(core)?],
        })
    }
}

impl ValidatedShared<'_> {
    pub fn emit_split(&self) -> (String, String) {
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
        self.ask.emit_function(&mut method, false);
        for function in self.success.iter().chain(&self.dispatch) {
            function.emit_function(&mut caller, false);
        }
        (caller, method)
    }

    pub fn dispatch(&self, op: SharedOp, inputs: [bool; 4], mut observe: impl FnMut(bool)) -> bool {
        self.call(
            Worker::SharedDispatch(op),
            &inputs.map(Value::Bool),
            &mut observe,
        )
        .boolean()
    }

    fn call(&self, worker: Worker, arguments: &[Value], observe: &mut dyn FnMut(bool)) -> Value {
        let function = match worker {
            Worker::SharedDispatch(op) => &self.dispatch[op.index()],
            Worker::SharedAsk => &self.ask,
            Worker::SharedAfter(op) => {
                observe(arguments[1].boolean());
                &self.success[op.index()]
            }
            _ => unreachable!("validated shared target"),
        };
        function
            .run(
                &[],
                arguments,
                &mut |_| {},
                Some(&mut |target, values| self.call(target, values, observe)),
            )
            .expect("shared worker returns a value")
    }
}
