//! Reference execution of the lowered graph, without consulting Core.

use super::{CALL_DEPTH_EXHAUSTED, STORAGE_REFUSED, WORK_EXHAUSTED, ir::*};
use crate::foreign::source_runtime::{NativeArgument, NativeCallError, NativeReply};

pub type NativeProvider =
    fn(&NativeImport, &[NativeArgument]) -> std::result::Result<NativeReply, NativeCallError>;

type Outcome<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy, Debug)]
enum Value {
    Bool(bool),
    Unit,
    Address(*mut core::ffi::c_void),
    Record(usize),
    Closure(FunctionId, Option<usize>),
}

impl Value {
    fn record(self) -> usize {
        let Self::Record(index) = self else {
            unreachable!("record operand")
        };
        index
    }

    fn boolean(self) -> bool {
        let Self::Bool(value) = self else {
            unreachable!("Boolean operand")
        };
        value
    }
}

struct Record {
    layout: LayoutId,
    fields: Vec<Value>,
    published: bool,
}

struct Invocation {
    records: Vec<Record>,
    remaining_work: usize,
    refuse_nullary: bool,
    native: Option<NativeProvider>,
}

pub fn execute(program: &Program, refuse_nullary: bool) -> (Outcome<bool>, usize) {
    execute_with_native(program, refuse_nullary, None)
}

pub fn execute_with_native(
    program: &Program,
    refuse_nullary: bool,
    native: Option<NativeProvider>,
) -> (Outcome<bool>, usize) {
    let mut invocation = Invocation {
        records: Vec::new(),
        remaining_work: usize::MAX,
        refuse_nullary,
        native,
    };
    let result = invocation
        .call(program, 0, Value::Unit, None)
        .map(Value::boolean);
    (result, invocation.records.len())
}

struct Activation {
    function: FunctionId,
    block: BlockId,
    values: Vec<Value>,
    returning_to: Option<(BlockId, BlockId)>,
}

impl Activation {
    fn new(
        program: &Program,
        function: FunctionId,
        argument: Value,
        environment: Option<usize>,
    ) -> Self {
        let mut values = vec![Value::Unit; program.functions[function].registers.len()];
        values[0] = argument;
        if let Some(index) = environment {
            values[1] = Value::Record(index);
        }
        Self {
            function,
            block: 0,
            values,
            returning_to: None,
        }
    }

    fn transfer(&mut self, program: &Program, block: BlockId, value: Value) {
        let parameter = program.functions[self.function].parameter(block);
        self.values[parameter] = value;
        self.block = block;
    }
}

impl Invocation {
    fn reserve(
        &mut self,
        program: &Program,
        layout: LayoutId,
        work: usize,
        nullary: bool,
    ) -> Outcome<Value> {
        self.remaining_work = self
            .remaining_work
            .checked_sub(work)
            .ok_or(WORK_EXHAUSTED)?;
        if self.refuse_nullary && nullary {
            return Err(STORAGE_REFUSED);
        }
        self.records.try_reserve(1).map_err(|_| STORAGE_REFUSED)?;
        let mut fields = Vec::new();
        fields
            .try_reserve_exact(program.layouts[layout].fields.len())
            .map_err(|_| STORAGE_REFUSED)?;
        let reference = Value::Record(self.records.len());
        self.records.push(Record {
            layout,
            fields,
            published: false,
        });
        Ok(reference)
    }

    fn call(
        &mut self,
        program: &Program,
        function: FunctionId,
        argument: Value,
        environment: Option<usize>,
    ) -> Outcome<Value> {
        let mut active = Activation::new(program, function, argument, environment);
        let mut callers = Vec::<Activation>::new();
        let mut failure = None;
        loop {
            let block = &program.functions[active.function].blocks[active.block];
            for (result, instruction) in &block.instructions {
                let values = &active.values;
                active.values[*result] = match instruction {
                    Instruction::Bool(value) => Value::Bool(*value),
                    Instruction::Unit => Value::Unit,
                    // The reference executor keeps the semantic payload.
                    Instruction::Erase(value) | Instruction::Recover(value) => values[*value],
                    Instruction::IsNull(value) => {
                        let Value::Address(address) = values[*value] else {
                            unreachable!("checked address")
                        };
                        Value::Bool(address.is_null())
                    }
                    Instruction::NativeCall {
                        import,
                        arguments,
                        backing,
                    } => {
                        let import = &program.imports[*import];
                        let arguments: Vec<_> = arguments
                            .iter()
                            .map(|reg| {
                                let Value::Address(address) = values[*reg] else {
                                    unreachable!("checked address")
                                };
                                NativeArgument::Pointer(address)
                            })
                            .collect();
                        let native = self.native.expect("native test provider");
                        match native(import, &arguments).expect("checked provider ABI") {
                            NativeReply::Void if import.result == NativeReturn::Void => Value::Unit,
                            NativeReply::Address(address)
                                if import.result == NativeReturn::Address =>
                            {
                                Value::Address(address)
                            }
                            NativeReply::PointerPair(pair)
                                if import.result == NativeReturn::PointerPair =>
                            {
                                let (reg, layout) = backing.expect("prepared native result record");
                                let value = values[reg];
                                let record = &mut self.records[value.record()];
                                assert_eq!(record.layout, layout);
                                assert!(!record.published);
                                record.fields.extend([
                                    Value::Address(pair.first),
                                    Value::Address(pair.second),
                                ]);
                                record.published = true;
                                value
                            }
                            _ => unreachable!("native provider matches admitted ABI"),
                        }
                    }
                    Instruction::Field {
                        record,
                        layout,
                        index,
                    } => {
                        let record = &self.records[values[*record].record()];
                        assert!(record.published && record.layout == *layout);
                        record.fields[*index]
                    }
                    Instruction::TagIs { record, tag } => {
                        let record = &self.records[values[*record].record()];
                        assert!(record.published);
                        Value::Bool(program.layouts[record.layout].tag == Some(*tag))
                    }
                    Instruction::Initialize {
                        record,
                        layout,
                        fields,
                    } => {
                        let value = values[*record];
                        let record = &mut self.records[value.record()];
                        assert!(!record.published && record.layout == *layout);
                        record
                            .fields
                            .extend(fields.iter().map(|field| values[*field]));
                        record.published = true;
                        value
                    }
                    Instruction::Closure {
                        function,
                        environment,
                    } => Value::Closure(*function, environment.map(|reg| values[reg].record())),
                };
            }
            match *block.end.as_ref().expect("sealed block") {
                End::Branch { test, yes, no } => {
                    active.block = if active.values[test].boolean() {
                        yes
                    } else {
                        no
                    };
                }
                End::Jump { block, value } => active.transfer(program, block, active.values[value]),
                End::Invoke {
                    operation:
                        Invoke::Reserve {
                            layout,
                            work,
                            nullary,
                        },
                    success,
                    failure: target,
                } => match self.reserve(program, layout, work, nullary) {
                    Ok(value) => active.transfer(program, success, value),
                    Err(reason) => {
                        failure = Some(reason);
                        active.block = target;
                    }
                },
                End::Invoke {
                    operation: Invoke::Call { callee, argument },
                    success,
                    failure,
                } => {
                    if callers.len() >= crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT {
                        return Err(CALL_DEPTH_EXHAUSTED);
                    }
                    let (function, environment) = match callee {
                        Callee::Direct(function) => (function, None),
                        Callee::Closure(reg) => match active.values[reg] {
                            Value::Closure(function, environment) => (function, environment),
                            _ => unreachable!("callable operand"),
                        },
                    };
                    let child =
                        Activation::new(program, function, active.values[argument], environment);
                    active.returning_to = Some((success, failure));
                    callers.push(std::mem::replace(&mut active, child));
                }
                End::Return(reg) => {
                    let result = active.values[reg];
                    let Some(mut caller) = callers.pop() else {
                        return Ok(result);
                    };
                    let (target, _) = caller.returning_to.take().expect("suspended caller");
                    caller.transfer(program, target, result);
                    active = caller;
                }
                End::Failure => {
                    let Some(mut caller) = callers.pop() else {
                        return Err(failure.expect("originating failure reason"));
                    };
                    let (_, target) = caller.returning_to.take().expect("suspended caller");
                    caller.block = target;
                    active = caller;
                }
                End::Unreachable => unreachable!("checked exhaustive match"),
            }
        }
    }
}
