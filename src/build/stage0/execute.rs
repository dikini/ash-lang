//! Reference execution of the lowered graph, without consulting Core.

use super::{CALL_DEPTH_EXHAUSTED, STORAGE_REFUSED, WORK_EXHAUSTED, ir::*};
use crate::{
    core::Primitive,
    foreign::source_runtime::{NativeArgument, NativeCallError, NativeReply},
    integer::Integer,
};

pub type NativeProvider =
    fn(&NativeImport, &[NativeArgument]) -> std::result::Result<NativeReply, NativeCallError>;

type Outcome<T> = std::result::Result<T, &'static str>;

#[derive(Clone, Copy, Debug)]
enum Value {
    Bool(bool),
    Int(usize),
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
    integers: Vec<Integer>,
    remaining_work: usize,
    refuse: Option<Reservation>,
    native: Option<NativeProvider>,
}

pub fn execute(program: &Program, refuse_nullary: bool) -> (Outcome<bool>, usize) {
    execute_with_native(
        program,
        refuse_nullary.then_some(Reservation::Nullary),
        None,
    )
}

pub fn execute_with_native(
    program: &Program,
    refuse: Option<Reservation>,
    native: Option<NativeProvider>,
) -> (Outcome<bool>, usize) {
    let (invocation, result) = run(program, refuse, native, usize::MAX);
    (result.map(Value::boolean), invocation.records.len())
}

pub fn execute_with_work(program: &Program, refuse: Reservation, work: usize) -> Outcome<bool> {
    run(program, Some(refuse), None, work).1.map(Value::boolean)
}

pub fn execute_integer(program: &Program) -> Outcome<String> {
    let (invocation, value) = run(program, None, None, usize::MAX);
    value.map(|value| invocation.integer(value).to_string())
}

pub fn execute_display(program: &Program) -> Outcome<String> {
    let display = program.display.as_ref().expect("nominal observation");
    let (invocation, value) = run(program, None, None, usize::MAX);
    let mut output = String::new();
    invocation.display(display, 0, value?, 0, &mut output)?;
    Ok(output)
}

fn run(
    program: &Program,
    refuse: Option<Reservation>,
    native: Option<NativeProvider>,
    work: usize,
) -> (Invocation, Outcome<Value>) {
    let mut invocation = Invocation {
        records: Vec::new(),
        integers: Vec::new(),
        remaining_work: work,
        refuse,
        native,
    };
    let result = invocation.call(program, 0, Value::Unit, None);
    (invocation, result)
}

struct Activation {
    function: FunctionId,
    block: BlockId,
    depth: usize,
    values: Vec<Value>,
    returning_to: Option<(BlockId, BlockId)>,
}

impl Activation {
    fn new(
        program: &Program,
        function: FunctionId,
        arguments: &[Value],
        environment: Option<usize>,
        depth: usize,
    ) -> Self {
        let body = &program.functions[function];
        let mut values = vec![Value::Unit; body.registers.len()];
        assert_eq!(body.parameters.len(), arguments.len());
        for (&reg, &value) in body.parameters.iter().zip(arguments) {
            values[reg] = value;
        }
        if let Some(index) = environment {
            values[1] = Value::Record(index);
        }
        Self {
            function,
            block: 0,
            depth,
            values,
            returning_to: None,
        }
    }

    fn read_arguments<'a>(
        &self,
        arguments: Arguments,
        values: &'a mut [Value; MAX_FIELD_ARGUMENTS],
    ) -> &'a [Value] {
        let registers = arguments.registers();
        let fields = &mut values[..registers.len()];
        for (field, &reg) in fields.iter_mut().zip(registers) {
            *field = self.values[reg];
        }
        fields
    }

    fn transfer(&mut self, program: &Program, block: BlockId, value: Value) {
        let parameter = program.functions[self.function].parameter(block);
        self.values[parameter] = value;
        self.block = block;
    }
}

impl Invocation {
    fn display(
        &self,
        display: &ResultDisplay,
        node: usize,
        value: Value,
        depth: usize,
        output: &mut String,
    ) -> Outcome<()> {
        if depth >= crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT {
            return Err(CALL_DEPTH_EXHAUSTED);
        }
        match &display.nodes[node].form {
            DisplayForm::Bool => output.push_str(if value.boolean() { "true" } else { "false" }),
            DisplayForm::Unit => output.push_str("()"),
            DisplayForm::Int => output.push_str(&self.integer(value).to_string()),
            DisplayForm::Tuple {
                children,
                parentheses,
                ..
            } => {
                let record = &self.records[value.record()];
                assert!(record.published);
                assert_eq!(record.fields.len(), children.len());
                if *parentheses {
                    output.push('(');
                }
                for (index, (&child, &field)) in children.iter().zip(&record.fields).enumerate() {
                    if index > 0 {
                        output.push_str(", ");
                    }
                    self.display(display, child, field, depth + 1, output)?;
                }
                if *parentheses {
                    output.push(')');
                }
            }
            DisplayForm::Nominal(cases) => {
                let record = &self.records[value.record()];
                assert!(record.published);
                let case = cases
                    .iter()
                    .find(|case| case.layout == record.layout)
                    .expect("checked constructor");
                output.push_str(&case.name);
                if let Some(child) = case.payload {
                    output.push('(');
                    self.display(display, child, record.fields[0], depth + 1, output)?;
                    output.push(')');
                }
            }
        }
        Ok(())
    }

    fn record_view(&self, program: &Program, value: Value, layout: LayoutId) -> &Record {
        let record = &self.records[value.record()];
        let backing = &program.layouts[record.layout];
        let view = &program.layouts[layout];
        // The lowering proves the semantic relation. These checks
        // also verify that the reference executor and native code
        // agree on the physical field positions.
        assert!(
            record.published
                && (record.layout == layout
                    || (backing.tuple
                        && view.tuple
                        && backing.fields.len() == view.fields.len()
                        && backing
                            .fields
                            .iter()
                            .zip(&view.fields)
                            .all(|(&actual, &expected)| {
                                actual == expected
                                    || (program.word_value(actual) && program.word_value(expected))
                            })))
        );
        record
    }

    fn integer(&self, value: Value) -> &Integer {
        let Value::Int(index) = value else {
            unreachable!("checked integer")
        };
        &self.integers[index]
    }

    fn integer_value(&mut self, integer: Integer) -> Value {
        let value = Value::Int(self.integers.len());
        self.integers.push(integer);
        value
    }

    fn charge(&mut self, work: usize) -> Outcome<()> {
        self.remaining_work = self
            .remaining_work
            .checked_sub(work)
            .ok_or(WORK_EXHAUSTED)?;
        Ok(())
    }

    fn reserve(
        &mut self,
        program: &Program,
        layout: LayoutId,
        work: usize,
        site: Reservation,
    ) -> Outcome<Value> {
        self.charge(work)?;
        if self.refuse == Some(site) {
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
        let mut active = Activation::new(program, function, &[argument], environment, 0);
        let mut callers = Vec::<Activation>::new();
        let mut failure = None;
        loop {
            let block = &program.functions[active.function].blocks[active.block];
            for (result, instruction) in &block.instructions {
                let values = &active.values;
                active.values[*result] = match instruction {
                    Instruction::Bool(value) => Value::Bool(*value),
                    Instruction::Unit => Value::Unit,
                    Instruction::SmallInt(number) => self.integer_value(Integer::from_i64(*number)),
                    // The reference executor keeps the semantic payload.
                    Instruction::Erase(value)
                    | Instruction::Recover(value)
                    | Instruction::CoerceClosure(value) => values[*value],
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
                    } => self.record_view(program, values[*record], *layout).fields[*index],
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
                    operation: Invoke::PrepareArguments(work),
                    success,
                    failure: target,
                } => match self.charge(work) {
                    Ok(()) => active.transfer(program, success, Value::Unit),
                    Err(reason) => {
                        failure = Some(reason);
                        active.block = target;
                    }
                },
                End::Invoke {
                    operation: Invoke::IntegerLiteral(index),
                    success,
                    ..
                } => {
                    let literal = &program.integer_literals[index];
                    let magnitude: Vec<_> = literal
                        .digits
                        .iter()
                        .flat_map(|digit| digit.to_le_bytes())
                        .collect();
                    let value = self
                        .integer_value(Integer::from_sign_magnitude(literal.negative, &magnitude));
                    active.transfer(program, success, value);
                }
                End::Invoke {
                    operation:
                        Invoke::Integer {
                            primitive,
                            left,
                            right,
                        },
                    success,
                    ..
                } => {
                    let a = self.integer(active.values[left]);
                    let b = self.integer(active.values[right]);
                    let value = match primitive {
                        Primitive::Add => self.integer_value(a + b),
                        Primitive::Multiply => self.integer_value(a * b),
                        Primitive::Equal => Value::Bool(a == b),
                    };
                    active.transfer(program, success, value);
                }
                End::Invoke {
                    operation: Invoke::Reserve { layout, work, site },
                    success,
                    failure: target,
                } => match self.reserve(program, layout, work, site) {
                    Ok(value) => active.transfer(program, success, value),
                    Err(reason) => {
                        failure = Some(reason);
                        active.block = target;
                    }
                },
                End::Invoke {
                    operation: Invoke::Call { callee, arguments },
                    success,
                    failure,
                } => {
                    if active.depth >= crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT {
                        return Err(CALL_DEPTH_EXHAUSTED);
                    }
                    let (function, environment) = match callee {
                        Callee::Direct(function) => (function, None),
                        Callee::Closure(reg) => match active.values[reg] {
                            Value::Closure(function, environment) => (function, environment),
                            _ => unreachable!("callable operand"),
                        },
                    };
                    let mut values = [Value::Unit; MAX_FIELD_ARGUMENTS];
                    let arguments = active.read_arguments(arguments, &mut values);
                    let target = &program.functions[function];
                    let arguments =
                        if matches!(callee, Callee::Closure(_)) && target.parameters != [0] {
                            let [record] = arguments else {
                                unreachable!("tuple closure entry")
                            };
                            let Repr::Tuple(layout) = program.types[target.registers[0]] else {
                                unreachable!("field closure domain")
                            };
                            &self.record_view(program, *record, layout).fields
                        } else {
                            arguments
                        };
                    let child = Activation::new(
                        program,
                        function,
                        arguments,
                        environment,
                        active.depth + 1,
                    );
                    active.returning_to = Some((success, failure));
                    callers.push(std::mem::replace(&mut active, child));
                }
                End::TailSelf {
                    arguments,
                    failure: target,
                } => {
                    if active.depth >= crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT {
                        failure = Some(CALL_DEPTH_EXHAUSTED);
                        active.block = target;
                    } else {
                        let mut values = [Value::Unit; MAX_FIELD_ARGUMENTS];
                        let values = active.read_arguments(arguments, &mut values);
                        let parameters = &program.functions[active.function].parameters;
                        assert_eq!(values.len(), parameters.len());
                        for (&reg, &value) in parameters.iter().zip(values) {
                            active.values[reg] = value;
                        }
                        active.values[1] = Value::Unit;
                        active.depth += 1;
                        active.block = 0;
                    }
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
