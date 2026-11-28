//! Reference execution of the lowered graph, without consulting Core.

use super::{CALL_DEPTH_EXHAUSTED, HEAP_CAPACITY, STORAGE_REFUSED, WORK_EXHAUSTED, ir::*};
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
    Recursive(usize),
    PackedLiteral(usize),
    Packed(usize),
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
    packed: Vec<Box<[u8]>>,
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
    invocation.display(display, 0, value?, 0, &mut Vec::new(), &mut output)?;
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
        packed: Vec::new(),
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
    fn bytes<'a>(&'a self, program: &'a Program, value: Value) -> &'a [u8] {
        match value {
            Value::PackedLiteral(index) => &program.packed_literals[index],
            Value::Packed(index) => &self.packed[index],
            _ => unreachable!("checked packed operand"),
        }
    }

    fn copy_bytes(
        &mut self,
        program: &Program,
        source: Value,
        suffix: Option<Value>,
    ) -> Outcome<Value> {
        let suffix = suffix.map(|value| {
            u8::try_from(self.integer(value).to_i64().expect("checked byte suffix"))
                .expect("checked byte range")
        });
        let length = self.bytes(program, source).len() + usize::from(suffix.is_some());
        self.charge(length + 1)?;
        if self.refuse == Some(Reservation::Packed) {
            return Err(HEAP_CAPACITY);
        }
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(length).map_err(|_| HEAP_CAPACITY)?;
        bytes.extend_from_slice(self.bytes(program, source));
        bytes.extend(suffix);
        self.packed.try_reserve(1).map_err(|_| HEAP_CAPACITY)?;
        let index = self.packed.len();
        self.packed.push(bytes.into_boxed_slice());
        Ok(Value::Packed(index))
    }

    fn test_bytes(
        &mut self,
        program: &Program,
        test: PackedTest,
        source: Value,
        other: Option<Value>,
    ) -> Outcome<Value> {
        let len = self.bytes(program, source).len();
        let result = match test {
            PackedTest::Utf8 => {
                self.charge(len)?;
                std::str::from_utf8(self.bytes(program, source)).is_ok()
            }
            PackedTest::Equal => {
                let other = other.expect("checked second packed operand");
                self.charge(len.min(self.bytes(program, other).len()))?;
                self.bytes(program, source) == self.bytes(program, other)
            }
            PackedTest::Appendable | PackedTest::ContainsIndex => {
                let integer = self.integer(other.expect("checked integer operand"));
                let width =
                    usize::try_from(integer.magnitude_byte_length()).map_err(|_| WORK_EXHAUSTED)?;
                let index = integer.to_usize();
                if matches!(test, PackedTest::ContainsIndex) {
                    self.charge(width + 3)?;
                    index.is_some_and(|index| index < len)
                } else {
                    let immediate = integer
                        .to_i64()
                        .is_some_and(|value| (-(1i64 << 62)..(1i64 << 62)).contains(&value));
                    if !immediate {
                        self.charge(width)?;
                    }
                    index.is_some_and(|index| u8::try_from(index).is_ok())
                }
            }
        };
        Ok(Value::Bool(result))
    }
    fn resolved_record(&self, value: Value) -> usize {
        if let Value::Recursive(slot) = value {
            // Guarded initialization publishes the constructor directly into
            // its slot. Recursive links in its payload are resolved on demand.
            return self.records[slot].fields[0].record();
        }
        value.record()
    }
    fn display(
        &self,
        display: &ResultDisplay,
        node: usize,
        value: Value,
        depth: usize,
        active: &mut Vec<usize>,
        output: &mut String,
    ) -> Outcome<()> {
        if depth >= crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT {
            return Err(CALL_DEPTH_EXHAUSTED);
        }
        let form = &display.nodes[node].form;
        let track = matches!(
            form,
            DisplayForm::Nominal(_)
                | DisplayForm::Tuple {
                    parentheses: true,
                    ..
                }
        );
        if track {
            let index = self.resolved_record(value);
            if active.contains(&index) {
                output.push_str("<cycle>");
                return Ok(());
            }
            active.push(index);
        }
        match form {
            DisplayForm::Bool => output.push_str(if value.boolean() { "true" } else { "false" }),
            DisplayForm::Unit => output.push_str("()"),
            DisplayForm::Int => output.push_str(&self.integer(value).to_string()),
            DisplayForm::Address => output.push_str("<address>"),
            DisplayForm::Function => output.push_str("<function>"),
            DisplayForm::Bytes | DisplayForm::String => {
                use std::fmt::Write;
                let Value::Packed(index) = value else {
                    unreachable!("observed packed backing");
                };
                let bytes = &self.packed[index];
                if matches!(form, DisplayForm::String) {
                    let text = std::str::from_utf8(bytes).expect("checked UTF-8");
                    write!(output, "{text:?}").unwrap();
                } else {
                    write!(output, "{bytes:?}").unwrap();
                }
            }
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
                    self.display(display, child, field, depth + 1, active, output)?;
                }
                if *parentheses {
                    output.push(')');
                }
            }
            DisplayForm::Nominal(cases) => {
                let record = &self.records[self.resolved_record(value)];
                assert!(record.published);
                let case = cases
                    .iter()
                    .find(|case| case.layout == record.layout)
                    .expect("checked constructor");
                output.push_str(&case.name);
                if let Some(child) = case.payload {
                    output.push('(');
                    self.display(display, child, record.fields[0], depth + 1, active, output)?;
                    output.push(')');
                }
            }
        }
        if track {
            active.pop();
        }
        Ok(())
    }

    fn record_view(&self, program: &Program, value: Value, layout: LayoutId) -> &Record {
        let record = &self.records[self.resolved_record(value)];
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
                    | Instruction::Retag(value) => values[*value],
                    Instruction::RecursivePart {
                        record,
                        group,
                        index,
                    } => {
                        let member = values[*record].record() + index;
                        assert_eq!(
                            self.records[member].layout,
                            program.recursive_groups[*group][*index]
                        );
                        Value::Record(member)
                    }
                    Instruction::RecursiveRef(slot) => Value::Recursive(values[*slot].record()),
                    Instruction::SetRecursive { slot, value } => {
                        let record = &mut self.records[values[*slot].record()];
                        assert!(!record.published);
                        record.fields.push(values[*value]);
                        record.published = true;
                        Value::Unit
                    }
                    Instruction::PackedLiteral(index) => Value::PackedLiteral(*index),
                    Instruction::PackedLength(value) => self.integer_value(Integer::from_usize(
                        self.bytes(program, values[*value]).len(),
                    )),
                    Instruction::PackedByte { source, index } => {
                        let index = self
                            .integer(values[*index])
                            .to_usize()
                            .expect("checked index");
                        let byte = self.bytes(program, values[*source])[index];
                        self.integer_value(Integer::from_u64(byte.into()))
                    }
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
                        let record = &self.records[self.resolved_record(values[*record])];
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
                    operation: Invoke::ReserveRecursive { group, work },
                    success,
                    failure: target,
                } => {
                    let start = self.records.len();
                    let prepared = self.charge(work).and_then(|()| {
                        for &layout in &program.recursive_groups[group] {
                            self.reserve(program, layout, 0, Reservation::RecursiveGroup)?;
                        }
                        Ok(Value::Record(start))
                    });
                    match prepared {
                        Ok(value) => active.transfer(program, success, value),
                        Err(reason) => {
                            failure = Some(reason);
                            active.block = target;
                        }
                    }
                }
                End::Invoke {
                    operation: Invoke::PackedCopy { source, suffix },
                    success,
                    failure: target,
                } => match self.copy_bytes(
                    program,
                    active.values[source],
                    suffix.map(|reg| active.values[reg]),
                ) {
                    Ok(value) => active.transfer(program, success, value),
                    Err(reason) => {
                        failure = Some(reason);
                        active.block = target;
                    }
                },
                End::Invoke {
                    operation:
                        Invoke::PackedTest {
                            test,
                            source,
                            other,
                        },
                    success,
                    failure: target,
                } => match self.test_bytes(
                    program,
                    test,
                    active.values[source],
                    other.map(|reg| active.values[reg]),
                ) {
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
