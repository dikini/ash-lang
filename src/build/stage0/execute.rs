//! Reference execution of the lowered graph, without consulting Core.

use super::{
    CALL_DEPTH_EXHAUSTED, CONTROL_HEADER_BYTES, CONTROL_SLOT_BYTES, CONTROL_STORAGE_LIMIT,
    FOREIGN_BINDING, HEAP_CAPACITY, STORAGE_REFUSED, WORK_EXHAUSTED, ir::*,
};
use crate::{
    core::Primitive,
    foreign::source_runtime::{NativeArgument, NativeCallError, NativeReply},
    integer::Integer,
    machine_scalar::{MachineOperation as Op, Scalar, ScalarKind, integer_operation},
};

pub type NativeProvider =
    fn(&NativeImport, &[NativeArgument]) -> std::result::Result<NativeReply, NativeCallError>;

type Outcome<T> = std::result::Result<T, &'static str>;
const I32_ZERO: &str = "checked I32 zero divisor";
const I32_RANGE: &str = "checked I32 unrepresentable result";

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
    Machine(u64),
    MachineResult(u64, u8),
    Closure(FunctionId, Option<usize>),
    Deferred(FunctionId, Option<usize>),
}

impl Value {
    fn address(self) -> *mut core::ffi::c_void {
        let Self::Address(address) = self else {
            unreachable!("checked address")
        };
        address
    }
    fn machine_bits(self) -> u64 {
        let Self::Machine(bits) = self else {
            unreachable!("checked machine operand")
        };
        bits
    }

    fn scalar(self, kind: ScalarKind) -> Scalar {
        let bits = self.machine_bits();
        let number = if kind.signed() {
            i128::from(bits as i64)
        } else {
            i128::from(bits)
        };
        Scalar::from_int(kind, number).expect("checked scalar representation")
    }

    fn machine_result(self) -> (u64, u8) {
        let Self::MachineResult(bits, tag) = self else {
            unreachable!("checked scalar outcome")
        };
        (bits, tag)
    }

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
    invocation.display(display, value?, &mut output)?;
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
    control_bytes: usize,
    values: Vec<Value>,
    returning_to: Option<(BlockId, BlockId, bool)>,
}

impl Activation {
    fn new(
        program: &Program,
        function: FunctionId,
        arguments: &[Value],
        environment: Option<usize>,
        depth: usize,
        control_bytes: usize,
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
            control_bytes,
            values,
            returning_to: None,
        }
    }

    fn child_control_bytes(&self, function: &Function) -> Outcome<usize> {
        if self.control_bytes == 0
            && (self.depth + 1 < crate::eval::LLVM_NATIVE_CALL_DEPTH_LIMIT || !function.has_calls())
        {
            return Ok(0);
        }
        let bytes = self.control_bytes
            + CONTROL_HEADER_BYTES
            + CONTROL_SLOT_BYTES * function.registers.len();
        if bytes > CONTROL_STORAGE_LIMIT {
            Err(CALL_DEPTH_EXHAUSTED)
        } else {
            Ok(bytes)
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
    fn call_operands<'a>(
        &'a self,
        program: &Program,
        active: &Activation,
        callee: Callee,
        arguments: Arguments,
        scratch: &'a mut [Value; MAX_FIELD_ARGUMENTS],
    ) -> (FunctionId, Option<usize>, &'a [Value]) {
        let arguments = active.read_arguments(arguments, scratch);
        let register = match callee {
            Callee::Direct(function) => return (function, None, arguments),
            Callee::Closure(reg) | Callee::CheckedHandler(reg) => reg,
        };
        let Value::Closure(function, environment) = active.values[register] else {
            unreachable!("callable operand");
        };
        let target = &program.functions[function];
        let arguments = if target.parameters == [0] {
            arguments
        } else {
            let [record] = arguments else {
                unreachable!("tuple closure entry");
            };
            let Repr::Tuple(layout) = program.types[target.registers[0]] else {
                unreachable!("field closure domain");
            };
            &self.record_view(program, *record, layout).fields
        };
        (function, environment, arguments)
    }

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
    fn display(&self, display: &ResultDisplay, value: Value, output: &mut String) -> Outcome<()> {
        #[derive(Clone, Copy)]
        struct Observer {
            node: usize,
            arguments: usize,
        }

        enum Step {
            Value {
                observer: Observer,
                incoming: usize,
                value: Value,
                flatten_tuple: bool,
            },
            Text(&'static str),
            Leave(usize),
            LeaveArguments,
        }

        let root = Observer {
            node: display.root,
            arguments: 0,
        };
        let mut pending = vec![Step::Value {
            observer: root,
            incoming: 0,
            value,
            flatten_tuple: false,
        }];
        let mut arguments = vec![Vec::<Option<Observer>>::new()];
        let mut active = std::collections::HashSet::<usize>::new();
        while let Some(step) = pending.pop() {
            let (observer, incoming, value, flatten_tuple) = match step {
                Step::Value {
                    observer,
                    incoming,
                    value,
                    flatten_tuple,
                } => (observer, incoming, value, flatten_tuple),
                Step::Text(text) => {
                    output.push_str(text);
                    continue;
                }
                Step::Leave(index) => {
                    active.remove(&index);
                    continue;
                }
                Step::LeaveArguments => {
                    arguments.pop();
                    continue;
                }
            };
            let form = &display.nodes[observer.node].form;
            let extra = match form {
                DisplayForm::Tuple { children, .. } => children.len().saturating_mul(2),
                _ => 2,
            };
            pending
                .try_reserve(extra.saturating_add(2))
                .map_err(|_| STORAGE_REFUSED)?;
            let visit = |observer, incoming, value, flatten_tuple| Step::Value {
                observer,
                incoming,
                value,
                flatten_tuple,
            };
            let child_observer = |node| Observer {
                node,
                arguments: observer.arguments,
            };
            if matches!(form, DisplayForm::Nominal(_))
                || (matches!(form, DisplayForm::Tuple { .. }) && !flatten_tuple)
            {
                let index = self.resolved_record(value);
                if active.contains(&index) {
                    output.push_str("<cycle>");
                    continue;
                }
                active.try_reserve(1).map_err(|_| STORAGE_REFUSED)?;
                active.insert(index);
                pending.push(Step::Leave(index));
            }
            match form {
                DisplayForm::Parameter(index) => {
                    pending.push(visit(
                        arguments[observer.arguments][*index].expect("checked observer argument"),
                        incoming,
                        value,
                        flatten_tuple,
                    ));
                }
                DisplayForm::Representation(child) => {
                    pending.push(visit(child_observer(*child), 0, value, flatten_tuple));
                }
                DisplayForm::Apply {
                    target,
                    arguments: recipes,
                    incoming: remaining,
                } => {
                    let scope = arguments.len();
                    let mut supplied = Vec::new();
                    supplied
                        .try_reserve_exact(recipes.len() + remaining)
                        .map_err(|_| STORAGE_REFUSED)?;
                    for recipe in recipes {
                        let resolved = recipe.map(|node| {
                            if let DisplayForm::Parameter(index) = display.nodes[node].form {
                                arguments[observer.arguments][index]
                                    .expect("checked observer argument")
                            } else {
                                child_observer(node)
                            }
                        });
                        supplied.push(resolved);
                    }
                    assert_eq!(arguments[incoming].len(), *remaining);
                    supplied.extend_from_slice(&arguments[incoming]);
                    let (callee, actual) = match target {
                        DisplayTarget::Worker(node) => (
                            Observer {
                                node: *node,
                                arguments: scope,
                            },
                            0,
                        ),
                        DisplayTarget::Parameter(index) => (
                            arguments[observer.arguments][*index]
                                .expect("checked renderer constructor"),
                            scope,
                        ),
                    };
                    arguments.try_reserve(1).map_err(|_| STORAGE_REFUSED)?;
                    arguments.push(supplied);
                    pending.push(Step::LeaveArguments);
                    pending.push(visit(callee, actual, value, flatten_tuple));
                }
                DisplayForm::Bool => {
                    output.push_str(if value.boolean() { "true" } else { "false" })
                }
                DisplayForm::Unit => output.push_str("()"),
                DisplayForm::Int => output.push_str(&self.integer(value).to_string()),
                DisplayForm::Address => output.push_str("<address>"),
                DisplayForm::Function => output.push_str("<function>"),
                DisplayForm::Uninhabited => return Err(INVALID_OBSERVATION),
                DisplayForm::Machine(kind) => output.push_str(&value.scalar(*kind).to_string()),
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
                DisplayForm::Tuple { children, .. } => {
                    let record = &self.records[value.record()];
                    assert!(record.published);
                    assert_eq!(record.fields.len(), children.len());
                    if !flatten_tuple {
                        output.push('(');
                        pending.push(Step::Text(")"));
                    }
                    for (index, (&child, &field)) in
                        children.iter().zip(&record.fields).enumerate().rev()
                    {
                        pending.push(visit(child_observer(child), 0, field, false));
                        if index > 0 {
                            pending.push(Step::Text(", "));
                        }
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
                        pending.push(Step::Text(")"));
                        pending.push(visit(child_observer(child), 0, record.fields[0], true));
                    }
                }
            }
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
        let mut active = Activation::new(program, function, &[argument], environment, 0, 0);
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
                    Instruction::IntegerSplitNegative(quotient) => {
                        Value::Bool(self.integer(values[*quotient]).to_i64() == Some(-1))
                    }
                    Instruction::IntegerLowByte(value) => {
                        let low = self.integer(values[*value]).low_magnitude_byte();
                        self.integer_value(Integer::from_i64(i64::from(low)))
                    }
                    Instruction::MachineBits(bits) => Value::Machine(*bits),
                    Instruction::MachineConstruct { kind, value } => {
                        match self
                            .integer(values[*value])
                            .to_i128()
                            .and_then(|value| Scalar::from_int(*kind, value))
                        {
                            Some(scalar) => Value::MachineResult(scalar.to_int() as u64, 0),
                            None => Value::MachineResult(0, 1),
                        }
                    }
                    Instruction::MachineBinary {
                        kind,
                        operation,
                        left,
                        right,
                    } => {
                        let left = values[*left].scalar(*kind);
                        let right = values[*right].scalar(*kind);
                        if operation.checked() {
                            let (tag, scalar) = integer_operation(*operation, left, right);
                            Value::MachineResult(
                                scalar.map_or(0, |value| value.to_int() as u64),
                                tag as u8,
                            )
                        } else {
                            let a = left.to_int();
                            let b = right.to_int();
                            Value::Machine(u64::from(match operation {
                                Op::Eq => a == b,
                                Op::Ne => a != b,
                                Op::Lt => a < b,
                                Op::Le => a <= b,
                                Op::Gt => a > b,
                                Op::Ge => a >= b,
                                _ => unreachable!("checked scalar comparison"),
                            }))
                        }
                    }
                    Instruction::MachineTagged { value, tag } => {
                        Value::Bool(values[*value].machine_result().1 == *tag)
                    }
                    Instruction::MachinePayload(value) => {
                        Value::Machine(values[*value].machine_result().0)
                    }
                    // The reference executor keeps the semantic payload.
                    Instruction::Erase(value)
                    | Instruction::Recover(value)
                    | Instruction::Retag(value) => values[*value],
                    Instruction::Deferred(value) => {
                        let Value::Closure(function, environment) = values[*value] else {
                            unreachable!("checked deferred recipe");
                        };
                        Value::Deferred(function, environment)
                    }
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
                    Instruction::IsNull(value) => Value::Bool(values[*value].address().is_null()),
                    Instruction::NullAddress => Value::Address(core::ptr::null_mut()),
                    Instruction::AddressEqual(left, right) => {
                        Value::Bool(values[*left].address() == values[*right].address())
                    }
                    Instruction::NativeCall {
                        import,
                        arguments,
                        backing,
                    } => {
                        let import = &program.imports[*import];
                        let arguments: Vec<_> = arguments
                            .iter()
                            .zip(&import.arguments)
                            .map(|(&reg, argument)| {
                                use crate::foreign::checked_source::NativeArgument as Kind;
                                match argument {
                                    Kind::Address => NativeArgument::Pointer(values[reg].address()),
                                    Kind::Bytes => NativeArgument::Pointer(
                                        self.bytes(program, values[reg]).as_ptr().cast_mut().cast(),
                                    ),
                                    Kind::Scalar(kind) => {
                                        NativeArgument::Scalar(values[reg].scalar(*kind))
                                    }
                                }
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
                            NativeReply::Scalar(scalar)
                                if import.result == NativeReturn::Scalar(scalar.kind()) =>
                            {
                                Value::Machine(scalar.to_int() as u64)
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
                    operation: Invoke::ForeignBindingFailure,
                    failure: target,
                    ..
                } => {
                    failure = Some(FOREIGN_BINDING);
                    active.block = target;
                }
                End::Invoke {
                    operation: Invoke::MachineInspect { kind, value },
                    success,
                    ..
                } => {
                    let value = self.integer_value(Integer::from_i128(
                        active.values[value].scalar(kind).to_int(),
                    ));
                    active.transfer(program, success, value);
                }
                End::Invoke {
                    operation: Invoke::DemandI32(value),
                    success,
                    failure: target,
                } => {
                    let (bits, tag) = active.values[value].machine_result();
                    if tag == 0 {
                        active.transfer(program, success, Value::Machine(bits));
                    } else {
                        failure = Some(if tag == 1 { I32_ZERO } else { I32_RANGE });
                        active.block = target;
                    }
                }
                End::Invoke {
                    operation: Invoke::Instantiate(value),
                    success,
                    failure: target,
                } => {
                    let value = active.values[value];
                    if let Value::Deferred(function, environment) = value {
                        let control_bytes =
                            match active.child_control_bytes(&program.functions[function]) {
                                Ok(bytes) => bytes,
                                Err(reason) => {
                                    failure = Some(reason);
                                    active.block = target;
                                    continue;
                                }
                            };
                        let child = Activation::new(
                            program,
                            function,
                            &[Value::Unit],
                            environment,
                            active.depth + 1,
                            control_bytes,
                        );
                        active.returning_to = Some((success, target, false));
                        callers.push(std::mem::replace(&mut active, child));
                    } else {
                        active.transfer(program, success, value);
                    }
                }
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
                    operation: Invoke::IntegerSplit256(value),
                    success,
                    failure: target,
                } => {
                    let input = active.values[value];
                    let width = usize::try_from(self.integer(input).magnitude_byte_length())
                        .unwrap_or(usize::MAX);
                    let split =
                        self.charge(width.saturating_mul(2).saturating_add(1))
                            .and_then(|()| {
                                let quotient = self.integer(input).split_base256().map_or_else(
                                    || Integer::from_i64(-1),
                                    |(quotient, _)| quotient,
                                );
                                if !quotient.to_i64().is_some_and(|value| {
                                    (-(1i64 << 62)..(1i64 << 62)).contains(&value)
                                }) {
                                    let width = usize::try_from(quotient.magnitude_byte_length())
                                        .unwrap_or(usize::MAX);
                                    self.charge(width.saturating_add(1))?;
                                }
                                Ok(quotient)
                            });
                    match split {
                        Ok(quotient) => {
                            let value = self.integer_value(quotient);
                            active.transfer(program, success, value);
                        }
                        Err(reason) => {
                            failure = Some(reason);
                            active.block = target;
                        }
                    }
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
                    failure: failed,
                } => {
                    let mut values = [Value::Unit; MAX_FIELD_ARGUMENTS];
                    let (function, environment, arguments) =
                        self.call_operands(program, &active, callee, arguments, &mut values);
                    let target = &program.functions[function];
                    let control_bytes = match active.child_control_bytes(target) {
                        Ok(bytes) => bytes,
                        Err(reason) => {
                            failure = Some(reason);
                            active.block = failed;
                            continue;
                        }
                    };
                    let child = Activation::new(
                        program,
                        function,
                        arguments,
                        environment,
                        active.depth + 1,
                        control_bytes,
                    );
                    active.returning_to =
                        Some((success, failed, matches!(callee, Callee::CheckedHandler(_))));
                    callers.push(std::mem::replace(&mut active, child));
                }
                End::TailSelf { arguments, .. } => {
                    let mut values = [Value::Unit; MAX_FIELD_ARGUMENTS];
                    let values = active.read_arguments(arguments, &mut values);
                    let parameters = &program.functions[active.function].parameters;
                    assert_eq!(values.len(), parameters.len());
                    for (&reg, &value) in parameters.iter().zip(values) {
                        active.values[reg] = value;
                    }
                    active.values[1] = Value::Unit;
                    active.block = 0;
                }
                End::TailCall {
                    callee,
                    arguments,
                    failure: failed,
                } => {
                    let mut values = [Value::Unit; MAX_FIELD_ARGUMENTS];
                    let (function, environment, arguments) =
                        self.call_operands(program, &active, callee, arguments, &mut values);
                    let target = &program.functions[function];
                    let (depth, control_bytes) = if active.control_bytes > 0 {
                        let parent_bytes = callers.last().map_or(0, |parent| parent.control_bytes);
                        let required = parent_bytes
                            + CONTROL_HEADER_BYTES
                            + CONTROL_SLOT_BYTES * target.registers.len();
                        (active.depth, active.control_bytes.max(required))
                    } else if matches!(callee, Callee::Direct(_))
                        && super::llvm::native_tail_compatible(
                            program,
                            &program.functions[active.function],
                            target,
                        )
                    {
                        (active.depth, 0)
                    } else {
                        match active.child_control_bytes(target) {
                            Ok(bytes) => (active.depth + 1, bytes),
                            Err(reason) => {
                                failure = Some(reason);
                                active.block = failed;
                                continue;
                            }
                        }
                    };
                    if control_bytes > CONTROL_STORAGE_LIMIT {
                        failure = Some(CALL_DEPTH_EXHAUSTED);
                        active.block = failed;
                        continue;
                    }
                    active = Activation::new(
                        program,
                        function,
                        arguments,
                        environment,
                        depth,
                        control_bytes,
                    );
                }
                End::Return(reg) => {
                    let result = active.values[reg];
                    let Some(mut caller) = callers.pop() else {
                        return Ok(result);
                    };
                    let (target, _, handle) = caller.returning_to.take().expect("suspended caller");
                    let value = if handle {
                        Value::MachineResult(result.machine_bits(), 0)
                    } else {
                        result
                    };
                    caller.transfer(program, target, value);
                    active = caller;
                }
                End::Failure => {
                    let Some(mut caller) = callers.pop() else {
                        return Err(failure.expect("originating failure reason"));
                    };
                    let (success, target, handle) =
                        caller.returning_to.take().expect("suspended caller");
                    if handle
                        && let Some(tag) = match failure {
                            Some(I32_ZERO) => Some(1),
                            Some(I32_RANGE) => Some(2),
                            _ => None,
                        }
                    {
                        failure = None;
                        caller.transfer(program, success, Value::MachineResult(0, tag));
                    } else {
                        caller.block = target;
                    }
                    active = caller;
                }
                End::Unreachable => unreachable!("checked exhaustive match"),
            }
        }
    }
}
