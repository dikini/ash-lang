//! Block parameters are the only values carried across edges. Within a block,
//! parameters and preceding instructions dominate their uses.

#[path = "local.rs"]
mod local;
#[path = "shared-blocks.rs"]
mod shared;
pub(super) use shared::{SharedOp, SharedProgram};

use std::{collections::HashSet, fmt::Write};

use crate::{
    core::{LoweredCall, NodeId, ValidatedEffectProgram},
    machine_scalar::MachineOperation,
};

pub(super) type Register = u8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Type {
    Bool,
    Flags,
    Cons,
    I32,
    U8,
    Closure,
    Environment,
}

impl Type {
    fn llvm(self) -> &'static str {
        match self {
            Self::Bool => "i1",
            Self::Flags | Self::Cons | Self::Environment => "ptr",
            Self::I32 => "i32",
            Self::U8 => "i8",
            Self::Closure => "{ ptr, ptr }",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Argument {
    Register(Register),
    NonEmpty(Register),
    CheckedResult,
}

impl Argument {
    fn llvm(self, predecessor: usize) -> String {
        match self {
            Self::Register(reg) | Self::NonEmpty(reg) => format!("%r{reg}"),
            Self::CheckedResult => format!("%checked{predecessor}"),
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Edge {
    pub target: usize,
    pub arguments: Vec<Argument>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum CallArguments {
    Three([Register; 3]),
    Four([Register; 4]),
}

impl CallArguments {
    fn as_slice(&self) -> &[Register] {
        match self {
            Self::Three(arguments) => arguments,
            Self::Four(arguments) => arguments,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Instruction {
    WidenByte {
        byte: Register,
        result: Register,
    },
    Fields {
        cell: Register,
        bit: Register,
        rest: Register,
    },
    Xor {
        left: Register,
        right: Register,
        result: Register,
    },
    And {
        left: Register,
        right: Register,
        result: Register,
    },
    MakeClosure {
        code: Worker,
        capture: Register,
        result: Register,
    },
    LoadCapture {
        environment: Register,
        result: Register,
    },
    Call {
        callee: Worker,
        arguments: CallArguments,
        result: Register,
    },
    CallClosure {
        closure: Register,
        argument: Register,
        result: Register,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CheckedOp {
    Add,
    Multiply,
}

impl CheckedOp {
    fn intrinsic(self) -> &'static str {
        match self {
            Self::Add => "llvm.sadd.with.overflow.i32",
            Self::Multiply => "llvm.smul.with.overflow.i32",
        }
    }

    fn observation_slot(self) -> usize {
        match self {
            Self::Add => 0,
            Self::Multiply => 1,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EdgeValue {
    None,
    NonEmpty(Register),
    CheckedResult,
}

#[derive(Clone, Debug)]
pub(super) enum Exit {
    Jump(Edge),
    Switch {
        list: Register,
        empty: Edge,
        cons: Edge,
    },
    Checked {
        operation: CheckedOp,
        left: Register,
        right: Register,
        success: Edge,
        failure: Edge,
    },
    Branch {
        condition: Register,
        yes: Edge,
        no: Edge,
    },
    Return(Register),
    ReturnBool(bool),
    Overflow,
}

impl Exit {
    fn edges(&self) -> [Option<(&Edge, EdgeValue)>; 2] {
        match self {
            Self::Jump(edge) => [Some((edge, EdgeValue::None)), None],
            Self::Switch { list, empty, cons } => [
                Some((empty, EdgeValue::None)),
                Some((cons, EdgeValue::NonEmpty(*list))),
            ],
            Self::Checked {
                success, failure, ..
            } => [
                Some((success, EdgeValue::CheckedResult)),
                Some((failure, EdgeValue::None)),
            ],
            Self::Branch { yes, no, .. } => {
                [Some((yes, EdgeValue::None)), Some((no, EdgeValue::None))]
            }
            Self::Return(_) | Self::ReturnBool(_) | Self::Overflow => [None, None],
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Block {
    pub parameters: Vec<(Register, Type)>,
    pub instructions: Vec<(NodeId, Instruction)>,
    pub exit: (NodeId, Exit),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Worker {
    Fold,
    Chain,
    ByteChain,
    Dispatch,
    LocalDispatch,
    Ask,
    ReturningAsk,
    AfterAsk,
    SharedDispatch(SharedOp),
    SharedAsk,
    SharedAfter(SharedOp),
}

impl Worker {
    fn is_chain(self) -> bool {
        matches!(self, Self::Chain | Self::ByteChain)
    }

    fn parameter_types(self) -> &'static [Type] {
        match self {
            Self::Fold => &[Type::Bool, Type::Flags],
            Self::Chain => &[Type::I32; 3],
            Self::ByteChain => &[Type::U8; 3],
            Self::Dispatch | Self::LocalDispatch => &[Type::Bool; 3],
            Self::Ask | Self::ReturningAsk => &[Type::Bool, Type::Bool, Type::Closure],
            Self::SharedDispatch(_) => &[Type::Bool; 4],
            Self::SharedAsk => &[Type::Bool, Type::Bool, Type::Bool, Type::Closure],
            Self::AfterAsk | Self::SharedAfter(_) => &[Type::Environment, Type::Bool],
        }
    }

    fn llvm_name(self) -> &'static str {
        match self {
            Self::Fold => "fold",
            Self::Chain => "chain",
            Self::ByteChain => "chain_bytes",
            Self::Dispatch => "dispatch_calls",
            Self::LocalDispatch => "dispatch",
            Self::Ask | Self::ReturningAsk => "ask",
            Self::AfterAsk => "after_ask",
            Self::SharedDispatch(SharedOp::Xor) => "shared_xor",
            Self::SharedDispatch(SharedOp::And) => "shared_and",
            Self::SharedAfter(SharedOp::Xor) => "shared_after_xor",
            Self::SharedAfter(SharedOp::And) => "shared_after_and",
            Self::SharedAsk => "shared_ask",
        }
    }

    fn success_type(self) -> Type {
        match self {
            Self::Chain | Self::ByteChain => Type::I32,
            Self::ReturningAsk => Type::Closure,
            Self::Fold
            | Self::Dispatch
            | Self::LocalDispatch
            | Self::Ask
            | Self::AfterAsk
            | Self::SharedDispatch(_)
            | Self::SharedAfter(_)
            | Self::SharedAsk => Type::Bool,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Program {
    pub worker: Worker,
    pub blocks: Vec<Block>,
}

pub(super) struct Validated<'a>(&'a Program);

impl Program {
    pub fn validate(&self, core: &ValidatedEffectProgram) -> Result<Validated<'_>, &'static str> {
        let Some(entry) = self.blocks.first() else {
            return Err("entry signature");
        };
        if !entry.parameters.iter().map(|&(_, ty)| ty).eq(self
            .worker
            .parameter_types()
            .iter()
            .copied())
        {
            return Err("entry signature");
        }

        let mut definitions = HashSet::new();
        let checked_core = core.shared();
        let origin = |node| core.node(node).map(|_| ()).ok_or("Core provenance");
        for block in &self.blocks {
            let mut types = [None; 256];
            let define =
                |types: &mut [_; 256], definitions: &mut HashSet<_>, register: Register, ty| {
                    if !definitions.insert(register) {
                        return Err("duplicate definition");
                    }
                    types[usize::from(register)] = Some(ty);
                    Ok(())
                };
            for &(reg, ty) in &block.parameters {
                define(&mut types, &mut definitions, reg, ty)?;
            }
            for &(node, instruction) in &block.instructions {
                origin(node)?;
                match instruction {
                    Instruction::WidenByte { byte, result } => {
                        if self.worker != Worker::ByteChain
                            || types[usize::from(byte)] != Some(Type::U8)
                        {
                            return Err("byte widening operand type");
                        }
                        define(&mut types, &mut definitions, result, Type::I32)?;
                    }
                    Instruction::Fields { cell, bit, rest } => {
                        if types[usize::from(cell)] != Some(Type::Cons) {
                            return Err("instruction operand type");
                        }
                        define(&mut types, &mut definitions, bit, Type::Bool)?;
                        define(&mut types, &mut definitions, rest, Type::Flags)?;
                    }
                    Instruction::Xor {
                        left,
                        right,
                        result,
                    }
                    | Instruction::And {
                        left,
                        right,
                        result,
                    } => {
                        if [left, right].map(|reg| types[usize::from(reg)]) != [Some(Type::Bool); 2]
                        {
                            return Err("instruction operand type");
                        }
                        define(&mut types, &mut definitions, result, Type::Bool)?;
                    }
                    Instruction::MakeClosure {
                        code,
                        capture,
                        result,
                    } => {
                        let expected = match self.worker {
                            Worker::Dispatch => Worker::AfterAsk,
                            Worker::SharedDispatch(op) => Worker::SharedAfter(op),
                            _ => return Err("closure signature"),
                        };
                        if code != expected || types[usize::from(capture)] != Some(Type::Bool) {
                            return Err("closure signature");
                        }
                        define(&mut types, &mut definitions, result, Type::Closure)?;
                    }
                    Instruction::LoadCapture {
                        environment,
                        result,
                    } => {
                        if !matches!(self.worker, Worker::AfterAsk | Worker::SharedAfter(_))
                            || types[usize::from(environment)] != Some(Type::Environment)
                        {
                            return Err("capture operand type");
                        }
                        define(&mut types, &mut definitions, result, Type::Bool)?;
                    }
                    Instruction::Call {
                        callee,
                        arguments,
                        result,
                    } => {
                        let supported = match self.worker {
                            Worker::Dispatch => {
                                matches!(callee, Worker::Ask | Worker::ReturningAsk)
                            }
                            Worker::SharedDispatch(_) => callee == Worker::SharedAsk,
                            _ => false,
                        };
                        if !supported
                            || !arguments
                                .as_slice()
                                .iter()
                                .map(|&reg| types[usize::from(reg)])
                                .eq(callee.parameter_types().iter().copied().map(Some))
                        {
                            return Err("direct call signature");
                        }
                        define(&mut types, &mut definitions, result, callee.success_type())?;
                    }
                    Instruction::CallClosure {
                        closure,
                        argument,
                        result,
                    } => {
                        if !matches!(
                            self.worker,
                            Worker::Ask | Worker::Dispatch | Worker::SharedAsk
                        ) || types[usize::from(closure)] != Some(Type::Closure)
                            || types[usize::from(argument)] != Some(Type::Bool)
                        {
                            return Err("indirect call signature");
                        }
                        define(&mut types, &mut definitions, result, Type::Bool)?;
                    }
                }
            }

            origin(block.exit.0)?;
            match &block.exit.1 {
                Exit::Switch { list, empty, cons } => {
                    if types[usize::from(*list)] != Some(Type::Flags) {
                        return Err("switch operand type");
                    }
                    if empty.target == cons.target {
                        return Err("switch edges have the same target");
                    }
                }
                Exit::Checked {
                    operation,
                    left,
                    right,
                    success,
                    failure,
                } => {
                    if !self.worker.is_chain()
                        || [*left, *right].map(|reg| types[usize::from(reg)])
                            != [Some(Type::I32); 2]
                    {
                        return Err("checked operand type");
                    }
                    if success.target == failure.target {
                        return Err("checked edges have the same target");
                    }
                    let expected = match operation {
                        CheckedOp::Add => MachineOperation::Add,
                        CheckedOp::Multiply => MachineOperation::Mul,
                    };
                    if !matches!(checked_core.lowered_integer_call(block.exit.0),
                        Some(LoweredCall::CheckedI32 { kernel, .. }) if kernel == expected)
                    {
                        return Err("checked operation provenance");
                    }
                }
                Exit::Branch { condition, yes, no } => {
                    if types[usize::from(*condition)] != Some(Type::Bool) {
                        return Err("branch operand type");
                    }
                    if yes.target == no.target {
                        return Err("branch edges have the same target");
                    }
                }
                Exit::Return(reg)
                    if types[usize::from(*reg)] != Some(self.worker.success_type()) =>
                {
                    return Err("return operand type");
                }
                Exit::Overflow if !self.worker.is_chain() => {
                    return Err("overflow result type");
                }
                Exit::ReturnBool(_) if self.worker.success_type() != Type::Bool => {
                    return Err("return operand type");
                }
                Exit::Jump(_) | Exit::Return(_) | Exit::ReturnBool(_) | Exit::Overflow => {}
            }

            for (edge, value) in block.exit.1.edges().into_iter().flatten() {
                if edge.target == 0 {
                    return Err("edge enters the function entry");
                }
                let target = self.blocks.get(edge.target).ok_or("unknown target")?;
                if edge.arguments.len() != target.parameters.len() {
                    return Err("edge argument count");
                }
                for (argument, &(_, ty)) in edge.arguments.iter().zip(&target.parameters) {
                    let actual = match *argument {
                        Argument::Register(reg) => types[usize::from(reg)],
                        Argument::NonEmpty(reg) if value == EdgeValue::NonEmpty(reg) => {
                            Some(Type::Cons)
                        }
                        Argument::NonEmpty(_) => return Err("invalid constructor refinement"),
                        Argument::CheckedResult if value == EdgeValue::CheckedResult => {
                            Some(Type::I32)
                        }
                        Argument::CheckedResult => {
                            return Err("checked result outside success edge");
                        }
                    };
                    if actual != Some(ty) {
                        return Err("edge argument type");
                    }
                }
            }
        }

        let mut reached = HashSet::new();
        let mut pending = vec![0];
        while let Some(index) = pending.pop() {
            if reached.insert(index) {
                pending.extend(
                    self.blocks[index]
                        .exit
                        .1
                        .edges()
                        .into_iter()
                        .flatten()
                        .map(|(edge, _)| edge.target),
                );
            }
        }
        if reached.len() != self.blocks.len() {
            return Err("unreachable block");
        }
        Ok(Validated(self))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Cell {
    pub bit: bool,
    pub rest: Option<usize>,
}

#[derive(Clone, Copy)]
enum Value {
    Bool(bool),
    List(Option<usize>),
    I32(i32),
    U8(u8),
    Closure { code: Worker, capture: bool },
    Environment(bool),
}

impl Value {
    fn boolean(self) -> bool {
        let Self::Bool(value) = self else {
            unreachable!("validated Bool operand");
        };
        value
    }

    fn i32(self) -> i32 {
        let Self::I32(value) = self else {
            unreachable!("validated I32 operand");
        };
        value
    }

    fn list(self) -> Option<usize> {
        let Self::List(value) = self else {
            unreachable!("validated list operand");
        };
        value
    }
}

impl Validated<'_> {
    pub fn fold(&self, cells: &[Cell], seed: bool, head: Option<usize>) -> bool {
        assert_eq!(self.0.worker, Worker::Fold);
        self.run(
            cells,
            &[Value::Bool(seed), Value::List(head)],
            &mut |_| {},
            None,
        )
        .expect("fold returns Bool")
        .boolean()
    }

    pub fn local_dispatch(&self, inputs: [bool; 3]) -> bool {
        assert_eq!(self.0.worker, Worker::LocalDispatch);
        self.run(&[], &inputs.map(Value::Bool), &mut |_| {}, None)
            .expect("local dispatch returns Bool")
            .boolean()
    }

    pub fn chain(&self, inputs: [i32; 3], mut observe: impl FnMut(CheckedOp)) -> Option<i32> {
        assert_eq!(self.0.worker, Worker::Chain);
        self.run(&[], &inputs.map(Value::I32), &mut observe, None)
            .map(Value::i32)
    }

    pub fn chain_bytes(&self, inputs: [u8; 3]) -> Option<i32> {
        assert_eq!(self.0.worker, Worker::ByteChain);
        self.run(&[], &inputs.map(Value::U8), &mut |_| {}, None)
            .map(Value::i32)
    }

    fn run(
        &self,
        cells: &[Cell],
        inputs: &[Value],
        observe: &mut dyn FnMut(CheckedOp),
        mut call: Option<&mut dyn FnMut(Worker, &[Value]) -> Value>,
    ) -> Option<Value> {
        let blocks = &self.0.blocks;
        let mut registers = [Value::Bool(false); 256];
        let mut arguments =
            Vec::with_capacity(blocks.iter().map(|b| b.parameters.len()).max().unwrap());
        arguments.extend_from_slice(inputs);
        let mut index = 0;
        loop {
            let block = &blocks[index];
            for (&(reg, _), value) in block.parameters.iter().zip(arguments.drain(..)) {
                registers[usize::from(reg)] = value;
            }
            for &(_, instruction) in &block.instructions {
                match instruction {
                    Instruction::WidenByte { byte, result } => {
                        let Value::U8(value) = registers[usize::from(byte)] else {
                            unreachable!("validated U8 operand");
                        };
                        registers[usize::from(result)] = Value::I32(i32::from(value));
                    }
                    Instruction::Fields { cell, bit, rest } => {
                        let cell = cells[registers[usize::from(cell)]
                            .list()
                            .expect("Cons refinement")];
                        registers[usize::from(bit)] = Value::Bool(cell.bit);
                        registers[usize::from(rest)] = Value::List(cell.rest);
                    }
                    Instruction::Xor {
                        left,
                        right,
                        result,
                    } => {
                        registers[usize::from(result)] = Value::Bool(
                            registers[usize::from(left)].boolean()
                                ^ registers[usize::from(right)].boolean(),
                        );
                    }
                    Instruction::And {
                        left,
                        right,
                        result,
                    } => {
                        registers[usize::from(result)] = Value::Bool(
                            registers[usize::from(left)].boolean()
                                & registers[usize::from(right)].boolean(),
                        );
                    }
                    Instruction::MakeClosure {
                        code,
                        capture,
                        result,
                    } => {
                        registers[usize::from(result)] = Value::Closure {
                            code,
                            capture: registers[usize::from(capture)].boolean(),
                        };
                    }
                    Instruction::LoadCapture {
                        environment,
                        result,
                    } => {
                        let Value::Environment(bit) = registers[usize::from(environment)] else {
                            unreachable!("validated environment operand");
                        };
                        registers[usize::from(result)] = Value::Bool(bit);
                    }
                    Instruction::Call {
                        callee,
                        arguments,
                        result,
                    } => {
                        let supplied = arguments.as_slice();
                        let mut operands = [Value::Bool(false); 4];
                        for (operand, reg) in operands.iter_mut().zip(supplied) {
                            *operand = registers[usize::from(*reg)];
                        }
                        registers[usize::from(result)] =
                            call.as_deref_mut().expect("validated handler module")(
                                callee,
                                &operands[..supplied.len()],
                            );
                    }
                    Instruction::CallClosure {
                        closure,
                        argument,
                        result,
                    } => {
                        let Value::Closure { code, capture } = registers[usize::from(closure)]
                        else {
                            unreachable!("validated closure operand");
                        };
                        registers[usize::from(result)] =
                            call.as_deref_mut().expect("validated handler module")(
                                code,
                                &[
                                    Value::Environment(capture),
                                    registers[usize::from(argument)],
                                ],
                            );
                    }
                }
            }
            let mut checked = None;
            let edge = match &block.exit.1 {
                Exit::Jump(edge) => edge,
                Exit::Switch { list, empty, cons } => {
                    if registers[usize::from(*list)].list().is_none() {
                        empty
                    } else {
                        cons
                    }
                }
                Exit::Checked {
                    operation,
                    left,
                    right,
                    success,
                    failure,
                } => {
                    observe(*operation);
                    let left = registers[usize::from(*left)].i32();
                    let right = registers[usize::from(*right)].i32();
                    checked = match operation {
                        CheckedOp::Add => left.checked_add(right),
                        CheckedOp::Multiply => left.checked_mul(right),
                    };
                    if checked.is_some() { success } else { failure }
                }
                Exit::Branch { condition, yes, no } => {
                    if registers[usize::from(*condition)].boolean() {
                        yes
                    } else {
                        no
                    }
                }
                Exit::Return(reg) => return Some(registers[usize::from(*reg)]),
                Exit::ReturnBool(value) => return Some(Value::Bool(*value)),
                Exit::Overflow => return None,
            };
            arguments.extend(edge.arguments.iter().map(|arg| match *arg {
                Argument::Register(reg) | Argument::NonEmpty(reg) => registers[usize::from(reg)],
                Argument::CheckedResult => Value::I32(checked.expect("validated success edge")),
            }));
            index = edge.target;
        }
    }

    pub fn emit_llvm(&self) -> String {
        self.emit(false)
    }

    pub fn emit_observed_chain(&self) -> String {
        assert_eq!(self.0.worker, Worker::Chain);
        self.emit(true)
    }

    fn emit(&self, observe: bool) -> String {
        let mut llvm = String::from("target triple = \"x86_64-pc-linux-gnu\"\n\n");
        match self.0.worker {
            Worker::Fold => llvm.push_str("%Cons = type { i8, ptr }\n\n"),
            Worker::Chain | Worker::ByteChain => {
                for operation in [CheckedOp::Add, CheckedOp::Multiply] {
                    writeln!(
                        llvm,
                        "declare {{ i32, i1 }} @{}(i32, i32)",
                        operation.intrinsic()
                    )
                    .unwrap();
                }
            }
            Worker::LocalDispatch => {}
            _ => unreachable!("handler functions are emitted by their module"),
        }
        self.emit_function(&mut llvm, observe);
        llvm
    }

    fn emit_function(&self, llvm: &mut String, observe: bool) {
        let blocks = &self.0.blocks;
        let worker = self.0.worker;
        let name = worker.llvm_name();
        let result = if worker.is_chain() {
            "{ i1, i32 }"
        } else {
            worker.success_type().llvm()
        };
        let linkage = if matches!(
            worker,
            Worker::Ask | Worker::ReturningAsk | Worker::AfterAsk | Worker::SharedAfter(_)
        ) {
            "internal "
        } else if worker == Worker::SharedAsk {
            "hidden "
        } else {
            ""
        };
        let mut parameters: Vec<_> = blocks[0]
            .parameters
            .iter()
            .map(|&(reg, ty)| format!("{} %r{reg}", ty.llvm()))
            .collect();
        if observe {
            parameters.push("ptr %entered".to_owned());
        }
        writeln!(
            llvm,
            "define {linkage}{result} @{name}({}) {{",
            parameters.join(", ")
        )
        .unwrap();
        for (index, block) in blocks.iter().enumerate() {
            writeln!(llvm, "b{index}:").unwrap();
            if index != 0 {
                for (position, &(reg, ty)) in block.parameters.iter().enumerate() {
                    let mut incoming = Vec::new();
                    for (pred, predecessor) in blocks.iter().enumerate() {
                        for (edge, _) in predecessor.exit.1.edges().into_iter().flatten() {
                            if edge.target == index {
                                let arg = edge.arguments[position].llvm(pred);
                                incoming.push(format!("[ {arg}, %b{pred} ]"));
                            }
                        }
                    }
                    writeln!(
                        llvm,
                        "  %r{reg} = phi {} {}",
                        ty.llvm(),
                        incoming.join(", ")
                    )
                    .unwrap();
                }
            }
            for &(origin, instruction) in &block.instructions {
                writeln!(llvm, "  ; Core node {}", origin.value()).unwrap();
                match instruction {
                    Instruction::WidenByte { byte, result } => {
                        writeln!(llvm, "  %r{result} = zext i8 %r{byte} to i32").unwrap();
                    }
                    Instruction::Fields { cell, bit, rest } => {
                        writeln!(
                            llvm,
                            "  %bit{bit} = getelementptr %Cons, ptr %r{cell}, i32 0, i32 0"
                        )
                        .unwrap();
                        writeln!(llvm, "  %byte{bit} = load i8, ptr %bit{bit}").unwrap();
                        writeln!(llvm, "  %r{bit} = trunc i8 %byte{bit} to i1").unwrap();
                        writeln!(
                            llvm,
                            "  %rest{rest} = getelementptr %Cons, ptr %r{cell}, i32 0, i32 1"
                        )
                        .unwrap();
                        writeln!(llvm, "  %r{rest} = load ptr, ptr %rest{rest}").unwrap();
                    }
                    Instruction::Xor {
                        left,
                        right,
                        result,
                    } => {
                        writeln!(llvm, "  %r{result} = xor i1 %r{left}, %r{right}").unwrap();
                    }
                    Instruction::And {
                        left,
                        right,
                        result,
                    } => {
                        writeln!(llvm, "  %r{result} = and i1 %r{left}, %r{right}").unwrap();
                    }
                    Instruction::MakeClosure {
                        code,
                        capture,
                        result,
                    } => {
                        writeln!(llvm, "  %env{result} = alloca i1").unwrap();
                        writeln!(llvm, "  store i1 %r{capture}, ptr %env{result}").unwrap();
                        writeln!(
                            llvm,
                            "  %code{result} = insertvalue {{ ptr, ptr }} poison, ptr @{}, 0",
                            code.llvm_name()
                        )
                        .unwrap();
                        writeln!(llvm, "  %r{result} = insertvalue {{ ptr, ptr }} %code{result}, ptr %env{result}, 1").unwrap();
                    }
                    Instruction::LoadCapture {
                        environment,
                        result,
                    } => {
                        writeln!(llvm, "  %r{result} = load i1, ptr %r{environment}").unwrap();
                    }
                    Instruction::Call {
                        callee,
                        arguments,
                        result,
                    } => {
                        let arguments: Vec<_> = arguments
                            .as_slice()
                            .iter()
                            .zip(callee.parameter_types())
                            .map(|(reg, ty)| format!("{} %r{reg}", ty.llvm()))
                            .collect();
                        writeln!(
                            llvm,
                            "  %r{result} = call {} @{}({})",
                            callee.success_type().llvm(),
                            callee.llvm_name(),
                            arguments.join(", ")
                        )
                        .unwrap();
                    }
                    Instruction::CallClosure {
                        closure,
                        argument,
                        result,
                    } => {
                        writeln!(
                            llvm,
                            "  %code{result} = extractvalue {{ ptr, ptr }} %r{closure}, 0"
                        )
                        .unwrap();
                        writeln!(
                            llvm,
                            "  %env{result} = extractvalue {{ ptr, ptr }} %r{closure}, 1"
                        )
                        .unwrap();
                        writeln!(llvm, "  %r{result} = call i1 %code{result}(ptr %env{result}, i1 %r{argument})").unwrap();
                    }
                }
            }
            writeln!(llvm, "  ; Core node {}", block.exit.0.value()).unwrap();
            match &block.exit.1 {
                Exit::Jump(edge) => writeln!(llvm, "  br label %b{}", edge.target).unwrap(),
                Exit::Switch { list, empty, cons } => {
                    writeln!(llvm, "  %empty{index} = icmp eq ptr %r{list}, null").unwrap();
                    writeln!(
                        llvm,
                        "  br i1 %empty{index}, label %b{}, label %b{}",
                        empty.target, cons.target
                    )
                    .unwrap();
                }
                Exit::Checked {
                    operation,
                    left,
                    right,
                    success,
                    failure,
                } => {
                    if observe {
                        let slot = operation.observation_slot();
                        writeln!(
                            llvm,
                            "  %site{index} = getelementptr i8, ptr %entered, i32 {slot}"
                        )
                        .unwrap();
                        writeln!(llvm, "  store volatile i8 1, ptr %site{index}").unwrap();
                    }
                    writeln!(
                        llvm,
                        "  %pair{index} = call {{ i32, i1 }} @{}(i32 %r{left}, i32 %r{right})",
                        operation.intrinsic()
                    )
                    .unwrap();
                    writeln!(
                        llvm,
                        "  %checked{index} = extractvalue {{ i32, i1 }} %pair{index}, 0"
                    )
                    .unwrap();
                    writeln!(
                        llvm,
                        "  %failed{index} = extractvalue {{ i32, i1 }} %pair{index}, 1"
                    )
                    .unwrap();
                    writeln!(
                        llvm,
                        "  br i1 %failed{index}, label %b{}, label %b{}",
                        failure.target, success.target
                    )
                    .unwrap();
                }
                Exit::Branch { condition, yes, no } => {
                    writeln!(
                        llvm,
                        "  br i1 %r{condition}, label %b{}, label %b{}",
                        yes.target, no.target
                    )
                    .unwrap();
                }
                Exit::Return(reg) if worker.is_chain() => {
                    writeln!(llvm, "  %out{index} = insertvalue {{ i1, i32 }} {{ i1 true, i32 0 }}, i32 %r{reg}, 1").unwrap();
                    writeln!(llvm, "  ret {{ i1, i32 }} %out{index}").unwrap();
                }
                Exit::Return(reg) => {
                    writeln!(llvm, "  ret {} %r{reg}", worker.success_type().llvm()).unwrap()
                }
                Exit::ReturnBool(value) => writeln!(llvm, "  ret i1 {value}").unwrap(),
                Exit::Overflow => {
                    writeln!(llvm, "  ret {{ i1, i32 }} {{ i1 false, i32 0 }}").unwrap()
                }
            }
        }
        llvm.push_str("}\n");
    }
}

#[derive(Clone)]
pub(super) struct HandlerProgram {
    pub dispatch: Program,
    pub ask: Program,
    pub after_ask: Program,
}

pub(super) struct ValidatedHandler<'a> {
    dispatch: Validated<'a>,
    ask: Validated<'a>,
    after_ask: Validated<'a>,
}

impl HandlerProgram {
    pub fn validate(
        &self,
        core: &ValidatedEffectProgram,
    ) -> Result<ValidatedHandler<'_>, &'static str> {
        if self.dispatch.worker != Worker::Dispatch
            || !matches!(self.ask.worker, Worker::Ask | Worker::ReturningAsk)
            || self.after_ask.worker != Worker::AfterAsk
        {
            return Err("handler callable layout");
        }
        if self.dispatch.blocks.iter().flat_map(|block| &block.instructions).any(|(_, instruction)| {
            matches!(instruction, Instruction::Call { callee, .. } if *callee != self.ask.worker)
        }) {
            return Err("unbound handler call target");
        }
        Ok(ValidatedHandler {
            dispatch: self.dispatch.validate(core)?,
            ask: self.ask.validate(core)?,
            after_ask: self.after_ask.validate(core)?,
        })
    }
}

impl ValidatedHandler<'_> {
    pub fn dispatch(&self, inputs: [bool; 3]) -> bool {
        self.call(Worker::Dispatch, &inputs.map(Value::Bool))
            .boolean()
    }

    fn call(&self, callee: Worker, arguments: &[Value]) -> Value {
        let function = match callee {
            Worker::Dispatch => &self.dispatch,
            Worker::Ask | Worker::ReturningAsk => &self.ask,
            Worker::AfterAsk => &self.after_ask,
            _ => unreachable!("validated handler call target"),
        };
        function
            .run(
                &[],
                arguments,
                &mut |_| {},
                Some(&mut |callee, arguments| self.call(callee, arguments)),
            )
            .expect("ordinary handler call returns a value")
    }

    pub fn emit_llvm(&self) -> String {
        let mut llvm = String::from("target triple = \"x86_64-pc-linux-gnu\"\n\n");
        for function in [&self.after_ask, &self.ask, &self.dispatch] {
            function.emit_function(&mut llvm, false);
        }
        llvm
    }
}
