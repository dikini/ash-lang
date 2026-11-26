//! Block parameters are the only values carried across edges. Within a block,
//! parameters and preceding instructions dominate their uses.

use std::{collections::HashSet, fmt::Write};

use crate::core::{NodeId, ValidatedEffectProgram};

pub(super) type Register = u8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Type {
    Bool,
    Flags,
    Cons,
}

impl Type {
    fn llvm(self) -> &'static str {
        match self {
            Self::Bool => "i1",
            Self::Flags | Self::Cons => "ptr",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Argument {
    Register(Register),
    NonEmpty(Register),
}

impl Argument {
    fn register(self) -> Register {
        match self {
            Self::Register(register) | Self::NonEmpty(register) => register,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Edge {
    pub target: usize,
    pub arguments: Vec<Argument>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Instruction {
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
}

#[derive(Clone, Debug)]
pub(super) enum Exit {
    Jump(Edge),
    Switch {
        list: Register,
        empty: Edge,
        cons: Edge,
    },
    Return(Register),
}

impl Exit {
    fn edges(&self) -> [Option<(&Edge, Option<Register>)>; 2] {
        match self {
            Self::Jump(edge) => [Some((edge, None)), None],
            Self::Switch { list, empty, cons } => [Some((empty, None)), Some((cons, Some(*list)))],
            Self::Return(_) => [None, None],
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct Block {
    pub parameters: Vec<(Register, Type)>,
    pub instructions: Vec<(NodeId, Instruction)>,
    pub exit: (NodeId, Exit),
}

#[derive(Clone, Debug)]
pub(super) struct Program {
    pub blocks: Vec<Block>,
}

pub(super) struct Validated<'a>(&'a Program);

impl Program {
    pub fn validate(&self, core: &ValidatedEffectProgram) -> Result<Validated<'_>, &'static str> {
        let Some(entry) = self.blocks.first() else {
            return Err("entry signature");
        };
        if !matches!(
            entry.parameters.as_slice(),
            [(_, Type::Bool), (_, Type::Flags)]
        ) {
            return Err("entry signature");
        }

        let mut definitions = HashSet::new();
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
                    } => {
                        if [left, right].map(|reg| types[usize::from(reg)]) != [Some(Type::Bool); 2]
                        {
                            return Err("instruction operand type");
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
                Exit::Return(reg) if types[usize::from(*reg)] != Some(Type::Bool) => {
                    return Err("return operand type");
                }
                Exit::Jump(_) | Exit::Return(_) => {}
            }

            for (edge, refined) in block.exit.1.edges().into_iter().flatten() {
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
                        Argument::NonEmpty(reg) if Some(reg) == refined => Some(Type::Cons),
                        Argument::NonEmpty(_) => return Err("invalid constructor refinement"),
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
}

impl Value {
    fn boolean(self) -> bool {
        let Self::Bool(value) = self else {
            unreachable!("validated Bool operand");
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
        let blocks = &self.0.blocks;
        let mut registers = [Value::Bool(false); 256];
        let mut arguments =
            Vec::with_capacity(blocks.iter().map(|b| b.parameters.len()).max().unwrap());
        arguments.extend([Value::Bool(seed), Value::List(head)]);
        let mut index = 0;
        loop {
            let block = &blocks[index];
            for (&(reg, _), value) in block.parameters.iter().zip(arguments.drain(..)) {
                registers[usize::from(reg)] = value;
            }
            for &(_, instruction) in &block.instructions {
                match instruction {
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
                }
            }
            let edge = match &block.exit.1 {
                Exit::Jump(edge) => edge,
                Exit::Switch { list, empty, cons } => {
                    if registers[usize::from(*list)].list().is_none() {
                        empty
                    } else {
                        cons
                    }
                }
                Exit::Return(reg) => return registers[usize::from(*reg)].boolean(),
            };
            arguments.extend(
                edge.arguments
                    .iter()
                    .map(|arg| registers[usize::from(arg.register())]),
            );
            index = edge.target;
        }
    }

    pub fn emit_llvm(&self) -> String {
        let mut llvm =
            String::from("target triple = \"x86_64-pc-linux-gnu\"\n\n%Cons = type { i8, ptr }\n\n");
        let blocks = &self.0.blocks;
        let [(seed, _), (head, _)] = blocks[0].parameters.as_slice() else {
            unreachable!("validated entry signature");
        };
        writeln!(llvm, "define i1 @fold(i1 %r{seed}, ptr %r{head}) {{").unwrap();
        for (index, block) in blocks.iter().enumerate() {
            writeln!(llvm, "b{index}:").unwrap();
            if index != 0 {
                for (position, &(reg, ty)) in block.parameters.iter().enumerate() {
                    let mut incoming = Vec::new();
                    for (pred, predecessor) in blocks.iter().enumerate() {
                        for (edge, _) in predecessor.exit.1.edges().into_iter().flatten() {
                            if edge.target == index {
                                let arg = edge.arguments[position].register();
                                incoming.push(format!("[ %r{arg}, %b{pred} ]"));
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
                Exit::Return(reg) => writeln!(llvm, "  ret i1 %r{reg}").unwrap(),
            }
        }
        llvm.push_str("}\n");
        llvm
    }
}
