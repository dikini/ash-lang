//! Executable representations and typed SSA for the concrete stage-0 profile.

use crate::foreign::checked_source::NativeArgument;
use crate::machine_scalar::{MachineOperation, ScalarKind};

pub type Ty = usize;
pub type Reg = usize;
pub type BlockId = usize;
pub type FunctionId = usize;
pub type LayoutId = usize;

#[derive(Debug)]
pub enum Failure {
    Unsupported(&'static str),
    Resource,
}

impl From<&'static str> for Failure {
    fn from(reason: &'static str) -> Self {
        Self::Unsupported(reason)
    }
}

pub type StageResult<T> = std::result::Result<T, Failure>;

pub const BOOL: Ty = 0;
pub const UNIT: Ty = 1;
pub const STORAGE: Ty = 2;
pub const ERASED: Ty = 3;
pub const ADDRESS: Ty = 4;
pub const INT: Ty = 5;
pub const BYTES: Ty = 6;
pub const STRING: Ty = 7;
pub const MAX_FIELD_ARGUMENTS: usize = 8;
pub const INVALID_OBSERVATION: &str = "internal.invalid-observation";
pub const OBSERVATION_FAILURE: u8 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repr {
    Bool,
    Unit,
    Storage,
    Erased,
    Address,
    Int,
    Bytes,
    String,
    Machine(ScalarKind),
    MachineResult,
    Tuple(LayoutId),
    Nominal,
    Closure { domain: Ty, result: Ty },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Layout {
    pub tuple: bool,
    pub tag: Option<u32>,
    // A capture record starts with the indirect call entry, then its fields.
    pub captures: bool,
    pub fields: Vec<Ty>,
}

#[derive(Debug)]
pub struct Program {
    pub helper_namespace: Option<usize>,
    pub types: Vec<Repr>,
    pub layouts: Vec<Layout>,
    pub functions: Vec<Function>,
    pub imports: Vec<NativeImport>,
    pub display: Option<ResultDisplay>,
    pub uses_integers: bool,
    pub integer_literals: Vec<IntegerLiteral>,
    pub recursive_data: bool,
    pub recursive_groups: Vec<Vec<LayoutId>>,
    pub uses_packed: bool,
    pub uses_machine: bool,
    pub uses_deferred: bool,
    pub packed_literals: Vec<Box<[u8]>>,
}

#[derive(Debug)]
pub struct ResultDisplay {
    pub label: String,
    pub root: usize,
    pub nodes: Vec<DisplayNode>,
}

#[derive(Debug)]
pub struct DisplayNode {
    pub repr: Ty,
    pub form: DisplayForm,
}

#[derive(Debug)]
pub enum DisplayForm {
    Bool,
    Unit,
    Int,
    Bytes,
    String,
    Function,
    Address,
    Uninhabited,
    Machine(ScalarKind),
    Tuple {
        layout: LayoutId,
        children: Vec<usize>,
    },
    Nominal(Vec<DisplayCase>),
    Parameter(usize),
    Representation(usize),
    Apply {
        target: DisplayTarget,
        arguments: Vec<Option<usize>>,
        incoming: usize,
    },
}

#[derive(Debug)]
pub enum DisplayTarget {
    Worker(usize),
    Parameter(usize),
}

#[derive(Debug)]
pub struct DisplayCase {
    pub layout: LayoutId,
    pub tag: u32,
    pub name: String,
    pub payload: Option<usize>,
}

#[derive(Debug)]
pub struct IntegerLiteral {
    pub negative: bool,
    pub digits: Vec<u32>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeReturn {
    Void,
    Address,
    PointerPair,
    Scalar(ScalarKind),
}

#[derive(Debug, Eq, PartialEq)]
pub struct NativeImport {
    pub name: String,
    pub arguments: Vec<NativeArgument>,
    pub result: NativeReturn,
}

impl NativeImport {
    pub fn same_abi(&self, other: &Self) -> bool {
        self.matches_abi(other.result, &other.arguments)
    }

    pub fn matches_abi(&self, result: NativeReturn, arguments: &[NativeArgument]) -> bool {
        fn same_scalar(a: ScalarKind, b: ScalarKind) -> bool {
            a.width() == b.width()
                && a.float() == b.float()
                && (a.width() >= 32 || a.signed() == b.signed())
        }
        fn pointers(argument: NativeArgument) -> bool {
            matches!(argument, NativeArgument::Address | NativeArgument::Bytes)
        }
        let result = match (self.result, result) {
            (NativeReturn::Scalar(a), NativeReturn::Scalar(b)) => same_scalar(a, b),
            (a, b) => a == b,
        };
        result
            && self.arguments.len() == arguments.len()
            && self
                .arguments
                .iter()
                .zip(arguments)
                .all(|(&a, &b)| match (a, b) {
                    (NativeArgument::Scalar(a), NativeArgument::Scalar(b)) => same_scalar(a, b),
                    _ => pointers(a) && pointers(b),
                })
    }
}

#[derive(Debug)]
pub struct Function {
    pub result: Ty,
    pub has_captures: bool,
    // Register 0 describes the source domain. Register 1 is the environment.
    // A field entry receives its arguments in registers after those two.
    pub parameters: Vec<Reg>,
    pub registers: Vec<Ty>,
    pub blocks: Vec<Block>,
}

#[derive(Debug, Default)]
pub struct Block {
    pub parameter: Option<Reg>,
    pub instructions: Vec<(Reg, Instruction)>,
    pub end: Option<End>,
}

#[derive(Debug)]
pub enum Instruction {
    Bool(bool),
    Unit,
    SmallInt(i64),
    IntegerSplitNegative(Reg),
    IntegerLowByte(Reg),
    MachineBits(u64),
    MachineConstruct {
        kind: ScalarKind,
        value: Reg,
    },
    MachineBinary {
        kind: ScalarKind,
        operation: MachineOperation,
        left: Reg,
        right: Reg,
    },
    MachineTagged {
        value: Reg,
        tag: u8,
    },
    MachinePayload(Reg),
    Erase(Reg),
    Recover(Reg),
    Retag(Reg),
    Deferred(Reg),
    RecursivePart {
        record: Reg,
        group: usize,
        index: usize,
    },
    RecursiveRef(Reg),
    SetRecursive {
        slot: Reg,
        value: Reg,
    },
    PackedLiteral(usize),
    PackedLength(Reg),
    PackedByte {
        source: Reg,
        index: Reg,
    },
    IsNull(Reg),
    NullAddress,
    AddressEqual(Reg, Reg),
    NativeCall {
        import: usize,
        arguments: Vec<Reg>,
        backing: Option<(Reg, LayoutId)>,
    },
    Field {
        record: Reg,
        layout: LayoutId,
        index: usize,
    },
    TagIs {
        record: Reg,
        tag: u32,
    },
    Initialize {
        record: Reg,
        layout: LayoutId,
        fields: Vec<Reg>,
    },
    Closure {
        function: FunctionId,
        environment: Option<Reg>,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum Callee {
    Direct(FunctionId),
    Closure(Reg),
    CheckedHandler(Reg),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arguments {
    Value(Reg),
    Fields {
        registers: [Reg; MAX_FIELD_ARGUMENTS],
        arity: usize,
    },
}

impl Arguments {
    pub fn registers(&self) -> &[Reg] {
        match self {
            Self::Value(reg) => std::slice::from_ref(reg),
            Self::Fields { registers, arity } => &registers[..*arity],
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reservation {
    Ordinary,
    Nullary,
    NativePair(usize),
    Packed,
    RecursiveGroup,
}

#[derive(Clone, Copy, Debug)]
pub enum PackedTest {
    Utf8,
    Equal,
    Appendable,
    ContainsIndex,
}

#[derive(Debug)]
pub enum Invoke {
    ForeignBindingFailure,
    PrepareArguments(usize),
    Instantiate(Reg),
    IntegerLiteral(usize),
    IntegerSplit256(Reg),
    MachineInspect {
        kind: ScalarKind,
        value: Reg,
    },
    DemandI32(Reg),
    Integer {
        primitive: crate::core::Primitive,
        left: Reg,
        right: Reg,
    },
    PackedCopy {
        source: Reg,
        suffix: Option<Reg>,
    },
    PackedTest {
        test: PackedTest,
        source: Reg,
        other: Option<Reg>,
    },
    Reserve {
        layout: LayoutId,
        work: usize,
        site: Reservation,
    },
    ReserveRecursive {
        group: usize,
        work: usize,
    },
    Call {
        callee: Callee,
        arguments: Arguments,
    },
}

#[derive(Debug)]
pub enum End {
    Branch {
        test: Reg,
        yes: BlockId,
        no: BlockId,
    },
    Jump {
        block: BlockId,
        value: Reg,
    },
    Invoke {
        operation: Invoke,
        success: BlockId,
        failure: BlockId,
    },
    TailSelf {
        arguments: Arguments,
        failure: BlockId,
    },
    TailCall {
        callee: Callee,
        arguments: Arguments,
        failure: BlockId,
    },
    Return(Reg),
    Failure,
    Unreachable,
}

impl Function {
    pub fn new(domain: Ty, result: Ty) -> Self {
        Self {
            result,
            has_captures: false,
            parameters: vec![0],
            registers: vec![domain, STORAGE],
            blocks: vec![
                Block::default(),
                Block {
                    end: Some(End::Failure),
                    ..Block::default()
                },
            ],
        }
    }

    pub fn bind_field_parameters(&mut self, fields: &[Ty]) {
        self.parameters = fields.iter().map(|&ty| self.register(ty)).collect();
    }

    pub fn block(&mut self, ty: Option<Ty>) -> BlockId {
        let parameter = ty.map(|ty| self.register(ty));
        let index = self.blocks.len();
        self.blocks.push(Block {
            parameter,
            ..Block::default()
        });
        index
    }

    fn register(&mut self, ty: Ty) -> Reg {
        let reg = self.registers.len();
        self.registers.push(ty);
        reg
    }

    pub fn emit(&mut self, block: BlockId, ty: Ty, instruction: Instruction) -> Reg {
        assert!(self.blocks[block].end.is_none());
        let reg = self.register(ty);
        self.blocks[block].instructions.push((reg, instruction));
        reg
    }

    pub fn end(&mut self, block: BlockId, end: End) {
        assert!(self.blocks[block].end.replace(end).is_none());
    }

    pub fn invoke(&mut self, block: &mut BlockId, ty: Ty, operation: Invoke) -> Reg {
        let success = self.block(Some(ty));
        self.end(
            *block,
            End::Invoke {
                operation,
                success,
                failure: 1,
            },
        );
        *block = success;
        self.parameter(success)
    }

    pub fn parameter(&self, block: BlockId) -> Reg {
        self.blocks[block].parameter.expect("block has a parameter")
    }

    pub fn can_fail(&self) -> bool {
        self.blocks.iter().any(|block| {
            matches!(
                block.end,
                Some(End::Invoke { .. } | End::TailSelf { .. } | End::TailCall { .. })
            )
        })
    }

    pub fn has_calls(&self) -> bool {
        self.blocks.iter().any(|block| {
            matches!(
                block.end,
                Some(
                    End::TailCall { .. }
                        | End::Invoke {
                            operation: Invoke::Call { .. } | Invoke::Instantiate(_),
                            ..
                        }
                )
            )
        })
    }
}

impl Program {
    pub fn word_value(&self, ty: Ty) -> bool {
        matches!(
            self.types[ty],
            Repr::Bool
                | Repr::Unit
                | Repr::Erased
                | Repr::Address
                | Repr::Nominal
                | Repr::Int
                | Repr::Bytes
                | Repr::String
                | Repr::Machine(_)
                | Repr::Tuple(_)
                | Repr::Closure { .. }
        )
    }

    pub fn layout(&mut self, tuple: bool, tag: Option<u32>, fields: Vec<Ty>) -> LayoutId {
        self.intern_layout(Layout {
            tuple,
            tag,
            captures: false,
            fields,
        })
    }

    pub fn capture_layout(&mut self, fields: Vec<Ty>) -> LayoutId {
        self.intern_layout(Layout {
            tuple: false,
            tag: None,
            captures: true,
            fields,
        })
    }

    fn intern_layout(&mut self, layout: Layout) -> LayoutId {
        if let Some(index) = self
            .layouts
            .iter()
            .position(|candidate| *candidate == layout)
        {
            return index;
        }
        let index = self.layouts.len();
        self.layouts.push(layout);
        index
    }
}
