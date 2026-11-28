//! Select operands, layouts, and branches from independently checked Core.

use std::collections::{HashMap, HashSet};

use crate::{
    core::{
        CorePattern, CorePatternKind, EffectOperation, LoweredCall, NodeId, PureComputation,
        PureExprKind, PureValue, TupleParameters, ValidatedEffectProgram, ValidatedProgram,
        effect::{NativeInterpretation, RequestNode},
        packed::Intrinsic,
        primitive::PrimitiveNode,
    },
    foreign::checked_source::{
        ForeignAdmissionReason, NativeArgument, NativeResult, authenticate_foreign_symbol,
    },
    machine_scalar::ScalarKind,
    resolved::{BinderId, ResolvedNominalDeclarationKind, is_builtin_address},
    types::{
        ConstructorId, NominalTypeId, Type, TypeWorkBudget, clone_type_with_budget,
        substitute_type_variables_with,
    },
};

use super::ir::{
    ADDRESS, Arguments, BOOL, BYTES, BlockId, Callee, ERASED, End, Failure, Function, FunctionId,
    INT, Instruction, IntegerLiteral, Invoke, LayoutId, MAX_FIELD_ARGUMENTS, NativeImport,
    NativeReturn, Program, Reg, Repr, Reservation, STORAGE, STRING, StageResult, Ty, UNIT,
};

mod checked_core;
mod machine;
mod observe;
mod packed;
mod recursive;
mod scheme;

use checked_core::{CheckedCore, NodeKind};

type Locals = HashMap<BinderId, Reg>;

#[cfg(test)]
pub fn lower(core: &ValidatedEffectProgram, work: &mut TypeWorkBudget) -> StageResult<Program> {
    lower_effect(core, &[], work)
}

pub fn lower_effect(
    core: &ValidatedEffectProgram,
    quote_guards: &[NodeId],
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    lower_checked(CheckedCore::Effect(&core.shared()), quote_guards, work)
}

pub fn lower_pure(core: &ValidatedProgram, work: &mut TypeWorkBudget) -> StageResult<Program> {
    lower_checked(CheckedCore::Pure(&core.shared()), &[], work)
}

fn lower_checked(
    core: CheckedCore<'_>,
    guards: &[NodeId],
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    work.charge(guards.len()).map_err(|()| Failure::Resource)?;
    let mut quote_guards = HashSet::new();
    quote_guards
        .try_reserve(guards.len())
        .map_err(|_| Failure::Resource)?;
    quote_guards.extend(guards.iter().copied());
    let mut lower = Lowering {
        core,
        quote_guards,
        work,
        globals: HashMap::new(),
        code: Vec::new(),
        definitions: HashMap::new(),
        constructor_functions: HashMap::new(),
        intrinsic_functions: HashMap::new(),
        nominals: HashMap::new(),
        native: Vec::new(),
        native_scopes: Vec::new(),
        program: Program {
            types: vec![
                Repr::Bool,
                Repr::Unit,
                Repr::Storage,
                Repr::Erased,
                Repr::Address,
                Repr::Int,
                Repr::Bytes,
                Repr::String,
            ],
            layouts: Vec::new(),
            functions: Vec::new(),
            imports: Vec::new(),
            display: None,
            uses_integers: false,
            integer_literals: Vec::new(),
            recursive_data: false,
            recursive_groups: Vec::new(),
            uses_packed: false,
            uses_machine: false,
            uses_deferred: false,
            packed_literals: Vec::new(),
        },
    };
    let mut root = core.root();
    loop {
        match core.node(root).ok_or("missing entry")?.kind {
            NodeKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(group))) => {
                lower.pay(group.members().len())?;
                if group.members().iter().any(|member| {
                    !matches!(
                        lower.kind(member.initializer()),
                        Ok(
                            PureExprKind::Value(PureValue::Function(_) | PureValue::Intrinsic(_))
                                | PureExprKind::Computation(PureComputation::TypeAbstraction(_))
                        )
                    )
                }) {
                    break;
                }
                for member in group.members() {
                    lower
                        .globals
                        .insert(member.binder().id(), member.initializer());
                }
                root = group.body();
            }
            NodeKind::Operation(EffectOperation::NativeInterpret(interpret)) => {
                lower.pay(interpret.interpretations().len())?;
                lower.native.extend(interpret.interpretations());
                lower.native_scopes.push(root);
                root = interpret.body();
            }
            _ => break,
        }
    }
    let result_source = core.node(root).ok_or("missing entry")?.ty;
    let result_type = lower.ty(result_source)?;
    if !matches!(
        lower.program.types[result_type],
        Repr::Bool
            | Repr::Int
            | Repr::Nominal
            | Repr::Tuple(_)
            | Repr::Unit
            | Repr::Bytes
            | Repr::String
            | Repr::Machine(_)
            | Repr::Address
            | Repr::Closure { .. }
    ) {
        return Err("entry result outside the standalone observation profile".into());
    }
    lower.code.push(None);
    let mut entry = Function::new(UNIT, result_type);
    let mut block = 0;
    let result = lower.expr(root, &mut entry, &mut block, &Locals::new(), 0)?;
    entry.end(block, End::Return(result));
    lower.code[0] = Some(entry);
    if !matches!(result_source.unqualified_shape(), Type::Bool | Type::Int) {
        lower.program.display = Some(lower.observe_result(result_source)?);
    }
    if lower.program.uses_packed
        && lower
            .program
            .imports
            .iter()
            .any(|import| matches!(import.name.as_str(), "bcmp" | "memcmp" | "fputc"))
    {
        return Err(
            "native symbol conflicts with a standalone packed implementation symbol".into(),
        );
    }
    if lower.program.uses_machine
        && lower.program.imports.iter().any(|import| {
            matches!(
                import.name.as_str(),
                "snprintf"
                    | "strchr"
                    | "strtof"
                    | "strtod"
                    | "strtold"
                    | "strtol"
                    | "fputc"
                    | "newlocale"
                    | "uselocale"
                    | "freelocale"
            )
        })
    {
        return Err(
            "native symbol conflicts with a standalone scalar implementation symbol".into(),
        );
    }
    lower.program.functions = lower
        .code
        .into_iter()
        .map(|body| body.ok_or(Failure::Unsupported("unfinished function")))
        .collect::<StageResult<_>>()?;
    if !lower.program.uses_deferred {
        for function in &mut lower.program.functions {
            for block in &mut function.blocks {
                if let Some(End::Invoke {
                    operation: Invoke::Instantiate(value),
                    success,
                    ..
                }) = block.end
                {
                    block.end = Some(End::Jump {
                        block: success,
                        value,
                    });
                }
            }
        }
    }
    Ok(lower.program)
}

struct Lowering<'a> {
    work: &'a mut TypeWorkBudget,
    core: CheckedCore<'a>,
    quote_guards: HashSet<NodeId>,
    globals: HashMap<BinderId, NodeId>,
    code: Vec<Option<Function>>,
    definitions: HashMap<(NodeId, Vec<NodeId>, bool), FunctionId>,
    constructor_functions: HashMap<ConstructorId, (FunctionId, Ty)>,
    intrinsic_functions: HashMap<NodeId, FunctionId>,
    nominals: HashMap<NominalTypeId, Ty>,
    native: Vec<&'a NativeInterpretation>,
    native_scopes: Vec<NodeId>,
    program: Program,
}

impl<'a> Lowering<'a> {
    fn pay(&mut self, work: usize) -> StageResult<()> {
        self.work.charge(work).map_err(|()| Failure::Resource)
    }

    fn kind(&self, id: NodeId) -> StageResult<&'a PureExprKind> {
        let node = self.core.node(id).ok_or("missing Core node")?;
        // Interface installations have already selected ordinary callees and
        // explicit handler arguments. Their retained row is compiler evidence.
        if let NodeKind::Pure(kind) = node.kind {
            Ok(kind)
        } else {
            Err("operation has no standalone lowering".into())
        }
    }

    fn intern(&mut self, repr: Repr) -> Ty {
        if let Some(index) = self
            .program
            .types
            .iter()
            .position(|candidate| *candidate == repr)
        {
            return index;
        }
        let index = self.program.types.len();
        self.program.types.push(repr);
        index
    }

    fn ty(&mut self, ty: &Type) -> StageResult<Ty> {
        self.ty_at(ty, 0)
    }

    fn ty_at(&mut self, ty: &Type, depth: usize) -> StageResult<Ty> {
        self.pay(1)?;
        if depth >= 128 {
            return Err("type depth exceeds standalone lowering capacity".into());
        }
        if let Some(function) = ty.function_view() {
            if self.native.is_empty() && function.authority().is_some() {
                return Err("authority-carrying call outside the standalone profile".into());
            }
            let domain = self.ty_at(function.domain(), depth + 1)?;
            let result = self.ty_at(function.value(), depth + 1)?;
            return Ok(self.intern(Repr::Closure { domain, result }));
        }
        let shape = ty.unqualified_shape();
        if let Type::Nominal(id) = shape
            && let Some(kind) = ScalarKind::from_nominal(*id)
        {
            return Ok(self.machine_type(kind));
        }
        if let Some(representation) = self.newtype_representation(shape)? {
            return self.ty_at(&representation, depth + 1);
        }
        if let Some(id) = shape.outer_nominal()
            && (is_builtin_address(id)
                || self.core.registry().nominal(id).is_some_and(|declaration| {
                    declaration.declaration_kind == ResolvedNominalDeclarationKind::ForeignAbstract
                        && declaration
                            .representation
                            .as_ref()
                            .and_then(|representation| {
                                representation.unqualified_shape().outer_nominal()
                            })
                            .is_some_and(is_builtin_address)
                }))
        {
            return Ok(ADDRESS);
        }
        match shape {
            Type::Bool => Ok(BOOL),
            Type::Unit => Ok(UNIT),
            Type::Bytes => {
                self.program.uses_packed = true;
                Ok(BYTES)
            }
            Type::String => {
                self.program.uses_packed = true;
                Ok(STRING)
            }
            Type::Int => {
                self.program.uses_integers = true;
                Ok(INT)
            }
            Type::Variable(_) => Ok(ERASED),
            Type::Forall(_, body) => self.ty_at(body, depth + 1),
            Type::Nominal(id) => Ok(self.nominal(*id)),
            Type::Application(_, _) if self.abstract_application(shape)? => Ok(ERASED),
            Type::Application(_, _)
                if shape.outer_nominal().is_some_and(|id| {
                    self.core.registry().nominal(id).is_some_and(|decl| {
                        decl.declaration_kind == ResolvedNominalDeclarationKind::Data
                    })
                }) =>
            {
                Ok(self.nominal(shape.outer_nominal().expect("nominal application")))
            }
            Type::Tuple(fields) => {
                let fields = fields
                    .iter()
                    .map(|field| self.ty_at(field, depth + 1))
                    .collect::<StageResult<_>>()?;
                let layout = self.program.layout(true, None, fields);
                Ok(self.intern(Repr::Tuple(layout)))
            }
            _ => Err("type outside the standalone profile".into()),
        }
    }

    fn abstract_application(&mut self, mut ty: &Type) -> StageResult<bool> {
        while let Type::Application(head, _) = ty {
            self.pay(1)?;
            ty = head;
        }
        Ok(matches!(ty, Type::Variable(_)))
    }

    fn newtype_representation(&mut self, ty: &Type) -> StageResult<Option<Type>> {
        let Some(id) = ty.outer_nominal() else {
            return Ok(None);
        };
        let registry = self.core.registry();
        let Some(declaration) = registry.nominal(id).filter(|declaration| {
            declaration.declaration_kind == ResolvedNominalDeclarationKind::Newtype
        }) else {
            return Ok(None);
        };
        let representation = declaration
            .representation
            .as_ref()
            .ok_or("newtype has no checked representation")?;
        let mut head = ty;
        let mut args = Vec::new();
        while let Type::Application(function, argument) = head {
            self.pay(1)?;
            args.push(argument.as_ref());
            head = function;
        }
        let parameters = registry.nominal_parameters(id).unwrap_or_default();
        if parameters.len() != args.len() {
            return Err("newtype has an incomplete representation application".into());
        }
        let mut replacements = HashMap::new();
        for (parameter, argument) in parameters.iter().zip(args.into_iter().rev()) {
            let argument =
                clone_type_with_budget(argument, self.work).map_err(|()| Failure::Resource)?;
            replacements.insert(parameter.id, argument);
        }
        substitute_type_variables_with(
            representation,
            &replacements,
            |work| self.work.charge(work).map_err(|()| Failure::Resource),
            || Failure::Resource,
        )
        .map(Some)
    }

    fn direct_scheme(&mut self, mut value: NodeId) -> StageResult<Option<NodeId>> {
        loop {
            self.pay(1)?;
            match self.kind(value)? {
                PureExprKind::Value(PureValue::Function(_)) | PureExprKind::Variable(_) => {
                    return Ok(Some(value));
                }
                PureExprKind::Value(PureValue::Constructor(_)) => {
                    let ty = self.core.node(value).ok_or("missing constructor")?.ty;
                    return Ok(ty.function_view().is_some().then_some(value));
                }
                PureExprKind::Computation(PureComputation::TypeApplication(application)) => {
                    value = application.function();
                }
                _ => return Ok(None),
            }
        }
    }

    fn nominal(&mut self, id: NominalTypeId) -> Ty {
        if let Some(&ty) = self.nominals.get(&id) {
            return ty;
        }
        let ty = self.program.types.len();
        self.program.types.push(Repr::Nominal);
        self.nominals.insert(id, ty);
        ty
    }

    fn constructor_value(&self, id: NodeId) -> StageResult<Option<ConstructorId>> {
        match self.kind(id)? {
            PureExprKind::Value(PureValue::Constructor(node)) => Ok(Some(node.constructor())),
            PureExprKind::Computation(PureComputation::TypeApplication(application))
                if application.row_arguments().is_empty() =>
            {
                if let PureExprKind::Value(PureValue::Constructor(node)) =
                    self.kind(application.function())?
                {
                    Ok(Some(node.constructor()))
                } else {
                    Ok(None)
                }
            }
            _ => Ok(None),
        }
    }

    fn constructor(&mut self, id: ConstructorId) -> StageResult<(LayoutId, u8)> {
        let declaration = self
            .core
            .registry()
            .constructor(id)
            .ok_or("missing constructor declaration")?;
        let tag = u8::try_from(id.constructor()).map_err(|_| "constructor tag exceeds one byte")?;
        let fields = declaration
            .payload
            .as_ref()
            .map(|ty| self.ty(ty))
            .transpose()?;
        Ok((
            self.program
                .layout(false, Some(tag), fields.into_iter().collect()),
            tag,
        ))
    }

    fn construct(
        body: &mut Function,
        block: &mut BlockId,
        ty: Ty,
        layout: LayoutId,
        payload: Option<Reg>,
    ) -> Reg {
        let site = if payload.is_some() {
            Reservation::Ordinary
        } else {
            Reservation::Nullary
        };
        let record = Self::reserve(body, block, layout, 1, site);
        body.emit(
            *block,
            ty,
            Instruction::Initialize {
                record,
                layout,
                fields: payload.into_iter().collect(),
            },
        )
    }

    fn constructor_function(&mut self, id: ConstructorId) -> StageResult<(FunctionId, Ty)> {
        if let Some(&function) = self.constructor_functions.get(&id) {
            return Ok(function);
        }
        let (layout, _) = self.constructor(id)?;
        let &[domain] = self.program.layouts[layout].fields.as_slice() else {
            return Err("constructor function has no payload".into());
        };
        let result = self.nominal(id.owner());
        let ty = self.intern(Repr::Closure { domain, result });
        let mut function = Function::new(domain, result);
        let mut block = 0;
        let value = Self::construct(&mut function, &mut block, result, layout, Some(0));
        function.end(block, End::Return(value));
        let index = self.code.len();
        self.code.push(Some(function));
        self.constructor_functions.insert(id, (index, ty));
        Ok((index, ty))
    }

    fn captures(
        &self,
        id: NodeId,
        function: &Function,
        locals: &Locals,
    ) -> StageResult<Vec<(BinderId, Ty, Reg)>> {
        self.core
            .function_capture_binders(id)
            .ok_or("missing checked capture layout")?
            .iter()
            .filter(|binder| !self.globals.contains_key(binder))
            .map(|binder| {
                let reg = *locals
                    .get(binder)
                    .ok_or("capture is unavailable in this scope")?;
                Ok((*binder, function.registers[reg], reg))
            })
            .collect()
    }

    fn function(
        &mut self,
        id: NodeId,
        captures: &[(BinderId, Ty)],
        fields: Option<TupleParameters>,
        depth: usize,
    ) -> StageResult<FunctionId> {
        self.pay(self.native_scopes.len())?;
        let key = (id, self.native_scopes.clone(), fields.is_some());
        if let Some(&function) = self.definitions.get(&key) {
            return Ok(function);
        }
        let PureExprKind::Value(PureValue::Function(node)) = self.kind(id)? else {
            return Err("called declaration is not a concrete function".into());
        };
        let ty = self.ty(self.core.node(id).ok_or("missing function node")?.ty)?;
        let Repr::Closure { domain, result } = self.program.types[ty] else {
            return Err("function has no concrete signature".into());
        };
        let function = self.code.len();
        self.code.push(None);
        self.definitions.insert(key, function);
        let mut body = Function::new(domain, result);
        body.has_captures = !captures.is_empty();
        let mut block = 0;
        let mut locals = Locals::from([(node.parameter().id(), 0)]);
        if !captures.is_empty() {
            let layout = self
                .program
                .capture_layout(captures.iter().map(|capture| capture.1).collect());
            for (index, &(binder, ty)) in captures.iter().enumerate() {
                let field = body.emit(
                    block,
                    ty,
                    Instruction::Field {
                        record: 1,
                        layout,
                        index,
                    },
                );
                locals.insert(binder, field);
            }
        }
        let source = if let Some(plan) = fields {
            let Repr::Tuple(layout) = self.program.types[domain] else {
                return Err("field entry requires a checked tuple domain".into());
            };
            let types = &self.program.layouts[layout].fields;
            if types.len() != plan.arity {
                return Err("field entry does not match the checked tuple arity".into());
            }
            body.bind_field_parameters(types);
            locals.remove(&node.parameter().id());
            locals.extend(
                plan.binders()
                    .iter()
                    .copied()
                    .zip(body.parameters.iter().copied()),
            );
            plan.arm
        } else {
            node.body()
        };
        let value = self.expr(source, &mut body, &mut block, &locals, depth + 1)?;
        if body.registers[value] != result {
            return Err("function result representation mismatch".into());
        }
        body.end(block, End::Return(value));
        self.code[function] = Some(body);
        Ok(function)
    }

    fn closure(
        &mut self,
        id: NodeId,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        let captures = self.captures(id, body, locals)?;
        let PureExprKind::Value(PureValue::Function(source)) = self.kind(id)? else {
            return Err("closure requires a checked function".into());
        };
        let fields = self
            .core
            .tuple_parameters(source.body(), source.parameter().id())
            .filter(|plan| (1..=MAX_FIELD_ARGUMENTS).contains(&plan.arity));
        let capture_types = captures
            .iter()
            .map(|&(binder, ty, _)| (binder, ty))
            .collect::<Vec<_>>();
        let function = self.function(id, &capture_types, fields, depth)?;
        Ok(self.materialize_closure(function, ty, captures, body, block))
    }

    fn materialize_closure(
        &mut self,
        function: FunctionId,
        ty: Ty,
        captures: Vec<(BinderId, Ty, Reg)>,
        body: &mut Function,
        block: &mut BlockId,
    ) -> Reg {
        let environment = if captures.is_empty() {
            None
        } else {
            let layout = self
                .program
                .capture_layout(captures.iter().map(|capture| capture.1).collect());
            let record = Self::reserve(body, block, layout, captures.len(), Reservation::Ordinary);
            let fields = captures.into_iter().map(|capture| capture.2).collect();
            Some(body.emit(
                *block,
                STORAGE,
                Instruction::Initialize {
                    record,
                    layout,
                    fields,
                },
            ))
        };
        body.emit(
            *block,
            ty,
            Instruction::Closure {
                function,
                environment,
            },
        )
    }

    fn reserve(
        body: &mut Function,
        block: &mut BlockId,
        layout: LayoutId,
        work: usize,
        site: Reservation,
    ) -> Reg {
        body.invoke(block, STORAGE, Invoke::Reserve { layout, work, site })
    }

    fn expr(
        &mut self,
        id: NodeId,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        if depth >= 128 {
            return Err("prototype lowering depth exceeded".into());
        }
        self.pay(32)?;
        let node = self.core.node(id).ok_or("missing expression")?;
        let ty = self.ty(node.ty)?;
        // The retained guard identifies the whole application, before operand evaluation.
        if self.quote_guards.contains(&id) {
            return Ok(body.invoke(block, ty, Invoke::QuoteGuard));
        }
        let nested = |lower: &mut Self, child, body: &mut Function, block: &mut BlockId| {
            lower.expr(child, body, block, locals, depth + 1)
        };
        match node.kind {
            NodeKind::Operation(EffectOperation::Request(request)) => {
                return self.native_request(request, ty, body, block, locals, depth);
            }
            NodeKind::Operation(EffectOperation::NativeInterpret(interpret)) => {
                self.pay(interpret.interpretations().len())?;
                let previous = self.native.len();
                self.native.extend(interpret.interpretations());
                self.native_scopes.push(id);
                let value = nested(self, interpret.body(), body, block);
                self.native_scopes.pop();
                self.native.truncate(previous);
                return value;
            }
            NodeKind::Pure(_) => {}
        }
        match self.core.lowered_integer_call(id) {
            Some(LoweredCall::Integer(operation)) => {
                return self.integer(operation, ty, body, block, locals, depth);
            }
            Some(LoweredCall::CheckedI32 { kernel, .. }) => {
                let PureExprKind::Computation(PureComputation::Apply(call)) = self.kind(id)? else {
                    return Err("checked arithmetic has no application".into());
                };
                let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
                    self.kind(call.argument())?
                else {
                    return Err("checked arithmetic has no operands".into());
                };
                let &[left, right] = tuple.elements() else {
                    return Err("checked arithmetic needs two operands".into());
                };
                let left = nested(self, left, body, block)?;
                let right = nested(self, right, body, block)?;
                return Ok(self.checked_i32(kernel, left, right, ty, body, block));
            }
            None => {}
        }
        if let Some(constructor) = self.constructor_value(id)? {
            if matches!(self.program.types[ty], Repr::Closure { .. }) {
                let (function, signature) = self.constructor_function(constructor)?;
                let value = body.emit(
                    *block,
                    signature,
                    Instruction::Closure {
                        function,
                        environment: None,
                    },
                );
                return self.coerce(value, ty, body, *block);
            }
            let (layout, _) = self.constructor(constructor)?;
            if !matches!(self.program.types[ty], Repr::Nominal)
                || !self.program.layouts[layout].fields.is_empty()
            {
                return Err("constructor type does not match its layout".into());
            }
            return Ok(Self::construct(body, block, ty, layout, None));
        }
        let value = match self.kind(id)? {
            PureExprKind::Value(PureValue::Float(literal)) => body.emit(
                *block,
                ty,
                Instruction::MachineBits(literal.scalar().to_int() as u64),
            ),
            PureExprKind::Value(PureValue::String(literal)) => {
                let source = self.packed_literal(literal.bytes(), STRING, body, *block)?;
                body.invoke(
                    block,
                    STRING,
                    Invoke::PackedCopy {
                        source,
                        suffix: None,
                    },
                )
            }
            PureExprKind::Value(PureValue::Intrinsic(intrinsic))
                if intrinsic.authentic_module()
                    && (packed::is_packed(intrinsic.operation())
                        || matches!(
                            intrinsic.operation(),
                            Intrinsic::Machine(..)
                                | Intrinsic::AddressNull
                                | Intrinsic::AddressIsNull
                                | Intrinsic::AddressEqual
                        )) =>
            {
                self.intrinsic_callable(id, *intrinsic, ty, body, *block)?
            }
            PureExprKind::Value(PureValue::Boolean(value)) => {
                body.emit(*block, BOOL, Instruction::Bool(value.value()))
            }
            PureExprKind::Value(PureValue::Integer(integer)) => {
                self.integer_literal(integer.value(), body, block)?
            }
            PureExprKind::Computation(PureComputation::Primitive(operation)) => {
                return self.integer(*operation, ty, body, block, locals, depth);
            }
            PureExprKind::Value(PureValue::Unit(_)) => body.emit(*block, UNIT, Instruction::Unit),
            PureExprKind::Variable(variable) => {
                if let Some(&reg) = locals.get(&variable.binder()) {
                    reg
                } else {
                    let id = *self
                        .globals
                        .get(&variable.binder())
                        .ok_or("unknown checked binding")?;
                    if matches!(self.kind(id)?, PureExprKind::Value(PureValue::Function(_))) {
                        self.closure(id, ty, body, block, locals, depth)?
                    } else {
                        nested(self, id, body, block)?
                    }
                }
            }
            PureExprKind::Value(PureValue::Function(_)) => {
                self.closure(id, ty, body, block, locals, depth)?
            }
            PureExprKind::Computation(PureComputation::TypeAbstraction(scheme)) => {
                if matches!(self.core, CheckedCore::Pure(_)) {
                    nested(self, scheme.body(), body, block)?
                } else if let Some(value) = self.direct_scheme(scheme.body())? {
                    let value = nested(self, value, body, block)?;
                    self.coerce(value, ty, body, *block)?
                } else {
                    self.deferred_scheme(id, scheme.body(), ty, body, block, locals, depth)?
                }
            }
            PureExprKind::Computation(PureComputation::TypeApplication(application)) => {
                let value = nested(self, application.function(), body, block)?;
                let value = self.instantiate(value, body, block);
                self.coerce(value, ty, body, *block)?
            }
            PureExprKind::Computation(PureComputation::Apply(call)) => {
                let fun = call.function();
                if let Some(constructor) = self.constructor_value(fun)? {
                    let (layout, _) = self.constructor(constructor)?;
                    let [payload] = self.program.layouts[layout].fields.as_slice() else {
                        return Err("constructor has no payload".into());
                    };
                    let argument =
                        self.lower_as(call.argument(), *payload, body, block, locals, depth + 1)?;
                    Self::construct(body, block, ty, layout, Some(argument))
                } else if let PureExprKind::Computation(PureComputation::TypeApplication(
                    application,
                )) = self.kind(fun)?
                {
                    self.call_generic(application, call.argument(), ty, body, block, locals, depth)?
                } else {
                    let direct = if let PureExprKind::Variable(variable) = self.kind(fun)? {
                        self.globals.get(&variable.binder()).copied()
                    } else {
                        None
                    };
                    if let Some(definition) = direct
                        && let PureExprKind::Value(PureValue::Intrinsic(intrinsic)) =
                            self.kind(definition)?
                    {
                        if !intrinsic.authentic_module() {
                            return Err("intrinsic outside the standalone profile".into());
                        }
                        let value = nested(self, call.argument(), body, block)?;
                        return match intrinsic.operation() {
                            operation @ (Intrinsic::AddressNull
                            | Intrinsic::AddressIsNull
                            | Intrinsic::AddressEqual) => {
                                self.address_call(operation, value, ty, body, *block)
                            }
                            Intrinsic::IntegerArithmetic(primitive) => {
                                let Repr::Tuple(layout) = self.program.types[body.registers[value]]
                                else {
                                    return Err(
                                        "integer intrinsic requires its argument pair".into()
                                    );
                                };
                                if self.program.layouts[layout].fields != [INT, INT] {
                                    return Err(
                                        "integer intrinsic has an incompatible argument pair"
                                            .into(),
                                    );
                                }
                                let left = body.emit(
                                    *block,
                                    INT,
                                    Instruction::Field {
                                        record: value,
                                        layout,
                                        index: 0,
                                    },
                                );
                                let right = body.emit(
                                    *block,
                                    INT,
                                    Instruction::Field {
                                        record: value,
                                        layout,
                                        index: 1,
                                    },
                                );
                                Ok(body.invoke(
                                    block,
                                    ty,
                                    Invoke::Integer {
                                        primitive,
                                        left,
                                        right,
                                    },
                                ))
                            }
                            operation if packed::is_packed(operation) => {
                                self.packed_call(operation, value, ty, body, block)
                            }
                            Intrinsic::Machine(..) => {
                                self.machine_call(*intrinsic, value, ty, body, block)
                            }
                            _ => Err("intrinsic outside the standalone profile".into()),
                        };
                    }
                    let signature =
                        self.ty(self.core.node(fun).ok_or("missing call target")?.ty)?;
                    let Repr::Closure { domain, result } = self.program.types[signature] else {
                        return Err("call requires executable function type".into());
                    };
                    if result != ty {
                        return Err("call result representation mismatch".into());
                    }
                    let (callee, arguments) = if let Some(definition) = direct
                        && matches!(
                            self.kind(definition)?,
                            PureExprKind::Value(PureValue::Function(_))
                        ) {
                        if !self.captures(definition, body, locals)?.is_empty() {
                            return Err("direct function needs a runtime capture".into());
                        }
                        self.known_call(
                            definition,
                            call.argument(),
                            signature,
                            false,
                            body,
                            block,
                            locals,
                            depth,
                        )?
                    } else {
                        let callee = Callee::Closure(nested(self, fun, body, block)?);
                        let argument =
                            self.lower_as(call.argument(), domain, body, block, locals, depth + 1)?;
                        (callee, Arguments::Value(argument))
                    };
                    body.invoke(block, ty, Invoke::Call { callee, arguments })
                }
            }
            PureExprKind::Computation(PureComputation::Tuple(tuple)) => {
                let Repr::Tuple(layout) = self.program.types[ty] else {
                    return Err("tuple has no layout".into());
                };
                // Core prepares the persistent operand slots before its first
                // operand runs, then publishes the filled record afterward.
                let record = Self::reserve(
                    body,
                    block,
                    layout,
                    2 * tuple.elements().len() + 1,
                    Reservation::Ordinary,
                );
                let mut fields = Vec::new();
                for &field in tuple.elements() {
                    fields.push(nested(self, field, body, block)?);
                }
                body.emit(
                    *block,
                    ty,
                    Instruction::Initialize {
                        record,
                        layout,
                        fields,
                    },
                )
            }
            PureExprKind::Computation(PureComputation::Bind(binding)) => {
                let value = nested(self, binding.initializer(), body, block)?;
                let mut extended = locals.clone();
                extended.insert(binding.binder().id(), value);
                self.expr(binding.body(), body, block, &extended, depth + 1)?
            }
            PureExprKind::Computation(PureComputation::RecursiveBind(group)) => {
                self.recursive(group, body, block, locals, depth)?
            }
            PureExprKind::Computation(PureComputation::LocalNominalScope(scope)) => {
                nested(self, scope.body(), body, block)?
            }
            PureExprKind::Computation(PureComputation::NewtypeConversion(conversion)) => {
                let value = nested(self, conversion.child(), body, block)?;
                self.coerce(value, ty, body, *block)?
            }
            PureExprKind::Computation(PureComputation::Match(matching)) => {
                let value = nested(self, matching.scrutinee(), body, block)?;
                let join = body.block(Some(ty));
                for arm in matching.arms() {
                    let next = body.block(None);
                    let mut bindings = locals.clone();
                    self.pattern(
                        arm.pattern(),
                        value,
                        body,
                        block,
                        next,
                        &mut bindings,
                        depth + 1,
                    )?;
                    let result = self.expr(arm.body(), body, block, &bindings, depth + 1)?;
                    if body.registers[result] != ty {
                        return Err("match result representation mismatch".into());
                    }
                    body.end(
                        *block,
                        End::Jump {
                            block: join,
                            value: result,
                        },
                    );
                    *block = next;
                }
                body.end(*block, End::Unreachable);
                *block = join;
                body.parameter(join)
            }
            _ => return Err("Core expression outside the prototype".into()),
        };
        if body.registers[value] != ty {
            return Err("expression representation mismatch".into());
        }
        Ok(value)
    }

    fn integer_literal(
        &mut self,
        integer: &crate::integer::Integer,
        function: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        if let Some(number) = integer.to_i128()
            && (-(1i128 << 62)..1i128 << 62).contains(&number)
        {
            return Ok(function.emit(*block, INT, Instruction::SmallInt(number as i64)));
        }
        let count =
            usize::try_from(integer.magnitude_byte_length()).map_err(|_| Failure::Resource)?;
        self.pay(count)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(count)
            .map_err(|_| Failure::Resource)?;
        let negative = integer.append_magnitude(&mut bytes, count);
        let mut digits = Vec::new();
        digits
            .try_reserve_exact(count.div_ceil(4))
            .map_err(|_| Failure::Resource)?;
        for chunk in bytes.chunks(4) {
            let mut digit = [0; 4];
            digit[..chunk.len()].copy_from_slice(chunk);
            digits.push(u32::from_le_bytes(digit));
        }
        let literal = self.program.integer_literals.len();
        self.program
            .integer_literals
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.program
            .integer_literals
            .push(IntegerLiteral { negative, digits });
        Ok(function.invoke(block, INT, Invoke::IntegerLiteral(literal)))
    }

    fn integer(
        &mut self,
        operation: PrimitiveNode,
        ty: Ty,
        function: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        let left = self.expr(operation.left(), function, block, locals, depth + 1)?;
        let right = self.expr(operation.right(), function, block, locals, depth + 1)?;
        if function.registers[left] != INT || function.registers[right] != INT {
            return Err("integer operation has an incompatible operand".into());
        }
        Ok(function.invoke(
            block,
            ty,
            Invoke::Integer {
                primitive: operation.primitive(),
                left,
                right,
            },
        ))
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "generic argument lowering consumes the current lexical context"
    )]
    fn call_generic(
        &mut self,
        application: &crate::core::type_ops::TypeApplicationNode,
        argument: NodeId,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        let function = application.function();
        let generic = self.ty(self.core.node(function).ok_or("missing scheme")?.ty)?;
        let Repr::Closure {
            domain,
            result: returned,
        } = self.program.types[generic]
        else {
            return Err("generic value is not a concrete callable".into());
        };
        let (callee, arguments) = if let Some(definition) = self.known_generic(function)? {
            self.known_call(
                definition, argument, generic, true, body, block, locals, depth,
            )?
        } else {
            let closure = self.expr(function, body, block, locals, depth + 1)?;
            let closure = self.instantiate(closure, body, block);
            let argument = self.lower_as(argument, domain, body, block, locals, depth + 1)?;
            (Callee::Closure(closure), Arguments::Value(argument))
        };
        let value = body.invoke(block, returned, Invoke::Call { callee, arguments });
        self.coerce(value, result, body, *block)
    }

    fn known_generic(&self, function: NodeId) -> StageResult<Option<NodeId>> {
        let PureExprKind::Variable(variable) = self.kind(function)? else {
            return Ok(None);
        };
        let Some(&abstraction) = self.globals.get(&variable.binder()) else {
            return Ok(None);
        };
        let PureExprKind::Computation(PureComputation::TypeAbstraction(scheme)) =
            self.kind(abstraction)?
        else {
            return Ok(None);
        };
        let definition = scheme.body();
        Ok(self
            .core
            .function_capture_binders(definition)
            .filter(|binders| {
                binders
                    .iter()
                    .all(|binder| self.globals.contains_key(binder))
            })
            .map(|_| definition))
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "known call preparation runs in the caller's lexical context"
    )]
    fn known_call(
        &mut self,
        definition: NodeId,
        argument: NodeId,
        signature: Ty,
        coerce_fields: bool,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<(Callee, Arguments)> {
        let Repr::Closure { domain, .. } = self.program.types[signature] else {
            return Err("known call has no checked signature".into());
        };
        let callee_type = &self
            .core
            .node(definition)
            .ok_or("missing call definition")?
            .ty;
        if self.ty(callee_type)? != signature {
            return Err("known call signature does not match the target".into());
        }
        let argument_node = self.core.node(argument).ok_or("missing call argument")?;
        if !coerce_fields && self.ty(argument_node.ty)? != domain {
            return Err("call argument representation mismatch".into());
        }
        let lower_operand =
            |lower: &mut Self, operand, expected, body: &mut Function, block: &mut BlockId| {
                if coerce_fields {
                    return lower.lower_as(operand, expected, body, block, locals, depth + 1);
                }
                let value = lower.expr(operand, body, block, locals, depth + 1)?;
                if body.registers[value] != expected {
                    return Err("call argument representation mismatch".into());
                }
                Ok(value)
            };
        if let Repr::Tuple(layout) = self.program.types[domain]
            && let NodeKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                argument_node.kind
            && let PureExprKind::Value(PureValue::Function(function)) = self.kind(definition)?
            && let Some(plan) = self
                .core
                .tuple_parameters(function.body(), function.parameter().id())
            && plan.arity == tuple.elements().len()
            && (1..=MAX_FIELD_ARGUMENTS).contains(&plan.arity)
        {
            let callee = Callee::Direct(self.function(definition, &[], Some(plan), depth)?);
            let fields = self.program.layouts[layout].fields.clone();
            if fields.len() != plan.arity {
                return Err("split call has an incompatible tuple layout".into());
            }
            // Pay for ordered preparation before any operand. The certified
            // destructuring entry consumes the fields in SSA without a record.
            body.invoke(block, UNIT, Invoke::PrepareArguments(2 * plan.arity + 1));
            let mut registers = [0; MAX_FIELD_ARGUMENTS];
            for ((slot, &operand), ty) in registers.iter_mut().zip(tuple.elements()).zip(fields) {
                *slot = lower_operand(self, operand, ty, body, block)?;
            }
            return Ok((
                callee,
                Arguments::Fields {
                    registers,
                    arity: plan.arity,
                },
            ));
        }
        let callee = Callee::Direct(self.function(definition, &[], None, depth)?);
        let argument = lower_operand(self, argument, domain, body, block)?;
        Ok((callee, Arguments::Value(argument)))
    }

    fn lower_as(
        &mut self,
        id: NodeId,
        expected: Ty,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        if depth >= 128 {
            return Err("tuple conversion exceeds standalone lowering depth".into());
        }
        let actual = self.ty(self.core.node(id).ok_or("missing argument")?.ty)?;
        if actual != expected
            && let Some(node) = self.core.node(id)
            && let NodeKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                node.kind
            && let Repr::Tuple(layout) = self.program.types[expected]
        {
            // The known consumer fixes the storage representation for this
            // tuple construction. Each operand still runs once and the
            // producer reserves its persistent record before the first.
            let expected_fields = self.program.layouts[layout].fields.clone();
            if expected_fields.len() != tuple.elements().len() {
                return Err("generic tuple argument arity mismatch".into());
            }
            let record = Self::reserve(
                body,
                block,
                layout,
                2 * expected_fields.len() + 1,
                Reservation::Ordinary,
            );
            let mut fields = Vec::new();
            for (&field, expected) in tuple.elements().iter().zip(expected_fields) {
                fields.push(self.lower_as(field, expected, body, block, locals, depth + 1)?);
            }
            return Ok(body.emit(
                *block,
                expected,
                Instruction::Initialize {
                    record,
                    layout,
                    fields,
                },
            ));
        }
        let value = self.expr(id, body, block, locals, depth)?;
        self.coerce(value, expected, body, *block)
    }

    fn coerce(
        &mut self,
        value: Reg,
        expected: Ty,
        body: &mut Function,
        block: BlockId,
    ) -> StageResult<Reg> {
        let actual = body.registers[value];
        if actual == expected {
            return Ok(value);
        }
        let instruction = if expected == ERASED && self.program.word_value(actual) {
            Instruction::Erase(value)
        } else if actual == ERASED && self.program.word_value(expected) {
            Instruction::Recover(value)
        } else if self.may_retag_word(actual, expected)? {
            Instruction::Retag(value)
        } else {
            return Err("unsupported conversion between checked executable representations".into());
        };
        Ok(body.emit(block, expected, instruction))
    }

    fn may_retag_word(&mut self, from: Ty, to: Ty) -> StageResult<bool> {
        fn compatible(
            program: &Program,
            from: Ty,
            to: Ty,
            work: &mut TypeWorkBudget,
        ) -> StageResult<bool> {
            work.charge(1).map_err(|()| Failure::Resource)?;
            if from == to {
                return Ok(true);
            }
            if (from == ERASED && program.word_value(to))
                || (to == ERASED && program.word_value(from))
            {
                return Ok(true);
            }
            if let (
                Repr::Closure {
                    domain: a,
                    result: b,
                },
                Repr::Closure {
                    domain: x,
                    result: y,
                },
            ) = (program.types[from], program.types[to])
            {
                return Ok(compatible(program, a, x, work)? && compatible(program, b, y, work)?);
            }
            let (Repr::Tuple(from), Repr::Tuple(to)) = (&program.types[from], &program.types[to])
            else {
                return Ok(false);
            };
            let from = &program.layouts[*from];
            let to = &program.layouts[*to];
            if !from.tuple || !to.tuple || from.fields.len() != to.fields.len() {
                return Ok(false);
            }
            for (&from, &to) in from.fields.iter().zip(&to.fields) {
                if !compatible(program, from, to, work)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        compatible(&self.program, from, to, self.work)
    }

    fn address_call(
        &self,
        operation: Intrinsic,
        value: Reg,
        ty: Ty,
        body: &mut Function,
        block: BlockId,
    ) -> StageResult<Reg> {
        let instruction = match operation {
            Intrinsic::AddressNull => Instruction::NullAddress,
            Intrinsic::AddressIsNull => Instruction::IsNull(value),
            Intrinsic::AddressEqual => {
                let [left, right] = self.pair_fields(value, body, block)?;
                Instruction::AddressEqual(left, right)
            }
            _ => unreachable!("checked address intrinsic"),
        };
        Ok(body.emit(block, ty, instruction))
    }

    fn native_request(
        &mut self,
        request: &RequestNode,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        // Core has checked the exact interpreted instances and their Scope
        // obligations. Instances of the same scoped symbol share its C ABI.
        let mut matching = self.native.iter().rev().copied().filter(|entry| {
            entry.symbol().operation() == request.operation()
                && entry.effect().effect() == request.effect().effect()
        });
        let entry = matching
            .next()
            .ok_or("native request has no checked entry binding")?;
        let symbol = entry.symbol();
        if matching.any(|other| !std::sync::Arc::ptr_eq(symbol, other.symbol()))
            || (symbol.parameter_ids().is_empty() && entry.effect() != request.effect())
        {
            return Err("native interpretation has inconsistent original symbols".into());
        }
        authenticate_foreign_symbol(symbol, self.core.registry(), self.work).map_err(|error| {
            match error.reason() {
                ForeignAdmissionReason::WorkExhausted | ForeignAdmissionReason::StorageRefused => {
                    Failure::Resource
                }
                _ => Failure::Unsupported("native symbol authority did not authenticate"),
            }
        })?;
        let result = match symbol.result() {
            NativeResult::Address if ty == ADDRESS => NativeReturn::Address,
            NativeResult::Void if ty == UNIT => NativeReturn::Void,
            NativeResult::Scalar(kind) if self.program.types[ty] == Repr::Machine(kind) => {
                NativeReturn::Scalar(kind)
            }
            NativeResult::PointerPair
                if matches!(self.program.types[ty], Repr::Tuple(layout)
                if self.program.layouts[layout].fields == [ADDRESS, ADDRESS]) =>
            {
                NativeReturn::PointerPair
            }
            _ => return Err("native result does not match the checked ABI".into()),
        };
        let name = symbol.symbol().native_name();
        if matches!(
            name,
            "main"
                | "stdin"
                | "stdout"
                | "stderr"
                | "memcpy"
                | "memset"
                | "malloc"
                | "free"
                | "puts"
                | "fputs"
                | "fwrite"
                | "fflush"
                | "fclose"
                | "fprintf"
                | "open_memstream"
                | "printf"
        ) || name.trim_start_matches(".L").starts_with("__ash_s0_")
        {
            return Err("native symbol conflicts with a standalone implementation symbol".into());
        }
        self.pay(name.len())?;
        let import = NativeImport {
            name: name.to_owned(),
            arguments: symbol.arguments().to_vec(),
            result,
        };
        let mut existing = None;
        for (index, declaration) in self.program.imports.iter().enumerate() {
            if declaration.name != name {
                continue;
            }
            if !declaration.same_abi(&import) {
                return Err("native link name has incompatible checked signatures".into());
            }
            if *declaration == import {
                existing = Some(index);
                break;
            }
        }
        let import = existing.unwrap_or_else(|| {
            let index = self.program.imports.len();
            self.program.imports.push(import);
            index
        });

        let operand = self.expr(request.operand(), body, block, locals, depth + 1)?;
        let expected: Vec<_> = symbol
            .arguments()
            .iter()
            .map(|argument| match argument {
                NativeArgument::Address => ADDRESS,
                NativeArgument::Bytes => BYTES,
                NativeArgument::Scalar(kind) => self.machine_type(*kind),
            })
            .collect();
        let operand_type = body.registers[operand];
        let arguments = match expected.as_slice() {
            [] if operand_type == UNIT => Vec::new(),
            [expected] if operand_type == *expected => vec![operand],
            expected => {
                let Repr::Tuple(layout) = self.program.types[operand_type] else {
                    return Err("native operand does not match the checked ABI".into());
                };
                if self.program.layouts[layout].fields != expected {
                    return Err("native operands do not match the checked ABI".into());
                }
                expected
                    .iter()
                    .enumerate()
                    .map(|(index, &ty)| {
                        body.emit(
                            *block,
                            ty,
                            Instruction::Field {
                                record: operand,
                                layout,
                                index,
                            },
                        )
                    })
                    .collect()
            }
        };
        let backing = if result == NativeReturn::PointerPair {
            let Repr::Tuple(layout) = self.program.types[ty] else {
                unreachable!()
            };
            let reserved = Self::reserve(body, block, layout, 3, Reservation::NativePair(import));
            Some((reserved, layout))
        } else {
            None
        };
        Ok(body.emit(
            *block,
            ty,
            Instruction::NativeCall {
                import,
                arguments,
                backing,
            },
        ))
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "pattern paths share the current function and failure target"
    )]
    fn pattern(
        &mut self,
        pattern: &CorePattern,
        value: Reg,
        body: &mut Function,
        block: &mut BlockId,
        failure: BlockId,
        bindings: &mut Locals,
        depth: usize,
    ) -> StageResult<()> {
        self.pay(16)?;
        let ty = self.ty(&pattern.ty)?;
        if depth >= 128 {
            return Err("pattern representation or depth outside the prototype".into());
        }
        match &pattern.kind {
            CorePatternKind::Binder(binder) => {
                let value = self.coerce(value, ty, body, *block)?;
                bindings.insert(binder.id(), value);
            }
            CorePatternKind::Wildcard | CorePatternKind::Unit => {}
            CorePatternKind::Boolean(expected) => {
                let value = self.coerce(value, ty, body, *block)?;
                let success = body.block(None);
                let (yes, no) = if *expected {
                    (success, failure)
                } else {
                    (failure, success)
                };
                body.end(
                    *block,
                    End::Branch {
                        test: value,
                        yes,
                        no,
                    },
                );
                *block = success;
            }
            CorePatternKind::Tuple(fields) => {
                let value = if body.registers[value] == ERASED {
                    self.coerce(value, ty, body, *block)?
                } else {
                    value
                };
                let Repr::Tuple(layout) = self.program.types[body.registers[value]] else {
                    return Err("tuple pattern has no layout".into());
                };
                if self.program.layouts[layout].fields.len() != fields.len() {
                    return Err("tuple pattern has an incompatible layout".into());
                }
                for (index, field) in fields.iter().enumerate() {
                    let ty = self.program.layouts[layout].fields[index];
                    let field_value = body.emit(
                        *block,
                        ty,
                        Instruction::Field {
                            record: value,
                            layout,
                            index,
                        },
                    );
                    self.pattern(
                        field,
                        field_value,
                        body,
                        block,
                        failure,
                        bindings,
                        depth + 1,
                    )?;
                }
            }
            CorePatternKind::Constructor {
                constructor,
                payload,
            } => {
                let value = self.coerce(value, ty, body, *block)?;
                let (layout, tag) = self.constructor(*constructor)?;
                let test = body.emit(*block, BOOL, Instruction::TagIs { record: value, tag });
                let success = body.block(None);
                body.end(
                    *block,
                    End::Branch {
                        test,
                        yes: success,
                        no: failure,
                    },
                );
                *block = success;
                if let Some(payload) = payload {
                    let ty = self.program.layouts[layout].fields[0];
                    let payload_value = body.emit(
                        *block,
                        ty,
                        Instruction::Field {
                            record: value,
                            layout,
                            index: 0,
                        },
                    );
                    self.pattern(
                        payload,
                        payload_value,
                        body,
                        block,
                        failure,
                        bindings,
                        depth + 1,
                    )?;
                }
            }
        }
        Ok(())
    }
}
