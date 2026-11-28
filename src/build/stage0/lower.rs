//! Select operands, layouts, and branches from independently checked Core.

use std::collections::HashMap;

use crate::{
    core::{
        CorePattern, CorePatternKind, EffectExprKind, EffectOperation, LoweredCall, NodeId,
        PureComputation, PureExprKind, PureValue, TupleParameters, ValidatedEffectProgram,
        effect::{NativeInterpretation, RequestNode},
        packed::Intrinsic,
        primitive::PrimitiveNode,
    },
    foreign::checked_source::{
        ForeignAdmissionReason, NativeArgument, NativeResult, authenticate_foreign_symbol,
    },
    resolved::{BinderId, ResolvedNominalDeclarationKind, is_builtin_address},
    types::{ConstructorId, Kind, NominalTypeId, Type, TypeWorkBudget},
};

use super::ir::{
    ADDRESS, Arguments, BOOL, BlockId, Callee, ERASED, End, Failure, Function, FunctionId, INT,
    Instruction, IntegerLiteral, Invoke, LayoutId, MAX_FIELD_ARGUMENTS, NativeImport, NativeReturn,
    Program, Reg, Repr, Reservation, STORAGE, StageResult, Ty, UNIT,
};

mod observe;

type Locals = HashMap<BinderId, Reg>;

pub fn lower(core: &ValidatedEffectProgram, work: &mut TypeWorkBudget) -> StageResult<Program> {
    let mut lower = Lowering {
        core,
        work,
        globals: HashMap::new(),
        code: Vec::new(),
        definitions: HashMap::new(),
        nominals: HashMap::new(),
        native: Vec::new(),
        native_scopes: Vec::new(),
        tuple_word_transport: false,
        callable_type_argument: false,
        program: Program {
            types: vec![
                Repr::Bool,
                Repr::Unit,
                Repr::Storage,
                Repr::Erased,
                Repr::Address,
                Repr::Int,
            ],
            layouts: Vec::new(),
            functions: Vec::new(),
            imports: Vec::new(),
            display: None,
            uses_integers: false,
            integer_literals: Vec::new(),
        },
    };
    let mut root = core.root();
    loop {
        match &core.node(root).ok_or("missing entry")?.kind {
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
                group,
            ))) => {
                lower.pay(group.members().len())?;
                for member in group.members() {
                    let id = member.initializer();
                    if !matches!(
                        lower.kind(id)?,
                        PureExprKind::Value(PureValue::Function(_) | PureValue::Intrinsic(_))
                            | PureExprKind::Computation(PureComputation::TypeAbstraction(_))
                    ) {
                        return Err("unsupported recursive initializer".into());
                    }
                    lower.globals.insert(member.binder().id(), id);
                }
                root = group.body();
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(interpret)) => {
                lower.pay(interpret.interpretations().len())?;
                lower.native.extend(interpret.interpretations());
                lower.native_scopes.push(root);
                root = interpret.body();
            }
            _ => break,
        }
    }
    let result_source = &core.node(root).ok_or("missing entry")?.ty;
    let result_type = lower.ty(result_source)?;
    if !matches!(
        lower.program.types[result_type],
        Repr::Bool | Repr::Int | Repr::Nominal | Repr::Tuple(_) | Repr::Unit
    ) {
        return Err("entry result outside the standalone observation profile".into());
    }
    lower.code.push(None);
    let mut entry = Function::new(UNIT, result_type);
    let mut block = 0;
    let result = lower.expr(root, &mut entry, &mut block, &Locals::new(), 0)?;
    entry.end(block, End::Return(result));
    lower.code[0] = Some(entry);
    if !matches!(result_type, BOOL | INT) {
        lower.program.display = Some(lower.observe_result(result_source)?);
    }
    if lower.tuple_word_transport && lower.callable_type_argument {
        return Err("opaque tuple transport requires word-sized type arguments".into());
    }
    lower.program.functions = lower
        .code
        .into_iter()
        .map(|body| body.ok_or(Failure::Unsupported("unfinished function")))
        .collect::<StageResult<_>>()?;
    Ok(lower.program)
}

struct Lowering<'a> {
    work: &'a mut TypeWorkBudget,
    core: &'a ValidatedEffectProgram,
    globals: HashMap<BinderId, NodeId>,
    code: Vec<Option<Function>>,
    definitions: HashMap<(NodeId, Vec<NodeId>, bool), FunctionId>,
    nominals: HashMap<NominalTypeId, Ty>,
    native: Vec<&'a NativeInterpretation>,
    native_scopes: Vec<NodeId>,
    tuple_word_transport: bool,
    callable_type_argument: bool,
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
        if let EffectExprKind::Pure(kind) = &node.kind {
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
            Type::Int => {
                self.program.uses_integers = true;
                Ok(INT)
            }
            Type::Variable(_) => Ok(ERASED),
            Type::Nominal(id) => Ok(self.nominal(*id)),
            Type::Application(_, _)
                if shape.outer_nominal().is_some_and(|id| {
                    self.core.registry().nominal(id).is_some_and(|decl| {
                        decl.declaration_kind == ResolvedNominalDeclarationKind::Data
                            && self.core.registry().nominal_parameters(id).is_some_and(
                                |parameters| {
                                    parameters
                                        .iter()
                                        .all(|parameter| parameter.kind == Kind::Type)
                                },
                            )
                    })
                }) =>
            {
                self.check_type_argument_shapes(shape, depth + 1)?;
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

    // A Type parameter has one word in tuples formed by generic code. A
    // concrete callable takes two words, so expanded applications cannot
    // coexist with unchecked opaque tuple round trips. Ordinary programs
    // without tuple erasure retain their existing typed representations.
    fn check_type_argument_shapes(&mut self, ty: &Type, depth: usize) -> StageResult<()> {
        self.pay(1)?;
        if depth >= 128 {
            self.callable_type_argument = true;
            return Ok(());
        }
        match ty.unqualified_shape() {
            Type::Application(head, argument) => {
                self.callable_type_argument |= argument.function_view().is_some();
                self.check_type_argument_shapes(head, depth + 1)?;
                self.check_type_argument_shapes(argument, depth + 1)?;
            }
            Type::Tuple(fields) => {
                for field in fields {
                    self.check_type_argument_shapes(field, depth + 1)?;
                }
            }
            _ => {
                if let Some(function) = ty.function_view() {
                    self.check_type_argument_shapes(function.domain(), depth + 1)?;
                    self.check_type_argument_shapes(function.value(), depth + 1)?;
                }
            }
        }
        Ok(())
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

    fn captures(
        &self,
        id: NodeId,
        function: &Function,
        locals: &Locals,
    ) -> StageResult<Vec<(BinderId, Ty, Reg)>> {
        self.core
            .shared()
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
        captures: &[(BinderId, Ty, Reg)],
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
        let ty = self.ty(&self.core.node(id).ok_or("missing function node")?.ty)?;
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
            let layout = self.program.layout(
                false,
                None,
                captures.iter().map(|capture| capture.1).collect(),
            );
            for (index, &(binder, ty, _)) in captures.iter().enumerate() {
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
            .shared()
            .tuple_parameters(source.body(), source.parameter().id())
            .filter(|plan| (1..=MAX_FIELD_ARGUMENTS).contains(&plan.arity));
        let function = self.function(id, &captures, fields, depth)?;
        let environment = if captures.is_empty() {
            None
        } else {
            let layout = self.program.layout(
                false,
                None,
                captures.iter().map(|capture| capture.1).collect(),
            );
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
        Ok(body.emit(
            *block,
            ty,
            Instruction::Closure {
                function,
                environment,
            },
        ))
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
        let core_ty = &self.core.node(id).ok_or("missing expression")?.ty;
        let ty = self.ty(core_ty)?;
        let nested = |lower: &mut Self, child, body: &mut Function, block: &mut BlockId| {
            lower.expr(child, body, block, locals, depth + 1)
        };
        match &self.core.node(id).ok_or("missing expression")?.kind {
            EffectExprKind::Operation(EffectOperation::Request(request)) => {
                return self.native_request(request, ty, body, block, locals, depth);
            }
            EffectExprKind::Operation(EffectOperation::NativeInterpret(interpret)) => {
                self.pay(interpret.interpretations().len())?;
                let previous = self.native.len();
                self.native.extend(interpret.interpretations());
                self.native_scopes.push(id);
                let value = nested(self, interpret.body(), body, block);
                self.native_scopes.pop();
                self.native.truncate(previous);
                return value;
            }
            EffectExprKind::Pure(_) => {}
        }
        if let Some(LoweredCall::Integer(operation)) = self.core.shared().lowered_integer_call(id) {
            return self.integer(operation, ty, body, block, locals, depth);
        }
        if matches!(self.program.types[ty], Repr::Nominal)
            && let Some(constructor) = self.constructor_value(id)?
        {
            let (layout, _) = self.constructor(constructor)?;
            if !self.program.layouts[layout].fields.is_empty() {
                return Err("nullary constructor has payload".into());
            }
            let record = Self::reserve(body, block, layout, 1, Reservation::Nullary);
            return Ok(body.emit(
                *block,
                ty,
                Instruction::Initialize {
                    record,
                    layout,
                    fields: vec![],
                },
            ));
        }
        let value = match self.kind(id)? {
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
                    self.closure(id, ty, body, block, locals, depth)?
                }
            }
            PureExprKind::Value(PureValue::Function(_)) => {
                self.closure(id, ty, body, block, locals, depth)?
            }
            PureExprKind::Computation(PureComputation::TypeApplication(application)) => {
                let (definition, generic) = self.generic_function(application, body)?;
                let value = self.closure(definition, generic, body, block, locals, depth)?;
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
                    let record = Self::reserve(body, block, layout, 1, Reservation::Ordinary);
                    body.emit(
                        *block,
                        ty,
                        Instruction::Initialize {
                            record,
                            layout,
                            fields: vec![argument],
                        },
                    )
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
                            Intrinsic::AddressIsNull
                                if ty == BOOL && body.registers[value] == ADDRESS =>
                            {
                                Ok(body.emit(*block, BOOL, Instruction::IsNull(value)))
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
                            _ => Err("intrinsic outside the standalone profile".into()),
                        };
                    }
                    let signature =
                        self.ty(&self.core.node(fun).ok_or("missing call target")?.ty)?;
                    let Repr::Closure { domain, result } = self.program.types[signature] else {
                        return Err("call requires executable function type".into());
                    };
                    if result != ty {
                        return Err("call result representation mismatch".into());
                    }
                    let (callee, arguments) = if let Some(definition) = direct {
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
                        let argument = nested(self, call.argument(), body, block)?;
                        if body.registers[argument] != domain {
                            return Err("call argument representation mismatch".into());
                        }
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
            PureExprKind::Computation(PureComputation::LocalNominalScope(scope)) => {
                nested(self, scope.body(), body, block)?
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
        let (definition, generic) = self.generic_function(application, body)?;
        let Repr::Closure {
            result: returned, ..
        } = self.program.types[generic]
        else {
            return Err("generic value is not a concrete callable".into());
        };
        let (callee, arguments) = self.known_call(
            definition, argument, generic, true, body, block, locals, depth,
        )?;
        let value = body.invoke(block, returned, Invoke::Call { callee, arguments });
        self.coerce(value, result, body, *block)
    }

    fn generic_function(
        &mut self,
        application: &crate::core::type_ops::TypeApplicationNode,
        body: &Function,
    ) -> StageResult<(NodeId, Ty)> {
        let PureExprKind::Variable(variable) = self.kind(application.function())? else {
            return Err("standalone type applications need a known function".into());
        };
        let abstraction = *self
            .globals
            .get(&variable.binder())
            .ok_or("type application requires a global scheme")?;
        let PureExprKind::Computation(PureComputation::TypeAbstraction(scheme)) =
            self.kind(abstraction)?
        else {
            return Err("type application has no checked abstraction".into());
        };
        if !application.row_arguments().is_empty()
            || scheme.parameters().iter().any(|(_, kind)| {
                *kind != Kind::Type && (self.native.is_empty() || *kind != Kind::Scope)
            })
        {
            return Err("standalone generic calls require first-order type parameters".into());
        }
        for (argument, (_, kind)) in application.arguments().iter().zip(scheme.parameters()) {
            if *kind == Kind::Type {
                self.callable_type_argument |= argument.function_view().is_some();
                self.check_type_argument_shapes(argument, 0)?;
            }
        }
        let definition = scheme.body();
        if !self.captures(definition, body, &Locals::new())?.is_empty() {
            return Err("generic function needs a dynamic environment".into());
        }
        let generic = self.ty(&self
            .core
            .node(definition)
            .ok_or("missing generic function")?
            .ty)?;
        Ok((definition, generic))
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
        if !coerce_fields && self.ty(&argument_node.ty)? != domain {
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
            && let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                &argument_node.kind
            && let PureExprKind::Value(PureValue::Function(function)) = self.kind(definition)?
            && let Some(plan) = self
                .core
                .shared()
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
        let actual = self.ty(&self.core.node(id).ok_or("missing argument")?.ty)?;
        if actual != expected
            && let Some(node) = self.core.node(id)
            && let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                &node.kind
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
            self.tuple_word_transport |= matches!(self.program.types[actual], Repr::Tuple(_));
            Instruction::Erase(value)
        } else if actual == ERASED && self.program.word_value(expected) {
            self.tuple_word_transport |= matches!(self.program.types[expected], Repr::Tuple(_));
            Instruction::Recover(value)
        } else if let (
            Repr::Closure {
                domain: a,
                result: b,
            },
            Repr::Closure {
                domain: x,
                result: y,
            },
        ) = (self.program.types[actual], self.program.types[expected])
            && self.program.word_callable(a, b)
            && self.program.word_callable(x, y)
            && self.may_retag_word(a, x)?
            && self.may_retag_word(b, y)?
        {
            Instruction::CoerceClosure(value)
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
            tuple_word_transport: &mut bool,
        ) -> StageResult<bool> {
            work.charge(1).map_err(|()| Failure::Resource)?;
            if from == to {
                return Ok(true);
            }
            if (from == ERASED && program.word_value(to))
                || (to == ERASED && program.word_value(from))
            {
                *tuple_word_transport |= matches!(program.types[from], Repr::Tuple(_))
                    || matches!(program.types[to], Repr::Tuple(_));
                return Ok(true);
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
                if !compatible(program, from, to, work, tuple_word_transport)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        compatible(
            &self.program,
            from,
            to,
            self.work,
            &mut self.tuple_word_transport,
        )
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
        if symbol
            .arguments()
            .iter()
            .any(|argument| *argument != NativeArgument::Address)
        {
            return Err("standalone native calls accept address arguments".into());
        }
        let result = match symbol.result() {
            NativeResult::Address if ty == ADDRESS => NativeReturn::Address,
            NativeResult::Void if ty == UNIT => NativeReturn::Void,
            NativeResult::PointerPair
                if matches!(self.program.types[ty], Repr::Tuple(layout)
                if self.program.layouts[layout].fields == [ADDRESS, ADDRESS]) =>
            {
                NativeReturn::PointerPair
            }
            _ => return Err("native result is outside the standalone address ABI".into()),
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
            arguments: symbol.arguments().len(),
            result,
        };
        let import = if let Some(index) = self
            .program
            .imports
            .iter()
            .position(|other| other.name == name)
        {
            if self.program.imports[index] != import {
                return Err("native link name has incompatible checked signatures".into());
            }
            index
        } else {
            let index = self.program.imports.len();
            self.program.imports.push(import);
            index
        };

        let operand = self.expr(request.operand(), body, block, locals, depth + 1)?;
        let arguments = match (
            self.program.imports[import].arguments,
            body.registers[operand],
        ) {
            (0, UNIT) => Vec::new(),
            (1, ADDRESS) => vec![operand],
            (count, ty)
                if matches!(self.program.types[ty], Repr::Tuple(layout)
                if self.program.layouts[layout].fields.len() == count
                    && self.program.layouts[layout].fields.iter().all(|&field| field == ADDRESS)) =>
            {
                let Repr::Tuple(layout) = self.program.types[ty] else {
                    unreachable!()
                };
                (0..count)
                    .map(|index| {
                        body.emit(
                            *block,
                            ADDRESS,
                            Instruction::Field {
                                record: operand,
                                layout,
                                index,
                            },
                        )
                    })
                    .collect()
            }
            _ => return Err("native operand does not match the checked address ABI".into()),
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
