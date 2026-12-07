//! Select operands, layouts, and branches from independently checked Core.

use std::collections::{HashMap, HashSet};

use crate::{
    core::{
        CorePattern, CorePatternKind, EffectExprKind, EffectOperation, LoweredCall, NodeId,
        PureComputation, PureExprKind, PureValue, TupleParameters, ValidatedEffectProgram,
        ValidatedProgram,
        effect::RequestNode,
        packed::{Intrinsic, IntrinsicNode},
    },
    foreign::checked_source::{
        ForeignAdmissionReason, NativeArgument, NativeResult, authenticate_foreign_symbol,
    },
    resolved::{BinderId, ResolvedNominalDeclarationKind},
    types::{
        ConstructorId, NominalTypeId, OperationId, Type, TypeWorkBudget, clone_type_with_budget,
        substitute_type_variables_with,
    },
};

use super::ir::{
    ADDRESS, BOOL, BYTES, BlockId, ERASED, End, Failure, Function, FunctionId, INT, Instruction,
    IntegerLiteral, Invoke, LayoutId, MAX_FIELD_ARGUMENTS, ModuleFunction, ModuleObserver,
    NativeImport, NativeReturn, Program, Reg, Repr, Reservation, STORAGE, STRING, StageResult, Ty,
    UNIT,
};

mod checked_core;
mod expression;
mod integer;
mod layout;
mod machine;
mod observe;
mod packed;
mod recursive;
mod scheme;

use checked_core::{CheckedCore, NodeKind};

type Locals = HashMap<BinderId, Reg>;

#[cfg(test)]
pub fn lower(core: &ValidatedEffectProgram, work: &mut TypeWorkBudget) -> StageResult<Program> {
    let mut program = lower_effect(core, &[], work)?;
    normalize(&mut program, work)?;
    Ok(program)
}

pub fn lower_effect(
    core: &ValidatedEffectProgram,
    quote_guards: &[NodeId],
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    let interpreted = native_interpretations(core, work)?;
    lower_effect_with_modules(core, quote_guards, None, interpreted, work)
}

pub(super) fn native_interpretations(
    core: &ValidatedEffectProgram,
    work: &mut TypeWorkBudget,
) -> StageResult<HashSet<OperationId>> {
    work.charge(core.nodes().len())
        .map_err(|_| Failure::Resource)?;
    let mut interpreted = HashSet::new();
    for node in core.nodes() {
        if let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) = &node.kind {
            let interpretations = boundary.interpretations();
            work.charge(interpretations.len())
                .map_err(|_| Failure::Resource)?;
            interpreted
                .try_reserve(interpretations.len())
                .map_err(|_| Failure::Resource)?;
            interpreted.extend(
                interpretations
                    .iter()
                    .map(|entry| entry.symbol().operation()),
            );
        }
    }
    Ok(interpreted)
}

pub(super) struct ModuleExports<'a> {
    pub symbols: &'a HashMap<BinderId, ModuleFunction>,
    pub observers: &'a HashMap<NominalTypeId, ModuleObserver>,
    pub observer_exports: &'a [NominalTypeId],
    pub source_modules: &'a HashSet<crate::module::ModuleId>,
    pub aliases: &'a HashSet<BinderId>,
    pub foreign: &'a HashMap<OperationId, (usize, super::native_symbols::Target)>,
    pub owner: crate::module::ModuleId,
    pub entry: bool,
}

pub(super) fn lower_module(
    core: &ValidatedEffectProgram,
    quote_guards: &[NodeId],
    module: ModuleExports<'_>,
    interpreted: &HashSet<OperationId>,
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    work.charge(interpreted.len())
        .map_err(|_| Failure::Resource)?;
    lower_effect_with_modules(core, quote_guards, Some(module), interpreted.clone(), work)
}

fn lower_effect_with_modules(
    core: &ValidatedEffectProgram,
    quote_guards: &[NodeId],
    module: Option<ModuleExports<'_>>,
    interpreted: HashSet<OperationId>,
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    lower_checked(
        CheckedCore::Effect(&core.shared()),
        quote_guards,
        interpreted,
        module,
        work,
    )
}

pub fn lower_pure(core: &ValidatedProgram, work: &mut TypeWorkBudget) -> StageResult<Program> {
    lower_checked(
        CheckedCore::Pure(&core.shared()),
        &[],
        HashSet::new(),
        None,
        work,
    )
}

fn lower_checked(
    core: CheckedCore<'_>,
    guards: &[NodeId],
    interpreted: HashSet<OperationId>,
    module: Option<ModuleExports<'_>>,
    work: &mut TypeWorkBudget,
) -> StageResult<Program> {
    work.charge(guards.len()).map_err(|()| Failure::Resource)?;
    let mut quote_guards = HashSet::new();
    quote_guards
        .try_reserve(guards.len())
        .map_err(|_| Failure::Resource)?;
    quote_guards.extend(guards.iter().copied());
    let native_library = module.as_ref().is_some_and(|module| !module.entry);
    let mut program = Program::without_functions(native_library);
    // A module can receive tagged recursive slots from another object, even
    // when it has no local recursive bindings or result observer.
    program.recursive_data = module.is_some();
    let mut lower = Lowering {
        module,
        module_functions: HashMap::new(),
        core,
        quote_guards,
        work,
        globals: HashMap::new(),
        code: Vec::new(),
        pending: Vec::new(),
        definitions: HashMap::new(),
        constructor_functions: HashMap::new(),
        intrinsic_functions: HashMap::new(),
        nominals: HashMap::new(),
        interpreted,
        native_imports: HashMap::new(),
        program,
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
                root = interpret.body();
            }
            _ => break,
        }
    }
    if let Some(module) = &lower.module {
        lower.globals.retain(|binder, _| {
            binder
                .module()
                .is_none_or(|id| id == module.owner || !module.source_modules.contains(&id))
                || module.symbols.contains_key(binder)
                || module.aliases.contains(binder)
        });
    }
    if let Some(module) = &lower.module {
        for (&binder, symbols) in module.symbols {
            if let Some(&definition) = lower.globals.get(&binder) {
                let mut symbols = symbols.clone();
                symbols.imported = binder.module() != Some(module.owner);
                lower.module_functions.insert(definition, symbols);
            }
        }
    }
    let result_source = core.node(root).ok_or("missing entry")?.ty;
    let result_type = if native_library {
        UNIT
    } else {
        lower.ty(result_source)?
    };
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
    ) && !(lower.module.is_some() && result_type == ERASED)
    {
        return Err("entry result outside the standalone observation profile".into());
    }
    lower.code.push(None);
    let mut entry = Function::new(UNIT, result_type);
    if lower.module.as_ref().is_some_and(|module| module.entry) {
        entry.module = Some(ModuleFunction {
            fast: "__ash_s0_f0".to_owned(),
            push: "__ash_s0_push0".to_owned(),
            imported: false,
        });
    }
    let mut block = 0;
    let result = if native_library {
        entry.emit(0, UNIT, Instruction::Unit)
    } else {
        lower.expression(root, None, &mut entry, &mut block, Locals::new())?
    };
    entry.end(block, End::Return(result));
    lower.code[0] = Some(entry);
    if let Some(module) = &lower.module {
        let mut exports = module
            .symbols
            .keys()
            .filter(|binder| binder.module() == Some(module.owner))
            .copied()
            .collect::<Vec<_>>();
        exports.sort_unstable();
        for binder in exports {
            let definition = *lower.globals.get(&binder).ok_or("missing native export")?;
            lower.function(definition, &[], None)?;
        }
    }
    lower.finish_pending_bodies()?;
    let display = (!native_library
        && !matches!(result_source.unqualified_shape(), Type::Bool | Type::Int))
    .then_some(result_source);
    if lower.module.is_some() || display.is_some() {
        lower.program.display = lower.observe_module(display)?;
    }
    lower.program.helper_namespace =
        super::native_symbols::helper_namespace(&lower.program, lower.work)?;
    lower.program.functions = lower
        .code
        .into_iter()
        .map(|body| body.ok_or(Failure::Unsupported("unfinished function")))
        .collect::<StageResult<_>>()?;
    Ok(lower.program)
}

pub(super) fn normalize(program: &mut Program, work: &mut TypeWorkBudget) -> StageResult<()> {
    super::verify::program(program, work)?;
    if !program.uses_deferred {
        let mut rewritten = false;
        for function in &mut program.functions {
            for block in &mut function.blocks {
                if let Some(End::Invoke {
                    operation: Invoke::Instantiate(value),
                    success,
                    ..
                }) = block.end
                    && matches!(
                        program.types[function.registers[value]],
                        Repr::Closure { .. }
                    )
                {
                    rewritten = true;
                    block.end = Some(End::Jump {
                        block: success,
                        value,
                    });
                }
            }
        }
        if rewritten {
            super::verify::program(program, work)?;
        }
    }
    Ok(())
}

struct PendingBody {
    entry_block: BlockId,
    id: FunctionId,
    source: NodeId,
    body: Function,
    locals: Locals,
    coerce_result: bool,
}

struct Lowering<'a> {
    module: Option<ModuleExports<'a>>,
    module_functions: HashMap<NodeId, ModuleFunction>,
    work: &'a mut TypeWorkBudget,
    core: CheckedCore<'a>,
    quote_guards: HashSet<NodeId>,
    globals: HashMap<BinderId, NodeId>,
    code: Vec<Option<Function>>,
    pending: Vec<PendingBody>,
    definitions: HashMap<(NodeId, bool), FunctionId>,
    constructor_functions: HashMap<ConstructorId, (FunctionId, Ty)>,
    intrinsic_functions: HashMap<NodeId, FunctionId>,
    nominals: HashMap<NominalTypeId, Ty>,
    interpreted: HashSet<OperationId>,
    native_imports: HashMap<OperationId, usize>,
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
            let node = self.core.node(value).ok_or("missing scheme body")?;
            let NodeKind::Pure(kind) = node.kind else {
                return Ok(None);
            };
            match kind {
                PureExprKind::Value(PureValue::Function(_)) | PureExprKind::Variable(_) => {
                    return Ok(Some(value));
                }
                PureExprKind::Value(PureValue::Constructor(_)) => {
                    return Ok(node.ty.function_view().is_some().then_some(value));
                }
                PureExprKind::Computation(PureComputation::TypeApplication(application)) => {
                    let operand = self
                        .core
                        .node(application.function())
                        .ok_or("missing scheme operand")?;
                    let operand = self.ty(operand.ty)?;
                    if matches!(self.program.types[operand], Repr::ValueScheme(_)) {
                        return Ok(None);
                    }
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

    fn constructor_value(&mut self, mut id: NodeId) -> StageResult<Option<ConstructorId>> {
        let mut pending = 0_usize;
        loop {
            self.pay(1)?;
            if self.quote_guards.contains(&id) {
                return Ok(None);
            }
            let node = self.core.node(id).ok_or("missing expression")?;
            match node.kind {
                NodeKind::Pure(PureExprKind::Value(PureValue::Constructor(constructor))) => {
                    return Ok(Some(constructor.constructor()));
                }
                NodeKind::Pure(PureExprKind::Computation(PureComputation::TypeApplication(
                    application,
                ))) => {
                    pending = pending.checked_add(1).ok_or(Failure::Resource)?;
                    id = application.function();
                }
                NodeKind::Pure(PureExprKind::Computation(PureComputation::TypeAbstraction(
                    abstraction,
                ))) if pending > 0 => {
                    // Type-only wrappers around a checked constructor do not
                    // have term captures or execute any prerequisite terms.
                    pending -= 1;
                    id = abstraction.body();
                }
                _ => return Ok(None),
            }
        }
    }

    fn constructor(&mut self, id: ConstructorId) -> StageResult<(LayoutId, u32)> {
        let declaration = self
            .core
            .registry()
            .constructor(id)
            .ok_or("missing constructor declaration")?;
        let tag = id.constructor();
        let owner = self.nominal(declaration.owner);
        let fields = declaration
            .payload
            .as_ref()
            .map(|ty| self.ty(ty))
            .transpose()?;
        Ok((
            self.program
                .layout(false, Some((owner, tag)), fields.into_iter().collect()),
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
        Self::construct_reserved(body, block, ty, layout, payload, site)
    }

    fn construct_reserved(
        body: &mut Function,
        block: &mut BlockId,
        ty: Ty,
        layout: LayoutId,
        payload: Option<Reg>,
        site: Reservation,
    ) -> Reg {
        // The byte lookup test paid for its complete result before inspecting
        // the index. Other constructors charge here.
        let work = usize::from(site != Reservation::ByteLookup);
        let record = Self::reserve(body, block, layout, work, site);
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
        if self
            .module_functions
            .get(&id)
            .is_some_and(|module| module.imported)
        {
            return Ok(Vec::new());
        }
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
    ) -> StageResult<FunctionId> {
        let module = self.module_functions.get(&id).cloned();
        let key = (id, module.is_none() && fields.is_some());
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
        body.module = module;
        if body.module.as_ref().is_some_and(|module| module.imported) {
            if let Repr::Tuple(layout) = self.program.types[domain] {
                body.bind_field_parameters(&self.program.layouts[layout].fields);
            }
            body.blocks.clear();
            self.code[function] = Some(body);
            return Ok(function);
        }
        let mut locals = Locals::from([(node.parameter().id(), 0)]);
        if !captures.is_empty() {
            let layout = self
                .program
                .capture_layout(captures.iter().map(|capture| capture.1).collect());
            body.capture_layout = Some(layout);
            for (index, &(binder, ty)) in captures.iter().enumerate() {
                let field = body.emit(
                    0,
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
        let fields =
            if body.module.is_some() && matches!(self.program.types[domain], Repr::Tuple(_)) {
                self.core
                    .tuple_parameters(node.body(), node.parameter().id())
            } else {
                fields
            };
        let mut entry_block = 0;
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
            if body.module.is_some()
                && let Repr::Tuple(layout) = self.program.types[domain]
            {
                body.bind_field_parameters(&self.program.layouts[layout].fields);
                let record = Self::reserve(
                    &mut body,
                    &mut entry_block,
                    layout,
                    0,
                    Reservation::Ordinary,
                );
                let fields = body.parameters.clone();
                let tuple = body.emit(
                    entry_block,
                    domain,
                    Instruction::Initialize {
                        record,
                        layout,
                        fields,
                    },
                );
                locals.insert(node.parameter().id(), tuple);
            }
            node.body()
        };
        self.schedule_body_at(function, source, body, locals, false, entry_block)?;
        Ok(function)
    }

    fn schedule_body(
        &mut self,
        id: FunctionId,
        source: NodeId,
        body: Function,
        locals: Locals,
        coerce_result: bool,
    ) -> StageResult<()> {
        self.schedule_body_at(id, source, body, locals, coerce_result, 0)
    }

    fn schedule_body_at(
        &mut self,
        id: FunctionId,
        source: NodeId,
        body: Function,
        locals: Locals,
        coerce_result: bool,
        entry_block: BlockId,
    ) -> StageResult<()> {
        self.pay(1)?;
        self.pending.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.pending.push(PendingBody {
            entry_block,
            id,
            source,
            body,
            locals,
            coerce_result,
        });
        Ok(())
    }

    fn finish_pending_bodies(&mut self) -> StageResult<()> {
        while let Some(PendingBody {
            entry_block,
            id,
            source,
            mut body,
            locals,
            coerce_result,
        }) = self.pending.pop()
        {
            let result = body.result;
            let mut block = entry_block;
            let value = self.expression(
                source,
                coerce_result.then_some(result),
                &mut body,
                &mut block,
                locals,
            )?;
            if body.registers[value] != result {
                return Err("function result representation mismatch".into());
            }
            body.end(block, End::Return(value));
            self.code[id] = Some(body);
        }
        Ok(())
    }

    fn closure(
        &mut self,
        id: NodeId,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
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
        let function = self.function(id, &capture_types, fields)?;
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

    fn known_generic(&self, function: NodeId) -> StageResult<Option<NodeId>> {
        let node = self.core.node(function).ok_or("missing generic callable")?;
        let NodeKind::Pure(PureExprKind::Variable(variable)) = node.kind else {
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
        } else if self
            .program
            .compatible_word_view(actual, expected, self.work)?
        {
            Instruction::Retag(value)
        } else {
            return Err("unsupported conversion between checked executable representations".into());
        };
        Ok(body.emit(block, expected, instruction))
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

    fn native_import(&mut self, request: &RequestNode, ty: Ty) -> StageResult<Option<usize>> {
        // Checked closed entries discharge exact request instances. Validation
        // requires every interpretation of an operation to use the same sealed
        // symbol and ABI. A latent request may belong to a callable without any
        // interpretation in the program, so it needs no linker input.
        let operation = request.operation();
        if !self.interpreted.contains(&operation) {
            return Ok(None);
        }
        let symbol = self
            .core
            .registry()
            .native_symbol(operation)
            .ok_or("native operation has no authenticated original symbol")?;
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
            NativeResult::Bytes if ty == BYTES => {
                self.program.uses_packed = true;
                NativeReturn::Bytes
            }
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
        if let Some(&index) = self.native_imports.get(&operation) {
            return Ok(Some(index));
        }
        let name = symbol.symbol().native_name();
        let library = symbol.prepared().name();
        self.pay(name.len() + library.len() + symbol.arguments().len() + 1)?;
        let mut import = NativeImport::from_checked(symbol);
        debug_assert_eq!(result, import.result);
        if let Some(module) = &self.module {
            let (slot, target) = module.foreign.get(&operation).ok_or(Failure::Unsupported(
                "native module request is absent from the executable provider plan",
            ))?;
            import.slot = Some(*slot);
            import.target = target.clone();
        }
        self.native_imports
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.program
            .imports
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        let index = self.program.imports.len();
        self.program.imports.push(import);
        self.native_imports.insert(operation, index);
        Ok(Some(index))
    }

    fn invoke_native(
        &mut self,
        import: usize,
        operand: Reg,
        ty: Ty,
        body: &mut Function,
        block: &mut BlockId,
    ) -> StageResult<Reg> {
        let declaration = &self.program.imports[import];
        let result = declaration.result;
        let arguments = declaration.arguments.clone();
        let expected: Vec<_> = arguments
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
        if result == NativeReturn::Bytes {
            return Ok(body.invoke(block, BYTES, Invoke::NativeBytes { import, arguments }));
        }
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

    fn pattern(
        &mut self,
        pattern: &CorePattern,
        value: Reg,
        body: &mut Function,
        block: &mut BlockId,
        failure: BlockId,
        bindings: &mut Locals,
    ) -> StageResult<()> {
        enum Task<'a> {
            Test(&'a CorePattern, Reg),
            Field {
                pattern: &'a CorePattern,
                record: Reg,
                layout: LayoutId,
                index: usize,
            },
        }

        let mut tasks = Vec::new();
        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        tasks.push(Task::Test(pattern, value));
        while let Some(task) = tasks.pop() {
            let (pattern, value) = match task {
                Task::Test(pattern, value) => (pattern, value),
                Task::Field {
                    pattern,
                    record,
                    layout,
                    index,
                } => {
                    let ty = self.program.layouts[layout].fields[index];
                    let value = body.emit(
                        *block,
                        ty,
                        Instruction::Field {
                            record,
                            layout,
                            index,
                        },
                    );
                    (pattern, value)
                }
            };
            self.pay(16)?;
            let ty = self.ty(&pattern.ty)?;
            match &pattern.kind {
                CorePatternKind::Binder(binder) => {
                    let value = self.coerce(value, ty, body, *block)?;
                    bindings.try_reserve(1).map_err(|_| Failure::Resource)?;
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
                    tasks
                        .try_reserve(fields.len())
                        .map_err(|_| Failure::Resource)?;
                    for (index, field) in fields.iter().enumerate().rev() {
                        tasks.push(Task::Field {
                            pattern: field,
                            record: value,
                            layout,
                            index,
                        });
                    }
                }
                CorePatternKind::Constructor {
                    constructor,
                    payload,
                } => {
                    let value = self.coerce(value, ty, body, *block)?;
                    let (layout, _) = self.constructor(*constructor)?;
                    let test = body.emit(
                        *block,
                        BOOL,
                        Instruction::TagIs {
                            record: value,
                            layout,
                        },
                    );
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
                        tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
                        tasks.push(Task::Field {
                            pattern: payload,
                            record: value,
                            layout,
                            index: 0,
                        });
                    }
                }
            }
        }
        Ok(())
    }
}
