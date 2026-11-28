//! Select operands, layouts, and branches from independently checked Core.

use std::collections::HashMap;

use crate::{
    core::{
        CorePattern, CorePatternKind, EffectExprKind, NodeId, PureComputation, PureExprKind,
        PureValue, ValidatedEffectProgram,
    },
    resolved::BinderId,
    types::{ConstructorId, Kind, NominalTypeId, Type, TypeWorkBudget},
};

use super::ir::*;

type Locals = HashMap<BinderId, Reg>;

pub fn lower(core: &ValidatedEffectProgram, work: &mut TypeWorkBudget) -> Result<Program> {
    let mut lower = Lowering {
        core,
        work,
        globals: HashMap::new(),
        code: Vec::new(),
        definitions: HashMap::new(),
        nominals: HashMap::new(),
        program: Program {
            types: vec![Repr::Bool, Repr::Unit, Repr::Storage, Repr::Erased],
            layouts: Vec::new(),
            functions: Vec::new(),
        },
    };
    let mut root = core.root();
    while let PureExprKind::Computation(PureComputation::RecursiveBind(group)) = lower.kind(root)? {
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
    if lower.ty(&core.node(root).ok_or("missing entry")?.ty)? != BOOL {
        return Err("expected a Bool entry result".into());
    }
    lower.code.push(None);
    let mut entry = Function::new(UNIT, BOOL);
    let mut block = 0;
    let result = lower.expr(root, &mut entry, &mut block, &Locals::new(), 0)?;
    entry.end(block, End::Return(result));
    lower.code[0] = Some(entry);
    lower.program.functions = lower
        .code
        .into_iter()
        .map(|body| body.ok_or_else(|| Failure::Unsupported("unfinished function")))
        .collect::<Result<_>>()?;
    Ok(lower.program)
}

struct Lowering<'a> {
    work: &'a mut TypeWorkBudget,
    core: &'a ValidatedEffectProgram,
    globals: HashMap<BinderId, NodeId>,
    code: Vec<Option<Function>>,
    definitions: HashMap<NodeId, FunctionId>,
    nominals: HashMap<NominalTypeId, Ty>,
    program: Program,
}

impl<'a> Lowering<'a> {
    fn pay(&mut self, work: usize) -> Result<()> {
        self.work.charge(work).map_err(|()| Failure::Resource)
    }

    fn kind(&self, id: NodeId) -> Result<&'a PureExprKind> {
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

    fn ty(&mut self, ty: &Type) -> Result<Ty> {
        self.ty_at(ty, 0)
    }

    fn ty_at(&mut self, ty: &Type, depth: usize) -> Result<Ty> {
        self.pay(1)?;
        if depth >= 128 {
            return Err("type depth exceeds standalone lowering capacity".into());
        }
        if let Some(function) = ty.function_view() {
            if function.authority().is_some() {
                return Err("authority-carrying call outside the standalone profile".into());
            }
            let domain = self.ty_at(function.domain(), depth + 1)?;
            let result = self.ty_at(function.value(), depth + 1)?;
            return Ok(self.intern(Repr::Closure { domain, result }));
        }
        match ty.unqualified_shape() {
            Type::Bool => Ok(BOOL),
            Type::Unit => Ok(UNIT),
            Type::Variable(_) => Ok(ERASED),
            Type::Nominal(id) => {
                if let Some(&ty) = self.nominals.get(id) {
                    return Ok(ty);
                }
                let ty = self.program.types.len();
                self.program.types.push(Repr::Nominal);
                self.nominals.insert(*id, ty);
                Ok(ty)
            }
            Type::Tuple(fields) => {
                let fields = fields
                    .iter()
                    .map(|field| self.ty_at(field, depth + 1))
                    .collect::<Result<_>>()?;
                let layout = self.program.layout(None, fields);
                Ok(self.intern(Repr::Tuple(layout)))
            }
            _ => Err("type outside the concrete stage-0 profile".into()),
        }
    }

    fn constructor(&mut self, id: ConstructorId) -> Result<(LayoutId, u8)> {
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
            self.program.layout(Some(tag), fields.into_iter().collect()),
            tag,
        ))
    }

    fn captures(
        &self,
        id: NodeId,
        function: &Function,
        locals: &Locals,
    ) -> Result<Vec<(BinderId, Ty, Reg)>> {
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
        depth: usize,
    ) -> Result<FunctionId> {
        if let Some(&function) = self.definitions.get(&id) {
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
        self.definitions.insert(id, function);
        let mut body = Function::new(domain, result);
        let mut block = 0;
        let mut locals = Locals::from([(node.parameter().id(), 0)]);
        if !captures.is_empty() {
            let layout = self
                .program
                .layout(None, captures.iter().map(|capture| capture.1).collect());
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
        let value = self.expr(node.body(), &mut body, &mut block, &locals, depth + 1)?;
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
    ) -> Result<Reg> {
        let captures = self.captures(id, body, locals)?;
        let function = self.function(id, &captures, depth)?;
        let environment = if captures.is_empty() {
            None
        } else {
            let layout = self
                .program
                .layout(None, captures.iter().map(|capture| capture.1).collect());
            let record = Self::reserve(body, block, layout, captures.len(), false);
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
        nullary: bool,
    ) -> Reg {
        body.invoke(
            block,
            STORAGE,
            Invoke::Reserve {
                layout,
                work,
                nullary,
            },
        )
    }

    fn expr(
        &mut self,
        id: NodeId,
        body: &mut Function,
        block: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> Result<Reg> {
        if depth >= 128 {
            return Err("prototype lowering depth exceeded".into());
        }
        self.pay(32)?;
        let core_ty = &self.core.node(id).ok_or("missing expression")?.ty;
        let ty = self.ty(core_ty)?;
        let nested = |lower: &mut Self, child, body: &mut Function, block: &mut BlockId| {
            lower.expr(child, body, block, locals, depth + 1)
        };
        let value = match self.kind(id)? {
            PureExprKind::Value(PureValue::Boolean(value)) => {
                body.emit(*block, BOOL, Instruction::Bool(value.value()))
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
            PureExprKind::Value(PureValue::Constructor(ctor))
                if matches!(self.program.types[ty], Repr::Nominal) =>
            {
                let (layout, _) = self.constructor(ctor.constructor())?;
                if !self.program.layouts[layout].fields.is_empty() {
                    return Err("nullary constructor has payload".into());
                }
                let record = Self::reserve(body, block, layout, 1, true);
                body.emit(
                    *block,
                    ty,
                    Instruction::Initialize {
                        record,
                        layout,
                        fields: vec![],
                    },
                )
            }
            PureExprKind::Computation(PureComputation::Apply(call)) => {
                let fun = call.function();
                if let PureExprKind::Value(PureValue::Constructor(ctor)) = self.kind(fun)? {
                    let argument = nested(self, call.argument(), body, block)?;
                    let (layout, _) = self.constructor(ctor.constructor())?;
                    if self.program.layouts[layout].fields != [body.registers[argument]] {
                        return Err("constructor payload representation mismatch".into());
                    }
                    let record = Self::reserve(body, block, layout, 1, false);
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
                    let argument = nested(self, call.argument(), body, block)?;
                    self.call_generic(application, argument, ty, body, block, depth)?
                } else {
                    let direct = if let PureExprKind::Variable(variable) = self.kind(fun)? {
                        self.globals.get(&variable.binder()).copied()
                    } else {
                        None
                    };
                    let callee = if let Some(definition) = direct {
                        if !self.captures(definition, body, locals)?.is_empty() {
                            return Err("direct function needs a runtime capture".into());
                        }
                        Callee::Direct(self.function(definition, &[], depth)?)
                    } else {
                        Callee::Closure(nested(self, fun, body, block)?)
                    };
                    let argument = nested(self, call.argument(), body, block)?;
                    let signature =
                        self.ty(&self.core.node(fun).ok_or("missing call target")?.ty)?;
                    if self.program.types[signature]
                        != (Repr::Closure {
                            domain: body.registers[argument],
                            result: ty,
                        })
                    {
                        return Err("call representation mismatch".into());
                    }
                    body.invoke(block, ty, Invoke::Call { callee, argument })
                }
            }
            PureExprKind::Computation(PureComputation::Tuple(tuple)) => {
                let Repr::Tuple(layout) = self.program.types[ty] else {
                    return Err("tuple has no layout".into());
                };
                // Core prepares the persistent operand slots before its first
                // operand runs, then publishes the filled record afterward.
                let record =
                    Self::reserve(body, block, layout, 2 * tuple.elements().len() + 1, false);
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

    fn call_generic(
        &mut self,
        application: &crate::core::type_ops::TypeApplicationNode,
        mut argument: Reg,
        result: Ty,
        body: &mut Function,
        block: &mut BlockId,
        depth: usize,
    ) -> Result<Reg> {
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
            || scheme
                .parameters()
                .iter()
                .any(|(_, kind)| *kind != Kind::Type)
        {
            return Err(
                "standalone generic calls require first-order value type parameters".into(),
            );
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
        let Repr::Closure {
            domain,
            result: returned,
        } = self.program.types[generic]
        else {
            return Err("generic value is not a concrete callable".into());
        };
        if body.registers[argument] != domain {
            if domain != ERASED || !self.word_compatible(body.registers[argument]) {
                return Err(
                    "generic argument needs an unsupported representation conversion".into(),
                );
            }
            argument = body.emit(*block, ERASED, Instruction::Erase(argument));
        }
        if result != returned && (returned != ERASED || !self.word_compatible(result)) {
            return Err("generic result needs an unsupported representation conversion".into());
        }
        let function = self.function(definition, &[], depth)?;
        let value = body.invoke(
            block,
            returned,
            Invoke::Call {
                callee: Callee::Direct(function),
                argument,
            },
        );
        Ok(if result == returned {
            value
        } else {
            body.emit(*block, result, Instruction::Recover(value))
        })
    }

    fn word_compatible(&self, ty: Ty) -> bool {
        matches!(
            self.program.types[ty],
            Repr::Bool | Repr::Unit | Repr::Tuple(_) | Repr::Nominal
        )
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
    ) -> Result<()> {
        self.pay(16)?;
        let ty = self.ty(&pattern.ty)?;
        if depth >= 128 || body.registers[value] != ty {
            return Err("pattern representation or depth outside the prototype".into());
        }
        match &pattern.kind {
            CorePatternKind::Binder(binder) => {
                bindings.insert(binder.id(), value);
            }
            CorePatternKind::Wildcard | CorePatternKind::Unit => {}
            CorePatternKind::Boolean(expected) => {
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
                let Repr::Tuple(layout) = self.program.types[ty] else {
                    return Err("tuple pattern has no layout".into());
                };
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
