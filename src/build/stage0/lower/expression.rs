//! Lower expressions with a worklist whose continuations emit code in source order.

use std::rc::Rc;

use crate::{
    core::{
        CoreMatchArm, MatchNode, Primitive, primitive::PrimitiveNode, type_ops::TypeApplicationNode,
    },
    machine_scalar::MachineOperation,
    resolved::BinderId,
};

use super::super::ir::{Arguments, Callee};
use super::{
    BOOL, BlockId, CheckedCore, EffectOperation, End, Failure, Function, INT, Instruction,
    IntrinsicNode, Invoke, LayoutId, Locals, LoweredCall, Lowering, MAX_FIELD_ARGUMENTS, NodeId,
    NodeKind, PureComputation, PureExprKind, PureValue, Reg, Repr, Reservation, STRING,
    StageResult, Ty, UNIT,
};

type Scope = Rc<Locals>;

enum Task<'a> {
    Visit(NodeId, Scope),
    As(NodeId, Ty, Scope),
    Check(Ty),
    Coerce(Ty),
    Instantiate,
    Integer(Primitive, Ty),
    CheckedI32(MachineOperation, Ty),
    Intrinsic(IntrinsicNode, Ty),
    Construct(Ty, LayoutId),
    Initialize {
        record: Reg,
        layout: LayoutId,
        ty: Ty,
        count: usize,
    },
    Call {
        target: Option<Callee>,
        fields: Option<usize>,
        returned: Ty,
    },
    Unpack(LayoutId),
    NativeCall(Option<usize>, Ty),
    Bind(BinderId, NodeId, Scope),
    Match(&'a MatchNode, Ty, Scope),
    Arm {
        arms: &'a [CoreMatchArm],
        value: Reg,
        join: BlockId,
        ty: Ty,
        locals: Scope,
    },
    ArmResult {
        join: BlockId,
        next: BlockId,
        ty: Ty,
    },
    SetRecursive(Reg),
}

struct Expression<'a, 'body> {
    body: &'body mut Function,
    block: BlockId,
    tasks: Vec<Task<'a>>,
    values: Vec<Reg>,
    unmatched: Option<BlockId>,
}

impl<'a> Lowering<'a> {
    pub(super) fn expression(
        &mut self,
        source: NodeId,
        expected: Option<Ty>,
        body: &mut Function,
        block: &mut BlockId,
        locals: Locals,
    ) -> StageResult<Reg> {
        let mut expression = Expression {
            body,
            block: *block,
            tasks: Vec::new(),
            values: Vec::new(),
            unmatched: None,
        };
        let scope = Rc::new(locals);
        expression.push(match expected {
            Some(ty) => Task::As(source, ty, scope),
            None => Task::Visit(source, scope),
        })?;
        let result = expression.run(self);
        *block = expression.block;
        result
    }
}

impl<'a> Expression<'a, '_> {
    fn push(&mut self, task: Task<'a>) -> StageResult<()> {
        self.tasks.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.tasks.push(task);
        Ok(())
    }

    fn value(&mut self, reg: Reg) -> StageResult<()> {
        self.values.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.values.push(reg);
        Ok(())
    }

    fn take(&mut self) -> Reg {
        self.values.pop().expect("scheduled operand")
    }

    fn emit(&mut self, ty: Ty, instruction: Instruction) -> StageResult<()> {
        let reg = self.body.emit(self.block, ty, instruction);
        self.value(reg)
    }

    fn invoke(&mut self, ty: Ty, operation: Invoke) -> StageResult<()> {
        let reg = self.body.invoke(&mut self.block, ty, operation);
        self.value(reg)
    }

    fn run(&mut self, lower: &mut Lowering<'a>) -> StageResult<Reg> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit(id, locals) => self.visit(lower, id, locals)?,
                Task::As(id, ty, locals) => self.lower_as(lower, id, ty, locals)?,
                Task::Check(ty) => {
                    let result = *self.values.last().expect("scheduled result");
                    if self.body.registers[result] != ty {
                        return Err("expression representation mismatch".into());
                    }
                }
                Task::Coerce(ty) => {
                    let value = self.take();
                    let result = lower.coerce(value, ty, self.body, self.block)?;
                    self.value(result)?;
                }
                Task::Instantiate => {
                    let value = self.take();
                    let result = lower.instantiate(value, self.body, &mut self.block);
                    self.value(result)?;
                }
                Task::Integer(primitive, ty) => {
                    let right = self.take();
                    let left = self.take();
                    if self.body.registers[left] != INT || self.body.registers[right] != INT {
                        return Err("integer operation has an incompatible operand".into());
                    }
                    self.invoke(
                        ty,
                        Invoke::Integer {
                            primitive,
                            left,
                            right,
                        },
                    )?;
                }
                Task::CheckedI32(kernel, ty) => {
                    let right = self.take();
                    let left = self.take();
                    let reg =
                        lower.checked_i32(kernel, left, right, ty, self.body, &mut self.block);
                    self.value(reg)?;
                }
                Task::Intrinsic(intrinsic, ty) => {
                    let value = self.take();
                    let reg =
                        lower.intrinsic_call(intrinsic, value, ty, self.body, &mut self.block)?;
                    self.value(reg)?;
                }
                Task::Construct(ty, layout) => {
                    let payload = self.take();
                    let reg =
                        Lowering::construct(self.body, &mut self.block, ty, layout, Some(payload));
                    self.value(reg)?;
                }
                Task::Initialize {
                    record,
                    layout,
                    ty,
                    count,
                } => {
                    let mut fields = Vec::new();
                    fields
                        .try_reserve_exact(count)
                        .map_err(|_| Failure::Resource)?;
                    fields.extend(self.values.drain(self.values.len() - count..));
                    self.emit(
                        ty,
                        Instruction::Initialize {
                            record,
                            layout,
                            fields,
                        },
                    )?;
                }
                Task::Call {
                    target,
                    fields,
                    returned,
                } => {
                    let arguments = if let Some(arity) = fields {
                        let mut registers = [0; MAX_FIELD_ARGUMENTS];
                        registers[..arity]
                            .copy_from_slice(&self.values[self.values.len() - arity..]);
                        self.values.truncate(self.values.len() - arity);
                        Arguments::Fields { registers, arity }
                    } else {
                        Arguments::Value(self.take())
                    };
                    let callee = target.unwrap_or_else(|| Callee::Closure(self.take()));
                    self.invoke(returned, Invoke::Call { callee, arguments })?;
                }
                Task::Unpack(layout) => {
                    let record = self.take();
                    for (index, &ty) in lower.program.layouts[layout].fields.iter().enumerate() {
                        self.emit(
                            ty,
                            Instruction::Field {
                                record,
                                layout,
                                index,
                            },
                        )?;
                    }
                }
                Task::NativeCall(import, ty) => {
                    let operand = self.take();
                    if let Some(import) = import {
                        let value =
                            lower.invoke_native(import, operand, ty, self.body, &mut self.block)?;
                        self.value(value)?;
                    } else {
                        self.invoke(ty, Invoke::ForeignBindingFailure)?;
                    }
                }
                Task::Bind(binder, body, mut locals) => {
                    let bindings = Self::scope_mut(lower, &mut locals)?;
                    bindings.try_reserve(1).map_err(|_| Failure::Resource)?;
                    bindings.insert(binder, self.take());
                    self.push(Task::Visit(body, locals))?;
                }
                Task::Match(matching, ty, locals) => {
                    let value = self.take();
                    if let [arm] = matching.arms() {
                        let failure = *self.unmatched.get_or_insert_with(|| {
                            let failure = self.body.block(None);
                            self.body.end(failure, End::Unreachable);
                            failure
                        });
                        self.pattern_arm(lower, arm, value, failure, locals)?;
                    } else {
                        let join = self.body.block(Some(ty));
                        self.push(Task::Arm {
                            arms: matching.arms(),
                            value,
                            join,
                            ty,
                            locals,
                        })?;
                    }
                }
                Task::Arm {
                    arms,
                    value,
                    join,
                    ty,
                    locals,
                } => {
                    if let Some((arm, remaining)) = arms.split_first() {
                        let next = self.body.block(None);
                        self.push(Task::Arm {
                            arms: remaining,
                            value,
                            join,
                            ty,
                            locals: locals.clone(),
                        })?;
                        self.push(Task::ArmResult { join, next, ty })?;
                        self.pattern_arm(lower, arm, value, next, locals)?;
                    } else {
                        self.body.end(self.block, End::Unreachable);
                        self.block = join;
                        self.value(self.body.parameter(join))?;
                    }
                }
                Task::ArmResult { join, next, ty } => {
                    let value = self.take();
                    if self.body.registers[value] != ty {
                        return Err("match result representation mismatch".into());
                    }
                    self.body.end(self.block, End::Jump { block: join, value });
                    self.block = next;
                }
                Task::SetRecursive(slot) => {
                    let value = self.take();
                    self.body
                        .emit(self.block, UNIT, Instruction::SetRecursive { slot, value });
                }
            }
        }
        debug_assert_eq!(self.values.len(), 1);
        Ok(self.take())
    }

    fn pattern_arm(
        &mut self,
        lower: &mut Lowering<'a>,
        arm: &CoreMatchArm,
        value: Reg,
        failure: BlockId,
        mut locals: Scope,
    ) -> StageResult<()> {
        let bindings = Self::scope_mut(lower, &mut locals)?;
        lower.pattern(
            arm.pattern(),
            value,
            self.body,
            &mut self.block,
            failure,
            bindings,
        )?;
        self.push(Task::Visit(arm.body(), locals))
    }

    fn scope_mut<'scope>(
        lower: &mut Lowering<'a>,
        scope: &'scope mut Scope,
    ) -> StageResult<&'scope mut Locals> {
        if Rc::get_mut(scope).is_none() {
            lower.pay(scope.len())?;
            let mut copied = Locals::new();
            copied
                .try_reserve(scope.len())
                .map_err(|_| Failure::Resource)?;
            copied.extend(scope.iter().map(|(&binder, &reg)| (binder, reg)));
            *scope = Rc::new(copied);
        }
        Ok(Rc::get_mut(scope).expect("unshared lexical scope"))
    }

    fn integer(&mut self, operation: PrimitiveNode, ty: Ty, locals: Scope) -> StageResult<()> {
        self.push(Task::Integer(operation.primitive(), ty))?;
        self.push(Task::Visit(operation.right(), locals.clone()))?;
        self.push(Task::Visit(operation.left(), locals))
    }

    fn visit(&mut self, lower: &mut Lowering<'a>, id: NodeId, locals: Scope) -> StageResult<()> {
        lower.pay(32)?;
        let node = lower.core.node(id).ok_or("missing expression")?;
        let ty = lower.ty(node.ty)?;
        if lower.quote_guards.contains(&id) {
            return self.invoke(ty, Invoke::ForeignBindingFailure);
        }

        let kind = match node.kind {
            NodeKind::Operation(EffectOperation::Request(request)) => {
                let import = lower.native_import(request, ty)?;
                self.push(Task::NativeCall(import, ty))?;
                return self.push(Task::Visit(request.operand(), locals));
            }
            NodeKind::Operation(EffectOperation::NativeInterpret(interpret)) => {
                return self.push(Task::Visit(interpret.body(), locals));
            }
            NodeKind::Pure(kind) => kind,
        };
        match lower.core.lowered_integer_call(id) {
            Some(LoweredCall::Integer(operation)) => return self.integer(operation, ty, locals),
            Some(LoweredCall::CheckedI32 { kernel, .. }) => {
                let PureExprKind::Computation(PureComputation::Apply(call)) = kind else {
                    return Err("checked arithmetic has no application".into());
                };
                let PureExprKind::Computation(PureComputation::Tuple(tuple)) =
                    lower.kind(call.argument())?
                else {
                    return Err("checked arithmetic has no operands".into());
                };
                let &[left, right] = tuple.elements() else {
                    return Err("checked arithmetic needs two operands".into());
                };
                self.push(Task::CheckedI32(kernel, ty))?;
                self.push(Task::Visit(right, locals.clone()))?;
                return self.push(Task::Visit(left, locals));
            }
            None => {}
        }

        if let Some(constructor) = lower.constructor_value(id)? {
            let reg = if matches!(lower.program.types[ty], Repr::Closure { .. }) {
                let (function, signature) = lower.constructor_function(constructor)?;
                let value = self.body.emit(
                    self.block,
                    signature,
                    Instruction::Closure {
                        function,
                        environment: None,
                    },
                );
                lower.coerce(value, ty, self.body, self.block)?
            } else {
                let (layout, _) = lower.constructor(constructor)?;
                let result = match lower.program.types[ty] {
                    Repr::ValueScheme(result) => result,
                    _ => ty,
                };
                if !matches!(lower.program.types[result], Repr::Nominal)
                    || !lower.program.layouts[layout].fields.is_empty()
                {
                    return Err("constructor type does not match its layout".into());
                }
                let record = Lowering::construct(self.body, &mut self.block, result, layout, None);
                if result == ty {
                    record
                } else {
                    self.body
                        .emit(self.block, ty, Instruction::ConstructorScheme(record))
                }
            };
            return self.value(reg);
        }

        self.push(Task::Check(ty))?;
        match kind {
            PureExprKind::Value(PureValue::Float(literal)) => self.emit(
                ty,
                Instruction::MachineBits(literal.scalar().to_int() as u64),
            ),
            PureExprKind::Value(PureValue::String(literal)) => {
                let source =
                    lower.packed_literal(literal.bytes(), STRING, self.body, self.block)?;
                self.invoke(
                    STRING,
                    Invoke::PackedCopy {
                        source,
                        suffix: None,
                    },
                )
            }
            PureExprKind::Value(PureValue::Intrinsic(intrinsic)) => {
                if !intrinsic.authentic_module() {
                    return Err("intrinsic authority did not authenticate".into());
                }
                let value = lower.intrinsic_callable(id, *intrinsic, ty, self.body, self.block)?;
                self.value(value)
            }
            PureExprKind::Value(PureValue::Boolean(value)) => {
                self.emit(BOOL, Instruction::Bool(value.value()))
            }
            PureExprKind::Value(PureValue::Integer(integer)) => {
                let value = lower.integer_literal(integer.value(), self.body, &mut self.block)?;
                self.value(value)
            }
            PureExprKind::Value(PureValue::Unit(_)) => self.emit(UNIT, Instruction::Unit),
            PureExprKind::Value(PureValue::Function(_)) => {
                let value = lower.closure(id, ty, self.body, &mut self.block, &locals)?;
                self.value(value)
            }
            PureExprKind::Value(PureValue::Constructor(_)) => {
                unreachable!("constructor value lowered above")
            }
            PureExprKind::Variable(variable) => {
                if let Some(&reg) = locals.get(&variable.binder()) {
                    return self.value(reg);
                }
                let id = *lower
                    .globals
                    .get(&variable.binder())
                    .ok_or("unknown checked binding")?;
                if matches!(lower.kind(id)?, PureExprKind::Value(PureValue::Function(_))) {
                    let value = lower.closure(id, ty, self.body, &mut self.block, &locals)?;
                    self.value(value)
                } else {
                    self.push(Task::Visit(id, locals))
                }
            }
            PureExprKind::Computation(computation) => match computation {
                PureComputation::Primitive(operation) => self.integer(*operation, ty, locals),
                PureComputation::TypeAbstraction(scheme) => {
                    if matches!(lower.core, CheckedCore::Pure(_)) {
                        self.push(Task::Visit(scheme.body(), locals))
                    } else if !matches!(lower.program.types[ty], Repr::ValueScheme(_))
                        && let Some(value) = lower.direct_scheme(scheme.body())?
                    {
                        self.push(Task::Coerce(ty))?;
                        self.push(Task::Visit(value, locals))
                    } else {
                        let value = lower.deferred_scheme(
                            id,
                            scheme.body(),
                            ty,
                            self.body,
                            &mut self.block,
                            &locals,
                        )?;
                        self.value(value)
                    }
                }
                PureComputation::TypeApplication(application) => {
                    self.push(Task::Coerce(ty))?;
                    self.push(Task::Instantiate)?;
                    self.push(Task::Visit(application.function(), locals))
                }
                PureComputation::Apply(call) => {
                    self.application(lower, call.function(), call.argument(), ty, locals)
                }
                PureComputation::Tuple(tuple) => {
                    let Repr::Tuple(layout) = lower.program.types[ty] else {
                        return Err("tuple has no layout".into());
                    };
                    self.reserve_tuple(ty, layout, tuple.elements().len())?;
                    for &field in tuple.elements().iter().rev() {
                        self.push(Task::Visit(field, locals.clone()))?;
                    }
                    Ok(())
                }
                PureComputation::Bind(binding) => {
                    self.push(Task::Bind(
                        binding.binder().id(),
                        binding.body(),
                        locals.clone(),
                    ))?;
                    self.push(Task::Visit(binding.initializer(), locals))
                }
                PureComputation::RecursiveBind(group) => {
                    let (locals, pending) =
                        lower.recursive_group(group, self.body, &mut self.block, &locals)?;
                    let locals = Rc::new(locals);
                    self.push(Task::Visit(group.body(), locals.clone()))?;
                    for (slot, ty, initializer) in pending.into_iter().rev() {
                        self.push(Task::SetRecursive(slot))?;
                        self.push(Task::As(initializer, ty, locals.clone()))?;
                    }
                    Ok(())
                }
                PureComputation::LocalNominalScope(scope) => {
                    self.push(Task::Visit(scope.body(), locals))
                }
                PureComputation::NewtypeConversion(conversion) => {
                    self.push(Task::Coerce(ty))?;
                    self.push(Task::Visit(conversion.child(), locals))
                }
                PureComputation::Match(matching) => {
                    self.push(Task::Match(matching, ty, locals.clone()))?;
                    self.push(Task::Visit(matching.scrutinee(), locals))
                }
            },
        }
    }

    fn reserve_tuple(&mut self, ty: Ty, layout: LayoutId, count: usize) -> StageResult<()> {
        // Persistent operand slots are reserved before the first operand runs.
        let record = Lowering::reserve(
            self.body,
            &mut self.block,
            layout,
            2 * count + 1,
            Reservation::Ordinary,
        );
        self.push(Task::Initialize {
            record,
            layout,
            ty,
            count,
        })
    }

    fn lower_as(
        &mut self,
        lower: &mut Lowering<'a>,
        id: NodeId,
        expected: Ty,
        locals: Scope,
    ) -> StageResult<()> {
        let node = lower.core.node(id).ok_or("missing argument")?;
        let actual = lower.ty(node.ty)?;
        if actual != expected
            && let NodeKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                node.kind
            && let Repr::Tuple(layout) = lower.program.types[expected]
        {
            let count = tuple.elements().len();
            let fields = &lower.program.layouts[layout].fields;
            if fields.len() != count {
                return Err("generic tuple argument arity mismatch".into());
            }
            self.reserve_tuple(expected, layout, count)?;
            for (&field, &ty) in tuple.elements().iter().zip(fields).rev() {
                self.push(Task::As(field, ty, locals.clone()))?;
            }
            return Ok(());
        }
        self.push(Task::Coerce(expected))?;
        self.push(Task::Visit(id, locals))
    }

    fn application(
        &mut self,
        lower: &mut Lowering<'a>,
        fun: NodeId,
        argument: NodeId,
        ty: Ty,
        locals: Scope,
    ) -> StageResult<()> {
        if let Some(constructor) = lower.constructor_value(fun)? {
            let (layout, _) = lower.constructor(constructor)?;
            let [payload] = lower.program.layouts[layout].fields.as_slice() else {
                return Err("constructor has no payload".into());
            };
            self.push(Task::Construct(ty, layout))?;
            return self.push(Task::As(argument, *payload, locals));
        }
        let function = lower.core.node(fun).ok_or("missing call target")?;
        if let NodeKind::Pure(PureExprKind::Computation(PureComputation::TypeApplication(
            application,
        ))) = function.kind
        {
            let scheme = lower
                .core
                .node(application.function())
                .ok_or("missing scheme")?;
            let signature = lower.ty(scheme.ty)?;
            if !matches!(lower.program.types[signature], Repr::ValueScheme(_)) {
                return self.generic_call(lower, application, signature, argument, ty, locals);
            }
        }
        let direct = if let NodeKind::Pure(PureExprKind::Variable(variable)) = function.kind {
            lower.globals.get(&variable.binder()).copied()
        } else {
            None
        };
        if let Some(definition) = direct
            && let PureExprKind::Value(PureValue::Intrinsic(intrinsic)) = lower.kind(definition)?
        {
            if !intrinsic.authentic_module() {
                return Err("intrinsic authority did not authenticate".into());
            }
            self.push(Task::Intrinsic(*intrinsic, ty))?;
            return self.push(Task::Visit(argument, locals));
        }
        let signature = lower.ty(function.ty)?;
        let Repr::Closure { domain, result } = lower.program.types[signature] else {
            return Err("call requires executable function type".into());
        };
        if result != ty {
            return Err("call result representation mismatch".into());
        }
        if let Some(definition) = direct
            && matches!(
                lower.kind(definition)?,
                PureExprKind::Value(PureValue::Function(_))
            )
        {
            if !lower.captures(definition, self.body, &locals)?.is_empty() {
                return Err("direct function needs a runtime capture".into());
            }
            self.known_call(lower, definition, argument, signature, false, locals)
        } else {
            self.push(Task::Call {
                target: None,
                fields: None,
                returned: ty,
            })?;
            self.push(Task::As(argument, domain, locals.clone()))?;
            self.push(Task::Visit(fun, locals))
        }
    }

    fn generic_call(
        &mut self,
        lower: &mut Lowering<'a>,
        application: &TypeApplicationNode,
        generic: Ty,
        argument: NodeId,
        result: Ty,
        locals: Scope,
    ) -> StageResult<()> {
        let function = application.function();
        let Repr::Closure {
            domain,
            result: returned,
        } = lower.program.types[generic]
        else {
            return Err("generic value is not a concrete callable".into());
        };
        self.push(Task::Coerce(result))?;
        if let Some(definition) = lower.known_generic(function)? {
            self.known_call(lower, definition, argument, generic, true, locals)
        } else {
            self.push(Task::Call {
                target: None,
                fields: None,
                returned,
            })?;
            self.push(Task::As(argument, domain, locals.clone()))?;
            self.push(Task::Instantiate)?;
            self.push(Task::Visit(function, locals))
        }
    }

    fn known_call(
        &mut self,
        lower: &mut Lowering<'a>,
        definition: NodeId,
        argument: NodeId,
        signature: Ty,
        coerce: bool,
        locals: Scope,
    ) -> StageResult<()> {
        let Repr::Closure {
            domain,
            result: returned,
        } = lower.program.types[signature]
        else {
            return Err("known call has no checked signature".into());
        };
        let callee_type = lower
            .core
            .node(definition)
            .ok_or("missing call definition")?
            .ty;
        if lower.ty(callee_type)? != signature {
            return Err("known call signature does not match the target".into());
        }
        let argument_node = lower.core.node(argument).ok_or("missing call argument")?;
        if !coerce && lower.ty(argument_node.ty)? != domain {
            return Err("call argument representation mismatch".into());
        }
        if lower.module_functions.contains_key(&definition)
            && let Repr::Tuple(layout) = lower.program.types[domain]
        {
            let target = Callee::Direct(lower.function(definition, &[], None)?);
            let fields = &lower.program.layouts[layout].fields;
            self.push(Task::Call {
                target: Some(target),
                fields: Some(fields.len()),
                returned,
            })?;
            if let NodeKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                argument_node.kind
            {
                self.body.invoke(
                    &mut self.block,
                    UNIT,
                    Invoke::PrepareArguments(2 * fields.len() + 1),
                );
                for (&operand, &ty) in tuple.elements().iter().zip(fields).rev() {
                    self.argument(operand, ty, coerce, locals.clone())?;
                }
                return Ok(());
            }
            self.push(Task::Unpack(layout))?;
            return self.argument(argument, domain, coerce, locals);
        }
        if let Repr::Tuple(layout) = lower.program.types[domain]
            && let NodeKind::Pure(PureExprKind::Computation(PureComputation::Tuple(tuple))) =
                argument_node.kind
            && let PureExprKind::Value(PureValue::Function(function)) = lower.kind(definition)?
            && let Some(plan) = lower
                .core
                .tuple_parameters(function.body(), function.parameter().id())
            && plan.arity == tuple.elements().len()
            && (1..=MAX_FIELD_ARGUMENTS).contains(&plan.arity)
        {
            let target = Callee::Direct(lower.function(definition, &[], Some(plan))?);
            let fields = &lower.program.layouts[layout].fields;
            if fields.len() != plan.arity {
                return Err("split call has an incompatible tuple layout".into());
            }
            // Charge the ordered preparation before evaluating any field.
            self.body.invoke(
                &mut self.block,
                UNIT,
                Invoke::PrepareArguments(2 * plan.arity + 1),
            );
            self.push(Task::Call {
                target: Some(target),
                fields: Some(plan.arity),
                returned,
            })?;
            for (&operand, &ty) in tuple.elements().iter().zip(fields).rev() {
                self.argument(operand, ty, coerce, locals.clone())?;
            }
            return Ok(());
        }
        let target = Callee::Direct(lower.function(definition, &[], None)?);
        self.push(Task::Call {
            target: Some(target),
            fields: None,
            returned,
        })?;
        self.argument(argument, domain, coerce, locals)
    }

    fn argument(
        &mut self,
        argument: NodeId,
        ty: Ty,
        coerce: bool,
        locals: Scope,
    ) -> StageResult<()> {
        if coerce {
            self.push(Task::As(argument, ty, locals))
        } else {
            self.push(Task::Check(ty))?;
            self.push(Task::Visit(argument, locals))
        }
    }
}
