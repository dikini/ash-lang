//! Closed scalar lowering for the opt-in LLVM program builder.

use std::{collections::HashMap, fmt::Write};

use crate::{
    core::{
        CorePatternKind, EffectExprKind, NodeId, PureComputation, PureExprKind, PureValue,
        ValidatedEffectProgram,
    },
    resolved::BinderId,
    types::{Type, TypeWorkBudget},
};

#[derive(Debug)]
pub(super) enum Failure {
    Unsupported,
    Resource,
    Invalid,
}

type Result<T> = std::result::Result<T, Failure>;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Scalar {
    Bool,
    Unit,
}

impl Scalar {
    fn from_type(ty: &Type) -> Result<Self> {
        match ty {
            Type::Bool => Ok(Self::Bool),
            Type::Unit => Ok(Self::Unit),
            _ => Err(Failure::Unsupported),
        }
    }
}

struct Expr {
    ty: Scalar,
    kind: ExprKind,
}

enum ExprKind {
    Immediate(u32),
    Read(u32),
    Call {
        function: u32,
        target: usize,
        argument: Box<Expr>,
    },
    Match {
        site: u32,
        input: Box<Expr>,
        arms: Vec<Expr>,
    },
}

struct Definition {
    input: Scalar,
    output: Scalar,
}

struct Lowering<'a> {
    core: &'a ValidatedEffectProgram,
    coordinates: &'a [Option<u32>],
    members: HashMap<BinderId, NodeId>,
    functions: Vec<Definition>,
    selected: HashMap<BinderId, usize>,
    active: Vec<BinderId>,
    code: Vec<Option<Expr>>,
    work: &'a mut TypeWorkBudget,
}

impl Lowering<'_> {
    fn coordinate(&self, id: NodeId) -> Result<u32> {
        self.coordinates
            .get(id.value() as usize)
            .copied()
            .flatten()
            .ok_or(Failure::Invalid)
    }

    fn expr(&mut self, id: NodeId, depth: usize) -> Result<Expr> {
        if depth >= 128 {
            return Err(Failure::Unsupported);
        }
        self.work.charge(48).map_err(|_| Failure::Resource)?;
        let node = self.core.node(id).ok_or(Failure::Invalid)?;
        if !node.effects().is_empty() {
            return Err(Failure::Unsupported);
        }
        let ty = Scalar::from_type(&node.ty)?;
        let kind = match &node.kind {
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Boolean(value))) => {
                ExprKind::Immediate(u32::from(value.value()))
            }
            EffectExprKind::Pure(PureExprKind::Value(PureValue::Unit(_))) => ExprKind::Immediate(2),
            EffectExprKind::Pure(PureExprKind::Variable(_)) => ExprKind::Read(self.coordinate(id)?),
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(call))) => {
                let callee = self.core.node(call.function()).ok_or(Failure::Invalid)?;
                let EffectExprKind::Pure(PureExprKind::Variable(callee)) = &callee.kind else {
                    return Err(Failure::Unsupported);
                };
                let function = self.coordinate(call.function())?;
                let target = self.function(callee.binder(), depth + 1)?;
                let argument = Box::new(self.expr(call.argument(), depth + 1)?);
                ExprKind::Call {
                    function,
                    target,
                    argument,
                }
            }
            EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Match(matcher))) => {
                let site = self.coordinate(id)?;
                let input = Box::new(self.expr(matcher.scrutinee(), depth + 1)?);
                let mut arms = Vec::new();
                arms.try_reserve_exact(matcher.arms().len())
                    .map_err(|_| Failure::Resource)?;
                for arm in matcher.arms() {
                    if !matches!(
                        arm.pattern().kind,
                        CorePatternKind::Unit
                            | CorePatternKind::Boolean(_)
                            | CorePatternKind::Binder(_)
                            | CorePatternKind::Wildcard
                    ) {
                        return Err(Failure::Unsupported);
                    }
                    arms.push(self.expr(arm.body(), depth + 1)?);
                }
                ExprKind::Match { site, input, arms }
            }
            _ => return Err(Failure::Unsupported),
        };
        Ok(Expr { ty, kind })
    }

    fn function(&mut self, binder: BinderId, depth: usize) -> Result<usize> {
        if self.active.contains(&binder) || depth >= 128 {
            return Err(Failure::Unsupported);
        }
        if let Some(&index) = self.selected.get(&binder) {
            return Ok(index);
        }
        let initializer = *self.members.get(&binder).ok_or(Failure::Unsupported)?;
        let expression = self.core.node(initializer).ok_or(Failure::Invalid)?;
        let EffectExprKind::Pure(PureExprKind::Value(PureValue::Function(function))) =
            &expression.kind
        else {
            return Err(Failure::Unsupported);
        };
        let layout = self.core.shared();
        if layout
            .function_capture_binders(initializer)
            .ok_or(Failure::Invalid)?
            .iter()
            .any(|free| !self.members.contains_key(free))
        {
            return Err(Failure::Unsupported);
        }
        let input = Scalar::from_type(function.parameter().ty())?;
        let body = function.body();
        let output = Scalar::from_type(&self.core.node(body).ok_or(Failure::Invalid)?.ty)?;
        let index = self.functions.len();
        self.functions
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.selected
            .try_reserve(1)
            .map_err(|_| Failure::Resource)?;
        self.active.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.code.try_reserve(1).map_err(|_| Failure::Resource)?;
        self.functions.push(Definition { input, output });
        self.selected.insert(binder, index);
        self.code.push(None);
        self.active.push(binder);
        let code = self.expr(body, depth + 1)?;
        self.active.pop();
        self.code[index] = Some(code);
        Ok(index)
    }
}

// Independently check the representation passed to the emitter.
fn verify(expr: &Expr, definitions: &[Definition]) -> Result<()> {
    match &expr.kind {
        ExprKind::Immediate(value) => {
            if (*value < 2 && expr.ty == Scalar::Bool) || (*value == 2 && expr.ty == Scalar::Unit) {
                return Ok(());
            }
            return Err(Failure::Invalid);
        }
        ExprKind::Read(_) => {}
        ExprKind::Call {
            target, argument, ..
        } => {
            let callee = definitions.get(*target).ok_or(Failure::Invalid)?;
            if callee.input != argument.ty || callee.output != expr.ty {
                return Err(Failure::Invalid);
            }
            verify(argument, definitions)?;
        }
        ExprKind::Match { input, arms, .. } => {
            if arms.is_empty() || arms.iter().any(|arm| arm.ty != expr.ty) {
                return Err(Failure::Invalid);
            }
            verify(input, definitions)?;
            for arm in arms {
                verify(arm, definitions)?;
            }
        }
    }
    Ok(())
}

pub(super) fn compile(
    core: &ValidatedEffectProgram,
    coordinates: &[Option<u32>],
    work: &mut TypeWorkBudget,
) -> Result<String> {
    if !core.scope_nominals().is_empty() {
        return Err(Failure::Unsupported);
    }
    let mut root = core.root();
    let mut members = HashMap::new();
    while let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(
        group,
    ))) = &core.node(root).ok_or(Failure::Invalid)?.kind
    {
        work.charge(group.members().len().saturating_add(1))
            .map_err(|_| Failure::Resource)?;
        members
            .try_reserve(group.members().len())
            .map_err(|_| Failure::Resource)?;
        for member in group.members() {
            let expr = core.node(member.initializer()).ok_or(Failure::Invalid)?;
            if !matches!(
                expr.kind,
                EffectExprKind::Pure(PureExprKind::Value(
                    PureValue::Function(_) | PureValue::Intrinsic(_)
                ))
            ) {
                return Err(Failure::Unsupported);
            }
            members.insert(member.binder().id(), member.initializer());
        }
        root = group.body();
    }
    let mut lower = Lowering {
        core,
        coordinates,
        members,
        functions: Vec::new(),
        selected: HashMap::new(),
        active: Vec::new(),
        code: Vec::new(),
        work,
    };
    let entry = lower.expr(root, 0)?;
    if entry.ty != Scalar::Bool {
        return Err(Failure::Unsupported);
    }
    verify(&entry, &lower.functions)?;
    let mut output = String::from("target triple = \"x86_64-unknown-linux-gnu\"\n\n");
    for (index, expr) in lower.code.iter().enumerate() {
        let expr = expr.as_ref().ok_or(Failure::Invalid)?;
        if expr.ty != lower.functions[index].output {
            return Err(Failure::Invalid);
        }
        verify(expr, &lower.functions)?;
        emit(
            &mut output,
            &format!("ash_llvm_fn_{index}"),
            "internal ",
            expr,
        );
    }
    emit(&mut output, "ash_llvm_entry", "", &entry);
    lower
        .work
        .charge(output.len())
        .map_err(|_| Failure::Resource)?;
    Ok(output)
}

fn emit(output: &mut String, name: &str, linkage: &str, expr: &Expr) {
    writeln!(
        output,
        "define {linkage}i32 @{name}(ptr %ctx, ptr %step) {{\nentry:"
    )
    .unwrap();
    let mut emitter = Emitter { output, next: 0 };
    let result = emitter.expr(expr);
    writeln!(
        emitter.output,
        "  ret i32 {result}\nfailed:\n  ret i32 -1\n}}\n"
    )
    .unwrap();
}

struct Emitter<'a> {
    output: &'a mut String,
    next: usize,
}

impl Emitter<'_> {
    fn fresh(&mut self) -> usize {
        let result = self.next;
        self.next += 1;
        result
    }

    fn checked(&mut self, call: &str) -> String {
        let id = self.fresh();
        writeln!(self.output, "  %v{id} = {call}\n  %ok{id} = icmp ne i32 %v{id}, -1\n  br i1 %ok{id}, label %ok_{id}, label %failed\nok_{id}:").unwrap();
        format!("%v{id}")
    }

    fn step(&mut self, op: u32, site: u32, arg: &str) -> String {
        self.checked(&format!(
            "call i32 %step(ptr %ctx, i32 {op}, i32 {site}, i32 {arg})"
        ))
    }

    fn expr(&mut self, expr: &Expr) -> String {
        match &expr.kind {
            ExprKind::Immediate(value) => value.to_string(),
            ExprKind::Read(site) => self.step(0, *site, "0"),
            ExprKind::Call {
                function,
                target,
                argument,
            } => {
                self.step(1, *function, "0");
                let arg = self.expr(argument);
                self.step(2, 0, &arg);
                let answer = self.checked(&format!(
                    "call i32 @ash_llvm_fn_{target}(ptr %ctx, ptr %step)"
                ));
                self.step(3, 0, "0");
                answer
            }
            ExprKind::Match { site, input, arms } => {
                let input = self.expr(input);
                let choice = self.step(4, *site, &input);
                let id = self.fresh();
                writeln!(self.output, "  switch i32 {choice}, label %failed [").unwrap();
                for index in 0..arms.len() {
                    writeln!(self.output, "    i32 {index}, label %arm_{id}_{index}").unwrap();
                }
                self.output.push_str("  ]\n");
                let mut incoming = Vec::new();
                for (index, arm) in arms.iter().enumerate() {
                    writeln!(self.output, "arm_{id}_{index}:").unwrap();
                    let answer = self.expr(arm);
                    self.step(3, 0, "0");
                    writeln!(
                        self.output,
                        "  br label %end_{id}_{index}\nend_{id}_{index}:\n  br label %join_{id}"
                    )
                    .unwrap();
                    incoming.push(format!("[ {answer}, %end_{id}_{index} ]"));
                }
                writeln!(
                    self.output,
                    "join_{id}:\n  %match{id} = phi i32 {}",
                    incoming.join(", ")
                )
                .unwrap();
                format!("%match{id}")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        build::{__run_private_llvm_image, runtime_fingerprint},
        driver::{RunConfiguration, compile_path},
        eval::{ResourceFailureCause, RuntimeFailure, machine_test_hooks, run_llvm_effect},
        module::ModuleRoots,
    };

    #[test]
    fn llvm_startup_refusals_precede_the_compiled_entry() {
        let fingerprint = runtime_fingerprint();
        assert!(
            __run_private_llvm_image(&fingerprint, b"malformed image", b"", |_| {
                panic!("a malformed startup image ran native code")
            })
            .is_err()
        );

        let path =
            std::env::temp_dir().join(format!("ash-llvm-startup-{}.ash", std::process::id()));
        std::fs::write(&path, "main : Unit -> Bool\nmain () = true\n").unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: path.clone(),
            roots: ModuleRoots::empty(),
        });
        std::fs::remove_file(path).unwrap();
        let compiled = compiled.unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        machine_test_hooks::FAIL_CONTROL_RESERVATION
            .set(Some(ResourceFailureCause::AllocatorRefused));
        let failure =
            run_llvm_effect(core, |_| panic!("refused startup ran native code")).unwrap_err();
        let RuntimeFailure::Report(report) = failure else {
            panic!("{failure:?}")
        };
        assert_eq!(
            report.primary.resource().unwrap().cause,
            ResourceFailureCause::AllocatorRefused
        );
    }
}
