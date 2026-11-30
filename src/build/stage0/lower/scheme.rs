//! Keep ordinary prerequisite computations at type instantiation.

use super::super::ir::{BlockId, Function, Instruction, Invoke, Repr, StageResult, Ty, UNIT};
use super::{Locals, Lowering, NodeId, Reg};

impl Lowering<'_> {
    pub(super) fn instantiate(&self, value: Reg, body: &mut Function, block: &mut BlockId) -> Reg {
        let ty = body.registers[value];
        match self.program.types[ty] {
            Repr::Closure { .. } => body.invoke(block, ty, Invoke::Instantiate(value)),
            Repr::ValueScheme(result) => body.invoke(block, result, Invoke::Instantiate(value)),
            _ => value,
        }
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "create a deferred closure in the enclosing activation"
    )]
    pub(super) fn deferred_scheme(
        &mut self,
        id: NodeId,
        expression: NodeId,
        scheme: Ty,
        parent: &mut Function,
        site: &mut BlockId,
        locals: &Locals,
    ) -> StageResult<Reg> {
        let result = match self.program.types[scheme] {
            Repr::Closure { .. } => scheme,
            Repr::ValueScheme(result) => result,
            _ => return Err("deferred abstraction has no scheme layout".into()),
        };
        self.program.uses_deferred = true;
        let shared = self.core;
        let captures = shared
            .type_abstraction_capture_binders(id)
            .ok_or("missing checked deferred capture layout")?
            .iter()
            .filter(|binder| !self.globals.contains_key(binder))
            .map(|binder| {
                let reg = *locals
                    .get(binder)
                    .ok_or("deferred capture is out of scope")?;
                Ok((*binder, parent.registers[reg], reg))
            })
            .collect::<StageResult<Vec<_>>>()?;
        self.pay(captures.len())?;
        let key = (id, false);
        let function = if let Some(&function) = self.definitions.get(&key) {
            function
        } else {
            let function = self.code.len();
            self.code.push(None);
            self.definitions.insert(key, function);
            let mut body = Function::new(UNIT, result);
            let mut locals = Locals::new();
            if !captures.is_empty() {
                let layout = self
                    .program
                    .capture_layout(captures.iter().map(|&(_, ty, _)| ty).collect());
                body.capture_layout = Some(layout);
                for (index, &(binder, ty, _)) in captures.iter().enumerate() {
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
            self.schedule_body(function, expression, body, locals, true)?;
            function
        };
        let ty = self.intern(Repr::Closure {
            domain: UNIT,
            result,
        });
        let recipe = self.materialize_closure(function, ty, captures, parent, site);
        Ok(parent.emit(*site, scheme, Instruction::Deferred(recipe)))
    }
}
