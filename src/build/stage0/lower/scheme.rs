//! Keep ordinary prerequisite computations at type instantiation.

use super::super::ir::{BlockId, End, Function, Instruction, Invoke, Repr, StageResult, Ty, UNIT};
use super::{Locals, Lowering, NodeId, Reg};

impl Lowering<'_> {
    pub(super) fn instantiate(&self, value: Reg, body: &mut Function, block: &mut BlockId) -> Reg {
        let ty = body.registers[value];
        if matches!(self.program.types[ty], Repr::Closure { .. }) {
            body.invoke(block, ty, Invoke::Instantiate(value))
        } else {
            value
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
        result: Ty,
        parent: &mut Function,
        site: &mut BlockId,
        locals: &Locals,
        depth: usize,
    ) -> StageResult<Reg> {
        if !matches!(self.program.types[result], Repr::Closure { .. }) {
            return Err("deferred evidence must produce a callable".into());
        }
        self.program.uses_deferred = true;
        let shared = self.core.shared();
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
        self.pay(captures.len() + self.native_scopes.len())?;
        let key = (id, self.native_scopes.clone(), false);
        let function = if let Some(&function) = self.definitions.get(&key) {
            function
        } else {
            let function = self.code.len();
            self.code.push(None);
            self.definitions.insert(key, function);
            let mut body = Function::new(UNIT, result);
            body.has_captures = !captures.is_empty();
            let mut block = 0;
            let mut locals = Locals::new();
            if !captures.is_empty() {
                let layout = self
                    .program
                    .capture_layout(captures.iter().map(|&(_, ty, _)| ty).collect());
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
            let value = self.lower_as(
                expression,
                result,
                &mut body,
                &mut block,
                &locals,
                depth + 1,
            )?;
            body.end(block, End::Return(value));
            self.code[function] = Some(body);
            function
        };
        let ty = self.intern(Repr::Closure {
            domain: UNIT,
            result,
        });
        let recipe = self.materialize_closure(function, ty, captures, parent, site);
        Ok(parent.emit(*site, result, Instruction::Deferred(recipe)))
    }
}
