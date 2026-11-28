//! Build executable display workers from the checked, closed result type.

use std::collections::HashMap;

use crate::{
    resolved::ResolvedNominalDeclarationKind,
    types::{Type, clone_type_with_budget, substitute_type_variables_with},
};

use super::super::ir::{
    DisplayCase, DisplayForm, DisplayNode, Failure, Repr, ResultDisplay, StageResult,
};
use super::Lowering;

impl Lowering<'_> {
    pub(super) fn observe_result(&mut self, ty: &Type) -> StageResult<ResultDisplay> {
        let mut keys = Vec::new();
        let mut nodes = Vec::new();
        let root = self.display_node(ty, true, 0, &mut keys, &mut nodes)?;
        assert_eq!(root, 0);
        Ok(ResultDisplay {
            label: self.core.registry().display_type(ty),
            nodes: nodes
                .into_iter()
                .map(|node| node.expect("sealed display worker"))
                .collect(),
        })
    }

    fn display_node(
        &mut self,
        ty: &Type,
        parentheses: bool,
        depth: usize,
        keys: &mut Vec<(Type, bool)>,
        nodes: &mut Vec<Option<DisplayNode>>,
    ) -> StageResult<usize> {
        self.pay(keys.len() + 1)?;
        if let Some(index) = keys
            .iter()
            .position(|(other, parens)| other == ty && *parens == parentheses)
        {
            return Ok(index);
        }
        if depth >= 128 {
            return Err("nominal result has expanding type recursion".into());
        }
        if let Some(representation) = self.newtype_representation(ty.unqualified_shape())? {
            return self.display_node(&representation, parentheses, depth + 1, keys, nodes);
        }
        let index = keys.len();
        keys.push((
            clone_type_with_budget(ty, self.work).map_err(|()| Failure::Resource)?,
            parentheses,
        ));
        nodes.push(None);
        let repr = self.ty(ty)?;
        let form = match self.program.types[repr] {
            Repr::Bool => DisplayForm::Bool,
            Repr::Unit => DisplayForm::Unit,
            Repr::Int => DisplayForm::Int,
            Repr::Bytes => DisplayForm::Bytes,
            Repr::String => DisplayForm::String,
            Repr::Machine(kind) => DisplayForm::Machine(kind),
            Repr::Address => DisplayForm::Address,
            Repr::Closure { .. } => DisplayForm::Function,
            Repr::Tuple(layout) => {
                let Type::Tuple(fields) = ty.unqualified_shape() else {
                    return Err("nominal result tuple has no checked field types".into());
                };
                let mut children = Vec::new();
                for field in fields {
                    children.push(self.display_node(field, true, depth + 1, keys, nodes)?);
                }
                DisplayForm::Tuple {
                    layout,
                    children,
                    parentheses,
                }
            }
            Repr::Nominal => {
                let mut head = ty.unqualified_shape();
                let mut args = Vec::new();
                while let Type::Application(f, arg) = head {
                    args.push(arg.as_ref());
                    head = f.unqualified_shape();
                }
                let Type::Nominal(id) = head else {
                    return Err("nominal result has no data declaration".into());
                };
                let registry = self.core.registry();
                let declaration = registry
                    .nominal(*id)
                    .ok_or("missing nominal result declaration")?;
                if declaration.declaration_kind != ResolvedNominalDeclarationKind::Data {
                    return Err(
                        "result observation needs an ordinary nominal data declaration".into(),
                    );
                }
                let parameters = registry.nominal_parameters(*id).unwrap_or_default();
                if parameters.len() != args.len() {
                    return Err("result observation needs a closed nominal type".into());
                }
                let mut replacements = HashMap::new();
                for (parameter, arg) in parameters.iter().zip(args.iter().rev()) {
                    let ty =
                        clone_type_with_budget(arg, self.work).map_err(|()| Failure::Resource)?;
                    replacements.insert(parameter.id, ty);
                }
                let mut cases = Vec::new();
                for &constructor in &declaration.constructors {
                    let checked = registry
                        .constructor(constructor)
                        .ok_or("missing display constructor")?;
                    let name = checked.spelling.clone();
                    let (layout, tag) = self.constructor(constructor)?;
                    let payload = if let Some(declared) = &checked.payload {
                        let ty = substitute_type_variables_with(
                            declared,
                            &replacements,
                            |n| self.work.charge(n).map_err(|()| Failure::Resource),
                            || Failure::Resource,
                        )?;
                        let concrete = self.ty(&ty)?;
                        let parentheses = !matches!(self.program.types[concrete], Repr::Tuple(_));
                        let stored = self.program.layouts[layout].fields[0];
                        if !self.may_retag_word(stored, concrete)? {
                            return Err(
                                "constructor result layout cannot be observed at its closed type"
                                    .into(),
                            );
                        }
                        Some(self.display_node(&ty, parentheses, depth + 1, keys, nodes)?)
                    } else {
                        None
                    };
                    cases.push(DisplayCase {
                        layout,
                        tag,
                        name,
                        payload,
                    });
                }
                DisplayForm::Nominal(cases)
            }
            _ => return Err("result field outside the standalone observation profile".into()),
        };
        nodes[index] = Some(DisplayNode { repr, form });
        Ok(index)
    }
}
