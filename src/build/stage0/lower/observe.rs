//! Compile checked result types to parameterized display workers with bounded specialization.

use std::collections::{HashMap, HashSet};

use crate::{
    resolved::ResolvedNominalDeclarationKind,
    types::{
        Kind, NominalTypeId, Type, TypeStructureNode, TypeVariableId, clone_type_with_budget,
        substitute_type_variables_with, visit_type_structure_with_budget,
    },
};

use super::super::ir::{
    DisplayCase, DisplayForm, DisplayNode, ERASED, Failure, Repr, ResultDisplay, StageResult, Ty,
};
use super::Lowering;

// First-order parameters are supplied at observation. A type constructor of
// higher kind still specializes its consumer, independently of those arguments.
type WorkerKey = (NominalTypeId, Vec<(TypeVariableId, Type)>, usize);

#[derive(Default)]
struct DisplayGraph {
    nodes: Vec<Option<DisplayNode>>,
    workers: HashMap<WorkerKey, usize>,
    pending: Vec<(WorkerKey, usize, Ty)>,
}

impl DisplayGraph {
    fn node(&mut self, repr: Ty, form: DisplayForm) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Some(DisplayNode { repr, form }));
        id
    }
}

impl Lowering<'_> {
    pub(super) fn observe_result(&mut self, ty: &Type) -> StageResult<ResultDisplay> {
        let mut graph = DisplayGraph::default();
        let root = self.display_node(ty, &[], 0, &mut graph)?;
        while let Some(((nominal, substitutions, captures), worker, repr)) = graph.pending.pop() {
            let registry = self.core.registry();
            let declaration = registry
                .nominal(nominal)
                .ok_or("missing nominal result declaration")?;
            let mut parameters = registry
                .nominal_parameters(nominal)
                .unwrap_or_default()
                .iter()
                .filter(|parameter| parameter.kind == Kind::Type)
                .map(|parameter| parameter.id)
                .collect::<Vec<_>>();
            for index in 0..captures {
                parameters.push(observer_capture(index)?);
            }
            let substitutions = substitutions.into_iter().collect::<HashMap<_, _>>();
            let mut cases = Vec::new();
            for &constructor in &declaration.constructors {
                self.pay(1)?;
                let checked = registry
                    .constructor(constructor)
                    .ok_or("missing display constructor")?;
                let (layout, tag) = self.constructor(constructor)?;
                let payload = if let Some(declared) = &checked.payload {
                    if substitutions.is_empty() {
                        Some(self.display_node(declared, &parameters, 0, &mut graph)?)
                    } else {
                        let ty = substitute_type_variables_with(
                            declared,
                            &substitutions,
                            |n| self.work.charge(n).map_err(|()| Failure::Resource),
                            || Failure::Resource,
                        )?;
                        Some(self.display_node(&ty, &parameters, 0, &mut graph)?)
                    }
                } else {
                    None
                };
                cases.push(DisplayCase {
                    layout,
                    tag,
                    name: checked.spelling.clone(),
                    payload,
                });
            }
            graph.nodes[worker] = Some(DisplayNode {
                repr,
                form: DisplayForm::Nominal(cases),
            });
        }
        Ok(ResultDisplay {
            label: self.core.registry().display_type(ty),
            root,
            nodes: graph
                .nodes
                .into_iter()
                .map(|node| node.expect("sealed display worker"))
                .collect(),
        })
    }

    fn display_node(
        &mut self,
        ty: &Type,
        parameters: &[TypeVariableId],
        depth: usize,
        graph: &mut DisplayGraph,
    ) -> StageResult<usize> {
        self.pay(1)?;
        if depth >= 128 {
            return Err("result observation type exceeds preparation depth".into());
        }
        let shape = ty.unqualified_shape();
        if let Type::Variable(variable) = shape {
            let index = parameters
                .iter()
                .position(|candidate| candidate == variable)
                .ok_or("result observation has an unbound type parameter")?;
            return Ok(graph.node(ERASED, DisplayForm::Parameter(index)));
        }
        if let Some(representation) = self.newtype_representation(shape)? {
            return self.display_node(&representation, parameters, depth + 1, graph);
        }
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
                let Type::Tuple(fields) = shape else {
                    return Err("nominal result tuple has no checked field types".into());
                };
                let mut children = Vec::new();
                for field in fields {
                    children.push(self.display_node(field, parameters, depth + 1, graph)?);
                }
                DisplayForm::Tuple { layout, children }
            }
            Repr::Nominal => {
                let mut head = shape;
                let mut args = Vec::new();
                while let Type::Application(f, arg) = head {
                    self.pay(1)?;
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
                let formals = registry.nominal_parameters(*id).unwrap_or_default();
                if formals.len() != args.len() {
                    return Err("result observation needs a closed nominal type".into());
                }
                let mut arguments = Vec::new();
                let mut static_args = Vec::new();
                for (parameter, arg) in formals.iter().zip(args.into_iter().rev()) {
                    if parameter.kind == Kind::Type {
                        arguments.push(self.display_node(arg, parameters, depth + 1, graph)?);
                    } else {
                        let ty = clone_type_with_budget(arg, self.work)
                            .map_err(|()| Failure::Resource)?;
                        static_args.push((parameter.id, ty));
                    }
                }
                // A partially applied higher-kinded argument may close over
                // first-order renderer arguments of this worker. Carry their
                // observers explicitly and key the specialization on the
                // argument recipe with those captures in canonical slots.
                let captures = self.capture_display_arguments(
                    &mut static_args,
                    parameters,
                    &mut arguments,
                    graph,
                )?;
                let key = (*id, static_args, captures);
                let worker = if let Some(&worker) = graph.workers.get(&key) {
                    worker
                } else {
                    let worker = graph.nodes.len();
                    graph.nodes.push(None);
                    let pending_args = key
                        .1
                        .iter()
                        .map(|(var, ty)| {
                            Ok((
                                *var,
                                clone_type_with_budget(ty, self.work)
                                    .map_err(|()| Failure::Resource)?,
                            ))
                        })
                        .collect::<StageResult<_>>()?;
                    graph
                        .pending
                        .push(((key.0, pending_args, key.2), worker, repr));
                    graph.workers.insert(key, worker);
                    worker
                };
                // Recursive workers commonly forward exactly their current
                // arguments. Borrow the existing renderer table in that case.
                if arguments.is_empty()
                    || arguments.iter().enumerate().all(|(index, &node)| {
                        graph.nodes[node].as_ref().is_some_and(|renderer| {
                            matches!(renderer.form, DisplayForm::Parameter(candidate) if index == candidate)
                        })
                    })
                {
                    return Ok(worker);
                }
                DisplayForm::Apply { worker, arguments }
            }
            _ => return Err("result field outside the standalone observation profile".into()),
        };
        Ok(graph.node(repr, form))
    }

    fn capture_display_arguments(
        &mut self,
        static_args: &mut [(TypeVariableId, Type)],
        parameters: &[TypeVariableId],
        arguments: &mut Vec<usize>,
        graph: &mut DisplayGraph,
    ) -> StageResult<usize> {
        if static_args.is_empty() || parameters.is_empty() {
            return Ok(0);
        }
        let mut free = HashSet::new();
        for (_, ty) in &*static_args {
            visit_type_structure_with_budget(ty, self.work, |node, _| {
                if let TypeStructureNode::Type(Type::Variable(id)) = node {
                    free.insert(*id);
                }
                Ok(false)
            })
            .map_err(|()| Failure::Resource)?;
        }
        let mut renames = HashMap::new();
        for (index, parameter) in parameters.iter().enumerate() {
            if free.contains(parameter) {
                let slot = observer_capture(renames.len())?;
                renames.insert(*parameter, Type::Variable(slot));
                arguments.push(graph.node(ERASED, DisplayForm::Parameter(index)));
            }
        }
        if !renames.is_empty() {
            for (_, ty) in static_args.iter_mut() {
                *ty = substitute_type_variables_with(
                    ty,
                    &renames,
                    |n| self.work.charge(n).map_err(|()| Failure::Resource),
                    || Failure::Resource,
                )?;
            }
        }
        Ok(renames.len())
    }
}

// Declared nominal formals have resolved identities. Generated identities
// here name compiler-private observer arguments outside those declarations.
fn observer_capture(index: usize) -> StageResult<TypeVariableId> {
    let index = u32::try_from(index).map_err(|_| Failure::Resource)?;
    Ok(TypeVariableId::generated(u32::MAX - index))
}
