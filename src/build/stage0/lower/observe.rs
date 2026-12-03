//! Compile constructor declarations to finite observation workers and closures.

use std::collections::{BTreeMap, HashMap};

use crate::{
    machine_scalar::ScalarKind,
    resolved::{ResolvedNominalDeclarationKind, ResolvedTypeVariable, is_builtin_address},
    types::{Kind, NominalTypeId, Type},
};

use super::super::ir::{
    ADDRESS, DisplayCase, DisplayForm, DisplayNode, DisplayTarget, ERASED, Failure, Repr,
    ResultDisplay, StageResult, Ty,
};
use super::Lowering;

#[derive(Default)]
struct DisplayGraph {
    nodes: Vec<Option<DisplayNode>>,
    workers: HashMap<NominalTypeId, usize>,
    pending: Vec<(NominalTypeId, usize)>,
}

impl DisplayGraph {
    fn node(&mut self, repr: Ty, form: DisplayForm) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Some(DisplayNode { repr, form }));
        id
    }

    fn worker(&mut self, nominal: NominalTypeId) -> usize {
        *self.workers.entry(nominal).or_insert_with(|| {
            let worker = self.nodes.len();
            self.nodes.push(None);
            self.pending.push((nominal, worker));
            worker
        })
    }
}

enum DisplayTask<'a> {
    Visit(&'a Type),
    Scope,
    Tuple(usize),
    Apply {
        target: DisplayTarget,
        arity: usize,
        incoming: usize,
    },
}

impl Lowering<'_> {
    pub(super) fn observe_module(
        &mut self,
        ty: Option<&Type>,
    ) -> StageResult<Option<ResultDisplay>> {
        let mut graph = DisplayGraph::default();
        let root = ty
            .map(|ty| self.display_node(ty, &[], &mut graph))
            .transpose()?;
        let mut exports = BTreeMap::new();
        if let Some(module) = &self.module {
            for &nominal in module.observer_exports {
                exports.insert(graph.worker(nominal), module.observers[&nominal].clone());
            }
        }
        if graph.nodes.is_empty() {
            return Ok(None);
        }
        let registry = self.core.registry();
        while let Some((nominal, worker)) = graph.pending.pop() {
            if let Some(module) = &self.module
                && nominal.module() != module.owner
                && let Some(symbols) = module.observers.get(&nominal)
            {
                graph.nodes[worker] = Some(DisplayNode {
                    repr: ERASED,
                    form: DisplayForm::External(symbols.clone()),
                });
                continue;
            }
            let declaration = registry
                .nominal(nominal)
                .ok_or("missing nominal result declaration")?;
            let parameters = registry.nominal_parameters(nominal).unwrap_or_default();
            let (repr, form) =
                if declaration.declaration_kind == ResolvedNominalDeclarationKind::Newtype {
                    let representation = declaration
                        .representation
                        .as_ref()
                        .ok_or("newtype has no checked representation")?;
                    let child = self.display_node(representation, parameters, &mut graph)?;
                    (ERASED, DisplayForm::Representation(child))
                } else {
                    let mut cases = Vec::new();
                    for &constructor in &declaration.constructors {
                        self.pay(1)?;
                        let checked = registry
                            .constructor(constructor)
                            .ok_or("missing display constructor")?;
                        let (layout, tag) = self.constructor(constructor)?;
                        let payload = checked
                            .payload
                            .as_ref()
                            .map(|ty| self.display_node(ty, parameters, &mut graph))
                            .transpose()?;
                        cases.push(DisplayCase {
                            layout,
                            tag,
                            name: checked.spelling.clone(),
                            payload,
                        });
                    }
                    (self.nominal(nominal), DisplayForm::Nominal(cases))
                };
            graph.nodes[worker] = Some(DisplayNode { repr, form });
        }
        Ok(Some(ResultDisplay {
            label: ty.map_or_else(String::new, |ty| registry.display_type(ty)),
            root,
            nodes: graph
                .nodes
                .into_iter()
                .map(|node| node.expect("sealed display worker"))
                .collect(),
            exports,
        }))
    }

    fn display_node(
        &mut self,
        ty: &Type,
        parameters: &[ResolvedTypeVariable],
        graph: &mut DisplayGraph,
    ) -> StageResult<usize> {
        let mut tasks = vec![DisplayTask::Visit(ty)];
        let mut ready = Vec::new();
        while let Some(task) = tasks.pop() {
            let node = match task {
                DisplayTask::Visit(ty) => {
                    let Some(node) = self.schedule_display(ty, parameters, graph, &mut tasks)?
                    else {
                        continue;
                    };
                    Some(node)
                }
                DisplayTask::Scope => None,
                DisplayTask::Tuple(arity) => {
                    let mut children = Vec::new();
                    children
                        .try_reserve_exact(arity)
                        .map_err(|_| Failure::Resource)?;
                    children.extend(
                        ready
                            .drain(ready.len() - arity..)
                            .map(|node: Option<usize>| node.expect("checked tuple field observer")),
                    );
                    // Every ordinary tuple field occupies one word, independent
                    // of the types supplied to this worker.
                    let layout = self.program.layout(true, None, vec![ERASED; arity]);
                    let repr = self.intern(Repr::Tuple(layout));
                    Some(graph.node(repr, DisplayForm::Tuple { layout, children }))
                }
                DisplayTask::Apply {
                    target,
                    arity,
                    incoming,
                } => {
                    let mut arguments = Vec::new();
                    arguments
                        .try_reserve_exact(arity)
                        .map_err(|_| Failure::Resource)?;
                    arguments.extend(ready.drain(ready.len() - arity..));
                    // A regular recursive edge can borrow its current arguments.
                    let worker = if let DisplayTarget::Worker(worker) = target
                        && incoming == 0
                        && arguments.iter().enumerate().all(|(index, argument)| {
                            argument.and_then(|node| graph.nodes[node].as_ref()).is_some_and(|node| {
                                matches!(node.form, DisplayForm::Parameter(candidate) if index == candidate)
                            })
                        })
                    {
                        worker
                    } else {
                        graph.node(ERASED, DisplayForm::Apply { target, arguments, incoming })
                    };
                    Some(worker)
                }
            };
            ready.try_reserve(1).map_err(|_| Failure::Resource)?;
            ready.push(node);
        }
        Ok(ready.pop().flatten().expect("sealed result observer"))
    }

    fn schedule_display<'ty>(
        &mut self,
        ty: &'ty Type,
        parameters: &[ResolvedTypeVariable],
        graph: &mut DisplayGraph,
        tasks: &mut Vec<DisplayTask<'ty>>,
    ) -> StageResult<Option<usize>> {
        self.pay(1)?;
        if ty.function_view().is_some() {
            return Ok(Some(graph.node(ERASED, DisplayForm::Function)));
        }
        let mut head = ty.unqualified_shape();
        let mut supplied = Vec::new();
        while let Type::Application(function, argument) = head {
            self.pay(1)?;
            supplied.try_reserve(1).map_err(|_| Failure::Resource)?;
            supplied.push(Some(argument.as_ref()));
            head = function.unqualified_shape();
        }
        let application = match head {
            Type::Variable(variable) => {
                self.pay(parameters.len())?;
                let (index, parameter) = parameters
                    .iter()
                    .enumerate()
                    .find(|(_, candidate)| candidate.id == *variable)
                    .ok_or("result observation has an unbound type parameter")?;
                if supplied.is_empty() {
                    return Ok(Some(graph.node(ERASED, DisplayForm::Parameter(index))));
                }
                let mut kind = &parameter.kind;
                for argument in supplied.iter_mut().rev() {
                    let Kind::Arrow(domain, codomain) = kind else {
                        return Err("result observer applies a ground parameter".into());
                    };
                    if **domain == Kind::Scope {
                        *argument = None;
                    }
                    kind = codomain;
                }
                let mut incoming = 0;
                while let Kind::Arrow(_, codomain) = kind {
                    self.pay(1)?;
                    incoming += 1;
                    kind = codomain;
                }
                Some((DisplayTarget::Parameter(index), incoming))
            }
            Type::Nominal(nominal) if is_builtin_address(*nominal) => {
                return Ok(Some(graph.node(ADDRESS, DisplayForm::Address)));
            }
            Type::Nominal(nominal) => {
                if let Some(kind) = ScalarKind::from_nominal(*nominal) {
                    let repr = self.machine_type(kind);
                    return Ok(Some(graph.node(repr, DisplayForm::Machine(kind))));
                }
                let registry = self.core.registry();
                let declaration = registry.nominal(*nominal);
                if declaration.is_some_and(|declaration| {
                    matches!(
                        declaration.declaration_kind,
                        ResolvedNominalDeclarationKind::Data
                            | ResolvedNominalDeclarationKind::Newtype
                    )
                }) {
                    let formals = registry.nominal_parameters(*nominal).unwrap_or_default();
                    let incoming = formals
                        .len()
                        .checked_sub(supplied.len())
                        .ok_or("result observer overapplies a nominal constructor")?;
                    for (formal, argument) in formals.iter().zip(supplied.iter_mut().rev()) {
                        if formal.kind == Kind::Scope {
                            *argument = None;
                        }
                    }
                    Some((DisplayTarget::Worker(graph.worker(*nominal)), incoming))
                } else if declaration.is_some_and(|declaration| {
                    declaration.declaration_kind == ResolvedNominalDeclarationKind::ForeignAbstract
                        && !declaration
                            .representation
                            .as_ref()
                            .and_then(|ty| ty.unqualified_shape().outer_nominal())
                            .is_some_and(is_builtin_address)
                }) {
                    // Only the authenticated opaque Address ABI can provide a value.
                    return Ok(Some(graph.node(ERASED, DisplayForm::Uninhabited)));
                } else {
                    None
                }
            }
            Type::Tuple(fields) => {
                self.pay(fields.len())?;
                tasks
                    .try_reserve(fields.len().saturating_add(1))
                    .map_err(|_| Failure::Resource)?;
                tasks.push(DisplayTask::Tuple(fields.len()));
                tasks.extend(fields.iter().rev().map(DisplayTask::Visit));
                return Ok(None);
            }
            _ => None,
        };
        if let Some((target, incoming)) = application {
            let arity = supplied.len();
            tasks
                .try_reserve(arity.saturating_add(1))
                .map_err(|_| Failure::Resource)?;
            tasks.push(DisplayTask::Apply {
                target,
                arity,
                incoming,
            });
            tasks.extend(
                supplied
                    .into_iter()
                    .map(|argument| argument.map_or(DisplayTask::Scope, DisplayTask::Visit)),
            );
            return Ok(None);
        }
        let repr = self.ty(ty)?;
        let form = match self.program.types[repr] {
            Repr::Bool => DisplayForm::Bool,
            Repr::Unit => DisplayForm::Unit,
            Repr::Int => DisplayForm::Int,
            Repr::Bytes => DisplayForm::Bytes,
            Repr::String => DisplayForm::String,
            Repr::Address => DisplayForm::Address,
            _ => return Err("result field outside the standalone observation profile".into()),
        };
        Ok(Some(graph.node(repr, form)))
    }
}
