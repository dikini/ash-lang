use std::{collections::HashMap, io, sync::Arc};

use crate::{
    contract::audit::method_signature,
    core::module_container::ContainerError,
    interface::{EvidenceNode, EvidenceNodeId, EvidenceSelection, ImplMethodId},
    module::{CanonicalModuleId, LoadedModule, ModuleId},
    resolved::{BinderId, CheckedModule, ResolvedExprKind, ResolvedOccurrence, ResolvedTermName},
    source::{ByteRange, Span},
    surface::{SurfaceImport, SurfaceImportItem, SurfaceImportSelection, SurfaceModulePath},
    types::{KindedArgument, Type, TypeWorkBudget},
};

use super::{Sort, unsupported};

/// A method selection observed in the original entry's checked law instance.
#[derive(Debug)]
pub(in crate::contract) struct SelectedLawMethod {
    pub(in crate::contract) operation: BinderId,
    pub(in crate::contract) identity: ImplMethodId,
    pub(in crate::contract) name: String,
    pub(in crate::contract) qualification: Span,
    pub(in crate::contract) selector: Span,
    pub(in crate::contract) arguments: Vec<Sort>,
    pub(in crate::contract) prerequisite: Option<(ImplMethodId, Span)>,
}

#[derive(Debug)]
enum LawMethodArgument {
    Unit,
    Bool,
    Int,
    Nominal {
        module: CanonicalModuleId,
        declaration: u32,
    },
}

#[derive(Debug)]
pub(crate) struct LawMethodRoute {
    pub(super) operation: BinderId,
    pub(crate) name: String,
    pub(crate) qualification: String,
    selector: Arc<ImplementationSelector>,
    prerequisite: Option<PrerequisiteMethodRoute>,
    provider: CanonicalModuleId,
    identity: ImplMethodId,
    arguments: Vec<LawMethodArgument>,
    signature: Vec<u8>,
}

impl LawMethodRoute {
    pub(super) fn from_source(
        method: SelectedLawMethod,
        types: &(Sort, Sort),
        loaded: &LoadedModule,
        identities: &HashMap<ModuleId, CanonicalModuleId>,
        work: &mut TypeWorkBudget,
    ) -> io::Result<Self> {
        let exhaustion = || unsupported("law method type retention exhausted");
        for sort in [&types.0, &types.1] {
            if !executable_sort(sort, work).map_err(|()| exhaustion())? {
                return Err(unsupported(
                    "executable law method types require finite bare data, scalars, or tuples of these",
                ));
            }
            sort.charge_copy(|units| work.charge(units).map_err(|()| exhaustion()))?;
        }
        let signature =
            method_signature(&types.0.type_view(), &types.1.type_view(), identities, work)
                .map_err(io::Error::other)?;
        let missing =
            || unsupported("law method needs a direct qualification and explicit impl selector");
        let imports = &loaded.surface().imports;
        let qualification = imports
            .iter()
            .find(|import| import.span == method.qualification)
            .filter(|import| matches!(import.selection, SurfaceImportSelection::Qualified { .. }))
            .ok_or_else(missing)?;
        let selector = Arc::new(ImplementationSelector::from_source(
            imports,
            method.selector,
            work,
        )?);
        let prerequisite = if let Some((identity, import)) = method.prerequisite {
            let selector = if import == method.selector {
                Arc::clone(&selector)
            } else {
                work.charge(imports.len())
                    .map_err(|()| unsupported("law prerequisite selector discovery exhausted"))?;
                Arc::new(ImplementationSelector::from_source(imports, import, work)?)
            };
            Some(PrerequisiteMethodRoute {
                selector,
                implementation_provider: identities
                    .get(&identity.implementation().module())
                    .ok_or_else(missing)?
                    .clone(),
                interface_provider: identities
                    .get(&identity.method().interface().module())
                    .ok_or_else(missing)?
                    .clone(),
                identity,
            })
        } else {
            None
        };
        let provider = identities
            .get(&method.identity.implementation().module())
            .ok_or_else(missing)?;
        let mut arguments = Vec::with_capacity(method.arguments.len());
        for sort in &method.arguments {
            if !executable_sort(sort, work).map_err(|()| exhaustion())? {
                return Err(unsupported(
                    "executable law method interface arguments require finite bare data or scalars",
                ));
            }
            let argument = match sort {
                Sort::Unit => LawMethodArgument::Unit,
                Sort::Bool => LawMethodArgument::Bool,
                Sort::Int => LawMethodArgument::Int,
                Sort::Data(data, _) => match data.application.as_ref() {
                    Type::Nominal(id) if !id.is_lexical() => LawMethodArgument::Nominal {
                        module: identities.get(&id.module()).ok_or_else(missing)?.clone(),
                        declaration: id.declaration(),
                    },
                    _ => {
                        return Err(unsupported(
                            "executable law method interface arguments require finite bare data or scalars",
                        ));
                    }
                },
                _ => {
                    return Err(unsupported(
                        "executable law method interface arguments require finite bare data or scalars",
                    ));
                }
            };
            arguments.push(argument);
        }
        Ok(Self {
            operation: method.operation,
            name: method.name,
            qualification: path(&qualification.path),
            selector,
            prerequisite,
            provider: provider.clone(),
            identity: method.identity,
            arguments,
            signature,
        })
    }

    pub(crate) fn implementation_selectors(&self) -> impl Iterator<Item = (&str, &Arc<[String]>)> {
        std::iter::once(self.selector.as_ref())
            .chain(
                self.prerequisite
                    .iter()
                    .map(|route| route.selector.as_ref()),
            )
            .map(|selector| (selector.path.as_str(), &selector.names))
    }
}

#[derive(Debug)]
struct ImplementationSelector {
    path: String,
    names: Arc<[String]>,
}

impl ImplementationSelector {
    fn from_source(
        imports: &[SurfaceImport],
        selector_span: Span,
        work: &mut TypeWorkBudget,
    ) -> io::Result<Self> {
        let missing = || unsupported("law method needs an explicit impl selector");
        let selector = imports
            .iter()
            .find(|import| import.span == selector_span)
            .ok_or_else(missing)?;
        let SurfaceImportSelection::Targeted(items) = &selector.selection else {
            return Err(missing());
        };
        let selector_exhausted = || unsupported("law method selector discovery exhausted");
        work.charge(items.len())
            .map_err(|()| selector_exhausted())?;
        let mut selector_names = Vec::new();
        for item in items {
            if let SurfaceImportItem::Implementation { interface, .. } = item {
                work.charge(interface.text.len().saturating_add(1))
                    .map_err(|()| selector_exhausted())?;
                selector_names
                    .try_reserve(1)
                    .map_err(|_| selector_exhausted())?;
                selector_names.push(interface.text.clone());
            }
        }
        if selector_names.is_empty() {
            return Err(missing());
        }
        Ok(Self {
            path: path(&selector.path),
            names: selector_names.into(),
        })
    }
}

#[derive(Debug)]
struct PrerequisiteMethodRoute {
    selector: Arc<ImplementationSelector>,
    implementation_provider: CanonicalModuleId,
    interface_provider: CanonicalModuleId,
    identity: ImplMethodId,
}

impl PrerequisiteMethodRoute {
    fn matches(
        &self,
        selection: &EvidenceSelection,
        child: EvidenceNodeId,
        identities: &HashMap<ModuleId, CanonicalModuleId>,
        work: &mut TypeWorkBudget,
    ) -> Result<bool, ()> {
        let Some(EvidenceNode::Implementation {
            implementation,
            substitution,
            prerequisites,
            methods,
        }) = selection.node(child)
        else {
            return Ok(false);
        };
        if !substitution.is_empty()
            || !prerequisites.is_empty()
            || implementation.declaration() != self.identity.implementation().declaration()
            || identities.get(&implementation.module()) != Some(&self.implementation_provider)
        {
            return Ok(false);
        }
        work.charge(methods.len())?;
        let original = self.identity.method();
        let mut selected = methods.iter().filter(|candidate| {
            let method = candidate.method();
            let interface = method.interface();
            method.declaration() == original.declaration()
                && interface.declaration() == original.interface().declaration()
                && identities.get(&interface.module()) == Some(&self.interface_provider)
        });
        Ok(selected
            .next()
            .is_some_and(|candidate| candidate.implementation() == implementation)
            && selected.next().is_none())
    }
}

fn path(path: &SurfaceModulePath) -> String {
    let (root, segments) = match path {
        SurfaceModulePath::Relative(segments) => (None, segments),
        SurfaceModulePath::Absolute { root, segments } => (Some(root.text.as_str()), segments),
    };
    let segment_path = segments
        .iter()
        .map(|name| name.text.as_str())
        .collect::<Vec<_>>()
        .join(".");
    match root {
        Some(root) => format!("@{root}.{segment_path}"),
        None => segment_path,
    }
}

/// The direct callee of an ordinary generated method application, sealed to its source range.
#[derive(Debug)]
pub(crate) struct GeneratedMethodCall {
    pub(super) range: ByteRange,
    pub(super) route: Arc<LawMethodRoute>,
}

impl GeneratedMethodCall {
    pub(super) fn verify_all(
        calls: &[Self],
        loaded: &LoadedModule,
        checked: &CheckedModule,
        identities: &HashMap<ModuleId, CanonicalModuleId>,
        work: &mut TypeWorkBudget,
    ) -> io::Result<()> {
        use crate::evidence_audit::{EvidenceAuditFailure, visit_checked_bodies};

        let exhausted = || unsupported("generated law method receipt budget exhausted");
        work.charge(calls.len().saturating_mul(2))
            .map_err(|()| exhausted())?;
        let mut expected = HashMap::new();
        expected.try_reserve(calls.len()).map_err(|_| exhausted())?;
        for call in calls {
            let span = loaded.source().span(call.range).map_err(io::Error::other)?;
            if expected.insert(span, (call, None)).is_some() {
                return Err(unsupported("duplicate generated law method receipt span"));
            }
        }
        visit_checked_bodies(
            checked.definitions(),
            checked.implementations(),
            work,
            |_, expression, work| {
                let ResolvedExprKind::Apply(application) = &expression.kind else {
                    return Ok(());
                };
                let ResolvedExprKind::Occurrence(occurrence) = &application.function.kind else {
                    return Ok(());
                };
                let Some((call, matched)) = expected.get_mut(&occurrence.origin.primary_span())
                else {
                    return Ok(());
                };
                if matched.is_some() {
                    return Err(EvidenceAuditFailure::InvalidState);
                }
                *matched = Some(
                    application.effect.is_none()
                        && call
                            .matches(occurrence, identities, work)
                            .map_err(|()| EvidenceAuditFailure::ConstraintResource)?,
                );
                Ok(())
            },
        )
        .map_err(|_| unsupported("generated law method receipt could not be checked"))?;
        if expected.values().any(|(_, matched)| *matched != Some(true)) {
            return Err(unsupported(
                "generated law method differs from the checked selection",
            ));
        }
        Ok(())
    }

    fn matches(
        &self,
        occurrence: &ResolvedOccurrence,
        identities: &HashMap<ModuleId, CanonicalModuleId>,
        work: &mut TypeWorkBudget,
    ) -> Result<bool, ()> {
        let [slot] = occurrence.checked_evidence() else {
            return Ok(false);
        };
        let Some((method, application, arguments, value_type, selection)) = slot.filled_method()
        else {
            return Ok(false);
        };
        let expected = &self.route;
        let interface = method.interface();
        let original = expected.identity.method();
        if occurrence.term != ResolvedTermName::Method(method)
            || method.declaration() != original.declaration()
            || interface.declaration() != original.interface().declaration()
            || identities.get(&interface.module()) != Some(&expected.provider)
            || application.interface() != interface
            || !arguments.is_empty()
        {
            return Ok(false);
        }
        let Some(EvidenceNode::Implementation {
            implementation,
            substitution,
            prerequisites,
            methods,
        }) = selection.node(selection.root())
        else {
            return Ok(false);
        };
        work.charge(methods.len())?;
        let mut selected = methods
            .iter()
            .filter(|candidate| candidate.method() == method);
        if selected
            .next()
            .is_none_or(|selected| selected.implementation() != implementation)
            || selected.next().is_some()
            || implementation.declaration() != expected.identity.implementation().declaration()
            || identities.get(&implementation.module()) != Some(&expected.provider)
            || !substitution.is_empty()
        {
            return Ok(false);
        }
        match (&expected.prerequisite, prerequisites) {
            (None, []) => {}
            (Some(route), [child]) if route.matches(selection, *child, identities, work)? => {}
            _ => return Ok(false),
        }
        work.charge(application.arguments().len())?;
        if application.arguments().len() != expected.arguments.len()
            || !application
                .arguments()
                .iter()
                .zip(&expected.arguments)
                .all(|(actual, expected_arg)| match (actual, expected_arg) {
                    (KindedArgument::TypeArg(Type::Unit), LawMethodArgument::Unit)
                    | (KindedArgument::TypeArg(Type::Bool), LawMethodArgument::Bool)
                    | (KindedArgument::TypeArg(Type::Int), LawMethodArgument::Int) => true,
                    (
                        KindedArgument::TypeArg(Type::Nominal(id)),
                        LawMethodArgument::Nominal {
                            module,
                            declaration,
                        },
                    ) => {
                        !id.is_lexical()
                            && id.declaration() == *declaration
                            && identities.get(&id.module()) == Some(module)
                    }
                    _ => false,
                })
        {
            return Ok(false);
        }
        let Some(view) = value_type
            .function_view()
            .filter(|view| view.effects().is_none() && view.authority().is_none())
        else {
            return Ok(false);
        };
        let actual = match method_signature(view.domain(), view.value(), identities, work) {
            Ok(actual) => actual,
            Err(ContainerError::InvalidRecord) => return Ok(false),
            Err(_) => return Err(()),
        };
        work.charge(actual.len().min(expected.signature.len()))?;
        Ok(actual == expected.signature)
    }
}

fn executable_sort(sort: &Sort, work: &mut TypeWorkBudget) -> Result<bool, ()> {
    work.charge(1)?;
    match sort {
        Sort::Unit | Sort::Bool | Sort::Int => Ok(true),
        Sort::Tuple(items) => {
            for item in items {
                if !executable_sort(item, work)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Sort::Data(data, constructors) => {
            if !matches!(data.application.as_ref(), Type::Nominal(id) if !id.is_lexical()) {
                return Ok(false);
            }
            work.charge(constructors.len())?;
            for (_, payload) in constructors {
                if let Some(payload) = payload
                    && !executable_sort(payload, work)?
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Sort::Parameter(_) | Sort::Reference(_) => Ok(false),
    }
}
