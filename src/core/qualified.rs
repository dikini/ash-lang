//! Per-occurrence normal-return authority and retained-value framing.

use std::collections::{HashMap, HashSet};

use super::{
    CorePattern, CorePatternKind, NodeId, PureComputation, PureExprKind, PureValue, TypedBinder,
    authority::PhaseContext,
    dialect::{CoreOperationFamily, OperationTypeMetadata, StoredNode},
    usage::{self, UsageError},
};
use crate::{
    resolved::{
        BinderId, ResolvedNominalDeclarationKind, ResolvedQualificationFailure, ResolvedRegistry,
    },
    types::{
        AuthorityContract, AuthorityStep, EffectRow, EffectRowVariable, FunctionTypeView, Kind,
        KindedArgument, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom, Type, TypeStructureNode,
        TypeVariableId, TypeWorkBudget, ValueUsage, same_type_with_budget,
        visit_argument_structure_with_budget, visit_type_structure_with_budget,
    },
};

fn charge(work: &mut TypeWorkBudget, units: usize) -> Result<(), UsageError> {
    work.charge(units).map_err(|()| UsageError::resource())
}
fn failure(error: ResolvedQualificationFailure) -> UsageError {
    match error {
        ResolvedQualificationFailure::Resource => UsageError::resource(),
        ResolvedQualificationFailure::Invalid => {
            UsageError::rule("authority or retained support is invalid")
        }
        ResolvedQualificationFailure::Unsupported => {
            UsageError::rule("this authority or retained support case is not supported")
        }
    }
}
fn push<T>(values: &mut Vec<T>, value: T, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
    charge(work, 1)?;
    values.try_reserve(1).map_err(|_| UsageError::resource())?;
    values.push(value);
    Ok(())
}
fn copy<T: Copy>(values: &[T], work: &mut TypeWorkBudget) -> Result<Vec<T>, UsageError> {
    charge(work, values.len())?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(values.len())
        .map_err(|_| UsageError::resource())?;
    result.extend_from_slice(values);
    Ok(result)
}
fn add_name(
    names: &mut Vec<ScopeAtom>,
    scope: ScopeAtom,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    if matches!(scope, ScopeAtom::Inference(_)) {
        return Err(UsageError::rule(
            "unresolved Scope indices cannot enter authority checking",
        ));
    }
    charge(work, names.len())?;
    if !names.contains(&scope) {
        push(names, scope, work)?;
    }
    Ok(())
}

fn function_view<'a>(
    mut ty: &'a Type,
    work: &mut TypeWorkBudget,
) -> Result<Option<FunctionTypeView<'a>>, UsageError> {
    loop {
        charge(work, 1)?;
        match ty {
            Type::Qualified(inner, _, _) => ty = inner,
            _ => return Ok(ty.function_view()),
        }
    }
}

/// Static Names include unknown type and row dependencies as well as known
/// Scope atoms. They do not imply retained support or authority availability.
#[derive(Default)]
struct NamesFootprint {
    scopes: Vec<ScopeAtom>,
    parameters: Vec<TypeVariableId>,
}
impl NamesFootprint {
    fn field(
        metadata: &Metadata<'_>,
        field: OperationTypeMetadata<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, UsageError> {
        Self::field_with_projection_names(metadata, field, true, work)
    }
    fn exposed(
        metadata: &Metadata<'_>,
        field: OperationTypeMetadata<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, UsageError> {
        // A support projection disappears when its actual has empty rho. Only
        // a full type occurrence carries that actual's latent lexical Names.
        Self::field_with_projection_names(metadata, field, false, work)
    }
    fn field_with_projection_names(
        metadata: &Metadata<'_>,
        field: OperationTypeMetadata<'_>,
        projection_names: bool,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, UsageError> {
        let mut found = Self::default();
        let mut bound = Self::default();
        let mut error = None;
        let mut component = |component: TypeStructureNode<'_>, work: &mut TypeWorkBudget| {
            let result = (|| {
                metadata.name_component(component, &mut found.scopes, &mut bound.scopes, work)?;
                match component {
                    TypeStructureNode::Type(Type::Variable(id)) => {
                        push(&mut found.parameters, *id, work)?;
                    }
                    TypeStructureNode::Scope(ScopeAtom::Variable(id)) => {
                        push(&mut found.parameters, id, work)?;
                    }
                    TypeStructureNode::SupportParameter(id) if projection_names => {
                        push(&mut found.parameters, id, work)?;
                    }
                    TypeStructureNode::Tail(tail) => match tail.variable() {
                        EffectRowVariable::Rigid(id) => push(&mut found.parameters, id, work)?,
                        EffectRowVariable::Inference(_) => {
                            return Err(UsageError::rule("unresolved row Names are not supported"));
                        }
                    },
                    TypeStructureNode::Type(Type::Forall(parameters, _)) => {
                        for (id, _) in parameters.iter() {
                            push(&mut bound.parameters, *id, work)?;
                        }
                    }
                    TypeStructureNode::Evidence(_) => {
                        return Err(UsageError::rule(
                            "unresolved evidence Names are not supported",
                        ));
                    }
                    _ => {}
                }
                Ok(())
            })();
            if let Err(found) = result {
                error = Some(found);
                Ok(true)
            } else {
                Ok(false)
            }
        };
        match field {
            OperationTypeMetadata::Type(ty) => {
                visit_type_structure_with_budget(ty, work, &mut component)
                    .map_err(|()| UsageError::resource())?;
            }
            OperationTypeMetadata::Argument(argument) => {
                visit_argument_structure_with_budget(argument, work, &mut component)
                    .map_err(|()| UsageError::resource())?;
            }
            OperationTypeMetadata::Row(row) => {
                if let Some(tail) = row.tail() {
                    component(TypeStructureNode::Tail(tail), work)
                        .map_err(|()| UsageError::resource())?;
                }
                for instance in row
                    .known()
                    .iter()
                    .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                {
                    charge(work, 1)?;
                    for argument in instance.arguments() {
                        visit_argument_structure_with_budget(argument, work, &mut component)
                            .map_err(|()| UsageError::resource())?;
                    }
                }
            }
            OperationTypeMetadata::Pattern(_) => unreachable!("patterns were flattened"),
        }
        if let Some(error) = error {
            return Err(error);
        }
        found.remove_bound(&bound, work)?;
        Ok(found)
    }
    fn remove_bound(&mut self, bound: &Self, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        charge(work, self.scopes.len().saturating_mul(bound.scopes.len()))?;
        self.scopes.retain(|name| !bound.scopes.contains(name));
        charge(
            work,
            self.parameters.len().saturating_mul(bound.parameters.len()),
        )?;
        self.parameters.retain(|id| !bound.parameters.contains(id));
        Ok(())
    }
    fn extend(&mut self, other: Self, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        for name in other.scopes {
            add_name(&mut self.scopes, name, work)?;
        }
        for parameter in other.parameters {
            charge(work, self.parameters.len())?;
            if !self.parameters.contains(&parameter) {
                push(&mut self.parameters, parameter, work)?;
            }
        }
        Ok(())
    }
    fn require_exposed(&self, exposed: &Self, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        for name in &self.scopes {
            charge(work, exposed.scopes.len().saturating_add(1))?;
            if !exposed.scopes.contains(name) {
                return Err(UsageError::rule(
                    "a callable hides Scope Names of its environment or code",
                ));
            }
        }
        for parameter in &self.parameters {
            charge(work, exposed.parameters.len().saturating_add(1))?;
            if !exposed.parameters.contains(parameter) {
                return Err(UsageError::rule(
                    "a callable hides unresolved Names of its environment or code",
                ));
            }
        }
        Ok(())
    }
}

struct Metadata<'a> {
    registry: &'a ResolvedRegistry,
    scope_parameters: HashSet<TypeVariableId>,
}
impl Metadata<'_> {
    fn scope_parameter(&self, id: TypeVariableId) -> bool {
        self.scope_parameters.contains(&id)
            || self
                .registry
                .type_variable(id)
                .is_some_and(|parameter| parameter.kind == Kind::Scope)
    }
    fn name_component(
        &self,
        component: TypeStructureNode<'_>,
        names: &mut Vec<ScopeAtom>,
        bound: &mut Vec<ScopeAtom>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        match component {
            TypeStructureNode::Scope(scope) => add_name(names, scope, work)?,
            TypeStructureNode::Type(Type::Inference(_)) => {
                return Err(UsageError::rule(
                    "unresolved type indices cannot enter authority checking",
                ));
            }
            TypeStructureNode::Type(Type::Variable(id)) if self.scope_parameter(*id) => {
                add_name(names, ScopeAtom::Variable(*id), work)?;
            }
            TypeStructureNode::Type(Type::Nominal(owner)) => {
                if self.registry.nominal(*owner).is_some_and(|nominal| {
                    nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                }) {
                    add_name(names, ScopeAtom::Nominal(*owner), work)?;
                } else if owner.is_lexical() {
                    // The returned container holds Names, not retained support.
                    let hidden = self
                        .registry
                        .lexical_nominal_free_scope_names_with_budget(*owner, work)
                        .map_err(failure)?;
                    for atom in hidden.atoms() {
                        let SupportAtom::Scope(scope) = atom else {
                            return Err(UsageError::rule("lexical nominal Names are unresolved"));
                        };
                        add_name(names, *scope, work)?;
                    }
                }
            }
            TypeStructureNode::Type(Type::Forall(parameters, _)) => {
                for (id, kind) in parameters.iter() {
                    charge(work, 1)?;
                    if *kind == Kind::Scope {
                        push(bound, ScopeAtom::Variable(*id), work)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn names(&self, ty: &Type, work: &mut TypeWorkBudget) -> Result<Vec<ScopeAtom>, UsageError> {
        let mut names = Vec::new();
        let mut bound = Vec::new();
        let mut error = None;
        visit_type_structure_with_budget(ty, work, |component, work| {
            if let Err(found) = self.name_component(component, &mut names, &mut bound, work) {
                error = Some(found);
                Ok(true)
            } else {
                Ok(false)
            }
        })
        .map_err(|()| UsageError::resource())?;
        if let Some(error) = error {
            return Err(error);
        }
        charge(work, names.len().saturating_mul(bound.len()))?;
        names.retain(|name| !bound.contains(name));
        Ok(names)
    }
    fn row_names(
        &self,
        row: &EffectRow,
        work: &mut TypeWorkBudget,
    ) -> Result<Vec<ScopeAtom>, UsageError> {
        let mut names = Vec::new();
        for instance in row
            .known()
            .iter()
            .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
        {
            charge(work, 1)?;
            for argument in instance.arguments() {
                self.argument_names(argument, &mut names, work)?;
            }
        }
        Ok(names)
    }
    fn argument_names(
        &self,
        argument: &KindedArgument,
        names: &mut Vec<ScopeAtom>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        let mut found = Vec::new();
        let mut bound = Vec::new();
        let mut error = None;
        visit_argument_structure_with_budget(argument, work, |component, work| {
            if let Err(failure) = self.name_component(component, &mut found, &mut bound, work) {
                error = Some(failure);
                Ok(true)
            } else {
                Ok(false)
            }
        })
        .map_err(|()| UsageError::resource())?;
        if let Some(error) = error {
            return Err(error);
        }
        for name in found {
            charge(work, bound.len())?;
            if !bound.contains(&name) {
                add_name(names, name, work)?;
            }
        }
        Ok(())
    }
    fn formed(&self, ty: &Type, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        let mut error = None;
        visit_type_structure_with_budget(ty, work, |component, work| {
            let result = (|| {
                if let TypeStructureNode::Type(current) = component {
                    if let Some(view) = function_view(current, work)? {
                        let formed = self
                            .registry
                            .formed_callable_authority_with_scope_lookup_with_budget(
                                current,
                                &|id| self.scope_parameters.contains(&id),
                                work,
                            )
                            .map_err(failure)?;
                        if view.authority().is_some_and(|declared| *declared != formed)
                            || (view.authority().is_none() && !formed.is_identity())
                        {
                            return Err(UsageError::rule(
                                "the callable omits required authority apartness",
                            ));
                        }
                    }
                    if matches!(current, Type::Qualified(_, _, _)) {
                        self.registry
                            .value_usage_of_type_with_budget(current, work)
                            .map_err(failure)?;
                        self.registry
                            .retained_support_of_type_with_budget(current, work)
                            .map_err(failure)?;
                    }
                }
                Ok(())
            })();
            if let Err(found) = result {
                error = Some(found);
                Ok(true)
            } else {
                Ok(false)
            }
        })
        .map_err(|()| UsageError::resource())?;
        error.map_or(Ok(()), Err)
    }
    fn support(&self, ty: &Type, work: &mut TypeWorkBudget) -> Result<ScopeSupport, UsageError> {
        self.registry
            .retained_support_of_type_with_budget(ty, work)
            .map_err(failure)
    }
    fn restrict(
        &self,
        actual: &Type,
        expected: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        if !self
            .registry
            .safe_value_restriction_with_budget(actual, expected, work)
            .map_err(failure)?
        {
            return Err(UsageError::rule(
                "a value boundary grants permissions or erases retained support",
            ));
        }
        Ok(())
    }
}

/// Enumerate every type-bearing payload before selecting the bounded checker.
/// An erased actual or latent clause must not conceal an unresolved Scope.
pub(super) fn metadata_fields<'a, F: CoreOperationFamily>(
    stored: &'a StoredNode<F>,
    work: &mut TypeWorkBudget,
) -> Result<Vec<OperationTypeMetadata<'a>>, UsageError> {
    let mut pending = Vec::new();
    push(&mut pending, OperationTypeMetadata::Type(&stored.ty), work)?;
    push(
        &mut pending,
        OperationTypeMetadata::Row(F::effect_row(&stored.effects)),
        work,
    )?;
    match F::pure(&stored.kind) {
        Some(PureExprKind::Value(PureValue::Function(function))) => push(
            &mut pending,
            OperationTypeMetadata::Type(function.parameter().ty()),
            work,
        )?,
        Some(PureExprKind::Computation(PureComputation::Bind(binding))) => push(
            &mut pending,
            OperationTypeMetadata::Type(binding.binder().ty()),
            work,
        )?,
        Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
            for member in binding.members() {
                push(
                    &mut pending,
                    OperationTypeMetadata::Type(member.binder().ty()),
                    work,
                )?;
            }
        }
        Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
            for arm in selection.arms() {
                push(
                    &mut pending,
                    OperationTypeMetadata::Pattern(arm.pattern()),
                    work,
                )?;
            }
        }
        Some(PureExprKind::Computation(PureComputation::TypeApplication(application))) => {
            for argument in application.arguments() {
                push(&mut pending, OperationTypeMetadata::Type(argument), work)?;
            }
            for row in application.row_arguments() {
                push(&mut pending, OperationTypeMetadata::Row(row), work)?;
            }
        }
        _ => {}
    }
    let mut error = None;
    F::visit_operation_type_metadata(&stored.kind, &mut |field| {
        if error.is_none()
            && let Err(found) = push(&mut pending, field, work)
        {
            error = Some(found);
        }
    });
    if let Some(error) = error {
        return Err(error);
    }
    let mut fields = Vec::new();
    while let Some(field) = pending.pop() {
        charge(work, 1)?;
        match field {
            OperationTypeMetadata::Pattern(pattern) => {
                push(&mut pending, OperationTypeMetadata::Type(&pattern.ty), work)?;
                match &pattern.kind {
                    CorePatternKind::Binder(binder) => {
                        push(&mut pending, OperationTypeMetadata::Type(binder.ty()), work)?
                    }
                    CorePatternKind::Tuple(fields) => {
                        for field in fields {
                            push(&mut pending, OperationTypeMetadata::Pattern(field), work)?;
                        }
                    }
                    CorePatternKind::Constructor {
                        payload: Some(payload),
                        ..
                    } => push(&mut pending, OperationTypeMetadata::Pattern(payload), work)?,
                    _ => {}
                }
            }
            field => push(&mut fields, field, work)?,
        }
    }
    Ok(fields)
}
/// This structural query is independent of ambient phase state. Ordinary Core
/// scope validation authenticates binder edges and canonical index ownership.
/// Nested latent code contributes free indices even without value captures.
fn code_names<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    body: NodeId,
    metadata: &Metadata<'_>,
    work: &mut TypeWorkBudget,
) -> Result<NamesFootprint, UsageError> {
    let mut found = NamesFootprint::default();
    let mut bound = NamesFootprint::default();
    let mut pending = Vec::new();
    let mut visited = HashSet::new();
    push(&mut pending, body, work)?;
    while let Some(node) = pending.pop() {
        charge(work, 1)?;
        visited.try_reserve(1).map_err(|_| UsageError::resource())?;
        if !visited.insert(node) {
            continue;
        }
        let stored = nodes
            .get(node.value() as usize)
            .ok_or_else(|| UsageError::rule("missing closure code node"))?;
        for field in metadata_fields(stored, work)? {
            found.extend(NamesFootprint::field(metadata, field, work)?, work)?;
        }
        match F::pure(&stored.kind) {
            Some(PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction))) => {
                for (id, kind) in abstraction.parameters() {
                    push(&mut bound.parameters, *id, work)?;
                    if *kind == Kind::Scope {
                        add_name(&mut bound.scopes, ScopeAtom::Variable(*id), work)?;
                    }
                }
            }
            Some(PureExprKind::Computation(PureComputation::LocalNominalScope(scope))) => {
                // An unused declaration can still mention outer Scope Names in
                // its representation. The registry query follows that payload.
                found.extend(
                    NamesFootprint::field(
                        metadata,
                        OperationTypeMetadata::Type(&Type::Nominal(scope.owner())),
                        work,
                    )?,
                    work,
                )?;
                if metadata
                    .registry
                    .nominal(scope.owner())
                    .is_some_and(|nominal| {
                        nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                    })
                {
                    add_name(&mut bound.scopes, ScopeAtom::Nominal(scope.owner()), work)?;
                }
            }
            _ => {}
        }
        let mut error = None;
        F::visit_operation_type_binders(&stored.kind, &mut |id| {
            if error.is_none()
                && let Err(found) = push(&mut bound.parameters, id, work)
            {
                error = Some(found);
            }
        });
        if let Some(error) = error {
            return Err(error);
        }
        for ordinal in 0..F::child_count(&stored.kind) {
            let child = F::child_at(&stored.kind, ordinal)
                .ok_or_else(|| UsageError::rule("missing closure code child"))?;
            push(&mut pending, child, work)?;
        }
    }
    found.remove_bound(&bound, work)?;
    Ok(found)
}

fn scan_metadata(
    metadata: &mut Metadata<'_>,
    field: OperationTypeMetadata<'_>,
    feature: &mut bool,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut error = None;
    let mut component = |component: TypeStructureNode<'_>, work: &mut TypeWorkBudget| {
        if matches!(
            component,
            TypeStructureNode::Type(Type::Inference(_))
                | TypeStructureNode::Scope(ScopeAtom::Inference(_))
        ) {
            error = Some(UsageError::rule(
                "unresolved indices cannot enter authority checking",
            ));
            return Ok(true);
        }
        if let TypeStructureNode::Type(Type::Forall(parameters, _)) = component {
            for (id, kind) in parameters.iter() {
                work.charge(1)?;
                if *kind == Kind::Scope {
                    *feature = true;
                    metadata.scope_parameters.try_reserve(1).map_err(|_| ())?;
                    metadata.scope_parameters.insert(*id);
                }
            }
        }
        *feature |= matches!(
            component,
            TypeStructureNode::Scope(_)
                | TypeStructureNode::SupportParameter(_)
                | TypeStructureNode::Evidence(_)
                | TypeStructureNode::Type(Type::Qualified(_, _, _))
        ) || matches!(component, TypeStructureNode::Type(Type::Nominal(owner)) if metadata.registry.nominal(*owner).is_some_and(|nominal| nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope))
            || matches!(component, TypeStructureNode::Type(Type::Variable(id)) if metadata.scope_parameter(*id));
        Ok(false)
    };
    match field {
        OperationTypeMetadata::Type(ty) => {
            visit_type_structure_with_budget(ty, work, &mut component)
                .map_err(|()| UsageError::resource())?;
        }
        OperationTypeMetadata::Argument(argument) => {
            visit_argument_structure_with_budget(argument, work, &mut component)
                .map_err(|()| UsageError::resource())?;
        }
        OperationTypeMetadata::Row(row) => {
            for instance in row
                .known()
                .iter()
                .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
            {
                charge(work, 1)?;
                for argument in instance.arguments() {
                    if visit_argument_structure_with_budget(argument, work, &mut component)
                        .map_err(|()| UsageError::resource())?
                    {
                        break;
                    }
                }
            }
        }
        OperationTypeMetadata::Pattern(_) => unreachable!("patterns were flattened"),
    }
    error.map_or(Ok(()), Err)
}

#[derive(Default)]
struct State<'a> {
    phases: PhaseContext,
    mandatory: HashMap<BinderId, &'a Type>,
    held: Vec<&'a Type>,
    names: Vec<ScopeAtom>,
    symbols: Vec<SupportAtom>,
    polymorphic: usize,
}
impl<'a> State<'a> {
    fn fork(&self, work: &mut TypeWorkBudget) -> Result<Self, UsageError> {
        charge(work, self.mandatory.len())?;
        let mut mandatory = HashMap::new();
        mandatory
            .try_reserve(self.mandatory.len())
            .map_err(|_| UsageError::resource())?;
        mandatory.extend(self.mandatory.iter().map(|(binder, ty)| (*binder, *ty)));
        Ok(Self {
            phases: self.phases.fork_with_budget(work).map_err(failure)?,
            mandatory,
            held: copy(&self.held, work)?,
            names: copy(&self.names, work)?,
            symbols: copy(&self.symbols, work)?,
            polymorphic: self.polymorphic,
        })
    }
    fn require_names(
        &self,
        names: &[ScopeAtom],
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        for name in names {
            charge(work, self.names.len().saturating_add(1))?;
            if !self.names.contains(name) {
                return Err(UsageError::rule(
                    "a value names a Scope outside its lexical context",
                ));
            }
        }
        Ok(())
    }
    fn concrete(
        &self,
        support: &ScopeSupport,
        changing: bool,
        work: &mut TypeWorkBudget,
    ) -> Result<ScopeSupport, UsageError> {
        let mut atoms = Vec::new();
        for atom in support.atoms() {
            charge(work, 1)?;
            match atom {
                SupportAtom::Scope(scope) => {
                    if matches!(scope, ScopeAtom::Inference(_)) {
                        return Err(UsageError::rule(
                            "unresolved Scope indices cannot enter authority checking",
                        ));
                    }
                    push(&mut atoms, *atom, work)?;
                }
                SupportAtom::TypeParameter(_) if !changing => {
                    charge(work, self.symbols.len())?;
                    if !self.symbols.contains(atom) {
                        return Err(UsageError::rule(
                            "symbolic support lacks an input-validity premise",
                        ));
                    }
                }
                _ => {
                    return Err(UsageError::rule(
                        "unresolved framed support is not supported",
                    ));
                }
            }
        }
        ScopeSupport::new_with_budget(atoms, work).map_err(|_| UsageError::resource())
    }
    fn require_value(
        &self,
        metadata: &Metadata<'_>,
        ty: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        let support = metadata.support(ty, work)?;
        let concrete = self.concrete(&support, false, work)?;
        self.phases.require_live(&concrete, work).map_err(failure)
    }
    fn accept_call_result(
        &mut self,
        metadata: &Metadata<'_>,
        declared: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        // Bare scalars and code retain no support. A Qualified wrapper must
        // still take the metadata path, including supported scalar/code types.
        if matches!(
            declared,
            Type::Bytes
                | Type::String
                | Type::Int
                | Type::Bool
                | Type::Unit
                | Type::Function(_, _)
                | Type::EffectfulFunction(_, _)
        ) {
            return Ok(());
        }
        let support = metadata.support(declared, work)?;
        let mut symbols = Vec::new();
        for atom in support.atoms() {
            charge(work, 1)?;
            match atom {
                SupportAtom::Scope(scope) => {
                    if self.phases.phase(*scope, work).map_err(failure)?
                        != Some(crate::types::ScopePhase::Live)
                    {
                        return Err(UsageError::rule("a call result retains non-live support"));
                    }
                }
                SupportAtom::TypeParameter(_) => {
                    charge(work, self.symbols.len())?;
                    if !self.symbols.contains(atom) {
                        push(&mut symbols, *atom, work)?;
                    }
                }
                SupportAtom::Evidence(_) => {
                    return Err(UsageError::rule(
                        "unresolved result support is not supported",
                    ));
                }
            }
        }
        // Support is canonical, so staged atoms are unique. Commit only after
        // every concrete poststate check and every fallible allocation/charge.
        charge(work, symbols.len())?;
        self.symbols
            .try_reserve(symbols.len())
            .map_err(|_| UsageError::resource())?;
        self.symbols.extend(symbols);
        Ok(())
    }
    fn introduce(
        &mut self,
        binder: &'a TypedBinder,
        metadata: &Metadata<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        if usage::permissions(metadata.registry, binder.ty(), work)? == ValueUsage::Linear {
            charge(work, 1)?;
            self.mandatory
                .try_reserve(1)
                .map_err(|_| UsageError::resource())?;
            if self.mandatory.insert(binder.id(), binder.ty()).is_some() {
                return Err(UsageError::rule("a mandatory binding is introduced twice"));
            }
        }
        Ok(())
    }
    fn move_value(
        &mut self,
        binder: BinderId,
        ty: &Type,
        metadata: &Metadata<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        self.require_value(metadata, ty, work)?;
        if usage::permissions(metadata.registry, ty, work)? == ValueUsage::Linear {
            charge(work, 1)?;
            if self.mandatory.remove(&binder).is_none() {
                return Err(UsageError::rule("a mandatory value is unavailable"));
            }
        }
        Ok(())
    }
    fn apply(
        &mut self,
        metadata: &Metadata<'_>,
        contract: &AuthorityContract,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        charge(work, contract.steps().len())?;
        let changing = contract
            .steps()
            .iter()
            .any(|step| step.before() != step.after());
        if changing {
            charge(work, self.symbols.len())?;
        }
        let mut atoms = Vec::new();
        for ty in self
            .held
            .iter()
            .copied()
            .chain(self.mandatory.values().copied())
        {
            let support = metadata.support(ty, work)?;
            let support = self.concrete(&support, changing, work)?;
            charge(work, support.atoms().len())?;
            atoms
                .try_reserve(support.atoms().len())
                .map_err(|_| UsageError::resource())?;
            atoms.extend_from_slice(support.atoms());
        }
        let frame =
            ScopeSupport::new_with_budget(atoms, work).map_err(|_| UsageError::resource())?;
        self.phases.apply(contract, &frame, work).map_err(failure)?;
        if changing {
            self.symbols.clear();
        }
        Ok(())
    }
    fn apply_call(
        &mut self,
        metadata: &Metadata<'_>,
        callee: &Type,
        argument: &Type,
        result: &Type,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        let view = function_view(callee, work)?
            .ok_or_else(|| UsageError::rule("an application lacks a callable contract"))?;
        metadata.restrict(argument, view.domain(), work)?;
        metadata.restrict(view.value(), result, work)?;
        self.require_value(metadata, view.domain(), work)?;
        let contract = metadata
            .registry
            .formed_callable_authority_with_scope_lookup_with_budget(
                callee,
                &|id| metadata.scope_parameters.contains(&id),
                work,
            )
            .map_err(failure)?;
        self.apply(metadata, &contract, work)?;
        self.accept_call_result(metadata, view.value(), work)
    }

    fn join(&mut self, other: Self, work: &mut TypeWorkBudget) -> Result<(), UsageError> {
        charge(
            work,
            self.mandatory.len().saturating_add(other.mandatory.len()),
        )?;
        if self.mandatory.len() != other.mandatory.len()
            || self
                .mandatory
                .keys()
                .any(|binder| !other.mandatory.contains_key(binder))
        {
            return Err(UsageError::rule(
                "branches leave different mandatory values",
            ));
        }
        let comparisons = self
            .symbols
            .len()
            .checked_mul(
                other
                    .symbols
                    .len()
                    .checked_add(1)
                    .ok_or_else(UsageError::resource)?,
            )
            .ok_or_else(UsageError::resource)?;
        charge(work, comparisons)?;
        let phases = self.phases.join(&other.phases, work).map_err(failure)?;
        self.symbols.retain(|atom| other.symbols.contains(atom));
        self.phases = phases;
        Ok(())
    }
}
struct Job<'a> {
    root: NodeId,
    state: State<'a>,
    contract: AuthorityContract,
    result: Option<&'a Type>,
}
struct Branch<'a> {
    node: NodeId,
    next: usize,
    incoming: State<'a>,
    outgoing: Option<State<'a>>,
}
enum Task<'a> {
    Eval(NodeId),
    Finish(NodeId),
    Bind(NodeId, &'a TypedBinder, NodeId),
    EndBind(BinderId),
    Children {
        node: NodeId,
        next: usize,
        count: usize,
        mark: usize,
    },
    Child {
        node: NodeId,
        next: usize,
        count: usize,
        mark: usize,
        child: NodeId,
    },
    Dispatch {
        node: NodeId,
        mark: usize,
    },
    Select(NodeId),
    NextBranch(Branch<'a>),
    EndBranch(Branch<'a>, &'a CorePattern),
    EndScope(ScopeAtom, usize, NodeId),
    EndAbstraction(usize, usize),
}

/// Typed result bindings and the exact operand of an optional retirement.
pub(crate) struct ScopeRetirement<'a> {
    pub(crate) bindings: [&'a TypedBinder; 2],
    pub(crate) argument: &'a TypedBinder,
    pub(crate) callee: &'a Type,
}

/// Inspect a fresh Scope at a Unit-domain body with an empty entry frame.
/// Source checking authenticates the direct calls and their operands.
pub(crate) fn phase_after_scope_prefix(
    registry: &ResolvedRegistry,
    scope: ScopeAtom,
    callee: &Type,
    result: &Type,
    retirement: Option<ScopeRetirement<'_>>,
    work: &mut TypeWorkBudget,
) -> Result<Option<ScopePhase>, UsageError> {
    let metadata = Metadata {
        registry,
        scope_parameters: HashSet::new(),
    };
    let mut state = State::default();
    state.phases.open_fresh(scope, &[], work).map_err(failure)?;
    add_name(&mut state.names, scope, work)?;
    for ty in [callee, result] {
        metadata.formed(ty, work)?;
        state.require_names(&metadata.names(ty, work)?, work)?;
    }
    state.require_value(&metadata, callee, work)?;
    state.apply_call(&metadata, callee, &Type::Unit, result, work)?;
    state.require_value(&metadata, result, work)?;
    if let Some(retirement) = retirement {
        let Type::Tuple(fields) = result else {
            return Ok(None);
        };
        let [left, right] = fields.as_ref() else {
            return Ok(None);
        };
        for (binding, field) in retirement.bindings.into_iter().zip([left, right]) {
            if !same_type_with_budget(binding.ty(), field, work)
                .map_err(|()| UsageError::resource())?
            {
                return Ok(None);
            }
            state.introduce(binding, &metadata, work)?;
        }
        let argument = retirement.argument;
        if !state.mandatory.contains_key(&argument.id()) {
            return Ok(None);
        }
        metadata.formed(retirement.callee, work)?;
        state.require_names(&metadata.names(retirement.callee, work)?, work)?;
        state.require_value(&metadata, retirement.callee, work)?;
        state.move_value(argument.id(), argument.ty(), &metadata, work)?;
        state.apply_call(
            &metadata,
            retirement.callee,
            argument.ty(),
            &Type::Unit,
            work,
        )?;
    }
    state.phases.phase(scope, work).map_err(failure)
}

/// Private body-check contract: each invocation validates the callable rho and
/// domain. Their concrete live premises are stable frames, not stored chi.
fn body_contract(
    contract: AuthorityContract,
    bound: &ScopeSupport,
    parameter: &ScopeSupport,
    work: &mut TypeWorkBudget,
) -> Result<AuthorityContract, UsageError> {
    let mut added = Vec::new();
    for atom in bound.atoms().iter().chain(parameter.atoms()) {
        charge(work, 1)?;
        let SupportAtom::Scope(scope) = atom else {
            continue;
        };
        charge(work, contract.steps().len())?;
        if let Some(step) = contract.steps().iter().find(|step| step.scope() == *scope) {
            if step.before() != ScopePhase::Live {
                return Err(UsageError::rule(
                    "callable support conflicts with its declared prephase",
                ));
            }
        } else {
            charge(work, added.len())?;
            if !added
                .iter()
                .any(|step: &AuthorityStep| step.scope() == *scope)
            {
                push(
                    &mut added,
                    AuthorityStep::new(*scope, ScopePhase::Live, ScopePhase::Live),
                    work,
                )?;
            }
        }
    }
    if added.is_empty() {
        return Ok(contract);
    }
    AuthorityContract::with_apartness_with_budget(
        contract.steps().iter().copied().chain(added),
        contract.apartness().iter().copied(),
        work,
    )
    .map_err(|error| match error {
        crate::types::QualificationFailure::Resource => UsageError::resource(),
        crate::types::QualificationFailure::Invalid => {
            UsageError::rule("invalid callable body-entry contract")
        }
    })
}

fn captures<'a, F: CoreOperationFamily>(
    nodes: &'a [StoredNode<F>],
    node: NodeId,
    binder_types: &HashMap<BinderId, &'a Type>,
    metadata: &Metadata<'_>,
    state: &mut State<'a>,
    jobs: &mut Vec<Job<'a>>,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let stored = &nodes[node.value() as usize];
    let (body, parameter, captured, strict) = match F::pure(&stored.kind) {
        Some(PureExprKind::Value(PureValue::Function(function))) => (
            function.body(),
            Some(function.parameter()),
            super::capture::function_capture_binders(nodes, function, work),
            false,
        ),
        _ => return Err(UsageError::rule("missing function body")),
    };
    let captured = captured.map_err(|error| match error {
        super::capture::Failure::Resource => UsageError::resource(),
        _ => UsageError::rule("the actual closure capture layout is invalid"),
    })?;
    let callable = function_view(&stored.ty, work)?
        .ok_or_else(|| UsageError::rule("a closure lacks a callable type"))?;
    let permissions = usage::permissions(metadata.registry, &stored.ty, work)?;
    let bound = metadata.support(&stored.ty, work)?;
    let exposed = NamesFootprint::exposed(metadata, OperationTypeMetadata::Type(&stored.ty), work)?;
    code_names(nodes, body, metadata, work)?.require_exposed(&exposed, work)?;
    // An Adapter delays a type-instantiation factory, not a term invocation.
    // Its body returns the whole callable; that callable's chi stays latent.
    let factory = parameter.is_none();
    if factory && (permissions != ValueUsage::Unrestricted || !bound.is_empty()) {
        return Err(UsageError::rule(
            "restricted or supported adapter factories are not supported",
        ));
    }
    let contract = if factory {
        AuthorityContract::identity()
    } else {
        metadata
            .registry
            .formed_callable_authority_with_scope_lookup_with_budget(
                &stored.ty,
                &|id| metadata.scope_parameters.contains(&id),
                work,
            )
            .map_err(failure)?
    };
    let result = if factory {
        &stored.ty
    } else {
        callable.value()
    };
    let parameter_support = match parameter {
        Some(parameter) => metadata.support(parameter.ty(), work)?,
        None => ScopeSupport::empty(),
    };
    let contract = body_contract(contract, &bound, &parameter_support, work)?;
    let mut latent = State {
        phases: PhaseContext::from_contract(&contract, work).map_err(failure)?,
        names: copy(&state.names, work)?,
        ..State::default()
    };
    if let Some(parameter) = parameter {
        latent.introduce(parameter, metadata, work)?;
        for atom in parameter_support.atoms() {
            if matches!(atom, SupportAtom::TypeParameter(_)) {
                push(&mut latent.symbols, *atom, work)?;
            }
        }
    }
    for binder in captured {
        charge(work, 1)?;
        let ty = *binder_types
            .get(&binder)
            .ok_or_else(|| UsageError::rule("a captured binding lacks an authenticated type"))?;
        let support = metadata.support(ty, work)?;
        // Without an actual-Names carrier, hidden environment/code Names
        // refuse at formation, including for a closure discarded locally.
        NamesFootprint::field(metadata, OperationTypeMetadata::Type(ty), work)?
            .require_exposed(&exposed, work)?;
        let captured_permissions = usage::permissions(metadata.registry, ty, work)?;
        for atom in support.atoms() {
            charge(work, 1)?;
            match atom {
                SupportAtom::Scope(_) => {}
                SupportAtom::TypeParameter(_)
                    if captured_permissions == ValueUsage::Unrestricted => {}
                _ => {
                    return Err(UsageError::rule(
                        "this symbolic or evidence capture is not supported",
                    ));
                }
            }
        }
        if factory && (captured_permissions != ValueUsage::Unrestricted || !support.is_empty()) {
            return Err(UsageError::rule(
                "an adapter factory requires closed unrestricted captures",
            ));
        }
        if (permissions.allows_copy() && !captured_permissions.allows_copy())
            || (permissions.allows_drop() && !captured_permissions.allows_drop())
        {
            return Err(UsageError::rule(
                "a callable grants permissions forbidden by its actual captures",
            ));
        }
        if state.polymorphic > 0
            && (captured_permissions != ValueUsage::Unrestricted || !support.is_empty())
        {
            return Err(UsageError::rule(
                "restricted or supported polymorphic capture is not supported",
            ));
        }
        for atom in support.atoms() {
            charge(work, bound.atoms().len().saturating_add(1))?;
            if !bound.atoms().contains(atom) {
                return Err(UsageError::rule("a callable erases actual capture support"));
            }
        }
        if strict {
            state.require_value(metadata, ty, work)?;
        } else {
            state.move_value(binder, ty, metadata, work)?;
        }
        // Creation just authenticated the actual field. Re-establish only its
        // validity for each separately checked invocation, never ambient facts.
        latent.accept_call_result(metadata, ty, work)?;
        if captured_permissions == ValueUsage::Linear {
            charge(work, 1)?;
            latent
                .mandatory
                .try_reserve(1)
                .map_err(|_| UsageError::resource())?;
            latent.mandatory.insert(binder, ty);
        }
    }
    // Default Host construction has no backing supported by a foreign Scope.
    // Captures transfer into the body; its frame must not retain the whole rho.
    push(
        jobs,
        Job {
            root: body,
            state: latent,
            contract,
            result: Some(result),
        },
        work,
    )
}

pub(super) fn check<F: CoreOperationFamily>(
    nodes: &[StoredNode<F>],
    roots: &[NodeId],
    registry: &ResolvedRegistry,
    overrides: &HashMap<usize, NodeId>,
    work: &mut TypeWorkBudget,
) -> Result<(), UsageError> {
    let mut metadata = Metadata {
        registry,
        scope_parameters: HashSet::new(),
    };
    let mut binder_types = HashMap::new();
    charge(work, nodes.len())?;
    binder_types
        .try_reserve(nodes.len())
        .map_err(|_| UsageError::resource())?;
    charge(
        work,
        registry
            .nominals()
            .len()
            .checked_add(registry.lexical_nominals().len())
            .ok_or_else(UsageError::resource)?,
    )?;
    let mut feature = registry
        .nominals()
        .iter()
        .chain(registry.lexical_nominals())
        .any(|nominal| nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope);
    for stored in nodes {
        match F::pure(&stored.kind) {
            Some(PureExprKind::Variable(variable)) => {
                binder_types.insert(variable.binder(), &stored.ty);
            }
            Some(PureExprKind::Computation(PureComputation::TypeAbstraction(abstraction))) => {
                for (id, kind) in abstraction.parameters() {
                    charge(work, 1)?;
                    if *kind == Kind::Scope {
                        feature = true;
                        metadata
                            .scope_parameters
                            .try_reserve(1)
                            .map_err(|_| UsageError::resource())?;
                        metadata.scope_parameters.insert(*id);
                    }
                }
            }
            _ => {}
        }
        for field in metadata_fields(stored, work)? {
            scan_metadata(&mut metadata, field, &mut feature, work)?;
        }
    }
    if !feature {
        return Ok(());
    }
    // Metadata is checked independently of executed children. In particular,
    // authenticated Handler overrides do not bypass latent clause metadata.
    for stored in nodes {
        let mut owned = Vec::new();
        match F::pure(&stored.kind) {
            Some(PureExprKind::Value(PureValue::Function(function))) => {
                push(&mut owned, function.parameter(), work)?
            }
            Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                push(&mut owned, binding.binder(), work)?
            }
            Some(PureExprKind::Computation(PureComputation::RecursiveBind(binding))) => {
                for member in binding.members() {
                    push(&mut owned, member.binder(), work)?;
                }
            }
            Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
                for arm in selection.arms() {
                    for binder in arm.pattern().binder_iter() {
                        push(&mut owned, binder, work)?;
                    }
                }
            }
            _ => {}
        }
        let mut allocation_failed = false;
        F::visit_operation_binders(&stored.kind, &mut |binder| {
            if allocation_failed {
                return;
            }
            if work.charge(1).is_err() || owned.try_reserve(1).is_err() {
                allocation_failed = true;
            } else {
                owned.push(binder);
            }
        });
        if allocation_failed {
            return Err(UsageError::resource());
        }
        charge(work, owned.len())?;
        binder_types
            .try_reserve(owned.len())
            .map_err(|_| UsageError::resource())?;
        for binder in owned {
            binder_types.insert(binder.id(), binder.ty());
        }
        let fields = metadata_fields(stored, work)?;
        for field in fields {
            match field {
                OperationTypeMetadata::Type(ty) => {
                    metadata.names(ty, work)?;
                    metadata.formed(ty, work)?;
                }
                OperationTypeMetadata::Row(row) => {
                    metadata.row_names(row, work)?;
                }
                OperationTypeMetadata::Argument(argument) => {
                    metadata.argument_names(argument, &mut Vec::new(), work)?;
                    let mut error = None;
                    visit_argument_structure_with_budget(argument, work, |component, work| {
                        if let TypeStructureNode::Type(ty) = component
                            && let Err(found) = metadata.formed(ty, work)
                        {
                            error = Some(found);
                            return Ok(true);
                        }
                        Ok(false)
                    })
                    .map_err(|()| UsageError::resource())?;
                    if let Some(error) = error {
                        return Err(error);
                    }
                }
                OperationTypeMetadata::Pattern(pattern) => {
                    for binder in pattern.binder_iter() {
                        metadata.names(binder.ty(), work)?;
                        metadata.formed(binder.ty(), work)?;
                    }
                }
            }
        }
    }
    let mut jobs = Vec::new();
    for &root in roots {
        push(
            &mut jobs,
            Job {
                root,
                state: State::default(),
                contract: AuthorityContract::identity(),
                result: None,
            },
            work,
        )?;
    }
    while let Some(Job {
        root,
        mut state,
        contract,
        result,
    }) = jobs.pop()
    {
        let mut tasks = Vec::new();
        push(&mut tasks, Task::Eval(root), work)?;
        while let Some(task) = tasks.pop() {
            charge(work, 1)?;
            match task {
                Task::Eval(node) => {
                    let stored = nodes
                        .get(node.value() as usize)
                        .ok_or_else(|| UsageError::rule("missing authority graph node"))?;
                    for field in metadata_fields(stored, work)? {
                        let names = match field {
                            OperationTypeMetadata::Type(ty) => metadata.names(ty, work)?,
                            OperationTypeMetadata::Row(row) => metadata.row_names(row, work)?,
                            OperationTypeMetadata::Argument(argument) => {
                                let mut names = Vec::new();
                                metadata.argument_names(argument, &mut names, work)?;
                                names
                            }
                            OperationTypeMetadata::Pattern(_) => {
                                unreachable!("patterns were flattened")
                            }
                        };
                        state.require_names(&names, work)?;
                    }
                    push(&mut tasks, Task::Finish(node), work)?;
                    if let Some(body) = overrides.get(&(node.value() as usize)) {
                        push(&mut tasks, Task::Eval(*body), work)?;
                        continue;
                    }
                    if let Some(PureExprKind::Computation(PureComputation::TypeApplication(
                        application,
                    ))) = F::pure(&stored.kind)
                        && let Some(scheme) = nodes.get(application.function().value() as usize)
                        && matches!(scheme.ty, Type::Forall(..))
                        && let Some(PureExprKind::Value(PureValue::Constructor(constructor))) =
                            F::pure(&scheme.kind)
                        && registry
                            .constructor(constructor.constructor())
                            .is_some_and(|fact| fact.payload.is_none())
                    {
                        // The scheme contributes lexical names. Only the instantiated
                        // constructor value has support to check here, at Finish.
                        state.require_names(&metadata.names(&scheme.ty, work)?, work)?;
                        continue;
                    }
                    match F::pure(&stored.kind) {
                        Some(PureExprKind::Variable(variable)) => {
                            state.move_value(variable.binder(), &stored.ty, &metadata, work)?
                        }
                        Some(PureExprKind::Value(PureValue::Function(_))) => captures(
                            nodes,
                            node,
                            &binder_types,
                            &metadata,
                            &mut state,
                            &mut jobs,
                            work,
                        )?,
                        Some(PureExprKind::Computation(PureComputation::Bind(binding))) => {
                            push(
                                &mut tasks,
                                Task::Bind(node, binding.binder(), binding.body()),
                                work,
                            )?;
                            push(&mut tasks, Task::Eval(binding.initializer()), work)?;
                        }
                        Some(PureExprKind::Computation(PureComputation::Match(selection))) => {
                            push(&mut tasks, Task::Select(node), work)?;
                            push(&mut tasks, Task::Eval(selection.scrutinee()), work)?;
                        }
                        Some(PureExprKind::Computation(PureComputation::LocalNominalScope(
                            scope,
                        ))) => {
                            if registry.nominal(scope.owner()).is_some_and(|nominal| {
                                nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
                            }) {
                                let scope_name = ScopeAtom::Nominal(scope.owner());
                                state
                                    .phases
                                    .open_fresh(scope_name, &state.names, work)
                                    .map_err(failure)?;
                                let mark = state.names.len();
                                add_name(&mut state.names, scope_name, work)?;
                                push(&mut tasks, Task::EndScope(scope_name, mark, node), work)?;
                            }
                            push(&mut tasks, Task::Eval(scope.body()), work)?;
                        }
                        Some(PureExprKind::Computation(PureComputation::TypeAbstraction(
                            abstraction,
                        ))) => {
                            if usage::permissions(registry, &stored.ty, work)?
                                != ValueUsage::Unrestricted
                                || !metadata.support(&stored.ty, work)?.is_empty()
                            {
                                return Err(UsageError::rule(
                                    "restricted or supported type abstraction is not supported",
                                ));
                            }
                            let mark = state.names.len();
                            let previous = state.polymorphic;
                            state.polymorphic = state
                                .polymorphic
                                .checked_add(1)
                                .ok_or_else(UsageError::resource)?;
                            for (id, kind) in abstraction.parameters() {
                                if *kind == Kind::Scope {
                                    add_name(&mut state.names, ScopeAtom::Variable(*id), work)?;
                                }
                            }
                            push(&mut tasks, Task::EndAbstraction(mark, previous), work)?;
                            push(&mut tasks, Task::Eval(abstraction.body()), work)?;
                        }
                        Some(PureExprKind::Computation(PureComputation::RecursiveBind(
                            binding,
                        ))) => {
                            for member in binding.members() {
                                let ty = member.binder().ty();
                                if usage::permissions(registry, ty, work)?
                                    != ValueUsage::Unrestricted
                                    || !metadata.support(ty, work)?.is_empty()
                                    || !metadata.names(ty, work)?.is_empty()
                                {
                                    return Err(UsageError::rule(
                                        "restricted or Scope-bearing recursion is not supported",
                                    ));
                                }
                            }
                            push(
                                &mut tasks,
                                Task::Children {
                                    node,
                                    next: 0,
                                    count: F::child_count(&stored.kind),
                                    mark: state.held.len(),
                                },
                                work,
                            )?;
                        }
                        _ => {
                            let count = F::child_count(&stored.kind);
                            push(
                                &mut tasks,
                                Task::Children {
                                    node,
                                    next: 0,
                                    count,
                                    mark: state.held.len(),
                                },
                                work,
                            )?;
                        }
                    }
                }
                Task::Finish(node) => {
                    state.require_value(&metadata, &nodes[node.value() as usize].ty, work)?
                }
                Task::Bind(node, binder, body) => {
                    let Some(PureExprKind::Computation(PureComputation::Bind(binding))) =
                        F::pure(&nodes[node.value() as usize].kind)
                    else {
                        unreachable!()
                    };
                    metadata.restrict(
                        &nodes[binding.initializer().value() as usize].ty,
                        binder.ty(),
                        work,
                    )?;
                    state.require_value(&metadata, binder.ty(), work)?;
                    state.introduce(binder, &metadata, work)?;
                    push(&mut tasks, Task::EndBind(binder.id()), work)?;
                    push(&mut tasks, Task::Eval(body), work)?;
                }
                Task::EndBind(binder) => {
                    charge(work, 1)?;
                    if state.mandatory.contains_key(&binder) {
                        return Err(UsageError::rule("a mandatory binding remains unconsumed"));
                    }
                }
                Task::Children {
                    node,
                    next,
                    count,
                    mark,
                } => {
                    if next == count {
                        push(&mut tasks, Task::Dispatch { node, mark }, work)?;
                    } else {
                        let child = F::child_at(&nodes[node.value() as usize].kind, next)
                            .ok_or_else(|| UsageError::rule("missing strict operand"))?;
                        push(
                            &mut tasks,
                            Task::Child {
                                node,
                                next: next + 1,
                                count,
                                mark,
                                child,
                            },
                            work,
                        )?;
                        push(&mut tasks, Task::Eval(child), work)?;
                    }
                }
                Task::Child {
                    node,
                    next,
                    count,
                    mark,
                    child,
                } => {
                    push(&mut state.held, &nodes[child.value() as usize].ty, work)?;
                    push(
                        &mut tasks,
                        Task::Children {
                            node,
                            next,
                            count,
                            mark,
                        },
                        work,
                    )?;
                }
                Task::Dispatch { node, mark } => {
                    state.held.truncate(mark);
                    let stored = &nodes[node.value() as usize];
                    if let Some(PureExprKind::Computation(PureComputation::Apply(application))) =
                        F::pure(&stored.kind)
                    {
                        state.apply_call(
                            &metadata,
                            &nodes[application.function().value() as usize].ty,
                            &nodes[application.argument().value() as usize].ty,
                            &stored.ty,
                            work,
                        )?;
                    } else if let Some(chi) = F::native_authority_contract(
                        &stored.kind,
                        registry,
                        &|id| metadata.scope_parameters.contains(&id),
                        &mut |units| work.charge(units),
                    )
                    .map_err(|resource| {
                        if resource {
                            UsageError::resource()
                        } else {
                            UsageError::rule(
                                "this operation lacks an authenticated authority contract",
                            )
                        }
                    })? {
                        state.apply(&metadata, &chi, work)?;
                    }
                }
                Task::Select(node) => {
                    let incoming = state.fork(work)?;
                    push(
                        &mut tasks,
                        Task::NextBranch(Branch {
                            node,
                            next: 0,
                            incoming,
                            outgoing: None,
                        }),
                        work,
                    )?;
                }
                Task::NextBranch(mut branch) => {
                    let Some(PureExprKind::Computation(PureComputation::Match(selection))) =
                        F::pure(&nodes[branch.node.value() as usize].kind)
                    else {
                        unreachable!()
                    };
                    if let Some(arm) = selection.arms().get(branch.next) {
                        state = branch.incoming.fork(work)?;
                        branch.next += 1;
                        for binder in arm.pattern().binder_iter() {
                            state.introduce(binder, &metadata, work)?;
                        }
                        push(&mut tasks, Task::EndBranch(branch, arm.pattern()), work)?;
                        push(&mut tasks, Task::Eval(arm.body()), work)?;
                    } else {
                        state = branch.outgoing.ok_or_else(|| {
                            UsageError::rule("an authority match has no branches")
                        })?;
                    }
                }
                Task::EndBranch(mut branch, pattern) => {
                    for binder in pattern.binder_iter() {
                        charge(work, 1)?;
                        if state.mandatory.contains_key(&binder.id()) {
                            return Err(UsageError::rule(
                                "a branch leaves a mandatory pattern binding",
                            ));
                        }
                    }
                    let outgoing = std::mem::take(&mut state);
                    if let Some(previous) = &mut branch.outgoing {
                        previous.join(outgoing, work)?;
                    } else {
                        branch.outgoing = Some(outgoing);
                    }
                    push(&mut tasks, Task::NextBranch(branch), work)?;
                }
                Task::EndScope(scope, mark, node) => {
                    let stored = &nodes[node.value() as usize];
                    let mut outgoing = metadata.names(&stored.ty, work)?;
                    for name in metadata.row_names(F::effect_row(&stored.effects), work)? {
                        add_name(&mut outgoing, name, work)?;
                    }
                    for ty in state
                        .held
                        .iter()
                        .copied()
                        .chain(state.mandatory.values().copied())
                    {
                        for name in metadata.names(ty, work)? {
                            add_name(&mut outgoing, name, work)?;
                        }
                    }
                    charge(work, outgoing.len())?;
                    if outgoing.contains(&scope) {
                        return Err(UsageError::rule(
                            "a lexical Scope escapes through outgoing Names",
                        ));
                    }
                    state.phases.project_closed(scope, work).map_err(failure)?;
                    state.names.truncate(mark);
                }
                Task::EndAbstraction(mark, previous) => {
                    state.names.truncate(mark);
                    state.polymorphic = previous;
                }
            }
        }
        if let Some(result) = result {
            metadata.restrict(&nodes[root.value() as usize].ty, result, work)?;
            state.require_value(&metadata, result, work)?;
        }
        if !state.mandatory.is_empty() {
            return Err(UsageError::rule(
                "a callable leaves mandatory input or captured authority",
            ));
        }
        if !state
            .phases
            .matches_postconditions(&contract, work)
            .map_err(failure)?
        {
            return Err(UsageError::rule(
                "the body does not establish its declared authority postconditions",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::{
            binding::BindingNode,
            dialect::{ArenaId, DialectId, PureOperationFamily},
            effect::EffectOperationFamily,
            function::FunctionNode,
            literal::{BooleanNode, UnitNode},
            type_ops::{LocalNominalScopeNode, TypeAbstractionNode, TypeApplicationNode},
            variable::VariableNode,
        },
        resolved::{ResolvedNominalType, ResolvedTypeVariable},
        source::{ByteRange, Origin, SourceFile},
        types::{
            AuthorityStep, ComputationType, EffectRowVariable, InferenceVariableId, NominalTypeId,
            ScopePhase,
        },
    };

    type Nodes = Vec<StoredNode<PureOperationFamily>>;
    fn append<F: CoreOperationFamily>(
        nodes: &mut Vec<StoredNode<F>>,
        ty: Type,
        kind: PureExprKind,
    ) -> NodeId {
        let node = NodeId::new(ArenaId::new(0), nodes.len() as u32);
        nodes.push(StoredNode {
            dialect: DialectId::named(F::DIALECT_NAME),
            ty,
            effects: F::store_effects(EffectRow::empty()),
            origin: None,
            kind: F::from_pure(kind),
        });
        node
    }
    fn unit<F: CoreOperationFamily>(nodes: &mut Vec<StoredNode<F>>) -> NodeId {
        append(
            nodes,
            Type::Unit,
            PureExprKind::Value(PureValue::Unit(UnitNode)),
        )
    }
    fn origin() -> Origin {
        let source = SourceFile::new("qualified-core.ash", "scope<S> { () }").unwrap();
        Origin::Source(source.span(ByteRange::new(0, 15).unwrap()).unwrap())
    }
    fn binder(id: u32, ty: Type) -> TypedBinder {
        TypedBinder::new(ArenaId::new(0), BinderId::new(id), ty, origin())
    }
    fn chi(scope: ScopeAtom, phase: ScopePhase) -> AuthorityContract {
        AuthorityContract::new_with_budget(
            [AuthorityStep::new(scope, phase, phase)],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    }
    fn supported(scope: ScopeAtom) -> Type {
        Type::Qualified(
            Box::new(Type::Unit),
            ValueUsage::Unrestricted,
            ScopeSupport::new_with_budget(
                [SupportAtom::Scope(scope)],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        )
    }
    fn checks(
        nodes: &[StoredNode<PureOperationFamily>],
        root: NodeId,
        registry: &ResolvedRegistry,
        work: &mut TypeWorkBudget,
    ) -> Result<(), UsageError> {
        check(nodes, &[root], registry, &HashMap::new(), work)
    }
    fn latent(live: bool, depth: usize) -> (Nodes, NodeId) {
        let scope_parameter = TypeVariableId::generated(700);
        let scope = ScopeAtom::Variable(scope_parameter);
        let parameter = binder(0, supported(scope));
        let mut nodes = Vec::new();
        let mut body = append(
            &mut nodes,
            supported(scope),
            PureExprKind::Variable(VariableNode::new(parameter.id())),
        );
        for index in 0..depth {
            let initializer = unit(&mut nodes);
            body = append(
                &mut nodes,
                supported(scope),
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(1000 + index as u32, Type::Unit),
                    initializer,
                    body,
                ))),
            );
        }
        let contract = if live {
            chi(scope, ScopePhase::Live)
        } else {
            AuthorityContract::identity()
        };
        let callable = Type::function_computation(
            supported(scope),
            ComputationType::with_authority(supported(scope), EffectRow::empty(), contract),
        );
        let function = append(
            &mut nodes,
            callable.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(parameter, body))),
        );
        let root = append(
            &mut nodes,
            Type::Forall(
                Box::new([(scope_parameter, Kind::Scope)]),
                Box::new(callable),
            ),
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                vec![(scope_parameter, Kind::Scope)],
                function,
            ))),
        );
        (nodes, root)
    }
    fn dormant(escape: bool) -> (Nodes, NodeId, ResolvedRegistry) {
        let source = SourceFile::new("qualified-scope.ash", "scope<S> { () }").unwrap();
        let owner = NominalTypeId::lexical(source.id(), 0);
        let scope = ScopeAtom::Nominal(owner);
        let declaration = ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::Scope,
            usage: ValueUsage::Unrestricted,
            support: Some(ScopeSupport::empty()),
            spelling: "S".to_owned(),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: Origin::Source(source.span(ByteRange::new(0, 15).unwrap()).unwrap()),
        };
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new())
            .with_lexical_nominals_with_budget(
                vec![declaration],
                Vec::new(),
                vec![(owner, Vec::new())],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        let mut nodes = Vec::new();
        let body = unit(&mut nodes);
        let callable = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                chi(scope, ScopePhase::Unissued),
            ),
        );
        let function = append(
            &mut nodes,
            callable.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(0, Type::Unit),
                body,
            ))),
        );
        let (body, result) = if escape {
            (function, callable)
        } else {
            (
                append(
                    &mut nodes,
                    Type::Unit,
                    PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                        binder(1, callable),
                        function,
                        body,
                    ))),
                ),
                Type::Unit,
            )
        };
        let root = append(
            &mut nodes,
            result,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, body),
            )),
        );
        (nodes, root, registry)
    }

    #[test]
    fn closed_unit_has_no_authority_obligation() {
        let mut nodes = Vec::new();
        let root = unit(&mut nodes);
        checks(
            &nodes,
            root,
            &ResolvedRegistry::new(Vec::new(), Vec::new()),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
    }
    #[test]
    fn latent_supported_domain_supplies_live_entry_with_or_without_an_explicit_step() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let (nodes, root) = latent(true, 0);
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
        let (nodes, root) = latent(false, 0);
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
    }
    #[test]
    fn nominal_scope_domain_supplies_its_live_body_entry() {
        let source =
            SourceFile::new("qualified-support.ash", "foreign type View<S: Scope>").unwrap();
        let owner = NominalTypeId::new(source.id(), 0);
        let template = TypeVariableId::generated(710);
        let formal = TypeVariableId::generated(711);
        let scope = ScopeAtom::Variable(formal);
        let registry = ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: ResolvedNominalDeclarationKind::ForeignAbstract,
                usage: ValueUsage::Unrestricted,
                support: Some(
                    ScopeSupport::new_with_budget(
                        [SupportAtom::Scope(ScopeAtom::Variable(template))],
                        &mut TypeWorkBudget::unbounded(),
                    )
                    .unwrap(),
                ),
                spelling: "View".to_owned(),
                constructors: Box::new([]),
                representation: None,
                representation_provenance: None,
                origin: origin(),
            }],
            Vec::new(),
        )
        .with_type_parameters(vec![(
            owner,
            vec![ResolvedTypeVariable {
                id: template,
                spelling: "S".to_owned(),
                kind: Kind::Scope,
                origin: origin(),
            }],
        )]);
        for live in [true, false] {
            let value = Type::Application(
                Box::new(Type::Nominal(owner)),
                Box::new(Type::Variable(formal)),
            );
            let parameter = binder(0, value.clone());
            let mut nodes = Vec::new();
            let body = append(
                &mut nodes,
                value.clone(),
                PureExprKind::Variable(VariableNode::new(parameter.id())),
            );
            let contract = if live {
                chi(scope, ScopePhase::Live)
            } else {
                AuthorityContract::identity()
            };
            let callable = Type::function_computation(
                value.clone(),
                ComputationType::with_authority(value, EffectRow::empty(), contract),
            );
            let function = append(
                &mut nodes,
                callable.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(parameter, body))),
            );
            let root = append(
                &mut nodes,
                Type::Forall(Box::new([(formal, Kind::Scope)]), Box::new(callable)),
                PureExprKind::Computation(PureComputation::TypeAbstraction(
                    TypeAbstractionNode::new(vec![(formal, Kind::Scope)], function),
                )),
            );
            let outcome = checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded());
            outcome.unwrap();
        }
    }
    #[test]
    fn unused_dormant_names_can_be_discarded_but_cannot_escape_a_fresh_scope() {
        let (nodes, root, registry) = dormant(false);
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
        let (nodes, root, registry) = dormant(true);
        assert!(
            !checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
    }
    #[test]
    fn captured_dormant_names_must_be_exposed_by_the_callable_type() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let scope = ScopeAtom::Nominal(owner);
        for escape in [false, true] {
            let mut nodes = Vec::new();
            let empty = unit(&mut nodes);
            let dormant_type = Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(
                    Type::Unit,
                    EffectRow::empty(),
                    chi(scope, ScopePhase::Unissued),
                ),
            );
            let dormant_value = append(
                &mut nodes,
                dormant_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(20, Type::Unit),
                    empty,
                ))),
            );
            let captured = binder(21, dormant_type.clone());
            let read = append(
                &mut nodes,
                dormant_type.clone(),
                PureExprKind::Variable(VariableNode::new(captured.id())),
            );
            let outer_body = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(22, dormant_type),
                    read,
                    empty,
                ))),
            );
            // With only type-carried Names, formation conservatively refuses a
            // hidden captured name even if that outer value would be discarded.
            // The positive exposes S without adding it to retained support.
            let outer_type = if escape {
                Type::function(Type::Unit, Type::Unit)
            } else {
                Type::function_computation(
                    Type::Unit,
                    ComputationType::with_authority(
                        Type::Unit,
                        EffectRow::empty(),
                        chi(scope, ScopePhase::Unissued),
                    ),
                )
            };
            let outer = append(
                &mut nodes,
                outer_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(23, Type::Unit),
                    outer_body,
                ))),
            );
            let (body, result) = if escape {
                (outer, outer_type)
            } else {
                (
                    append(
                        &mut nodes,
                        Type::Unit,
                        PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                            binder(24, outer_type),
                            outer,
                            empty,
                        ))),
                    ),
                    Type::Unit,
                )
            };
            let body = append(
                &mut nodes,
                result.clone(),
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    captured,
                    dormant_value,
                    body,
                ))),
            );
            let root = append(
                &mut nodes,
                result,
                PureExprKind::Computation(PureComputation::LocalNominalScope(
                    LocalNominalScopeNode::new(owner, body),
                )),
            );
            let outcome = checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded());
            if escape {
                assert!(!outcome.unwrap_err().resource);
            } else {
                outcome.unwrap();
            }
        }
    }
    #[test]
    fn free_type_names_in_captures_must_be_exposed_by_the_callable_type() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(720);
        for expose in [true, false] {
            let mut nodes = Vec::new();
            let empty = unit(&mut nodes);
            let captured_type = Type::function(Type::Variable(formal), Type::Bool);
            let captured = binder(30, captured_type.clone());
            let read = append(
                &mut nodes,
                captured_type.clone(),
                PureExprKind::Variable(VariableNode::new(captured.id())),
            );
            let outer_body = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(31, captured_type.clone()),
                    read,
                    empty,
                ))),
            );
            let outer_type = Type::function(
                if expose {
                    Type::Variable(formal)
                } else {
                    Type::Unit
                },
                Type::Unit,
            );
            let outer = append(
                &mut nodes,
                outer_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(
                        32,
                        if expose {
                            Type::Variable(formal)
                        } else {
                            Type::Unit
                        },
                    ),
                    outer_body,
                ))),
            );
            let enclosing_type = Type::function(captured_type, outer_type);
            let enclosing = append(
                &mut nodes,
                enclosing_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(captured, outer))),
            );
            let scheme = Type::Forall(Box::new([(formal, Kind::Type)]), Box::new(enclosing_type));
            let abstraction = append(
                &mut nodes,
                scheme.clone(),
                PureExprKind::Computation(PureComputation::TypeAbstraction(
                    TypeAbstractionNode::new(vec![(formal, Kind::Type)], enclosing),
                )),
            );
            let discarded = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(33, scheme),
                    abstraction,
                    empty,
                ))),
            );
            let root = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::LocalNominalScope(
                    LocalNominalScopeNode::new(owner, discarded),
                )),
            );
            let outcome = checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded());
            if expose {
                outcome.unwrap();
            } else {
                assert!(!outcome.unwrap_err().resource);
            }
        }
    }
    #[test]
    fn free_row_names_in_captures_must_be_exposed_by_the_callable_type() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(721);
        for expose in [true, false] {
            let mut nodes: Vec<StoredNode<EffectOperationFamily>> = Vec::new();
            let empty = unit(&mut nodes);
            let captured_type = Type::function_computation(
                Type::Unit,
                ComputationType::new(
                    Type::Unit,
                    EffectRow::open(EffectRowVariable::rigid(formal), Box::new([])),
                ),
            );
            let captured = binder(40, captured_type.clone());
            let read = append(
                &mut nodes,
                captured_type.clone(),
                PureExprKind::Variable(VariableNode::new(captured.id())),
            );
            let outer_body = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(41, captured_type.clone()),
                    read,
                    empty,
                ))),
            );
            let outer_type = if expose {
                captured_type.clone()
            } else {
                Type::function(Type::Unit, Type::Unit)
            };
            let outer = append(
                &mut nodes,
                outer_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(42, Type::Unit),
                    outer_body,
                ))),
            );
            let enclosing_type = Type::function(captured_type, outer_type);
            let enclosing = append(
                &mut nodes,
                enclosing_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(captured, outer))),
            );
            let scheme = Type::Forall(
                Box::new([(formal, Kind::EffectRow)]),
                Box::new(enclosing_type),
            );
            let abstraction = append(
                &mut nodes,
                scheme.clone(),
                PureExprKind::Computation(PureComputation::TypeAbstraction(
                    TypeAbstractionNode::new(vec![(formal, Kind::EffectRow)], enclosing),
                )),
            );
            let discarded = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(43, scheme),
                    abstraction,
                    empty,
                ))),
            );
            let root = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::LocalNominalScope(
                    LocalNominalScopeNode::new(owner, discarded),
                )),
            );
            let outcome = check(
                &nodes,
                &[root],
                &registry,
                &HashMap::new(),
                &mut TypeWorkBudget::unbounded(),
            );
            if expose {
                outcome.unwrap();
            } else {
                assert!(!outcome.unwrap_err().resource);
            }
        }
    }
    #[test]
    fn bound_forall_names_in_a_closed_capture_do_not_escape() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(722);
        let mut nodes: Nodes = Vec::new();
        let empty = unit(&mut nodes);
        let truth = append(
            &mut nodes,
            Type::Bool,
            PureExprKind::Value(PureValue::Boolean(BooleanNode::new(true))),
        );
        let inner_type = Type::function(Type::Variable(formal), Type::Bool);
        let inner = append(
            &mut nodes,
            inner_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(50, Type::Variable(formal)),
                truth,
            ))),
        );
        let scheme = Type::Forall(Box::new([(formal, Kind::Type)]), Box::new(inner_type));
        let abstraction = append(
            &mut nodes,
            scheme.clone(),
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                vec![(formal, Kind::Type)],
                inner,
            ))),
        );
        let captured = binder(51, scheme.clone());
        let read = append(
            &mut nodes,
            scheme.clone(),
            PureExprKind::Variable(VariableNode::new(captured.id())),
        );
        let outer_body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(52, scheme),
                read,
                empty,
            ))),
        );
        let outer_type = Type::function(Type::Unit, Type::Unit);
        let outer = append(
            &mut nodes,
            outer_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(53, Type::Unit),
                outer_body,
            ))),
        );
        let discarded = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(54, outer_type),
                outer,
                empty,
            ))),
        );
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                captured,
                abstraction,
                discarded,
            ))),
        );
        let root = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, body),
            )),
        );
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
    }
    #[test]
    fn free_scope_names_in_latent_code_must_be_exposed_by_the_callable_type() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let scope = ScopeAtom::Nominal(owner);
        for escape in [false, true] {
            let mut nodes: Nodes = Vec::new();
            let empty = unit(&mut nodes);
            let dormant_type = Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(
                    Type::Unit,
                    EffectRow::empty(),
                    chi(scope, ScopePhase::Unissued),
                ),
            );
            let dormant_value = append(
                &mut nodes,
                dormant_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(60, Type::Unit),
                    empty,
                ))),
            );
            let outer_body = append(
                &mut nodes,
                Type::Unit,
                PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                    binder(61, dormant_type),
                    dormant_value,
                    empty,
                ))),
            );
            let outer_type = if escape {
                Type::function(Type::Unit, Type::Unit)
            } else {
                Type::function_computation(
                    Type::Unit,
                    ComputationType::with_authority(
                        Type::Unit,
                        EffectRow::empty(),
                        chi(scope, ScopePhase::Unissued),
                    ),
                )
            };
            let outer = append(
                &mut nodes,
                outer_type.clone(),
                PureExprKind::Value(PureValue::Function(FunctionNode::new(
                    binder(62, Type::Unit),
                    outer_body,
                ))),
            );
            let (body, result) = if escape {
                (outer, outer_type)
            } else {
                (
                    append(
                        &mut nodes,
                        Type::Unit,
                        PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                            binder(63, outer_type),
                            outer,
                            empty,
                        ))),
                    ),
                    Type::Unit,
                )
            };
            let root = append(
                &mut nodes,
                result,
                PureExprKind::Computation(PureComputation::LocalNominalScope(
                    LocalNominalScopeNode::new(owner, body),
                )),
            );
            let outcome = checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded());
            if escape {
                assert!(!outcome.unwrap_err().resource);
            } else {
                outcome.unwrap();
            }
        }
    }
    #[test]
    fn a_scope_introduced_inside_latent_code_is_not_a_free_name() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let mut nodes: Nodes = Vec::new();
        let empty = unit(&mut nodes);
        let dormant_type = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                chi(ScopeAtom::Nominal(owner), ScopePhase::Unissued),
            ),
        );
        let dormant_value = append(
            &mut nodes,
            dormant_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(64, Type::Unit),
                empty,
            ))),
        );
        let discard = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(65, dormant_type),
                dormant_value,
                empty,
            ))),
        );
        let local = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, discard),
            )),
        );
        let root = append(
            &mut nodes,
            Type::function(Type::Unit, Type::Unit),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(66, Type::Unit),
                local,
            ))),
        );
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
    }
    #[test]
    fn a_type_parameter_introduced_inside_latent_code_is_not_a_free_name() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(732);
        let mut nodes: Nodes = Vec::new();
        let empty = unit(&mut nodes);
        let inner_type = Type::function(Type::Variable(formal), Type::Unit);
        let inner = append(
            &mut nodes,
            inner_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(72, Type::Variable(formal)),
                empty,
            ))),
        );
        let scheme = Type::Forall(Box::new([(formal, Kind::Type)]), Box::new(inner_type));
        let abstracted = append(
            &mut nodes,
            scheme.clone(),
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                vec![(formal, Kind::Type)],
                inner,
            ))),
        );
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(73, scheme),
                abstracted,
                empty,
            ))),
        );
        let outer_type = Type::function(Type::Unit, Type::Unit);
        let outer = append(
            &mut nodes,
            outer_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(74, Type::Unit),
                body,
            ))),
        );
        let root = append(
            &mut nodes,
            outer_type,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, outer),
            )),
        );
        checks(&nodes, root, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
    }
    fn code_parameter_names(expose: bool, row: bool) -> Result<(), UsageError> {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(730);
        let inner_formal = TypeVariableId::generated(731);
        let kind = if row { Kind::EffectRow } else { Kind::Type };
        let mut nodes: Vec<StoredNode<EffectOperationFamily>> = Vec::new();
        let empty = unit(&mut nodes);
        let inner_type = Type::Forall(
            Box::new([(inner_formal, kind.clone())]),
            Box::new(Type::Unit),
        );
        let constant = append(
            &mut nodes,
            inner_type,
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                vec![(inner_formal, kind.clone())],
                empty,
            ))),
        );
        let application = if row {
            TypeApplicationNode::new_with_row_arguments(
                constant,
                Vec::new(),
                vec![EffectRow::open(
                    EffectRowVariable::rigid(formal),
                    Box::new([]),
                )],
            )
        } else {
            TypeApplicationNode::new(constant, vec![Type::Variable(formal)])
        };
        let body = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::TypeApplication(application)),
        );
        let domain = if expose && !row {
            Type::Variable(formal)
        } else {
            Type::Unit
        };
        let outer_type = if expose && row {
            Type::function_computation(
                domain.clone(),
                ComputationType::new(
                    Type::Unit,
                    EffectRow::open(EffectRowVariable::rigid(formal), Box::new([])),
                ),
            )
        } else {
            Type::function(domain.clone(), Type::Unit)
        };
        let outer = append(
            &mut nodes,
            outer_type.clone(),
            PureExprKind::Value(PureValue::Function(FunctionNode::new(
                binder(70, domain),
                body,
            ))),
        );
        let scheme = Type::Forall(Box::new([(formal, kind.clone())]), Box::new(outer_type));
        let abstraction = append(
            &mut nodes,
            scheme.clone(),
            PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
                vec![(formal, kind)],
                outer,
            ))),
        );
        let discard = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::Bind(BindingNode::new(
                binder(71, scheme),
                abstraction,
                empty,
            ))),
        );
        let root = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, discard),
            )),
        );
        check(
            &nodes,
            &[root],
            &registry,
            &HashMap::new(),
            &mut TypeWorkBudget::unbounded(),
        )
    }
    #[test]
    fn free_type_names_in_erased_latent_code_actuals_must_be_exposed() {
        code_parameter_names(true, false).unwrap();
        assert!(!code_parameter_names(false, false).unwrap_err().resource);
    }
    #[test]
    fn free_row_names_in_erased_latent_code_actuals_must_be_exposed() {
        code_parameter_names(true, true).unwrap();
        assert!(!code_parameter_names(false, true).unwrap_err().resource);
    }
    #[test]
    fn scope_inference_never_establishes_a_published_name_or_phase() {
        let mut nodes = Vec::new();
        let root = append(
            &mut nodes,
            supported(ScopeAtom::Inference(InferenceVariableId::new(0))),
            PureExprKind::Value(PureValue::Unit(UnitNode)),
        );
        assert!(
            !checks(
                &nodes,
                root,
                &ResolvedRegistry::new(Vec::new(), Vec::new()),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }
    #[test]
    fn erased_type_actuals_cannot_hide_scope_inference_metadata() {
        let mut nodes = Vec::new();
        let parameter = TypeVariableId::generated(701);
        let callee = append(
            &mut nodes,
            Type::Forall(Box::new([(parameter, Kind::Type)]), Box::new(Type::Unit)),
            PureExprKind::Variable(VariableNode::new(BinderId::new(0))),
        );
        let root = append(
            &mut nodes,
            Type::Unit,
            PureExprKind::Computation(PureComputation::TypeApplication(TypeApplicationNode::new(
                callee,
                vec![supported(ScopeAtom::Inference(InferenceVariableId::new(1)))],
            ))),
        );
        assert!(
            !checks(
                &nodes,
                root,
                &ResolvedRegistry::new(Vec::new(), Vec::new()),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap_err()
            .resource
        );
    }
    #[test]
    fn erased_scope_actuals_require_their_lexical_scope_at_each_occurrence() {
        let (_, _, registry) = dormant(false);
        let owner = registry.lexical_nominals()[0].id;
        let formal = TypeVariableId::generated(702);
        let result = Type::function(Type::Unit, Type::Unit);
        let mut nodes = Vec::new();
        let callee = append(
            &mut nodes,
            Type::Forall(Box::new([(formal, Kind::Scope)]), Box::new(result.clone())),
            PureExprKind::Variable(VariableNode::new(BinderId::new(20))),
        );
        let actual = append(
            &mut nodes,
            result.clone(),
            PureExprKind::Computation(PureComputation::TypeApplication(TypeApplicationNode::new(
                callee,
                vec![Type::Nominal(owner)],
            ))),
        );
        let scoped = append(
            &mut nodes,
            result,
            PureExprKind::Computation(PureComputation::LocalNominalScope(
                LocalNominalScopeNode::new(owner, actual),
            )),
        );
        checks(&nodes, scoped, &registry, &mut TypeWorkBudget::unbounded()).unwrap();
        assert!(
            !checks(&nodes, actual, &registry, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
    }
    #[test]
    fn authority_traversal_charges_the_existing_budget_at_every_prefix() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let (nodes, root) = latent(true, 2);
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(3).unwrap();
        checks(&nodes, root, &registry, &mut measured).unwrap();
        let used = measured.used();
        for limit in 3..used {
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(3).unwrap();
            assert!(
                checks(&nodes, root, &registry, &mut short)
                    .unwrap_err()
                    .resource,
                "limit {limit} of {used}"
            );
        }
        let mut exact = TypeWorkBudget::with_limit(used);
        exact.charge(3).unwrap();
        checks(&nodes, root, &registry, &mut exact).unwrap();
        assert_eq!(exact.used(), used);
    }
    #[test]
    fn registry_activation_uses_the_cumulative_work_budget() {
        let nodes: Nodes = Vec::new();
        let (_, _, registry) = dormant(false);
        check(
            &nodes,
            &[],
            &registry,
            &HashMap::new(),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        assert!(
            check(
                &nodes,
                &[],
                &registry,
                &HashMap::new(),
                &mut TypeWorkBudget::with_limit(0)
            )
            .unwrap_err()
            .resource
        );
        check(
            &nodes,
            &[],
            &ResolvedRegistry::new(Vec::new(), Vec::new()),
            &HashMap::new(),
            &mut TypeWorkBudget::with_limit(0),
        )
        .unwrap();
    }
    #[test]
    fn latent_deep_binding_traversal_keeps_the_host_stack_bounded() {
        std::thread::Builder::new()
            .stack_size(128 * 1024)
            .spawn(|| {
                let (nodes, root) = latent(true, 3000);
                checks(
                    &nodes,
                    root,
                    &ResolvedRegistry::new(Vec::new(), Vec::new()),
                    &mut TypeWorkBudget::unbounded(),
                )
                .unwrap();
            })
            .unwrap()
            .join()
            .unwrap();
    }
    #[test]
    fn call_result_validity_joins_only_facts_from_both_branches() {
        let a = SupportAtom::TypeParameter(TypeVariableId::generated(950));
        let b = SupportAtom::TypeParameter(TypeVariableId::generated(951));
        let c = SupportAtom::TypeParameter(TypeVariableId::generated(952));
        let mut left = State {
            symbols: vec![a, b],
            ..State::default()
        };
        let right = State {
            symbols: vec![a, c],
            ..State::default()
        };
        left.join(right, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(left.symbols, [a]);
    }
    #[test]
    fn call_result_validity_is_invalidated_after_a_successful_phase_change() {
        let scope = ScopeAtom::Variable(TypeVariableId::generated(953));
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let metadata = Metadata {
            registry: &registry,
            scope_parameters: HashSet::new(),
        };
        let mut state = State {
            phases: PhaseContext::from_contract(
                &chi(scope, ScopePhase::Live),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
            symbols: vec![SupportAtom::TypeParameter(TypeVariableId::generated(950))],
            ..State::default()
        };
        let close = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        state
            .apply(&metadata, &close, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert!(state.symbols.is_empty());
    }

    fn call_result_metadata(registry: &ResolvedRegistry) -> Metadata<'_> {
        Metadata {
            registry,
            scope_parameters: HashSet::new(),
        }
    }
    fn call_result_state<'a>(scope: ScopeAtom, phase: ScopePhase) -> State<'a> {
        State {
            phases: PhaseContext::from_contract(
                &chi(scope, phase),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
            ..State::default()
        }
    }
    fn call_result_mixed(scope: ScopeAtom, parameter: TypeVariableId) -> Type {
        Type::Tuple(Box::new([Type::Variable(parameter), supported(scope)]))
    }
    #[test]
    fn call_result_validity_comes_only_from_the_declared_result() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let metadata = call_result_metadata(&registry);
        let a = TypeVariableId::generated(950);
        let b = TypeVariableId::generated(951);
        let mut state = State::default();
        state
            .accept_call_result(
                &metadata,
                &Type::Variable(a),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        state
            .require_value(
                &metadata,
                &Type::Variable(a),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        assert!(
            !state
                .require_value(
                    &metadata,
                    &Type::Variable(b),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap_err()
                .resource
        );
        state
            .accept_call_result(
                &metadata,
                &Type::Variable(a),
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap();
        assert_eq!(state.symbols, [SupportAtom::TypeParameter(a)]);
    }
    #[test]
    fn call_result_validity_does_not_commit_symbols_when_poststate_support_is_closed() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let metadata = call_result_metadata(&registry);
        let scope = ScopeAtom::Variable(TypeVariableId::generated(953));
        let parameter = TypeVariableId::generated(950);
        let declared = call_result_mixed(scope, parameter);
        let mut state = call_result_state(scope, ScopePhase::Closed);
        assert!(
            !state
                .accept_call_result(&metadata, &declared, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
        assert!(state.symbols.is_empty());
        // The wrapper must take the metadata path even around a bare scalar.
        assert!(
            !state
                .accept_call_result(
                    &metadata,
                    &supported(scope),
                    &mut TypeWorkBudget::unbounded()
                )
                .unwrap_err()
                .resource
        );
        let mut live = call_result_state(scope, ScopePhase::Live);
        live.accept_call_result(&metadata, &declared, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert_eq!(live.symbols, [SupportAtom::TypeParameter(parameter)]);
    }
    #[test]
    fn call_result_validity_introduction_is_atomic_at_every_budget_prefix() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let metadata = call_result_metadata(&registry);
        let scope = ScopeAtom::Variable(TypeVariableId::generated(953));
        let parameter = TypeVariableId::generated(950);
        let declared = call_result_mixed(scope, parameter);
        let mut query = TypeWorkBudget::unbounded();
        let support = metadata.support(&declared, &mut query).unwrap();
        assert_eq!(support.atoms().len(), 2);
        let mut phase = TypeWorkBudget::unbounded();
        call_result_state(scope, ScopePhase::Live)
            .phases
            .phase(scope, &mut phase)
            .unwrap();
        // Query + two atoms + concrete lookup + staged push + committed write.
        let expected = query.used() + 2 + phase.used() + 1 + 1;
        let mut measured = TypeWorkBudget::unbounded();
        measured.charge(3).unwrap();
        call_result_state(scope, ScopePhase::Live)
            .accept_call_result(&metadata, &declared, &mut measured)
            .unwrap();
        assert_eq!(measured.used(), expected + 3);
        for limit in 3..measured.used() {
            let mut state = call_result_state(scope, ScopePhase::Live);
            let mut short = TypeWorkBudget::with_limit(limit);
            short.charge(3).unwrap();
            assert!(
                state
                    .accept_call_result(&metadata, &declared, &mut short)
                    .unwrap_err()
                    .resource,
                "limit {limit}"
            );
            assert!(state.symbols.is_empty(), "limit {limit}");
        }
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        exact.charge(3).unwrap();
        let mut state = call_result_state(scope, ScopePhase::Live);
        state
            .accept_call_result(&metadata, &declared, &mut exact)
            .unwrap();
        assert_eq!(exact.used(), measured.used());
        // A fresh bounded retry has the same complete tariff.
        let mut retry = TypeWorkBudget::with_limit(measured.used());
        retry.charge(3).unwrap();
        call_result_state(scope, ScopePhase::Live)
            .accept_call_result(&metadata, &declared, &mut retry)
            .unwrap();
    }
    #[test]
    fn call_result_validity_cannot_cross_a_changing_held_frame_or_failed_transition() {
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let metadata = call_result_metadata(&registry);
        let scope = ScopeAtom::Variable(TypeVariableId::generated(953));
        let parameter = TypeVariableId::generated(950);
        let held = Type::Variable(parameter);
        let close = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let mut state = call_result_state(scope, ScopePhase::Live);
        state
            .accept_call_result(&metadata, &held, &mut TypeWorkBudget::unbounded())
            .unwrap();
        state.held.push(&held);
        assert!(
            !state
                .apply(&metadata, &close, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
        assert_eq!(state.symbols, [SupportAtom::TypeParameter(parameter)]);
        assert_eq!(
            state
                .phases
                .phase(scope, &mut TypeWorkBudget::unbounded())
                .unwrap(),
            Some(ScopePhase::Live)
        );
        state.held.clear();
        state
            .apply(&metadata, &close, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert!(
            !state
                .require_value(&metadata, &held, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
    }
    #[test]
    fn call_result_validity_intersection_charges_each_left_fact_even_against_empty() {
        let atom = SupportAtom::TypeParameter(TypeVariableId::generated(950));
        for right in [vec![], vec![atom]] {
            let expected = 1 + right.len() + 1; // N*(M+1), then empty phase join.
            let make = || State {
                symbols: vec![atom],
                ..State::default()
            };
            let other = || State {
                symbols: right.clone(),
                ..State::default()
            };
            let mut measured = TypeWorkBudget::unbounded();
            make().join(other(), &mut measured).unwrap();
            assert_eq!(measured.used(), expected);
            for limit in 0..expected {
                let mut state = make();
                assert!(
                    state
                        .join(other(), &mut TypeWorkBudget::with_limit(limit))
                        .unwrap_err()
                        .resource
                );
                assert_eq!(state.symbols, [atom]);
            }
        }
    }
    #[test]
    fn call_result_validity_rejects_evidence_and_unresolved_scope_without_new_facts() {
        let registry = ResolvedRegistry::default();
        let metadata = call_result_metadata(&registry);
        for atom in [
            SupportAtom::Scope(ScopeAtom::Inference(InferenceVariableId::new(1))),
            SupportAtom::Evidence(crate::interface::RequirementId::new(
                crate::interface::RequirementOwner::Global(BinderId::new(1)),
                0,
            )),
        ] {
            let ty = Type::Qualified(
                Box::new(Type::Unit),
                ValueUsage::Unrestricted,
                ScopeSupport::new_with_budget([atom], &mut TypeWorkBudget::unbounded()).unwrap(),
            );
            let mut state = State::default();
            assert!(
                !state
                    .accept_call_result(&metadata, &ty, &mut TypeWorkBudget::unbounded())
                    .unwrap_err()
                    .resource
            );
            assert!(state.symbols.is_empty());
        }
        for ty in [Type::Int, Type::function(Type::Unit, Type::Int)] {
            State::default()
                .accept_call_result(&metadata, &ty, &mut TypeWorkBudget::with_limit(0))
                .unwrap();
        }
    }
    #[test]
    fn call_result_validity_invalidation_is_atomic_at_every_budget_prefix() {
        let registry = ResolvedRegistry::default();
        let metadata = call_result_metadata(&registry);
        let scope = ScopeAtom::Variable(TypeVariableId::generated(953));
        let atom = SupportAtom::TypeParameter(TypeVariableId::generated(950));
        let close = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let mut base = TypeWorkBudget::unbounded();
        call_result_state(scope, ScopePhase::Live)
            .apply(&metadata, &close, &mut base)
            .unwrap();
        let make = || {
            let mut state = call_result_state(scope, ScopePhase::Live);
            state.symbols.push(atom);
            state
        };
        let mut measured = TypeWorkBudget::unbounded();
        make().apply(&metadata, &close, &mut measured).unwrap();
        assert_eq!(measured.used(), base.used() + 1); // one cleared symbolic fact.
        for limit in 0..measured.used() {
            let mut state = make();
            assert!(
                state
                    .apply(&metadata, &close, &mut TypeWorkBudget::with_limit(limit))
                    .unwrap_err()
                    .resource
            );
            assert_eq!(state.symbols, [atom]);
            assert_eq!(
                state
                    .phases
                    .phase(scope, &mut TypeWorkBudget::unbounded())
                    .unwrap(),
                Some(ScopePhase::Live)
            );
        }
        let mut exact = TypeWorkBudget::with_limit(measured.used());
        let mut state = make();
        state.apply(&metadata, &close, &mut exact).unwrap();
        assert!(state.symbols.is_empty());
    }
}

#[cfg(test)]
mod body_entry_tests {
    use super::*;
    #[test]
    fn effective_body_frame_is_exact_conflict_checked_and_budgeted() {
        let scope = ScopeAtom::Variable(TypeVariableId::generated(807));
        let rho = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(scope)],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let empty = ScopeSupport::empty();
        let mut measured = TypeWorkBudget::unbounded();
        let framed =
            body_contract(AuthorityContract::identity(), &rho, &empty, &mut measured).unwrap();
        assert_eq!(
            framed.steps(),
            &[AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Live
            )]
        );
        let cost = measured.used();
        assert!(
            body_contract(
                AuthorityContract::identity(),
                &rho,
                &empty,
                &mut TypeWorkBudget::with_limit(cost - 1)
            )
            .unwrap_err()
            .resource
        );
        assert_eq!(
            body_contract(
                AuthorityContract::identity(),
                &rho,
                &empty,
                &mut TypeWorkBudget::with_limit(cost)
            )
            .unwrap(),
            framed
        );
        let wrong = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Unissued,
                ScopePhase::Live,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        assert!(
            !body_contract(wrong, &rho, &empty, &mut TypeWorkBudget::unbounded())
                .unwrap_err()
                .resource
        );
        let close = AuthorityContract::new_with_budget(
            [AuthorityStep::new(
                scope,
                ScopePhase::Live,
                ScopePhase::Closed,
            )],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap();
        let mut phases =
            PhaseContext::from_contract(&framed, &mut TypeWorkBudget::unbounded()).unwrap();
        phases
            .apply(&close, &empty, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert!(
            !phases
                .matches_postconditions(&framed, &mut TypeWorkBudget::unbounded())
                .unwrap()
        );
    }
}
