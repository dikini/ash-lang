//! Lexical name resolution for recovery-free surface syntax.

use std::{
    collections::{HashMap, HashSet},
    fmt,
    ops::{Deref, Range},
    sync::Arc,
};

#[cfg(test)]
use crate::resolved::CheckedInterfaceMethodFact;

use crate::{
    core::capture::CaptureGraphVisits,
    diagnostic::{Diagnostic, SourceLabel},
    interface::{
        CheckedRequirement, ConstrainedScheme, EvidenceSlot, ImplId, ImplMethodId,
        InterfaceConstraintBudget, InterfaceId, MatchedNominalIdentities, MethodId, RequirementId,
        RequirementOwner, collect_type_nominal_identities_with_constraint_budget,
    },
    module::{LoadedModule, ModuleDependency, ModuleId},
    resolved::{
        AuthorizedImplementationFact, Binder, BinderId, CandidateConstructor, CandidateEffect,
        CandidateFactSource, CandidateGlobal, CandidateHiddenNominal, CandidateInterface,
        CandidateMethod, CandidateNominal, CheckedImplementationFact, CheckedInterfaceFact,
        DirectDependencyRoute, ExportSummary, ExportedConstructor, ExportedGlobal, ExportedType,
        ExportedTypeAccess, ImplementationAuthorization, ImplementationRouteRank,
        ImportedConstructorFact, ImportedFacts, ImportedGlobalScheme, ImportedNominalMergeFailure,
        ImportedTypeAccess, ResolvedApplicationExpr, ResolvedBinaryExpr, ResolvedBinding,
        ResolvedBlock, ResolvedBuildFailure, ResolvedConstructor, ResolvedConstructorOccurrence,
        ResolvedDefinition, ResolvedDefinitionKind, ResolvedDeterminationParameter,
        ResolvedDeterminationSide, ResolvedEffectBuffer, ResolvedEffectDeclaration,
        ResolvedEffectOperation, ResolvedEffectOperationBuffer, ResolvedEquation,
        ResolvedEquationalGlobal, ResolvedExportCandidate, ResolvedExpr, ResolvedExprKind,
        ResolvedExternalInterface, ResolvedFunctionExpr, ResolvedImplementation,
        ResolvedImplementationMethodGroup, ResolvedInlineOperationalGlobal,
        ResolvedInlineOperationalHeader, ResolvedInterfaceApplication,
        ResolvedInterfaceDeclaration, ResolvedInterfaceDetermination, ResolvedInterfaceMethod,
        ResolvedInterfaceOccurrence, ResolvedLocalDeclaration, ResolvedMatchArm, ResolvedMatchExpr,
        ResolvedModule, ResolvedModuleParts, ResolvedNominalDeclarationKind, ResolvedNominalType,
        ResolvedOccurrence, ResolvedPattern, ResolvedPatternKind, ResolvedRecursiveGroup,
        ResolvedRecursiveMember, ResolvedRegistry, ResolvedRequirement, ResolvedTermName,
        ResolvedType, ResolvedTypeProvenance, ResolvedTypeProvenanceNode, ResolvedTypeVariable,
        ResolvedTypedPattern, ValidatedImportedNominalMerge, WithheldExport, WithheldExportKind,
        WithheldNamespace, clone_resolved_effect_with_budget,
        clone_resolved_type_variable_with_budget, discard_resolved_definition_iteratively,
        discard_resolved_effect_iteratively, discard_resolved_equation_iteratively,
        discard_resolved_expression_iteratively, discard_resolved_implementation_iteratively,
        discard_resolved_interface_iteratively, discard_resolved_local_declaration_iteratively,
        discard_resolved_pattern_iteratively, discard_resolved_requirement,
        same_checked_implementation_fact_observing_nominals_with_budget,
        same_checked_interface_fact_observing_nominals_with_budget,
        same_imported_constructor_fact_observing_nominals_with_budget,
        same_imported_global_fact_observing_nominals_with_budget,
        same_imported_nominal_closure_with_constraint_budget,
    },
    source::{Origin, Span, discard_origin_iteratively},
    surface::{
        BinaryExpr, SurfaceBinding, SurfaceBlock, SurfaceConstructorDeclaration,
        SurfaceDeclarationIndex, SurfaceDefinition, SurfaceDefinitionKind, SurfaceExpr,
        SurfaceExprKind, SurfaceImplementation, SurfaceImportItem, SurfaceImportSelection,
        SurfaceInterfaceApplication, SurfaceInterfaceDeclaration, SurfaceInterfaceDetermination,
        SurfaceKind, SurfaceKindKind, SurfaceLocalDeclaration, SurfaceModule, SurfaceName,
        SurfaceNominalDeclarationKind, SurfacePattern, SurfacePatternKind, SurfaceRecursiveGroup,
        SurfaceReference, SurfaceRequirement, SurfaceType, SurfaceTypeDeclaration, SurfaceTypeKind,
        SurfaceTypeParameter, SurfaceTypeVisibility,
    },
    types::{
        ComputationType, ConstructorId, EffectId, EffectInstance, EffectRow, EffectRowVariable,
        IterativeTypeOwner, Kind, NominalTypeId, OperationId, Type, TypeVariableId, TypeWorkBudget,
        charge_kind_nodes, charge_type_cells, compare_effect_instances_with_budget,
        discard_type_iteratively, effect_row_from_canonical_source_parts_with_budget,
        same_kind_with_charge,
    },
};

mod foreign;
pub(crate) use foreign::EffectSource;

struct ResolvedTypeBuffer(Vec<(crate::types::KindedArgument, usize)>);

struct ImportedTypeVariableBuffer(Vec<ResolvedTypeVariable>);

struct ImportedConstructorFactBuffer(Vec<ImportedConstructorFact>);

fn build_source_effect_row_with_provenance(
    written: Vec<(EffectInstance, crate::source::Span, Box<[usize]>)>,
    tail: Option<EffectRowVariable>,
    span: crate::source::Span,
    budget: &mut TypeWorkBudget,
) -> Result<(EffectRow, Box<[usize]>), ResolveError> {
    for index in 0..written.len() {
        for earlier in 0..index {
            if compare_effect_instances_with_budget(&written[earlier].0, &written[index].0, budget)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        written[index].1,
                        "effect-row duplicate comparison exceeded its type-work budget",
                    )
                })?
                == std::cmp::Ordering::Equal
            {
                let mut failure = error(
                    ResolveReason::DuplicateEffect,
                    written[index].1,
                    "this exact effect instance is already present in the written row",
                );
                failure.0.diagnostic.related.push(SourceLabel::new(
                    written[earlier].1,
                    "the first exact effect instance is here",
                ));
                return Err(failure);
            }
        }
    }

    let mut canonical: Vec<(EffectInstance, Box<[usize]>)> = Vec::new();
    for (instance, instance_span, roots) in written {
        let mut position = 0;
        while position < canonical.len()
            && compare_effect_instances_with_budget(&canonical[position].0, &instance, budget)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        instance_span,
                        "effect-row canonicalization exceeded its type-work budget",
                    )
                })?
                == std::cmp::Ordering::Less
        {
            position += 1;
        }
        budget.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                instance_span,
                "effect-row retention exceeded its type-work budget",
            )
        })?;
        canonical.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                instance_span,
                "effect-row retention could not reserve storage",
            )
        })?;
        canonical.insert(position, (instance, roots));
    }

    let root_count = canonical
        .iter()
        .try_fold(0usize, |count, (_, roots)| count.checked_add(roots.len()));
    let root_count = root_count.ok_or_else(|| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "effect-argument provenance exceeded its type-work budget",
        )
    })?;
    budget.charge(root_count).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "effect-argument provenance exceeded its type-work budget",
        )
    })?;
    let mut roots = Vec::new();
    roots.try_reserve_exact(root_count).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "effect-argument provenance could not reserve storage",
        )
    })?;
    budget.charge(canonical.len()).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "effect-row retention exceeded its type-work budget",
        )
    })?;
    let mut instances = Vec::new();
    instances.try_reserve_exact(canonical.len()).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "effect-row retention could not reserve storage",
        )
    })?;
    for (instance, argument_roots) in canonical {
        instances.push(instance);
        roots.extend(argument_roots);
    }
    let row = effect_row_from_canonical_source_parts_with_budget(instances, tail, budget).map_err(
        |()| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "effect-row rebuild exceeded its type-work budget",
            )
        },
    )?;
    if tail.is_some() {
        // Source-row exclusions repeat the known instances, so their type
        // arguments retain the same source provenance in the lacks positions.
        budget.charge(root_count).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "effect-argument provenance exceeded its type-work budget",
            )
        })?;
        roots.try_reserve_exact(root_count).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "effect-argument provenance could not reserve storage",
            )
        })?;
        roots.extend_from_within(..);
    }
    Ok((row, roots.into_boxed_slice()))
}

#[derive(Clone, Copy)]
struct ValidatedImportedConstructorRoute<'summary> {
    exported: &'summary ExportedConstructor,
    requires_commit: bool,
}

impl ImportedConstructorFactBuffer {
    fn try_reserve(&mut self, additional: usize) -> Result<(), std::collections::TryReserveError> {
        self.0.try_reserve(additional)
    }

    fn push(&mut self, fact: ImportedConstructorFact) {
        self.0.push(fact);
    }

    fn into_vec(mut self) -> Vec<ImportedConstructorFact> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ImportedConstructorFactBuffer {
    fn drop(&mut self) {
        for fact in self.0.drain(..) {
            fact.discard_iteratively();
        }
    }
}

impl ImportedTypeVariableBuffer {
    fn try_reserve(&mut self, additional: usize) -> Result<(), std::collections::TryReserveError> {
        self.0.try_reserve(additional)
    }

    fn push(&mut self, parameter: ResolvedTypeVariable) {
        self.0.push(parameter);
    }

    fn into_vec(mut self) -> Vec<ResolvedTypeVariable> {
        std::mem::take(&mut self.0)
    }

    fn into_boxed_slice(mut self) -> Box<[ResolvedTypeVariable]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for ImportedTypeVariableBuffer {
    fn drop(&mut self) {
        for parameter in self.0.drain(..) {
            discard_origin_iteratively(parameter.origin);
        }
    }
}

impl Deref for ResolvedTypeBuffer {
    type Target = Vec<(crate::types::KindedArgument, usize)>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl ResolvedTypeBuffer {
    fn push(&mut self, value: (Type, usize)) {
        self.0
            .push((crate::types::KindedArgument::TypeArg(value.0), value.1));
    }
    fn push_argument(&mut self, value: (crate::types::KindedArgument, usize)) {
        self.0.push(value);
    }
    fn pop_owned(&mut self) -> Option<(IterativeTypeOwner, usize)> {
        let (argument, root) = self.0.pop()?;
        match argument {
            crate::types::KindedArgument::TypeArg(ty) => Some((IterativeTypeOwner::new(ty), root)),
            argument => {
                crate::types::discard_kinded_argument_iteratively(argument);
                None
            }
        }
    }
    fn pop_argument(&mut self) -> Option<(crate::types::IterativeArgumentOwner, usize)> {
        self.0
            .pop()
            .map(|(arg, root)| (crate::types::IterativeArgumentOwner::new(arg), root))
    }
    fn split_off(&mut self, at: usize) -> Self {
        Self(self.0.split_off(at))
    }
    fn into_vec(mut self) -> Vec<(crate::types::KindedArgument, usize)> {
        std::mem::take(&mut self.0)
    }
}
impl Drop for ResolvedTypeBuffer {
    fn drop(&mut self) {
        while let Some((arg, _)) = self.0.pop() {
            crate::types::discard_kinded_argument_iteratively(arg);
        }
    }
}

struct ResolvedExpressionOwner(Option<ResolvedExpr>);

impl ResolvedExpressionOwner {
    fn new(expression: ResolvedExpr) -> Self {
        Self(Some(expression))
    }

    fn into_inner(mut self) -> ResolvedExpr {
        self.0.take().expect("a resolved expression transfers once")
    }
}

impl Deref for ResolvedExpressionOwner {
    type Target = ResolvedExpr;

    fn deref(&self) -> &Self::Target {
        self.0
            .as_ref()
            .expect("a resolved expression remains owned")
    }
}

impl Drop for ResolvedExpressionOwner {
    fn drop(&mut self) {
        if let Some(expression) = self.0.take() {
            discard_resolved_expression_iteratively(expression);
        }
    }
}

struct ResolvedExpressionBuffer(Vec<ResolvedExpr>);

impl Deref for ResolvedExpressionBuffer {
    type Target = Vec<ResolvedExpr>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl ResolvedExpressionBuffer {
    fn push(&mut self, expression: ResolvedExpr) {
        self.0.push(expression);
    }

    fn pop_owned(&mut self) -> Option<ResolvedExpressionOwner> {
        self.0.pop().map(ResolvedExpressionOwner::new)
    }

    fn split_off(&mut self, at: usize) -> Self {
        Self(self.0.split_off(at))
    }

    fn into_vec(mut self) -> Vec<ResolvedExpr> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedExpressionBuffer {
    fn drop(&mut self) {
        for expression in self.0.drain(..) {
            discard_resolved_expression_iteratively(expression);
        }
    }
}

struct ResolvedPatternOwner(Option<ResolvedPattern>);

impl ResolvedPatternOwner {
    fn new(pattern: ResolvedPattern) -> Self {
        Self(Some(pattern))
    }

    fn into_inner(mut self) -> ResolvedPattern {
        self.0.take().expect("a resolved pattern transfers once")
    }
}

impl Drop for ResolvedPatternOwner {
    fn drop(&mut self) {
        if let Some(pattern) = self.0.take() {
            discard_resolved_pattern_iteratively(pattern);
        }
    }
}

struct ResolvedPatternBuffer(Vec<ResolvedPattern>);

impl ResolvedPatternBuffer {
    fn pop(&mut self) -> Option<ResolvedPattern> {
        self.0.pop()
    }

    fn into_vec(mut self) -> Vec<ResolvedPattern> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedPatternBuffer {
    fn drop(&mut self) {
        for pattern in self.0.drain(..) {
            discard_resolved_pattern_iteratively(pattern);
        }
    }
}

struct ResolvedDeclarationBuffer(Vec<ResolvedLocalDeclaration>);

impl Deref for ResolvedDeclarationBuffer {
    type Target = Vec<ResolvedLocalDeclaration>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl ResolvedDeclarationBuffer {
    fn push(&mut self, declaration: ResolvedLocalDeclaration) {
        self.0.push(declaration);
    }

    fn split_off(&mut self, at: usize) -> Self {
        Self(self.0.split_off(at))
    }

    fn into_vec(mut self) -> Vec<ResolvedLocalDeclaration> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedDeclarationBuffer {
    fn drop(&mut self) {
        for declaration in self.0.drain(..) {
            discard_resolved_local_declaration_iteratively(declaration);
        }
    }
}

struct ResolvedOwnerOccurrenceBuffer(Vec<crate::resolved::ResolvedOwnerArgument>);
impl ResolvedOwnerOccurrenceBuffer {
    fn into_vec(mut self) -> Vec<crate::resolved::ResolvedOwnerArgument> {
        std::mem::take(&mut self.0)
    }
}
impl Drop for ResolvedOwnerOccurrenceBuffer {
    fn drop(&mut self) {
        for arg in self.0.drain(..) {
            arg.discard_iteratively();
        }
    }
}

struct ResolvedTypeOccurrenceBuffer(Vec<ResolvedType>);

impl ResolvedTypeOccurrenceBuffer {
    fn into_vec(mut self) -> Vec<ResolvedType> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedTypeOccurrenceBuffer {
    fn drop(&mut self) {
        for resolved in self.0.drain(..) {
            resolved.discard_iteratively();
        }
    }
}

struct ResolvedDeterminationParameterBuffer(Vec<ResolvedDeterminationParameter>);

impl ResolvedDeterminationParameterBuffer {
    fn into_boxed_slice(mut self) -> Box<[ResolvedDeterminationParameter]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for ResolvedDeterminationParameterBuffer {
    fn drop(&mut self) {
        for parameter in self.0.drain(..) {
            discard_origin_iteratively(parameter.origin);
        }
    }
}

struct ResolvedTypeOccurrenceOwner(Option<ResolvedType>);

impl ResolvedTypeOccurrenceOwner {
    fn new(resolved: ResolvedType) -> Self {
        Self(Some(resolved))
    }

    fn into_inner(mut self) -> ResolvedType {
        self.0
            .take()
            .expect("a resolved type occurrence transfers once")
    }
}

impl Drop for ResolvedTypeOccurrenceOwner {
    fn drop(&mut self) {
        if let Some(resolved) = self.0.take() {
            resolved.discard_iteratively();
        }
    }
}

struct ResolvedMatchArmBuffer(Vec<ResolvedMatchArm>);

impl ResolvedMatchArmBuffer {
    fn into_vec(mut self) -> Vec<ResolvedMatchArm> {
        std::mem::take(&mut self.0)
    }
}

struct ResolvedInterfaceMethodBuffer(Vec<ResolvedInterfaceMethod>);

impl ResolvedInterfaceMethodBuffer {
    fn into_vec(mut self) -> Vec<ResolvedInterfaceMethod> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedInterfaceMethodBuffer {
    fn drop(&mut self) {
        for method in self.0.drain(..) {
            method.annotation.discard_iteratively();
            drop(method.type_parameters);
            discard_origin_iteratively(method.origin);
        }
    }
}

struct ResolvedInterfaceBuffer(Vec<ResolvedInterfaceDeclaration>);

impl ResolvedInterfaceBuffer {
    fn into_vec(mut self) -> Vec<ResolvedInterfaceDeclaration> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedInterfaceBuffer {
    fn drop(&mut self) {
        for interface in self.0.drain(..) {
            discard_resolved_interface_iteratively(interface);
        }
    }
}

struct ResolvedRequirementBuffer(Vec<ResolvedRequirement>);

impl ResolvedRequirementBuffer {
    fn into_boxed_slice(mut self) -> Box<[ResolvedRequirement]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for ResolvedRequirementBuffer {
    fn drop(&mut self) {
        for requirement in self.0.drain(..) {
            discard_resolved_requirement(requirement);
        }
    }
}

struct ResolvedEquationBuffer(Vec<ResolvedEquation>);

impl ResolvedEquationBuffer {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn into_vec(mut self) -> Vec<ResolvedEquation> {
        std::mem::take(&mut self.0)
    }

    fn into_boxed_slice(mut self) -> Box<[ResolvedEquation]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for ResolvedEquationBuffer {
    fn drop(&mut self) {
        for equation in self.0.drain(..) {
            discard_resolved_equation_iteratively(equation);
        }
    }
}

struct ResolvedTypedPatternBuffer(Vec<ResolvedTypedPattern>);

impl ResolvedTypedPatternBuffer {
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn into_vec(mut self) -> Vec<ResolvedTypedPattern> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedTypedPatternBuffer {
    fn drop(&mut self) {
        for pattern in self.0.drain(..) {
            discard_resolved_pattern_iteratively(pattern.pattern);
            pattern.annotation.discard_iteratively();
        }
    }
}

struct ResolvedDefinitionBuffer(Vec<ResolvedDefinition>);

impl ResolvedDefinitionBuffer {
    fn into_vec(mut self) -> Vec<ResolvedDefinition> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedDefinitionBuffer {
    fn drop(&mut self) {
        for definition in self.0.drain(..) {
            discard_resolved_definition_iteratively(definition);
        }
    }
}

struct ResolvedImplementationMethodGroupBuffer(Vec<ResolvedImplementationMethodGroup>);

impl ResolvedImplementationMethodGroupBuffer {
    fn into_boxed_slice(mut self) -> Box<[ResolvedImplementationMethodGroup]> {
        std::mem::take(&mut self.0).into_boxed_slice()
    }
}

impl Drop for ResolvedImplementationMethodGroupBuffer {
    fn drop(&mut self) {
        for group in self.0.drain(..) {
            for parameter in group.contextual_parameters.into_vec() {
                discard_origin_iteratively(parameter.origin);
            }
            discard_origin_iteratively(group.binder.origin);
            for equation in group.equations.into_vec() {
                discard_resolved_equation_iteratively(equation);
            }
        }
    }
}

struct ResolvedImplementationBuffer(Vec<ResolvedImplementation>);

impl ResolvedImplementationBuffer {
    fn into_vec(mut self) -> Vec<ResolvedImplementation> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedImplementationBuffer {
    fn drop(&mut self) {
        for implementation in self.0.drain(..) {
            discard_resolved_implementation_iteratively(implementation);
        }
    }
}

struct ResolvedConstructorOwnerBuffer(Vec<ResolvedConstructor>);

impl ResolvedConstructorOwnerBuffer {
    fn into_vec(mut self) -> Vec<ResolvedConstructor> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedConstructorOwnerBuffer {
    fn drop(&mut self) {
        for constructor in self.0.drain(..) {
            constructor.discard_iteratively();
        }
    }
}

struct ResolvedNominalOwnerBuffer(Vec<ResolvedNominalType>);

impl ResolvedNominalOwnerBuffer {
    fn into_vec(mut self) -> Vec<ResolvedNominalType> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedNominalOwnerBuffer {
    fn drop(&mut self) {
        for nominal in self.0.drain(..) {
            if let Some(representation) = nominal.representation {
                discard_type_iteratively(representation);
            }
            discard_origin_iteratively(nominal.origin);
        }
    }
}

struct ResolvedNominalParameterOwnerBuffer(Vec<(NominalTypeId, Vec<ResolvedTypeVariable>)>);

impl ResolvedNominalParameterOwnerBuffer {
    fn into_vec(mut self) -> Vec<(NominalTypeId, Vec<ResolvedTypeVariable>)> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedNominalParameterOwnerBuffer {
    fn drop(&mut self) {
        for (_, parameters) in self.0.drain(..) {
            for parameter in parameters {
                discard_origin_iteratively(parameter.origin);
            }
        }
    }
}

impl Drop for ResolvedMatchArmBuffer {
    fn drop(&mut self) {
        for arm in self.0.drain(..) {
            discard_resolved_pattern_iteratively(arm.pattern);
            discard_resolved_expression_iteratively(arm.body);
        }
    }
}

/// The semantic reason that prevented name resolution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResolveReason {
    /// A source foreign declaration has not passed canonical contract admission.
    ForeignContract,
    /// A syntax declaration does not name an admitted local transformer.
    InvalidSyntaxTransformer,
    /// An occurrence has no binding in lexical scope.
    UnknownName,
    /// The equation head repeats a different name from its interface.
    EquationNameMismatch,
    /// A file contains a second global with the same spelling.
    DuplicateGlobal,
    /// A file contains a second nominal type spelling.
    DuplicateType,
    /// A file contains a second constructor spelling.
    DuplicateConstructor,
    /// A newtype constructor does not repeat its nominal spelling.
    NewtypeConstructorName,
    /// Two complete imports bind the same module alias.
    DuplicateModuleAlias,
    /// An imported spelling is private or otherwise unavailable.
    UnavailableExport,
    /// An import binding conflicts with another file-wide binding.
    ImportConflict,
    /// A source occurrence attempts to inspect an opaque constructor.
    OpaqueConstructor,
    /// A declaration repeats one type-parameter spelling.
    DuplicateTypeParameter,
    /// An explicit declaration type parameter has no header occurrence.
    UnusedTypeParameter,
    /// A source type occurrence names no declaration.
    UnknownType,
    /// An uppercase type name has the wrong sort or incompatible type roles.
    TypeKind,
    /// An interface position names no interface declaration.
    UnknownInterface,
    /// A nominal type or type parameter was used as an interface.
    InterfaceKind,
    /// An effect operation did not have one pure outer function arrow.
    EffectOperationShape,
    /// A source row or request names no effect declaration.
    UnknownEffect,
    /// A non-effect uppercase name was used as an effect.
    EffectKind,
    /// A written row repeats one exact effect instance.
    DuplicateEffect,
    /// An uppercase term or pattern names no constructor.
    UnknownConstructor,
    /// One pattern vector binds the same spelling more than once.
    DuplicatePatternBinder,
    /// A recursive group contains a second member with the same spelling.
    DuplicateRecursiveMember,
    /// The resolver cannot assign another distinct binder identity.
    BinderIdExhausted,
    /// Cumulative source-type resolution exceeded the compiler work budget.
    TypeResourceExhausted,
    /// Graph-wide interface and constraint processing exceeded its work budget.
    ConstraintResourceExhausted,
    /// An internal resolver invariant was lost.
    InternalState,
}

impl fmt::Display for ResolveReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::ForeignContract => "foreign.contract",

            Self::InvalidSyntaxTransformer => "syntax.invalid-transformer",
            Self::UnknownName => "resolve.unknown-name",
            Self::EquationNameMismatch => "resolve.equation-name-mismatch",
            Self::DuplicateGlobal => "resolve.duplicate-global",
            Self::DuplicateType => "resolve.duplicate-type",
            Self::DuplicateConstructor => "resolve.duplicate-constructor",
            Self::NewtypeConstructorName => "resolve.newtype-constructor-name",
            Self::DuplicateModuleAlias => "resolve.duplicate-module-alias",
            Self::UnavailableExport => "resolve.unavailable-export",
            Self::ImportConflict => "resolve.import-conflict",
            Self::OpaqueConstructor => "resolve.opaque-constructor",
            Self::DuplicateTypeParameter => "resolve.duplicate-type-parameter",
            Self::UnusedTypeParameter => "resolve.unused-type-parameter",
            Self::UnknownType => "resolve.unknown-type",
            Self::TypeKind => "resolve.type-kind",
            Self::UnknownInterface => "resolve.unknown-interface",
            Self::InterfaceKind => "resolve.interface-kind",
            Self::EffectOperationShape => "effect.operation-shape",
            Self::UnknownEffect => "effect.unknown",
            Self::EffectKind => "effect.kind",
            Self::DuplicateEffect => "effect.duplicate",

            Self::UnknownConstructor => "resolve.unknown-constructor",
            Self::DuplicatePatternBinder => "pattern.duplicate-binder",
            Self::DuplicateRecursiveMember => "resolve.duplicate-recursive-member",
            Self::BinderIdExhausted => "resolve.binder-id-exhausted",
            Self::TypeResourceExhausted => "resolve.type-resource",
            Self::ConstraintResourceExhausted => "internal.resource.constraint-work",
            Self::InternalState => "resolve.internal-state",
        })
    }
}

/// A structured name-resolution failure kept compact in pipeline results.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolveError(Box<ResolveErrorData>);

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResolveErrorData {
    diagnostic: Diagnostic<ResolveReason>,
    context: Option<ResolveContext>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ResolveContext {
    WorkState {
        part: &'static str,
        problem: &'static str,
    },
    DeclarationOrder {
        kind: &'static str,
        problem: &'static str,
    },
    MissingFileScope,
    MissingLexicalScope,
    MissingNominalScope,
    MissingConstructorScope,
    DependencySummaryMismatch,
    Kind(crate::kind::KindFailureContext),
    Term,

    Type,
    EffectRowParameter,
    InterfaceParameter,
    Constructor,
    Interface,
    Effect,
    ExportedEffect,
    PrivateExport,
    MissingExport,
    MissingModuleAlias,
    SyntaxNameReservation,
    InfixSyntaxConflict {
        implicit: bool,
    },
    MixedTypeRowRoles,
    ForeignContract(crate::foreign::source_contract::ForeignContractCause),
    IdentityExhaustion(ResolveIdentitySpace),
}

/// The compiler identity space exhausted during resolution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResolveIdentitySpace {
    /// Identifiers for interfaces in a module.
    Interface,
    /// Identifiers for methods in an interface.
    Method,
    /// Identifiers for effects in a module.
    Effect,
    /// Identifiers for operations in an effect.
    Operation,
    /// Identifiers for implementations in a module.
    Implementation,
    /// Identifiers for interface requirements in a declaration.
    Requirement,
    /// Identifiers for nominal types in a module.
    Nominal,
    /// Identifiers for constructors in a declaration.
    Constructor,
    /// Value binders, including generated implementation binders.
    TermBinder,
    /// Type binders, including lexical method parameters.
    TypeBinder,
    /// Local nominal declarations.
    LocalNominal,
    /// Lexical evidence identities.
    LexicalEvidence,
}

impl ResolveIdentitySpace {
    pub(crate) const fn diagnostic_name(self) -> &'static str {
        match self {
            Self::TermBinder => "term-binder",
            Self::Interface => "interface",
            Self::Method => "method",
            Self::Effect => "effect",
            Self::Operation => "operation",
            Self::Implementation => "implementation",
            Self::Requirement => "requirement",
            Self::Nominal => "nominal",
            Self::Constructor => "constructor",
            Self::TypeBinder => "type-binder",
            Self::LocalNominal => "local-nominal",

            Self::LexicalEvidence => "lexical-evidence",
        }
    }
}

impl ResolveError {
    pub(crate) fn syntax_depth(&self) -> Option<(Span, Span)> {
        if self.0.context
            != Some(ResolveContext::WorkState {
                part: "syntax-expansion",
                problem: "structural-depth",
            })
        {
            return None;
        }
        Some((self.primary.span(), self.related.first()?.span()))
    }
    fn new(diagnostic: Diagnostic<ResolveReason>, context: Option<ResolveContext>) -> Self {
        Self(Box::new(ResolveErrorData {
            diagnostic,
            context,
        }))
    }

    fn with_context(mut self, context: ResolveContext) -> Self {
        // A contextual boundary must not replace a more specific retained cause.
        if self.0.context.is_none() {
            self.0.context = Some(context);
        }
        self
    }

    fn with_fallback_diagnostic(
        mut self,
        location: Option<&crate::syntax::DiagnosticLocation>,
        frames: &[Arc<crate::syntax::ExpansionFrame>],
    ) -> Self {
        if let Some(location) = location
            && self.0.diagnostic.primary.diagnostic_location().is_none()
        {
            let mut location = location.clone();
            let own_frames = std::mem::take(&mut location.frames);
            for frame in frames.iter().chain(&own_frames) {
                location.add_frame(frame);
            }
            self.0.diagnostic.primary = self
                .0
                .diagnostic
                .primary
                .clone()
                .with_location(Some(&location));
        }
        self
    }

    fn with_name(self, name: &SurfaceName, frames: &[Arc<crate::syntax::ExpansionFrame>]) -> Self {
        self.with_fallback_diagnostic(name.diagnostic.as_deref(), frames)
    }

    fn internal_message(&self) -> Option<(crate::message::Message<'static>, &'static str)> {
        use crate::message::Message;
        match self.0.context {
            Some(ResolveContext::WorkState { part, problem }) => {
                Some((Message::resolve_work_state(part, problem), "work-state"))
            }
            Some(ResolveContext::DeclarationOrder { kind, problem }) => Some((
                Message::resolve_declaration_order(kind, problem),
                "declaration-order",
            )),
            Some(ResolveContext::MissingFileScope) => {
                Some((Message::resolve_missing_file_scope(), "missing-file-scope"))
            }
            Some(ResolveContext::MissingLexicalScope) => Some((
                Message::resolve_missing_lexical_scope(),
                "missing-lexical-scope",
            )),
            Some(ResolveContext::MissingNominalScope) => Some((
                Message::resolve_missing_nominal_scope(),
                "missing-nominal-scope",
            )),
            Some(ResolveContext::MissingConstructorScope) => Some((
                Message::resolve_missing_constructor_scope(),
                "missing-constructor-scope",
            )),
            Some(ResolveContext::DependencySummaryMismatch) => Some((
                Message::resolve_dependency_summary_mismatch(),
                "dependency-summary-mismatch",
            )),
            _ => None,
        }
    }
    pub(crate) fn kind_context(&self) -> Option<crate::kind::KindFailureContext> {
        match self.0.context {
            Some(ResolveContext::Kind(context)) => Some(context),
            _ => None,
        }
    }

    pub(crate) fn declaration_order_context(&self) -> Option<(&'static str, &'static str)> {
        match self.0.context {
            Some(ResolveContext::DeclarationOrder { kind, problem }) => Some((kind, problem)),
            _ => None,
        }
    }

    pub(crate) fn work_state_context(&self) -> Option<(&'static str, &'static str)> {
        match self.0.context {
            Some(ResolveContext::WorkState { part, problem }) => Some((part, problem)),
            _ => None,
        }
    }

    pub(crate) const fn foreign_contract_cause(&self) -> Option<&'static str> {
        use crate::foreign::source_contract::ForeignContractCause;
        match self.0.context {
            Some(ResolveContext::ForeignContract(
                ForeignContractCause::MissingSupportedProfile,
            )) => Some("missing-supported-profile"),
            Some(ResolveContext::ForeignContract(ForeignContractCause::UnsupportedMember)) => {
                Some("unsupported-member")
            }
            _ => None,
        }
    }

    pub(crate) fn resource_name(&self) -> Option<&'static str> {
        match self.reason {
            ResolveReason::TypeResourceExhausted => Some("type-work"),
            ResolveReason::ConstraintResourceExhausted => Some("constraint-work"),
            _ => None,
        }
    }

    pub(crate) const fn is_source_rejection(&self) -> bool {
        !matches!(
            self.0.diagnostic.reason,
            ResolveReason::BinderIdExhausted
                | ResolveReason::TypeResourceExhausted
                | ResolveReason::ConstraintResourceExhausted
                | ResolveReason::InternalState
        )
    }

    fn identity_space(&self) -> Option<ResolveIdentitySpace> {
        match self.0.context {
            Some(ResolveContext::IdentityExhaustion(space)) => Some(space),
            _ => None,
        }
    }

    const fn is_duplicate_declaration(&self) -> bool {
        matches!(
            self.0.diagnostic.reason,
            ResolveReason::DuplicateGlobal
                | ResolveReason::DuplicateType
                | ResolveReason::DuplicateConstructor
                | ResolveReason::DuplicateModuleAlias
                | ResolveReason::DuplicateTypeParameter
                | ResolveReason::DuplicatePatternBinder
                | ResolveReason::DuplicateRecursiveMember
        )
    }

    pub(crate) fn primary_message(&self) -> Option<(crate::message::Message<'_>, &'static str)> {
        if self.identity_space().is_some() {
            return Some((self.message()?, "identity_allocation"));
        }
        if let Some((message, _)) = self.internal_message() {
            return Some((message, "resolution_site"));
        }
        if let Some(context) = self.kind_context() {
            return Some((
                if context.span() == self.primary.span() {
                    context.message()
                } else {
                    crate::message::Message::resolve_kind_use()
                },
                "resolution_site",
            ));
        }
        if self.resource_name().is_some() {
            return Some((self.message()?, "resolution_site"));
        }
        match self.reason {
            ResolveReason::ForeignContract if self.foreign_contract_cause().is_some() => {
                return Some((self.message()?, "foreign_contract"));
            }
            ResolveReason::BinderIdExhausted => {
                return Some((self.message()?, "identity_allocation"));
            }
            ResolveReason::DuplicateEffect => {
                return Some((
                    crate::message::Message::resolve_duplicate_effect(),
                    "duplicate_effect_instance",
                ));
            }
            ResolveReason::EffectOperationShape => {
                return Some((self.message()?, "effect_operation_signature"));
            }
            ResolveReason::InvalidSyntaxTransformer => {
                return Some((self.message()?, "syntax_transformer"));
            }

            ResolveReason::TypeKind | ResolveReason::InterfaceKind | ResolveReason::EffectKind => {
                return Some((
                    crate::message::Message::incompatible_name_role(),
                    "incompatible_name_role",
                ));
            }
            ResolveReason::EquationNameMismatch | ResolveReason::NewtypeConstructorName => {
                return Some((crate::message::Message::incorrect_name(), "incorrect_name"));
            }
            ResolveReason::UnusedTypeParameter => {
                return Some((
                    crate::message::Message::unused_parameter(),
                    "unused_parameter",
                ));
            }
            ResolveReason::ImportConflict => {
                return Some((
                    crate::message::Message::conflicting_binding(),
                    "conflicting_binding",
                ));
            }
            ResolveReason::UnavailableExport | ResolveReason::OpaqueConstructor => {
                return Some((
                    crate::message::Message::inaccessible_name(),
                    "inaccessible_name",
                ));
            }
            _ => {}
        }
        if self.is_duplicate_declaration() {
            Some((crate::message::Message::duplicate_name(), "duplicate_name"))
        } else if self.0.context.is_some() {
            Some((
                crate::message::Message::unresolved_name(),
                "unresolved_name",
            ))
        } else {
            None
        }
    }

    pub(crate) fn related_message(
        &self,
        index: usize,
    ) -> Option<(crate::message::Message<'_>, &'static str)> {
        if index == 0 {
            match self.0.context {
                Some(ResolveContext::InfixSyntaxConflict { implicit: true }) => {
                    return Some((
                        crate::message::Message::implicit_operator_import(),
                        "implicit_prelude",
                    ));
                }
                Some(
                    ResolveContext::SyntaxNameReservation
                    | ResolveContext::InfixSyntaxConflict { implicit: false },
                ) => {
                    return Some((crate::message::Message::selection_import(), "syntax_import"));
                }
                _ => {}
            }
        }
        if index == 0 {
            match self.reason {
                ResolveReason::DuplicateEffect => {
                    return Some((
                        crate::message::Message::first_effect_instance(),
                        "first_effect_instance",
                    ));
                }
                ResolveReason::EquationNameMismatch | ResolveReason::NewtypeConstructorName => {
                    return Some((
                        crate::message::Message::required_name_declaration(),
                        "required_name_declaration",
                    ));
                }
                ResolveReason::UnavailableExport | ResolveReason::OpaqueConstructor => {
                    return Some((
                        crate::message::Message::inaccessible_declaration(),
                        "inaccessible_declaration",
                    ));
                }
                _ => {}
            }
        }
        if !self.is_duplicate_declaration() {
            return None;
        }
        match index {
            0 => Some((
                crate::message::Message::first_declaration(),
                "first_declaration",
            )),
            1 if self.reason == ResolveReason::DuplicateGlobal => Some((
                crate::message::Message::first_definition(),
                "first_definition",
            )),
            _ => None,
        }
    }

    pub(crate) const fn lookup_scope_name(&self) -> Option<&'static str> {
        match self.0.context {
            Some(ResolveContext::Term) => Some("term"),

            Some(ResolveContext::Type) => Some("type"),
            Some(ResolveContext::EffectRowParameter) => Some("effect-row-parameter"),
            Some(ResolveContext::InterfaceParameter) => Some("interface-parameter"),
            Some(ResolveContext::Constructor) => Some("constructor"),
            Some(ResolveContext::Interface) => Some("interface"),
            Some(ResolveContext::Effect) => Some("effect"),
            Some(ResolveContext::ExportedEffect) => Some("exported-effect"),
            None
            | Some(
                ResolveContext::PrivateExport
                | ResolveContext::MissingExport
                | ResolveContext::MissingModuleAlias
                | ResolveContext::SyntaxNameReservation
                | ResolveContext::InfixSyntaxConflict { .. }
                | ResolveContext::MixedTypeRowRoles
                | ResolveContext::Kind(_)
                | ResolveContext::DependencySummaryMismatch
                | ResolveContext::DeclarationOrder { .. }
                | ResolveContext::WorkState { .. }
                | ResolveContext::MissingFileScope
                | ResolveContext::MissingLexicalScope
                | ResolveContext::MissingNominalScope
                | ResolveContext::MissingConstructorScope
                | ResolveContext::ForeignContract(_)
                | ResolveContext::IdentityExhaustion(_),
            ) => None,
        }
    }

    pub(crate) fn subject_fact(&self) -> Option<(&'static str, &'static str, &str)> {
        if let Some(space) = self.identity_space() {
            return Some((
                "identity_space",
                "resolver-identity-space",
                space.diagnostic_name(),
            ));
        }
        if let Some((_, cause)) = self.internal_message() {
            return Some(("cause", "resolver-internal-cause", cause));
        }
        if let Some(context) = self.kind_context() {
            return Some(("kind_cause", "kind-internal-cause", context.name()));
        }
        if let Some(resource) = self.resource_name() {
            return Some(("resource", "resource", resource));
        }
        match self.reason {
            ResolveReason::BinderIdExhausted => Some((
                "identity_space",
                "resolver-identity-space",
                self.identity_space()?.diagnostic_name(),
            )),

            ResolveReason::EffectOperationShape | ResolveReason::DuplicateEffect => None,
            _ => Some(("name", "identifier", self.found.as_deref()?)),
        }
    }

    pub(crate) fn name_use(&self) -> Option<&'static str> {
        match self.reason {
            ResolveReason::TypeKind
                if self.0.context == Some(ResolveContext::MixedTypeRowRoles) =>
            {
                Some("mixed-type-and-row-tail")
            }
            ResolveReason::TypeKind => Some("interface-as-type"),
            ResolveReason::InterfaceKind => Some("interface-required"),
            ResolveReason::EffectKind => Some("effect-required"),
            _ => None,
        }
    }

    pub(crate) fn related_name(&self) -> Option<&str> {
        if self.is_duplicate_declaration() {
            self.found.as_deref()
        } else {
            // An imported spelling may differ from the inaccessible declaration's name.
            self.expected_name()
        }
    }

    pub(crate) fn expected_name(&self) -> Option<&str> {
        match self.reason {
            ResolveReason::EquationNameMismatch | ResolveReason::NewtypeConstructorName => {
                self.expected.as_deref()
            }
            _ => None,
        }
    }

    pub(crate) fn access_name(&self) -> Option<&'static str> {
        if self.reason == ResolveReason::OpaqueConstructor {
            return Some("opaque-constructor");
        }
        match self.0.context {
            Some(ResolveContext::PrivateExport) => Some("private"),
            Some(ResolveContext::MissingExport) => Some("not-exported"),
            Some(ResolveContext::MissingModuleAlias) => Some("unknown-module-alias"),
            _ => None,
        }
    }

    pub(crate) fn message(&self) -> Option<crate::message::Message<'_>> {
        if let Some(space) = self.identity_space() {
            return Some(crate::message::Message::resolve_identity_exhausted(space));
        }
        if let Some((message, _)) = self.internal_message() {
            return Some(message);
        }
        if let Some(context) = self.kind_context() {
            return Some(context.message());
        }
        match self.reason {
            ResolveReason::ForeignContract => {
                use crate::foreign::source_contract::ForeignContractCause;
                return Some(match self.0.context? {
                    ResolveContext::ForeignContract(
                        ForeignContractCause::MissingSupportedProfile,
                    ) => crate::message::Message::foreign_missing_profile(),
                    ResolveContext::ForeignContract(ForeignContractCause::UnsupportedMember) => {
                        crate::message::Message::foreign_unsupported_member()
                    }
                    _ => return None,
                });
            }
            ResolveReason::TypeResourceExhausted => {
                return Some(crate::message::Message::resolve_type_resources());
            }
            ResolveReason::ConstraintResourceExhausted => {
                return Some(crate::message::Message::resolve_constraint_resources());
            }
            ResolveReason::BinderIdExhausted => {
                return Some(crate::message::Message::resolve_identity_exhausted(
                    self.identity_space()?,
                ));
            }
            ResolveReason::DuplicateEffect => {
                return Some(crate::message::Message::resolve_duplicate_effect());
            }
            ResolveReason::EffectOperationShape => {
                return Some(crate::message::Message::resolve_operation_shape());
            }
            ResolveReason::InvalidSyntaxTransformer => {
                return Some(crate::message::Message::syntax_invalid_transformer());
            }

            _ => {}
        }
        let name = self.found.as_deref()?;
        match self.reason {
            ResolveReason::TypeKind
                if self.0.context == Some(ResolveContext::MixedTypeRowRoles) =>
            {
                return Some(crate::message::Message::resolve_mixed_type_row_roles(name));
            }
            ResolveReason::TypeKind => {
                return Some(crate::message::Message::resolve_type_kind(name));
            }
            ResolveReason::InterfaceKind => {
                return Some(crate::message::Message::resolve_interface_kind(name));
            }
            ResolveReason::EffectKind => {
                return Some(crate::message::Message::resolve_effect_kind(name));
            }
            ResolveReason::EquationNameMismatch => {
                return Some(crate::message::Message::resolve_equation_name(
                    name,
                    self.expected_name()?,
                ));
            }
            ResolveReason::NewtypeConstructorName => {
                return Some(crate::message::Message::resolve_newtype_name(
                    name,
                    self.expected_name()?,
                ));
            }
            ResolveReason::UnusedTypeParameter => {
                return Some(crate::message::Message::resolve_unused_parameter(name));
            }
            ResolveReason::ImportConflict => {
                return Some(crate::message::Message::resolve_import_conflict(name));
            }
            ResolveReason::OpaqueConstructor => {
                return Some(crate::message::Message::resolve_opaque_constructor(name));
            }
            _ => {}
        }
        if self.is_duplicate_declaration() {
            return Some(match self.reason {
                ResolveReason::DuplicateGlobal => {
                    crate::message::Message::resolve_duplicate_global(name)
                }
                ResolveReason::DuplicateType => {
                    crate::message::Message::resolve_duplicate_type(name)
                }
                ResolveReason::DuplicateConstructor => {
                    crate::message::Message::resolve_duplicate_constructor(name)
                }
                ResolveReason::DuplicateModuleAlias => {
                    crate::message::Message::resolve_duplicate_alias(name)
                }
                ResolveReason::DuplicateTypeParameter => {
                    crate::message::Message::resolve_duplicate_parameter(name)
                }
                ResolveReason::DuplicatePatternBinder => {
                    crate::message::Message::resolve_duplicate_binder(name)
                }
                ResolveReason::DuplicateRecursiveMember => {
                    crate::message::Message::resolve_duplicate_recursive_member(name)
                }
                _ => return None,
            });
        }
        Some(match self.0.context? {
            ResolveContext::Term => crate::message::Message::resolve_unknown_term(name),

            ResolveContext::Type => crate::message::Message::resolve_unknown_type(name),
            ResolveContext::EffectRowParameter => {
                crate::message::Message::resolve_unknown_row_parameter(name)
            }
            ResolveContext::InterfaceParameter => {
                crate::message::Message::resolve_unknown_interface_parameter(name)
            }
            ResolveContext::Constructor => {
                crate::message::Message::resolve_unknown_constructor(name)
            }
            ResolveContext::Interface => crate::message::Message::resolve_unknown_interface(name),
            ResolveContext::Effect => crate::message::Message::resolve_unknown_effect(name),
            ResolveContext::ExportedEffect => {
                crate::message::Message::resolve_unexported_effect(name)
            }
            ResolveContext::PrivateExport => crate::message::Message::resolve_private_export(name),
            ResolveContext::MissingExport => crate::message::Message::resolve_missing_export(name),
            ResolveContext::MissingModuleAlias => {
                crate::message::Message::resolve_missing_module_alias(name)
            }
            ResolveContext::MixedTypeRowRoles => {
                crate::message::Message::resolve_mixed_type_row_roles(name)
            }
            ResolveContext::IdentityExhaustion(_)
            | ResolveContext::ForeignContract(_)
            | ResolveContext::SyntaxNameReservation
            | ResolveContext::InfixSyntaxConflict { .. }
            | ResolveContext::Kind(_)
            | ResolveContext::DependencySummaryMismatch
            | ResolveContext::DeclarationOrder { .. }
            | ResolveContext::WorkState { .. }
            | ResolveContext::MissingFileScope
            | ResolveContext::MissingLexicalScope
            | ResolveContext::MissingNominalScope
            | ResolveContext::MissingConstructorScope => return None,
        })
    }
    /// Returns the common structured diagnostic fields.
    /// Phase-specific diagnostic context remains on this failure owner.
    #[must_use]
    pub fn diagnostic(&self) -> &Diagnostic<ResolveReason> {
        &self.0.diagnostic
    }

    /// Consumes the failure and returns its common diagnostic fields.
    /// This legacy conversion does not retain phase-specific diagnostic context.
    #[must_use]
    pub fn into_diagnostic(self) -> Diagnostic<ResolveReason> {
        self.0.diagnostic
    }
}

impl From<Diagnostic<ResolveReason>> for ResolveError {
    fn from(diagnostic: Diagnostic<ResolveReason>) -> Self {
        Self::new(diagnostic, None)
    }
}

impl Deref for ResolveError {
    type Target = Diagnostic<ResolveReason>;

    fn deref(&self) -> &Self::Target {
        self.diagnostic()
    }
}

impl fmt::Display for ResolveError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0.diagnostic.render_plain())
    }
}

impl std::error::Error for ResolveError {}

/// A failure from the complete resolved-module pipeline.
#[derive(Debug)]
pub enum ResolveModuleError {
    /// Name and identity resolution rejected the source or lost an invariant.
    Resolution(ResolveError),
    /// Total resolved kind checking rejected the source or lost an invariant.
    Kind(crate::kind::KindFailure),
    /// Module representation admission rejected a cycle or exhausted its ledger.
    Representation(crate::elaborate::TypeError),
}

impl fmt::Display for ResolveModuleError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Resolution(error) => error.fmt(formatter),
            Self::Kind(error) => error.fmt(formatter),
            Self::Representation(error) => error.fmt(formatter),
        }
    }
}

impl std::error::Error for ResolveModuleError {}

/// One source import edge paired with its checked dependency summary.
#[derive(Clone, Copy, Debug)]
pub struct DependencyExports<'a> {
    edge: &'a ModuleDependency,
    summary: &'a ExportSummary,
}

impl<'a> DependencyExports<'a> {
    /// Authenticates a dependency edge and summary pair.
    ///
    /// # Errors
    ///
    /// Returns [`DependencyExportMismatch`] when the summary belongs to a
    /// different canonical module.
    pub fn new(
        edge: &'a ModuleDependency,
        summary: &'a ExportSummary,
    ) -> Result<Self, DependencyExportMismatch> {
        if edge.target() != summary.module() {
            return Err(DependencyExportMismatch);
        }
        Ok(Self { edge, summary })
    }
}

/// A dependency edge was paired with another module's summary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DependencyExportMismatch;

impl fmt::Display for DependencyExportMismatch {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("dependency export summary does not match its module edge")
    }
}

impl std::error::Error for DependencyExportMismatch {}

/// Resolves one declarations-only module from checked dependency summaries.
///
/// # Errors
///
/// Returns a structured name/identity, kind or representation-cycle failure.
/// A successful result has passed representation kinds, cycles and remaining
/// resolved kind checks in that order.
pub fn resolve_module(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
) -> Result<ResolvedModule, ResolveModuleError> {
    let mut type_work = TypeWorkBudget::default();
    let mut constraint_work = InterfaceConstraintBudget::default();
    resolve_module_with_budget(loaded, dependencies, &mut type_work, &mut constraint_work)
}

/// Resolves one module while sharing type-work accounting across a graph pass.
pub(crate) fn resolve_module_with_budget(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<ResolvedModule, ResolveModuleError> {
    resolve_module_with_foreign_catalog(loaded, dependencies, type_work, constraint_work, None)
}

#[allow(clippy::too_many_arguments)] // Checked owners and work ledgers have distinct borrows.
pub(crate) fn resolve_module_with_syntax<'a>(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    uses: &'a [crate::syntax::SyntaxNameUse],
    owners: &'a [Arc<crate::resolved::CheckedModule>],
    terms: &'a [crate::syntax::SyntaxOwnerBindings],
    expansion: Option<&mut crate::syntax::SyntaxExpansion<'a>>,
) -> Result<ResolvedModule, ResolveModuleError> {
    resolve_generator_module_with_syntax(
        loaded,
        dependencies,
        type_work,
        constraint_work,
        uses,
        owners,
        terms,
        &[],
        expansion,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_generator_module_with_syntax<'a>(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    uses: &'a [crate::syntax::SyntaxNameUse],
    owners: &'a [Arc<crate::resolved::CheckedModule>],
    terms: &'a [crate::syntax::SyntaxOwnerBindings],
    advance_sites: &'a [crate::syntax::SurfaceAdvanceSite],
    expansion: Option<&mut crate::syntax::SyntaxExpansion<'a>>,
) -> Result<ResolvedModule, ResolveModuleError> {
    resolve_module_for_catalogue(
        loaded,
        dependencies,
        type_work,
        constraint_work,
        None,
        Some(SyntaxInputs {
            uses,
            owners,
            terms,
            advance_sites,
        }),
        expansion,
    )
}

#[derive(Clone, Copy)]
struct SyntaxInputs<'a> {
    uses: &'a [crate::syntax::SyntaxNameUse],
    owners: &'a [Arc<crate::resolved::CheckedModule>],
    terms: &'a [crate::syntax::SyntaxOwnerBindings],
    advance_sites: &'a [crate::syntax::SurfaceAdvanceSite],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SyntaxTermOutcome {
    BoundMethod(MethodId),
    BoundNonMethod,
    GenuineUnbound,
    Unavailable,
}

#[derive(Clone, Copy)]
struct SyntaxOwnerLookup<'a> {
    owner: &'a crate::resolved::CheckedModule,
    graph: &'a [Arc<crate::resolved::CheckedModule>],
}

#[cfg(test)]
type CheckedCaptureObserver =
    for<'a> fn(&'a ExportedGlobal, SyntaxOwnerLookup<'a>, crate::source::Span);

#[cfg(test)]
std::thread_local! {
    static CHECKED_CAPTURE_OBSERVER: std::cell::Cell<Option<CheckedCaptureObserver>> = const { std::cell::Cell::new(None) };
}

impl<'a> SyntaxOwnerLookup<'a> {
    fn effect(self, id: EffectId) -> Option<&'a ResolvedEffectDeclaration> {
        self.owner.effect(id).or_else(|| {
            self.graph
                .iter()
                .find(|module| module.module() == id.module())
                .and_then(|module| module.effect(id))
        })
    }

    fn private_nominal(
        self,
        id: NominalTypeId,
    ) -> Option<crate::resolved::ImportedNominalFactRef<'a>> {
        if id.is_lexical() || id.module() != self.owner.module() {
            return None;
        }
        self.owner.syntax_nominal_fact(id)
    }

    fn nominal_summary(self, id: NominalTypeId) -> Option<&'a ExportSummary> {
        self.graph
            .iter()
            .find(|module| module.module() == id.module())
            .map(|module| module.exports())
    }
}

/// Optional authoring-only retention of the original passive declarations.
/// The driver exposes this catalogue only after the complete compilation succeeds.
pub(crate) fn resolve_module_with_foreign_catalog(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    catalogue: Option<&mut Vec<Arc<crate::foreign::source_contract::PreparedForeignLibrary>>>,
) -> Result<ResolvedModule, ResolveModuleError> {
    resolve_module_for_catalogue(
        loaded,
        dependencies,
        type_work,
        constraint_work,
        catalogue,
        None,
        None,
    )
}

fn resolve_module_for_catalogue<'a>(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    catalogue: Option<&mut Vec<Arc<crate::foreign::source_contract::PreparedForeignLibrary>>>,
    syntax: Option<SyntaxInputs<'a>>,
    expansion: Option<&mut crate::syntax::SyntaxExpansion<'a>>,
) -> Result<ResolvedModule, ResolveModuleError> {
    let admission = resolve_module_names_with_budget(
        loaded,
        dependencies,
        type_work,
        constraint_work,
        catalogue,
        syntax,
        expansion,
    )
    .map_err(ResolveModuleError::Resolution)?;
    finish_module_resolution(loaded, dependencies, type_work, admission)
}

// Kind checking and publication stage large owning results after name traversal.
// Keep their temporaries off the name-resolution call chain on bounded stacks.
#[inline(never)]
fn finish_module_resolution(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    admission: ResolvedModuleAdmission,
) -> Result<ResolvedModule, ResolveModuleError> {
    let admission = match admission {
        ResolvedModuleAdmission::Complete(candidate) => candidate,
        ResolvedModuleAdmission::Rejected { candidate, error } => {
            return Err(diagnose_rejected_source_contract(
                candidate, error, type_work,
            ));
        }
    };
    let environments = crate::kind::prepare_module_representation_kinds(
        &admission.parts,
        &admission.constructor_payload_provenance,
        &admission.written_effect_arities,
        type_work,
    )
    .map_err(ResolveModuleError::Kind)?;
    crate::elaborate::check_newtype_representation_cycles(&admission.parts.registry, type_work)
        .map_err(ResolveModuleError::Representation)?;
    crate::kind::check_remaining_module_kinds(&admission.parts, environments, type_work)
        .map_err(ResolveModuleError::Kind)?;
    let mut resolved = ResolvedModule::new_with_sites(
        admission.parts,
        admission.quote_sites,
        admission.advance_sites,
    );
    resolved
        .retain_defining_sources(
            loaded.retained_source(),
            dependencies.iter().map(|dependency| dependency.summary),
            type_work,
        )
        .map_err(|failure| {
            ResolveModuleError::Resolution(error(
                if failure == crate::resolved::ResolvedBuildFailure::TypeResource {
                    ResolveReason::TypeResourceExhausted
                } else {
                    ResolveReason::ImportConflict
                },
                loaded.surface().span,
                "defining source provenance could not be retained",
            ))
        })?;
    resolved
        .retain_effect_coordinates(admission.effect_coordinates, type_work)
        .map_err(|failure| {
            ResolveModuleError::Resolution(error(
                if failure == crate::resolved::ResolvedBuildFailure::TypeResource {
                    ResolveReason::TypeResourceExhausted
                } else {
                    ResolveReason::InternalState
                },
                loaded.surface().span,
                "effect syntax provenance could not be retained",
            ))
        })?;
    resolved
        .retain_dependency_lowerings(
            dependencies.iter().map(|dependency| dependency.summary),
            type_work,
        )
        .map_err(|failure| {
            ResolveModuleError::Resolution(error(
                if failure == crate::resolved::ResolvedBuildFailure::TypeResource {
                    ResolveReason::TypeResourceExhausted
                } else {
                    ResolveReason::ImportConflict
                },
                loaded.surface().span,
                "compiled dependency metadata could not be retained",
            ))
        })?;
    Ok(resolved)
}

enum ResolvedModuleAdmission {
    Complete(ResolvedModuleCandidate),
    Rejected {
        candidate: ResolvedModuleCandidate,
        error: ResolveError,
    },
}

struct ResolvedModuleCandidate {
    parts: ResolvedModuleParts,
    constructor_payload_provenance: Vec<Vec<ConstructorPayloadProvenance>>,
    written_effect_arities: Vec<WrittenEffectArity>,
    quote_sites: Vec<crate::syntax::ResolvedQuoteSite>,
    advance_sites: Vec<crate::syntax::ResolvedAdvanceSite>,
    effect_coordinates: Arc<crate::core::validate::AdmittedEffectCoordinates>,
}

// A rejected candidate can recover an earlier kind diagnostic, but can never
// produce a resolved module or proceed through foreign/export publication.
#[inline(never)]
fn diagnose_rejected_source_contract(
    candidate: ResolvedModuleCandidate,
    error: ResolveError,
    type_work: &mut TypeWorkBudget,
) -> ResolveModuleError {
    let original = ResolveModuleError::Resolution(error);
    let environments = match crate::kind::prepare_rejected_module_representation_kinds(
        &candidate.parts,
        &candidate.constructor_payload_provenance,
        &candidate.written_effect_arities,
        type_work,
    ) {
        Ok(environments) => environments,
        Err(
            failure @ (crate::kind::KindFailure::Source(_) | crate::kind::KindFailure::Resource(_)),
        ) => {
            return ResolveModuleError::Kind(failure);
        }
        Err(_) => return original,
    };
    if let Err(failure) =
        crate::elaborate::check_newtype_representation_cycles(&candidate.parts.registry, type_work)
    {
        return if matches!(
            failure,
            crate::elaborate::TypeError::Internal(
                crate::elaborate::ElaborationFailure::TypeResourceExhausted
            )
        ) {
            ResolveModuleError::Representation(failure)
        } else {
            original
        };
    }
    match crate::kind::check_remaining_module_kinds(&candidate.parts, environments, type_work) {
        Err(
            failure @ (crate::kind::KindFailure::Source(_) | crate::kind::KindFailure::Resource(_)),
        ) => ResolveModuleError::Kind(failure),
        Ok(()) | Err(_) => original,
    }
}

/// Admission-only origins for malformed written rows. These scalar diagnostics
/// never enter a resolved module, summary or executable image.
#[derive(Clone, Copy)]
pub(crate) struct WrittenEffectArity {
    pub(crate) effect: EffectId,
    pub(crate) owner: Span,
    pub(crate) application: Span,
    pub(crate) declaration: Span,
    pub(crate) expected: usize,
    pub(crate) supplied: usize,
    pub(crate) first_argument_root: Option<usize>,
}

/// Performs name and identity resolution without publishing unchecked output.
fn resolve_module_names_with_budget<'a>(
    loaded: &LoadedModule,
    dependencies: &[DependencyExports<'_>],
    type_work: &mut TypeWorkBudget,
    constraint_work: &mut InterfaceConstraintBudget,
    catalogue: Option<&mut Vec<Arc<crate::foreign::source_contract::PreparedForeignLibrary>>>,
    syntax: Option<SyntaxInputs<'a>>,
    expansion: Option<&mut crate::syntax::SyntaxExpansion<'a>>,
) -> Result<ResolvedModuleAdmission, ResolveError> {
    let module = loaded.id();
    let surface = loaded.surface();
    if syntax.is_none() {
        let contexts = crate::syntax::SyntaxContexts::new(&[], &[], &[]);
        for declaration in &surface.syntax_declarations {
            crate::syntax::validate_template_syntax(declaration, loaded.source(), &contexts)
                .map_err(|_| unsupported_syntax_template(declaration.span))?;
        }
    }
    // Reserved identities are observable coordinates. Authenticate the actual
    // source bytes before any role can be reconstructed from those coordinates.
    type_work.charge(dependencies.len()).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            surface.span,
            "builtin dependency-source traversal exceeded its type-work budget",
        )
    })?;
    let mut authenticate_builtin_source = |owner: ModuleId, source: &crate::source::SourceFile| {
        type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "builtin source-candidate traversal exceeded its type-work budget",
            )
        })?;
        if !owner.is_builtin_foreign()
            && !owner.is_builtin_compiler_syntax()
            && !owner.is_builtin_machine()
        {
            return Ok(());
        }
        type_work
            .charge(source.text().len().saturating_add(1))
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "builtin source authentication exceeded its type-work budget",
                )
            })?;
        let canonical = if owner.is_builtin_compiler_syntax() {
            crate::module::compiler_syntax_builtin_source_text()
        } else if owner.is_builtin_machine() {
            crate::module::machine_builtin_source_text()
        } else {
            crate::module::foreign_builtin_source_text()
        };
        if source.text() != canonical {
            return Err(error(
                ResolveReason::ImportConflict,
                surface.span,
                "reserved builtin identity requires its immutable compiler source",
            ));
        }
        Ok(())
    };
    authenticate_builtin_source(module, loaded.source())?;
    for dependency in dependencies {
        for (owner, source) in dependency.summary.defining_sources() {
            authenticate_builtin_source(*owner, source)?;
        }
    }
    reject_duplicate_module_aliases(surface)?;
    if dependencies.len() != loaded.dependencies().len()
        || surface.imports.len()
            != loaded
                .dependencies()
                .iter()
                .filter(|edge| !edge.is_compiler_private())
                .count()
        || dependencies
            .iter()
            .zip(loaded.dependencies())
            .any(|(dependency, loaded_edge)| {
                dependency.edge != loaded_edge
                    || dependency.edge.target() != dependency.summary.module()
            })
        || loaded
            .dependencies()
            .iter()
            .filter(|edge| !edge.is_compiler_private())
            .zip(&surface.imports)
            .any(|(edge, import)| edge.import_span() != import.span)
        || loaded
            .dependencies()
            .iter()
            .filter(|edge| edge.is_compiler_private())
            .any(|edge| {
                !edge.target().is_builtin_compiler_syntax() || edge.import_span() != surface.span
            })
        || loaded
            .dependencies()
            .iter()
            .filter(|edge| edge.is_compiler_private() && edge.target().is_builtin_compiler_syntax())
            .count()
            > 1
    {
        return Err(error(
            ResolveReason::InternalState,
            surface.span,
            "the resolver received incomplete or mismatched dependency summaries",
        )
        .with_context(ResolveContext::DependencySummaryMismatch));
    }

    let mut resolver = Resolver::with_budgets(
        module,
        std::mem::take(type_work),
        std::mem::take(constraint_work),
    );
    resolver.syntax_inputs = syntax;
    resolver.syntax_expansion = expansion;
    resolver.surface_quote_sites = loaded.quote_sites();
    resolver.current_caller = Some(loaded);
    let result = (|| {
        let advance_count = resolver
            .syntax_inputs
            .map_or(0, |inputs| inputs.advance_sites.len());
        let storage = advance_count.checked_mul(3).ok_or_else(|| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "advance-site storage exceeded its work budget",
            )
        })?;
        resolver.type_work.charge(storage).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "advance-site storage exceeded its work budget",
            )
        })?;
        resolver
            .advance_seen
            .try_reserve_exact(advance_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "advance-site storage could not be reserved",
                )
            })?;
        resolver
            .pending_advance_bindings
            .try_reserve_exact(advance_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "advance-site storage could not be reserved",
                )
            })?;
        resolver
            .advance_sites
            .try_reserve_exact(advance_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "advance-site storage could not be reserved",
                )
            })?;
        resolver.advance_seen.resize(advance_count, false);
        resolver
            .constraint_work
            .charge(dependencies.len())
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    surface.span,
                    "direct dependency route retention exceeded its work budget",
                )
            })?;
        let mut direct_dependencies = Vec::new();
        direct_dependencies
            .try_reserve(dependencies.len())
            .map_err(|_| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    surface.span,
                    "direct dependency route retention exceeded its work budget",
                )
            })?;
        direct_dependencies.extend(dependencies.iter().map(|dependency| {
            DirectDependencyRoute::new(dependency.edge.target(), dependency.edge.import_span())
        }));
        resolver.install_imports(surface, dependencies)?;
        if let Some(syntax) = syntax {
            resolver.install_syntax_terms(syntax)?;
        }
        resolver.validate_source_foreign_members(surface)?;
        resolver.validate_local_namespaces(surface)?;
        let prepared_foreign = resolver.prepare_source_foreign(surface)?;
        resolver
            .type_work
            .charge(prepared_foreign.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "source foreign library retention exceeded its budget",
                )
            })?;
        resolver
            .source_foreign_libraries
            .try_reserve_exact(prepared_foreign.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "source foreign library retention could not be reserved",
                )
            })?;
        resolver.source_foreign_libraries.extend(
            prepared_foreign
                .iter()
                .map(|library| Arc::clone(&library.prepared)),
        );
        let (mut declarations, effect_coordinates) =
            resolver.resolve_loaded_declarations(loaded)?;
        let rejected_contract = declarations.rejected_contract.take();
        if rejected_contract.is_none() {
            resolver.bind_source_foreign(
                surface,
                &prepared_foreign,
                &mut declarations,
                dependencies,
            )?;
        }
        let imported = std::mem::take(&mut resolver.imported);
        let export_candidate = if rejected_contract.is_none() {
            build_export_candidate(
                resolver.module,
                surface,
                &declarations.registry,
                &declarations.interfaces,
                &declarations.effects,
                &declarations.definitions,
                std::mem::take(&mut resolver.public_import_candidate),
                &mut resolver.type_work,
            )?
        } else {
            ResolvedExportCandidate::default()
        };
        let mut declaration_order = foreign::retain_module_declaration_order(
            surface,
            &prepared_foreign,
            &mut resolver.type_work,
        )?;
        if module.is_builtin_machine() {
            resolver.type_work.charge(1).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "checked machine declaration order exceeded its budget",
                )
            })?;
            declaration_order.push(crate::resolved::ResolvedDeclarationIndex::Effect(0));
        }
        if module.is_builtin_compiler_syntax() {
            let count = declarations.definitions.len().saturating_add(1);
            resolver.type_work.charge(count).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "canonical Syntax declaration order work exhausted",
                )
            })?;
            declaration_order.try_reserve_exact(count).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "canonical Syntax declaration order storage exhausted",
                )
            })?;
            declaration_order.push(crate::resolved::ResolvedDeclarationIndex::Effect(0));
            declaration_order.extend(
                (0..declarations.definitions.len())
                    .map(crate::resolved::ResolvedDeclarationIndex::Global),
            );
        }
        let (
            registry,
            constructor_payload_provenance,
            interfaces,
            effects,
            implementations,
            definitions,
        ) = declarations.into_parts();
        if let Some(catalogue) = catalogue.filter(|_| rejected_contract.is_none()) {
            resolver
                .type_work
                .charge(resolver.source_foreign_libraries.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "foreign verification catalogue retention exceeded its work budget",
                    )
                })?;
            catalogue
                .try_reserve_exact(resolver.source_foreign_libraries.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "foreign verification catalogue storage could not be reserved",
                    )
                })?;
            catalogue.extend(resolver.source_foreign_libraries.iter().map(Arc::clone));
        }
        resolver
            .type_work
            .charge(resolver.advance_seen.len())
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "advance-site completion exceeded its work budget",
                )
            })?;
        if resolver.advance_seen.iter().any(|seen| !seen)
            || !resolver.pending_advance_bindings.is_empty()
        {
            return Err(error(
                ResolveReason::InternalState,
                surface.span,
                "an issued advance binding did not resolve exactly once",
            ));
        }
        let candidate = ResolvedModuleCandidate {
            parts: ResolvedModuleParts {
                module,
                registry,
                imported,
                direct_dependencies,
                declaration_order,
                interfaces,
                effects,
                implementations,
                definitions,
                export_candidate,

                span: surface.span,
            },
            constructor_payload_provenance,
            written_effect_arities: std::mem::take(&mut resolver.written_effect_arities),
            quote_sites: std::mem::take(&mut resolver.quote_sites),
            advance_sites: std::mem::take(&mut resolver.advance_sites),
            effect_coordinates,
        };
        Ok(match rejected_contract {
            Some(error) => ResolvedModuleAdmission::Rejected { candidate, error },
            None => ResolvedModuleAdmission::Complete(candidate),
        })
    })();
    *type_work = std::mem::take(&mut resolver.type_work);
    *constraint_work = std::mem::take(&mut resolver.constraint_work);
    result
}

fn retain_declaration_order(
    source: &[SurfaceDeclarationIndex],
    span: crate::source::Span,
    budget: &mut TypeWorkBudget,
) -> Result<Vec<crate::resolved::ResolvedDeclarationIndex>, ResolveError> {
    budget.charge(source.len()).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "resolved declaration-order retention exceeded its type-work budget",
        )
    })?;
    let mut retained = Vec::new();
    retained.try_reserve(source.len()).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "resolved declaration-order retention could not reserve storage",
        )
    })?;
    for declaration in source {
        let declaration = match *declaration {
            SurfaceDeclarationIndex::ForeignLibrary(_) => {
                return Err(error(
                    ResolveReason::ForeignContract,
                    span,
                    "source foreign declarations require canonical contract admission",
                ));
            }

            SurfaceDeclarationIndex::Type(index) => {
                crate::resolved::ResolvedDeclarationIndex::Type(index)
            }
            SurfaceDeclarationIndex::Interface(index) => {
                crate::resolved::ResolvedDeclarationIndex::Interface(index)
            }

            SurfaceDeclarationIndex::Global(index) => {
                crate::resolved::ResolvedDeclarationIndex::Global(index)
            }
            SurfaceDeclarationIndex::Implementation(index) => {
                crate::resolved::ResolvedDeclarationIndex::Implementation(index)
            }
        };
        retained.push(declaration);
    }
    Ok(retained)
}

fn reject_duplicate_module_aliases(surface: &SurfaceModule) -> Result<(), ResolveError> {
    let mut aliases = HashMap::new();
    for import in &surface.imports {
        let SurfaceImportSelection::Qualified { alias } = &import.selection else {
            continue;
        };
        if let Some(first) = aliases.insert(alias.text.as_str(), alias.span) {
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateModuleAlias,
                SourceLabel::new(alias.span, "this module alias is already bound"),
            );
            diagnostic
                .related
                .push(SourceLabel::new(first, "the first module alias is here"));
            diagnostic.found = Some(alias.text.clone());
            return Err(diagnostic.into());
        }
    }
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "publication checks retain the original declaration tables and caller work ledger at one boundary"
)]
fn build_export_candidate(
    module: ModuleId,
    surface: &SurfaceModule,
    registry: &ResolvedRegistry,
    interfaces: &[ResolvedInterfaceDeclaration],
    effects: &[ResolvedEffectDeclaration],
    definitions: &[ResolvedDefinition],
    mut candidate: ResolvedExportCandidate,
    type_work: &mut TypeWorkBudget,
) -> Result<ResolvedExportCandidate, ResolveError> {
    type_work
        .charge(definitions.len().saturating_mul(2))
        .map_err(|()| {
            export_candidate_resource_error(surface.span, "source global selection work exhausted")
        })?;
    let ordinary = definitions.iter().filter(|definition| {
        !matches!(
            definition.kind,
            ResolvedDefinitionKind::ForeignCallable(_)
                | ResolvedDefinitionKind::CompilerSyntaxCallable(_)
        )
    });
    for (source, resolved) in surface.definitions.iter().zip(ordinary) {
        if !source.public {
            let binder = definition_binder(resolved);
            candidate
                .try_insert_withheld(
                    WithheldNamespace::Term,
                    binder.spelling.clone(),
                    WithheldExport {
                        kind: WithheldExportKind::Private,
                        owner: None,
                        origin: Some(binder.origin.clone()),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        surface_definition_name(source).span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
            continue;
        }
        let binder = definition_binder(resolved);
        candidate
            .try_insert_term(
                binder.spelling.clone(),
                CandidateGlobal {
                    binder: binder.id,
                    source: CandidateFactSource::Local,
                    origin: binder.origin.clone(),
                },
                type_work,
            )
            .map_err(|()| {
                export_candidate_resource_error(
                    surface_definition_name(source).span,
                    "local export candidate retention exceeded its type-work budget",
                )
            })?;
    }

    let mut foreign_definitions = definitions
        .iter()
        .filter(|definition| matches!(definition.kind, ResolvedDefinitionKind::ForeignCallable(_)));
    for library in &surface.foreign_libraries {
        for member in &library.members {
            type_work.charge(1).map_err(|()| {
                export_candidate_resource_error(
                    library.span,
                    "foreign callable export work exhausted",
                )
            })?;
            let crate::surface::SurfaceForeignMember::Symbol(symbol) = member else {
                continue;
            };
            let Some(name) = &symbol.callable else {
                continue;
            };
            let resolved = foreign_definitions.next().ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    name.span,
                    "missing foreign callable export definition",
                )
            })?;
            let ResolvedDefinitionKind::ForeignCallable(callable) = &resolved.kind else {
                return Err(error(
                    ResolveReason::InternalState,
                    name.span,
                    "mismatched foreign callable export role",
                ));
            };
            type_work.charge(name.text.len()).map_err(|()| {
                export_candidate_resource_error(
                    name.span,
                    "foreign callable export name work exhausted",
                )
            })?;
            if callable.name.spelling != name.text
                || callable.span != name.span
                || resolved.span != symbol.span
            {
                return Err(error(
                    ResolveReason::InternalState,
                    name.span,
                    "mismatched authored foreign callable",
                ));
            }
            let binder = &callable.name;
            if library.public {
                candidate.try_insert_term(
                    binder.spelling.clone(),
                    CandidateGlobal {
                        binder: binder.id,
                        source: CandidateFactSource::Local,
                        origin: binder.origin.clone(),
                    },
                    type_work,
                )
            } else {
                candidate.try_insert_withheld(
                    WithheldNamespace::Term,
                    binder.spelling.clone(),
                    WithheldExport {
                        kind: WithheldExportKind::Private,
                        owner: None,
                        origin: Some(binder.origin.clone()),
                    },
                    type_work,
                )
            }
            .map_err(|()| {
                export_candidate_resource_error(
                    name.span,
                    "foreign callable export storage exhausted",
                )
            })?;
        }
    }
    if foreign_definitions.next().is_some() {
        return Err(error(
            ResolveReason::InternalState,
            surface.span,
            "unexpected appended source definition",
        ));
    }

    for definition in definitions {
        if let ResolvedDefinitionKind::CompilerSyntaxCallable(callable) = &definition.kind {
            if !module.is_builtin_compiler_syntax() || callable.name.id.module() != Some(module) {
                return Err(error(
                    ResolveReason::InternalState,
                    surface.span,
                    "compiler Syntax callables require their canonical defining module",
                ));
            }
            type_work
                .charge(callable.name.spelling.len())
                .map_err(|()| {
                    export_candidate_resource_error(
                        surface.span,
                        "Syntax callable spelling work exhausted",
                    )
                })?;
            candidate
                .try_insert_term(
                    callable.name.spelling.clone(),
                    CandidateGlobal {
                        binder: callable.name.id,
                        source: CandidateFactSource::Local,
                        origin: callable.name.origin.clone(),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        surface.span,
                        "Syntax callable export work exhausted",
                    )
                })?;
        }
    }

    for (source, resolved) in surface.type_declarations.iter().zip(registry.nominals()) {
        if source.visibility == SurfaceTypeVisibility::Private {
            candidate
                .try_insert_hidden_nominal(
                    CandidateHiddenNominal {
                        id: resolved.id,
                        parameter_count: source.parameters.len(),
                        spelling: source.name.text.clone(),
                        origin: resolved.origin.clone(),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        source.name.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
            candidate
                .try_insert_withheld(
                    WithheldNamespace::Nominal,
                    source.name.text.clone(),
                    WithheldExport {
                        kind: WithheldExportKind::Private,
                        owner: None,
                        origin: Some(resolved.origin.clone()),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        source.name.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
            for (constructor, id) in source.constructors.iter().zip(&resolved.constructors) {
                let resolved_constructor = registry.constructor(*id).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        constructor.span,
                        "the resolver lost a private constructor",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "private-constructor",
                        problem: "missing",
                    })
                })?;
                candidate
                    .try_insert_withheld(
                        WithheldNamespace::Constructor,
                        constructor.name.text.clone(),
                        WithheldExport {
                            kind: WithheldExportKind::Private,
                            owner: Some(resolved.id),
                            origin: Some(resolved_constructor.origin.clone()),
                        },
                        type_work,
                    )
                    .map_err(|()| {
                        export_candidate_resource_error(
                            constructor.name.span,
                            "local export candidate retention exceeded its type-work budget",
                        )
                    })?;
            }
            continue;
        }
        let access = match source.visibility {
            SurfaceTypeVisibility::PublicOpaque => ExportedTypeAccess::Opaque,
            SurfaceTypeVisibility::PublicTransparent => ExportedTypeAccess::Transparent,
            SurfaceTypeVisibility::Private => {
                return Err(error(
                    ResolveReason::InternalState,
                    source.name.span,
                    "a private nominal reached public export candidate construction",
                )
                .with_context(ResolveContext::WorkState {
                    part: "public-nominal-visibility",
                    problem: "wrong",
                }));
            }
        };
        candidate
            .try_insert_nominal(
                source.name.text.clone(),
                CandidateNominal {
                    id: resolved.id,
                    access,
                    source: CandidateFactSource::Local,
                    origin: resolved.origin.clone(),
                },
                type_work,
            )
            .map_err(|()| {
                export_candidate_resource_error(
                    source.name.span,
                    "local export candidate retention exceeded its type-work budget",
                )
            })?;
        if source.visibility != SurfaceTypeVisibility::PublicTransparent {
            for (constructor, id) in source.constructors.iter().zip(&resolved.constructors) {
                let resolved_constructor = registry.constructor(*id).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        constructor.span,
                        "the resolver lost an opaque constructor",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "opaque-constructor",
                        problem: "missing",
                    })
                })?;
                candidate
                    .try_insert_withheld(
                        WithheldNamespace::Constructor,
                        constructor.name.text.clone(),
                        WithheldExport {
                            kind: WithheldExportKind::OpaqueConstructor,
                            owner: Some(resolved.id),
                            origin: Some(resolved_constructor.origin.clone()),
                        },
                        type_work,
                    )
                    .map_err(|()| {
                        export_candidate_resource_error(
                            constructor.name.span,
                            "local export candidate retention exceeded its type-work budget",
                        )
                    })?;
            }
            continue;
        }
        for (constructor, id) in source.constructors.iter().zip(&resolved.constructors) {
            let resolved_constructor = registry.constructor(*id).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    constructor.span,
                    "the resolver lost a public constructor",
                )
                .with_context(ResolveContext::WorkState {
                    part: "public-constructor",
                    problem: "missing",
                })
            })?;
            candidate
                .try_insert_constructor(
                    constructor.name.text.clone(),
                    CandidateConstructor {
                        id: *id,
                        source: CandidateFactSource::Local,
                        origin: resolved_constructor.origin.clone(),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        constructor.name.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
        }
    }

    for interface in interfaces {
        if !interface.public {
            candidate
                .try_insert_withheld(
                    WithheldNamespace::Nominal,
                    interface.spelling.clone(),
                    WithheldExport {
                        kind: WithheldExportKind::Private,
                        owner: None,
                        origin: Some(interface.origin.clone()),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        interface.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
            for method in &interface.methods {
                candidate
                    .try_insert_withheld(
                        WithheldNamespace::Term,
                        method.spelling.clone(),
                        WithheldExport {
                            kind: WithheldExportKind::Private,
                            owner: None,
                            origin: Some(method.origin.clone()),
                        },
                        type_work,
                    )
                    .map_err(|()| {
                        export_candidate_resource_error(
                            method.span,
                            "local export candidate retention exceeded its type-work budget",
                        )
                    })?;
            }
            continue;
        }
        candidate
            .try_insert_interface(
                interface.spelling.clone(),
                CandidateInterface {
                    id: interface.id,
                    source: CandidateFactSource::Local,
                },
                type_work,
            )
            .map_err(|()| {
                export_candidate_resource_error(
                    interface.span,
                    "local export candidate retention exceeded its type-work budget",
                )
            })?;
        for method in &interface.methods {
            candidate
                .try_insert_method(
                    method.spelling.clone(),
                    CandidateMethod {
                        id: method.id,
                        source: CandidateFactSource::Local,
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        method.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
        }
    }
    for effect in effects {
        if !effect.public {
            candidate
                .try_insert_withheld(
                    WithheldNamespace::Nominal,
                    effect.spelling.clone(),
                    WithheldExport {
                        kind: WithheldExportKind::Private,
                        owner: None,
                        origin: Some(effect.origin.clone()),
                    },
                    type_work,
                )
                .map_err(|()| {
                    export_candidate_resource_error(
                        effect.span,
                        "local export candidate retention exceeded its type-work budget",
                    )
                })?;
            continue;
        }
        candidate
            .try_insert_effect(
                effect.spelling.clone(),
                CandidateEffect {
                    id: effect.id,
                    source: CandidateFactSource::Local,
                },
                type_work,
            )
            .map_err(|()| {
                export_candidate_resource_error(
                    effect.span,
                    "local export candidate retention exceeded its type-work budget",
                )
            })?;
    }
    Ok(candidate)
}

fn export_candidate_resource_error(span: crate::source::Span, message: &str) -> ResolveError {
    error(ResolveReason::TypeResourceExhausted, span, message)
}

fn definition_binder(definition: &ResolvedDefinition) -> &Binder {
    match &definition.kind {
        ResolvedDefinitionKind::Equational(global)
        | ResolvedDefinitionKind::ForeignConstant(global) => &global.interface.name,
        ResolvedDefinitionKind::InlineOperational(global) => &global.header.name,
        ResolvedDefinitionKind::ForeignCallable(global) => &global.name,
        ResolvedDefinitionKind::CompilerSyntaxCallable(global) => &global.name,
    }
}

fn surface_definition_name(definition: &SurfaceDefinition) -> &crate::surface::SurfaceName {
    match &definition.kind {
        SurfaceDefinitionKind::Equational(global) => &global.interface.name,
        SurfaceDefinitionKind::InlineOperational(global) => &global.header.name,
    }
}

struct Resolver<'state, 'inputs> {
    module: ModuleId,

    source_foreign_libraries: Vec<Arc<crate::foreign::source_contract::PreparedForeignLibrary>>,
    next_binder: u32,
    next_type_variable: u32,
    next_lexical_nominal: u32,
    next_lexical_evidence: u32,
    resolved_interfaces: ResolvedInterfaceBuffer,
    lexical_method_parameters: ImportedTypeVariableBuffer,
    scopes: Vec<HashMap<(String, usize), ResolvedTermBinding>>,
    syntax_inputs: Option<SyntaxInputs<'inputs>>,
    syntax_expansion: Option<&'state mut crate::syntax::SyntaxExpansion<'inputs>>,
    surface_quote_sites: &'state [crate::syntax::SurfaceQuoteSite],
    current_caller: Option<&'state LoadedModule>,
    replacement_quote_sites: Vec<crate::syntax::SurfaceQuoteSite>,
    quote_sites: Vec<crate::syntax::ResolvedQuoteSite>,
    advance_seen: Vec<bool>,
    pending_advance_bindings: Vec<[BinderId; 2]>,
    advance_sites: Vec<crate::syntax::ResolvedAdvanceSite>,
    active_expansions: usize,
    diagnostic_frames: Vec<Arc<crate::syntax::ExpansionFrame>>,
    binder_introductions: HashMap<BinderId, usize>,
    syntax_terms: HashMap<(String, usize), ResolvedTermBinding>,
    syntax_qualified_terms: HashMap<(String, String, usize), ResolvedTermBinding>,
    syntax_qualified_constructors: HashMap<(String, String, usize), ConstructorId>,
    syntax_constructors: HashMap<(String, usize), ConstructorId>,
    syntax_nominals: HashMap<(String, usize), NominalTypeId>,
    syntax_qualified_nominals: HashMap<(String, String, usize), NominalTypeId>,
    syntax_effects: HashMap<(String, usize), EffectId>,
    syntax_qualified_effects: HashMap<(String, String, usize), EffectId>,
    syntax_interfaces: HashMap<(String, usize), InterfaceId>,
    syntax_qualified_interfaces: HashMap<(String, String, usize), InterfaceId>,
    globals: HashMap<String, GlobalFact>,
    type_names: HashMap<String, NominalTypeId>,
    interface_names: HashMap<String, InterfaceId>,
    effect_names: HashMap<String, EffectId>,
    local_effect_headers: Vec<(usize, Span)>,
    written_effect_arities: Vec<WrittenEffectArity>,
    local_operation_names: HashMap<EffectId, HashMap<String, OperationId>>,
    method_names: HashMap<String, ResolvedTermBinding>,
    global_requirement_counts: HashMap<BinderId, usize>,
    constructor_names: HashMap<String, ConstructorId>,
    lexical_nominal_scopes: Vec<HashMap<(String, usize), NominalTypeId>>,
    lexical_constructor_scopes: Vec<HashMap<(String, usize), ConstructorId>>,
    lexical_nominals: ResolvedNominalOwnerBuffer,
    lexical_constructors: ResolvedConstructorOwnerBuffer,
    lexical_nominal_parameters: ResolvedNominalParameterOwnerBuffer,
    generated_parameter_orders: Vec<Arc<GeneratedParameterOrder>>,
    module_aliases: HashMap<String, ImportedNamespaces>,
    targeted_withheld: HashMap<(String, WithheldNamespace), WithheldImport>,
    public_import_candidate: ResolvedExportCandidate,
    imported: ImportedFacts,
    implementation_route_ranks: HashMap<ImplId, ImplementationRouteRank>,
    public_implementation_route_ranks: HashMap<ImplId, ImplementationRouteRank>,
    type_scopes: Vec<HashMap<String, TypeVariableId>>,
    syntax_type_scopes: Vec<HashMap<(String, usize), TypeVariableId>>,
    nominal_parameter_counts: HashMap<NominalTypeId, usize>,
    type_work: TypeWorkBudget,
    constraint_work: InterfaceConstraintBudget,
    #[cfg(test)]
    max_type_pending_tasks: usize,
}

struct GlobalFact {
    name_span: crate::source::Span,
    definition_span: crate::source::Span,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ResolvedTermBinding {
    term: ResolvedTermName,
    import_span: Option<crate::source::Span>,
}

impl ResolvedTermBinding {
    const fn local(term: ResolvedTermName) -> Self {
        Self {
            term,
            import_span: None,
        }
    }

    const fn imported(term: ResolvedTermName, import_span: crate::source::Span) -> Self {
        Self {
            term,
            import_span: Some(import_span),
        }
    }
}

struct PendingImplementation {
    id: ImplId,
    head_parameters: Vec<ResolvedTypeVariable>,
    prerequisite_only_parameters: Vec<ResolvedTypeVariable>,
    method_groups: Vec<PendingImplementationMethodGroup>,
}

struct NominalDeclarationIdentity {
    id: NominalTypeId,
    constructors: Vec<ConstructorId>,
}

/// Parser order bound once to the identities allocated for this occurrence.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct GeneratedParameterOrder {
    syntax: Arc<crate::parser::ParsedParameterOrder>,
    owner: NominalTypeId,
    parameters: Box<[TypeVariableId]>,
}

impl GeneratedParameterOrder {
    fn bind(
        syntax: Arc<crate::parser::ParsedParameterOrder>,
        owner: NominalTypeId,
        parameters: &[ResolvedTypeVariable],
    ) -> Result<Arc<Self>, ()> {
        if syntax.parameters().len() != parameters.len()
            || syntax
                .parameters()
                .iter()
                .zip(parameters)
                .any(|(original, parameter)| original.name().text != parameter.spelling)
        {
            return Err(());
        }
        let mut identities = Vec::new();
        identities
            .try_reserve_exact(parameters.len())
            .map_err(|_| ())?;
        identities.extend(parameters.iter().map(|parameter| parameter.id));
        Ok(Arc::new(Self {
            syntax,
            owner,
            parameters: identities.into_boxed_slice(),
        }))
    }

    pub(crate) fn syntax(&self) -> &crate::parser::ParsedParameterOrder {
        &self.syntax
    }

    pub(crate) fn owner(&self) -> NominalTypeId {
        self.owner
    }

    pub(crate) fn parameters(&self) -> &[TypeVariableId] {
        &self.parameters
    }
}

// Pay for the actual flat DiagnosticLocation clone before a new label retains
// it. Combined origins retain two Arcs; their shared inputs are not cloned.
fn prepay_diagnostic_location(
    work: &mut TypeWorkBudget,
    location: Option<&crate::syntax::DiagnosticLocation>,
    span: Span,
) -> Result<(), ResolveError> {
    let Some(location) = location else {
        return Ok(());
    };
    let resource = || {
        error(
            ResolveReason::TypeResourceExhausted,
            span,
            "diagnostic location retention exceeded its type-work budget",
        )
    };
    work.charge(2).map_err(|()| resource())?;
    work.charge(location.related.len())
        .map_err(|()| resource())?;
    work.charge(location.frames.len())
        .map_err(|()| resource())?;
    work.charge(location.frames.len())
        .map_err(|()| resource())?;
    for origin in std::iter::once(&location.primary).chain(&location.related) {
        work.charge(1).map_err(|()| resource())?;
        let depth = match origin {
            crate::syntax::MacroOrigin::Source(_) => 0,
            crate::syntax::MacroOrigin::Combined { depth, .. } => {
                work.charge(2).map_err(|()| resource())?;
                *depth
            }
        };
        if depth
            .checked_add(1)
            .is_none_or(|depth| depth > crate::parser::STRUCTURAL_DEPTH_LIMIT)
        {
            return Err(resource());
        }
    }
    Ok(())
}

fn validate_newtype_shape<'a>(
    declaration: &'a SurfaceTypeDeclaration,
    work: &mut TypeWorkBudget,
) -> Result<(&'a SurfaceConstructorDeclaration, &'a SurfaceType), ResolveError> {
    let [constructor] = declaration.constructors.as_slice() else {
        return Err(error(
            ResolveReason::InternalState,
            declaration.span,
            "a projected newtype does not retain exactly one constructor",
        )
        .with_context(ResolveContext::WorkState {
            part: "projected-newtype-constructor",
            problem: "not-single",
        }));
    };
    let [representation] = constructor.fields.as_slice() else {
        return Err(error(
            ResolveReason::InternalState,
            constructor.span,
            "a projected newtype does not retain exactly one representation",
        )
        .with_context(ResolveContext::WorkState {
            part: "projected-newtype-representation",
            problem: "not-single",
        }));
    };
    if constructor.name.text != declaration.name.text {
        prepay_diagnostic_location(
            work,
            constructor.name.diagnostic.as_deref(),
            constructor.name.span,
        )?;
        prepay_diagnostic_location(
            work,
            declaration.name.diagnostic.as_deref(),
            declaration.name.span,
        )?;
        let mut diagnostic = Diagnostic::new(
            ResolveReason::NewtypeConstructorName,
            SourceLabel::new(
                constructor.name.span,
                "this newtype constructor must use the nominal type's spelling",
            )
            .with_location_preserving_span(constructor.name.diagnostic.as_deref()),
        );
        diagnostic.related.push(
            SourceLabel::new(
                declaration.name.span,
                "this nominal declaration defines the required spelling",
            )
            .with_location_preserving_span(declaration.name.diagnostic.as_deref()),
        );
        diagnostic.expected = Some(declaration.name.text.clone());
        diagnostic.found = Some(constructor.name.text.clone());
        return Err(diagnostic.into());
    }
    Ok((constructor, representation))
}

fn resolved_newtype_fact_pair(
    declaration: &SurfaceTypeDeclaration,
    constructor: &SurfaceConstructorDeclaration,
    id: NominalTypeId,
    constructor_id: ConstructorId,
    representation: IterativeTypeOwner,
    provenance: ResolvedTypeProvenance,
) -> Result<(ResolvedNominalType, ResolvedConstructor), ResolveError> {
    let nominal_spelling = try_clone_resolution_string(
        &declaration.name.text,
        declaration.name.span,
        "newtype nominal spelling storage could not be reserved",
    )?;
    let constructor_spelling = try_clone_resolution_string(
        &constructor.name.text,
        constructor.name.span,
        "newtype constructor spelling storage could not be reserved",
    )?;
    Ok((
        ResolvedNominalType {
            id,
            declaration_kind: ResolvedNominalDeclarationKind::Newtype,
            usage: declaration.usage,
            support: None,
            spelling: nominal_spelling,
            constructors: Box::new([constructor_id]),
            representation: Some(representation.into_inner()),
            representation_provenance: Some(provenance),
            origin: match declaration.name.introduced_at {
                Some(invocation) => Origin::Expansion {
                    invocation,
                    definition: declaration.span,
                },
                None => Origin::Source(declaration.span),
            },
        },
        ResolvedConstructor {
            id: constructor_id,
            owner: id,
            spelling: constructor_spelling,
            payload: None,
            origin: match constructor.name.introduced_at {
                Some(invocation) => Origin::Expansion {
                    invocation,
                    definition: constructor.span,
                },
                None => Origin::Source(constructor.span),
            },
        },
    ))
}

struct InterfaceDeclarationIdentity {
    id: InterfaceId,
    methods: Vec<MethodId>,
}

struct EffectDeclarationIdentity {
    id: EffectId,
    operations: Vec<OperationId>,
}

struct PendingInterfaceTypeParameters {
    parameters: Vec<ResolvedTypeVariable>,
    methods: Vec<Vec<ResolvedTypeVariable>>,
}

struct PendingImplementationMethodGroup {
    equations: Range<usize>,
    binder: Option<Binder>,
}

enum DeclarationEffectOwner<'a> {
    Admitted {
        loaded: &'a LoadedModule,
        retained: &'a mut Option<Arc<crate::core::validate::AdmittedEffectCoordinates>>,
    },
    // Existing malformed resolver fixtures do not have an admitted owner.
    #[cfg(test)]
    Synthetic,
}

/// Completed declaration preparation retained while resolving bodies. Keeping
/// preparation in a separate call releases its temporary stack storage first.
struct PreparedDeclarationSetup {
    registry: ResolvedRegistry,
    constructor_payload_provenance: Vec<Vec<ConstructorPayloadProvenance>>,
    effects: ResolvedEffectBuffer,
    global_type_parameters: ImportedTypeVariableRows,
    global_binders: ResolvedBinderIterator,
    pending_implementations: PendingImplementationBuffer,
    foreign_callables: ResolvedDefinitionBuffer,
}

struct ImportedTypeVariableRows(std::vec::IntoIter<Vec<ResolvedTypeVariable>>);

impl Drop for ImportedTypeVariableRows {
    fn drop(&mut self) {
        for row in self.0.by_ref() {
            drop(ImportedTypeVariableBuffer(row));
        }
    }
}

struct ResolvedBinderIterator(std::vec::IntoIter<Binder>);

impl Drop for ResolvedBinderIterator {
    fn drop(&mut self) {
        for binder in self.0.by_ref() {
            discard_origin_iteratively(binder.origin);
        }
    }
}

struct PendingImplementationBuffer(Vec<PendingImplementation>);

impl PendingImplementationBuffer {
    fn into_vec(mut self) -> Vec<PendingImplementation> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for PendingImplementationBuffer {
    fn drop(&mut self) {
        for pending in self.0.drain(..) {
            drop(ImportedTypeVariableBuffer(pending.head_parameters));
            drop(ImportedTypeVariableBuffer(
                pending.prerequisite_only_parameters,
            ));
            for group in pending.method_groups {
                if let Some(binder) = group.binder {
                    discard_origin_iteratively(binder.origin);
                }
            }
        }
    }
}

struct ResolvedDeclarations {
    registry: Arc<ResolvedRegistry>,
    constructor_payload_provenance: Vec<Vec<ConstructorPayloadProvenance>>,
    interfaces: Vec<ResolvedInterfaceDeclaration>,
    effects: Vec<ResolvedEffectDeclaration>,
    implementations: Vec<ResolvedImplementation>,
    definitions: Vec<ResolvedDefinition>,
    rejected_contract: Option<ResolveError>,
}

type ResolvedDeclarationParts = (
    Arc<ResolvedRegistry>,
    Vec<Vec<ConstructorPayloadProvenance>>,
    Vec<ResolvedInterfaceDeclaration>,
    Vec<ResolvedEffectDeclaration>,
    Vec<ResolvedImplementation>,
    Vec<ResolvedDefinition>,
);

impl ResolvedDeclarations {
    fn into_parts(mut self) -> ResolvedDeclarationParts {
        (
            std::mem::take(&mut self.registry),
            std::mem::take(&mut self.constructor_payload_provenance),
            std::mem::take(&mut self.interfaces),
            std::mem::take(&mut self.effects),
            std::mem::take(&mut self.implementations),
            std::mem::take(&mut self.definitions),
        )
    }
}

#[derive(Debug)]
pub(crate) struct ConstructorPayloadProvenance {
    pub(crate) constructor: ConstructorId,
    pub(crate) fields: Vec<ResolvedTypeProvenance>,
}

impl Drop for ResolvedDeclarations {
    fn drop(&mut self) {
        for interface in self.interfaces.drain(..) {
            discard_resolved_interface_iteratively(interface);
        }
        for effect in self.effects.drain(..) {
            discard_resolved_effect_iteratively(effect);
        }
        for implementation in self.implementations.drain(..) {
            discard_resolved_implementation_iteratively(implementation);
        }
        for definition in self.definitions.drain(..) {
            discard_resolved_definition_iteratively(definition);
        }
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum LocalTypeDeclarationKind {
    Nominal,
    Interface,
    Effect,
}

#[derive(Debug, Default)]
struct ImportedNamespaces {
    terms: HashMap<String, ResolvedTermBinding>,
    nominals: HashMap<String, ImportedNominalName>,
    interfaces: HashMap<String, InterfaceId>,
    effects: HashMap<String, EffectId>,
    constructors: HashMap<String, ConstructorId>,
    withheld: HashMap<(String, WithheldNamespace), WithheldImport>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ImportedInterfaceAccess {
    PublicExport,
    HiddenSummaryClosure,
}

#[derive(Clone, Copy, Debug)]
struct WithheldImport {
    kind: WithheldExportKind,
    declaration: Option<crate::source::Span>,
}

#[derive(Clone, Copy, Debug)]
struct ImportedNominalName {
    id: NominalTypeId,
}

#[derive(Clone, Copy, Debug)]
struct ImplementationImportSelection {
    direct_dependency: ModuleId,
    selector_span: crate::source::Span,
    import_span: crate::source::Span,
    public: bool,
    route_rank: ImplementationRouteRank,
}

fn effective_implementation_route_precedes(
    candidate: &ImplementationAuthorization,
    candidate_rank: ImplementationRouteRank,
    existing: &ImplementationAuthorization,
    existing_rank: ImplementationRouteRank,
    span: crate::source::Span,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<bool, ResolveError> {
    candidate
        .candidate_precedes(candidate_rank, existing, existing_rank, constraint_work)
        .map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "effective implementation route comparison exceeded its work budget",
            )
        })
}

fn public_implementation_route_precedes(
    candidate: &ImplementationAuthorization,
    candidate_rank: ImplementationRouteRank,
    existing: &ImplementationAuthorization,
    existing_rank: ImplementationRouteRank,
    span: crate::source::Span,
    constraint_work: &mut InterfaceConstraintBudget,
) -> Result<bool, ResolveError> {
    candidate
        .candidate_precedes(candidate_rank, existing, existing_rank, constraint_work)
        .map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "public implementation route comparison exceeded its work budget",
            )
        })
}

impl Resolver<'_, '_> {
    #[cfg(test)]
    fn new(module: ModuleId) -> Self {
        Self::with_budgets(
            module,
            TypeWorkBudget::default(),
            InterfaceConstraintBudget::default(),
        )
    }

    #[cfg(test)]
    fn with_type_work(module: ModuleId, type_work: TypeWorkBudget) -> Self {
        Self::with_budgets(module, type_work, InterfaceConstraintBudget::default())
    }

    fn with_budgets(
        module: ModuleId,
        type_work: TypeWorkBudget,
        constraint_work: InterfaceConstraintBudget,
    ) -> Self {
        Self {
            module,
            source_foreign_libraries: Vec::new(),
            next_binder: 0,

            next_type_variable: 0,
            next_lexical_nominal: 0,
            next_lexical_evidence: 0,
            resolved_interfaces: ResolvedInterfaceBuffer(Vec::new()),
            lexical_method_parameters: ImportedTypeVariableBuffer(Vec::new()),
            scopes: vec![HashMap::new()],
            syntax_inputs: None,
            syntax_expansion: None,
            surface_quote_sites: &[],
            current_caller: None,
            replacement_quote_sites: Vec::new(),
            quote_sites: Vec::new(),
            advance_seen: Vec::new(),
            pending_advance_bindings: Vec::new(),
            advance_sites: Vec::new(),
            active_expansions: 0,
            diagnostic_frames: Vec::new(),
            binder_introductions: HashMap::new(),
            syntax_terms: HashMap::new(),
            syntax_qualified_terms: HashMap::new(),
            syntax_qualified_constructors: HashMap::new(),
            syntax_constructors: HashMap::new(),
            syntax_nominals: HashMap::new(),
            syntax_qualified_nominals: HashMap::new(),
            syntax_effects: HashMap::new(),
            syntax_qualified_effects: HashMap::new(),
            syntax_interfaces: HashMap::new(),
            syntax_qualified_interfaces: HashMap::new(),
            globals: HashMap::new(),
            type_names: HashMap::new(),
            interface_names: HashMap::new(),
            effect_names: HashMap::new(),
            local_effect_headers: Vec::new(),
            written_effect_arities: Vec::new(),
            local_operation_names: HashMap::new(),
            method_names: HashMap::new(),
            global_requirement_counts: HashMap::new(),
            constructor_names: HashMap::new(),
            lexical_nominal_scopes: Vec::new(),
            lexical_constructor_scopes: Vec::new(),
            lexical_nominals: ResolvedNominalOwnerBuffer(Vec::new()),
            lexical_constructors: ResolvedConstructorOwnerBuffer(Vec::new()),
            lexical_nominal_parameters: ResolvedNominalParameterOwnerBuffer(Vec::new()),
            generated_parameter_orders: Vec::new(),
            module_aliases: HashMap::new(),
            targeted_withheld: HashMap::new(),
            public_import_candidate: ResolvedExportCandidate::default(),
            imported: ImportedFacts::default(),
            implementation_route_ranks: HashMap::new(),
            public_implementation_route_ranks: HashMap::new(),
            type_scopes: Vec::new(),
            syntax_type_scopes: Vec::new(),
            nominal_parameter_counts: HashMap::new(),
            type_work,
            constraint_work,
            #[cfg(test)]
            max_type_pending_tasks: 0,
        }
    }

    fn validate_local_namespaces(&mut self, surface: &SurfaceModule) -> Result<(), ResolveError> {
        let mut type_names: HashMap<&str, (&SurfaceName, LocalTypeDeclarationKind)> =
            HashMap::new();
        let mut term_names: HashMap<&str, (&SurfaceName, Option<crate::source::Span>)> =
            HashMap::new();

        for declaration in &surface.declaration_order {
            match *declaration {
                SurfaceDeclarationIndex::ForeignLibrary(index) => {
                    let library = surface.foreign_libraries.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "invalid foreign declaration index",
                        )
                    })?;
                    for member in &library.members {
                        if let crate::surface::SurfaceForeignMember::Symbol(symbol) = member {
                            if let Some(callable) = &symbol.callable {
                                self.validate_local_term_name(
                                    callable,
                                    Some(symbol.span),
                                    &mut term_names,
                                )?;
                            }
                            self.validate_local_type_name(
                                &symbol.name,
                                LocalTypeDeclarationKind::Effect,
                                &mut type_names,
                            )?;
                        }
                    }
                }

                SurfaceDeclarationIndex::Type(index) => {
                    let declaration = surface.type_declarations.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid type index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "nominal",
                            problem: "invalid-index",
                        })
                    })?;
                    self.validate_local_type_name(
                        &declaration.name,
                        LocalTypeDeclarationKind::Nominal,
                        &mut type_names,
                    )?;
                }
                SurfaceDeclarationIndex::Interface(index) => {
                    let declaration = surface.interfaces.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid interface index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "interface",
                            problem: "invalid-index",
                        })
                    })?;
                    self.validate_local_type_name(
                        &declaration.name,
                        LocalTypeDeclarationKind::Interface,
                        &mut type_names,
                    )?;
                    for method in &declaration.methods {
                        self.validate_local_term_name(&method.name, None, &mut term_names)?;
                    }
                }

                SurfaceDeclarationIndex::Global(index) => {
                    let definition = surface.definitions.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid global index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "global",
                            problem: "invalid-index",
                        })
                    })?;
                    let name = surface_definition_name(definition);
                    self.validate_local_term_name(name, Some(definition.span), &mut term_names)?;
                }
                SurfaceDeclarationIndex::Implementation(index) => {
                    if surface.implementations.get(index).is_none() {
                        return Err(error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid impl index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "implementation",
                            problem: "invalid-index",
                        }));
                    }
                }
            }
        }
        Ok(())
    }

    fn validate_local_type_name<'a>(
        &self,
        name: &'a crate::surface::SurfaceName,
        kind: LocalTypeDeclarationKind,
        names: &mut HashMap<&'a str, (&'a SurfaceName, LocalTypeDeclarationKind)>,
    ) -> Result<(), ResolveError> {
        if self.module_aliases.contains_key(&name.text)
            || self.type_names.contains_key(&name.text)
            || self.interface_names.contains_key(&name.text)
            || self.effect_names.contains_key(&name.text)
        {
            return Err(import_conflict(name.span, &name.text));
        }
        if let Some((first, first_kind)) = names.insert(&name.text, (name, kind)) {
            if first_kind == LocalTypeDeclarationKind::Nominal
                && kind == LocalTypeDeclarationKind::Nominal
            {
                let mut diagnostic = Diagnostic::new(
                    ResolveReason::DuplicateType,
                    SourceLabel::new(name.span, "this nominal type name is already defined")
                        .with_location_preserving_span(name.diagnostic.as_deref()),
                );
                diagnostic.related.push(
                    SourceLabel::new(first.span, "the first nominal type is here")
                        .with_location_preserving_span(first.diagnostic.as_deref()),
                );
                diagnostic.found = Some(name.text.clone());
                return Err(diagnostic.into());
            }
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateType,
                SourceLabel::new(name.span, "this type-namespace name is already declared")
                    .with_location_preserving_span(name.diagnostic.as_deref()),
            );
            diagnostic.related.push(
                SourceLabel::new(first.span, "the first declaration is here")
                    .with_location_preserving_span(first.diagnostic.as_deref()),
            );
            diagnostic.found = Some(name.text.clone());
            return Err(diagnostic.into());
        }
        Ok(())
    }

    fn check_written_term_name(&self, name: &SurfaceName) -> Result<(), ResolveError> {
        if !name.written {
            return Ok(());
        }
        let Some(selection) = self
            .syntax_expansion
            .as_ref()
            .and_then(|expansion| expansion.selected(name))
        else {
            return Ok(());
        };
        let mut diagnostic = Diagnostic::new(
            ResolveReason::ImportConflict,
            SourceLabel::new(name.span, "this term name is reserved by imported syntax"),
        );
        diagnostic.related.push(SourceLabel::new(
            selection.import_span,
            "the syntax is imported here",
        ));
        diagnostic.found = Some(name.text.clone());
        Err(ResolveError::from(diagnostic).with_context(ResolveContext::SyntaxNameReservation))
    }

    fn validate_local_term_name<'a>(
        &self,
        name: &'a crate::surface::SurfaceName,
        complete_definition: Option<crate::source::Span>,
        names: &mut HashMap<&'a str, (&'a SurfaceName, Option<crate::source::Span>)>,
    ) -> Result<(), ResolveError> {
        self.check_written_term_name(name)?;
        if self.module_aliases.contains_key(&name.text)
            || self.constructor_names.contains_key(&name.text)
            || self.method_names.contains_key(&name.text)
            || self
                .scopes
                .first()
                .is_some_and(|scope| scope.contains_key(&(name.text.clone(), 0)))
        {
            return Err(import_conflict(name.span, &name.text));
        }
        if let Some((first, first_definition)) =
            names.insert(&name.text, (name, complete_definition))
        {
            if let (Some(first_definition), Some(_)) = (first_definition, complete_definition) {
                let mut diagnostic = Diagnostic::new(
                    ResolveReason::DuplicateGlobal,
                    SourceLabel::new(name.span, "this global name is already defined")
                        .with_location_preserving_span(name.diagnostic.as_deref()),
                );
                diagnostic.related.push(
                    SourceLabel::new(first.span, "the first global name is here")
                        .with_location_preserving_span(first.diagnostic.as_deref()),
                );
                diagnostic.related.push(SourceLabel::new(
                    first_definition,
                    "the first complete definition is here",
                ));
                diagnostic.found = Some(name.text.clone());
                return Err(diagnostic.into());
            }
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateGlobal,
                SourceLabel::new(name.span, "this term name is already declared")
                    .with_location_preserving_span(name.diagnostic.as_deref()),
            );
            diagnostic.related.push(
                SourceLabel::new(first.span, "the first term name is here")
                    .with_location_preserving_span(first.diagnostic.as_deref()),
            );
            if let Some(first_definition) = first_definition {
                diagnostic.related.push(SourceLabel::new(
                    first_definition,
                    "the first complete definition is here",
                ));
            }
            diagnostic.found = Some(name.text.clone());
            return Err(diagnostic.into());
        }
        Ok(())
    }

    fn install_interface_identities(
        &mut self,
        declarations: &[SurfaceInterfaceDeclaration],
    ) -> Result<Vec<InterfaceDeclarationIdentity>, ResolveError> {
        let mut identities = Vec::with_capacity(declarations.len());
        for (index, declaration) in declarations.iter().enumerate() {
            let index = u32::try_from(index).map_err(|_| {
                error(
                    ResolveReason::InternalState,
                    declaration.span,
                    "the file contains too many interface declarations",
                )
                .with_context(ResolveContext::IdentityExhaustion(
                    ResolveIdentitySpace::Interface,
                ))
            })?;
            let id = InterfaceId::new(self.module, index);
            self.interface_names
                .insert(declaration.name.text.clone(), id);
            let mut methods = Vec::with_capacity(declaration.methods.len());
            for (method_index, method) in declaration.methods.iter().enumerate() {
                let method_index = u32::try_from(method_index).map_err(|_| {
                    error(
                        ResolveReason::InternalState,
                        method.span,
                        "the interface contains too many method declarations",
                    )
                    .with_context(ResolveContext::IdentityExhaustion(
                        ResolveIdentitySpace::Method,
                    ))
                })?;
                let method_id = MethodId::new(id, method_index);
                self.method_names.insert(
                    method.name.text.clone(),
                    ResolvedTermBinding::local(ResolvedTermName::Method(method_id)),
                );
                methods.push(method_id);
            }
            identities.push(InterfaceDeclarationIdentity { id, methods });
        }
        Ok(identities)
    }

    fn install_effect_identities(
        &mut self,
        declarations: &[EffectSource<'_>],
    ) -> Result<Vec<EffectDeclarationIdentity>, ResolveError> {
        self.type_work.charge(declarations.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                declarations
                    .last()
                    .expect("nonempty charged effect headers")
                    .span(),
                "effect-header diagnostic origins exceeded their type-work budget",
            )
        })?;
        self.local_effect_headers
            .try_reserve_exact(declarations.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declarations
                        .last()
                        .expect("nonempty effect header reservation")
                        .span(),
                    "effect-header diagnostic origins could not reserve storage",
                )
            })?;
        let mut identities = Vec::new();
        identities
            .try_reserve_exact(declarations.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declarations
                        .last()
                        .expect("nonempty effect storage can fail to reserve")
                        .span(),
                    "effect identity storage could not be reserved",
                )
            })?;
        for (declaration_index, declaration) in declarations.iter().enumerate() {
            let declaration_index = u32::try_from(declaration_index).map_err(|_| {
                error(
                    ResolveReason::InternalState,
                    declaration.span(),
                    "the file contains too many effect declarations",
                )
                .with_context(ResolveContext::IdentityExhaustion(
                    ResolveIdentitySpace::Effect,
                ))
            })?;
            let id = EffectId::new(self.module, declaration_index);
            self.local_effect_headers
                .push((declaration.parameters().len(), declaration.span()));
            self.effect_names
                .insert(declaration.name().text.clone(), id);
            self.type_work
                .charge(
                    declaration
                        .operation_count()
                        .checked_add(1)
                        .ok_or_else(|| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                declaration.span(),
                                "effect operation-name retention exceeded its type-work budget",
                            )
                        })?,
                )
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span(),
                        "effect operation-name retention exceeded its type-work budget",
                    )
                })?;
            self.local_operation_names.try_reserve(1).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span(),
                    "effect operation-name storage could not be reserved",
                )
            })?;
            let mut operation_names = HashMap::new();
            operation_names
                .try_reserve(declaration.operation_count())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span(),
                        "effect operation-name storage could not be reserved",
                    )
                })?;
            let mut operations = Vec::new();
            operations
                .try_reserve_exact(declaration.operation_count())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span(),
                        "effect operation identity storage could not be reserved",
                    )
                })?;
            for (operation_index, operation) in (0..declaration.operation_count()).map(|index| {
                (
                    index,
                    declaration
                        .operation(index)
                        .expect("source operation index is in range"),
                )
            }) {
                let operation_index = u32::try_from(operation_index).map_err(|_| {
                    error(
                        ResolveReason::InternalState,
                        operation.span,
                        "the effect contains too many operations",
                    )
                    .with_context(ResolveContext::IdentityExhaustion(
                        ResolveIdentitySpace::Operation,
                    ))
                })?;
                let operation_id = OperationId::new(id, operation_index);
                let operation_name = try_clone_resolution_string(
                    operation.spelling,
                    operation.name.span,
                    "effect operation name could not be retained",
                )?;
                operation_names.insert(operation_name, operation_id);
                operations.push(operation_id);
            }
            self.local_operation_names.insert(id, operation_names);
            identities.push(EffectDeclarationIdentity { id, operations });
        }
        Ok(identities)
    }

    fn push_prepared_type_scope(
        &mut self,
        groups: &[(&[ResolvedTypeVariable], Option<&[SurfaceTypeParameter]>)],
        span: Span,
        duplicate_error: Option<(&'static str, Option<&'static str>)>,
    ) -> Result<(), ResolveError> {
        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "prepared type-scope retention exceeded its type-work budget",
            )
        };
        self.type_work
            .charge(groups.len())
            .map_err(|()| exhausted())?;
        let mut entries = 0usize;
        for (parameters, source) in groups {
            if source.is_some_and(|source| source.len() != parameters.len()) {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "the resolver retained mismatched type-parameter preparation records",
                ));
            }
            entries = entries
                .checked_add(parameters.len())
                .ok_or_else(exhausted)?;
        }
        self.type_work.charge(entries).map_err(|()| exhausted())?;
        let mut ordinary_count = 0usize;
        let mut contextual_count = 0usize;
        let mut work = 2usize;
        for (parameters, source) in groups {
            for (index, parameter) in parameters.iter().enumerate() {
                let introduction = source.map_or(0, |source| source[index].name.introduction);
                let count = if introduction == 0 {
                    &mut ordinary_count
                } else {
                    &mut contextual_count
                };
                *count = count.checked_add(1).ok_or_else(exhausted)?;
                work = parameter
                    .spelling
                    .len()
                    .checked_mul(3)
                    .and_then(|bytes| bytes.checked_add(1))
                    .and_then(|entry_work| work.checked_add(entry_work))
                    .ok_or_else(exhausted)?;
            }
        }
        self.type_work.charge(work).map_err(|()| exhausted())?;
        let mut ordinary = HashMap::new();
        ordinary
            .try_reserve(ordinary_count)
            .map_err(|_| exhausted())?;
        let mut contextual = HashMap::new();
        contextual
            .try_reserve(contextual_count)
            .map_err(|_| exhausted())?;
        self.type_scopes.try_reserve(1).map_err(|_| exhausted())?;
        self.syntax_type_scopes
            .try_reserve(1)
            .map_err(|_| exhausted())?;
        for (parameters, source) in groups {
            for (index, parameter) in parameters.iter().enumerate() {
                let introduction = source.map_or(0, |source| source[index].name.introduction);
                let spelling = try_clone_resolution_string(
                    &parameter.spelling,
                    span,
                    "prepared type-scope spelling could not be retained",
                )?;
                let displaced = if introduction == 0 {
                    ordinary.insert(spelling, parameter.id)
                } else {
                    contextual.insert((spelling, introduction), parameter.id)
                };
                if displaced.is_some()
                    && let Some((message, part)) = duplicate_error
                {
                    let failure = error(ResolveReason::InternalState, span, message);
                    return Err(match part {
                        Some(part) => failure.with_context(ResolveContext::WorkState {
                            part,
                            problem: "duplicate",
                        }),
                        None => failure,
                    });
                }
            }
        }
        self.type_scopes.push(ordinary);
        self.syntax_type_scopes.push(contextual);
        Ok(())
    }

    fn allocate_effect_type_parameters(
        &mut self,
        declaration: &EffectSource<'_>,
    ) -> Result<Vec<ResolvedTypeVariable>, ResolveError> {
        validate_explicit_type_parameters(Some(declaration.parameters()))?;
        let mut parameters = Vec::new();
        parameters
            .try_reserve_exact(declaration.parameters().len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span(),
                    "effect parameter storage could not be reserved",
                )
            })?;
        for parameter in declaration.parameters() {
            let resolved =
                self.allocate_type_variable(&parameter.name, parameter.kind.as_ref(), Kind::Type)?;
            parameters.push(resolved);
        }
        Ok(parameters)
    }

    fn resolve_effect_declarations(
        &mut self,
        declarations: &[EffectSource<'_>],
        identities: Vec<EffectDeclarationIdentity>,
        parameters: Vec<Vec<ResolvedTypeVariable>>,
        module_span: crate::source::Span,
    ) -> Result<(Vec<ResolvedEffectDeclaration>, Vec<ResolvedTypeVariable>), ResolveError> {
        struct ParameterRows(std::vec::IntoIter<Vec<ResolvedTypeVariable>>);
        impl Drop for ParameterRows {
            fn drop(&mut self) {
                for row in self.0.by_ref() {
                    drop(ImportedTypeVariableBuffer(row));
                }
            }
        }
        let mut pending_parameters = ParameterRows(parameters.into_iter());
        if declarations.len() != identities.len()
            || declarations.len() != pending_parameters.0.len()
        {
            return Err(error(
                ResolveReason::InternalState,
                module_span,
                "the resolver retained mismatched effect preparation records",
            )
            .with_context(ResolveContext::WorkState {
                part: "effect-preparation",
                problem: "mismatch",
            }));
        }
        let mut resolved_effects = ResolvedEffectBuffer(Vec::new());
        let mut registry_parameters = ImportedTypeVariableBuffer(Vec::new());
        self.type_work.charge(declarations.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                module_span,
                "effect preparation exceeded its type-work budget",
            )
        })?;
        resolved_effects
            .0
            .try_reserve_exact(declarations.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    module_span,
                    "effect storage could not be reserved",
                )
            })?;
        for (declaration, identity) in declarations.iter().zip(identities) {
            let parameters = ImportedTypeVariableBuffer(
                pending_parameters
                    .0
                    .next()
                    .expect("prepared parameter rows have exact coverage"),
            );
            if declaration.operation_count() != identity.operations.len() {
                return Err(error(
                    ResolveReason::InternalState,
                    declaration.span(),
                    "the resolver retained mismatched operation identities",
                )
                .with_context(ResolveContext::WorkState {
                    part: "operation-identities",
                    problem: "mismatch",
                }));
            }
            self.type_work.charge(parameters.0.len()).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span(),
                    "effect parameter retention exceeded its type-work budget",
                )
            })?;
            registry_parameters
                .try_reserve(parameters.0.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span(),
                        "effect parameter registry storage could not be reserved",
                    )
                })?;
            for parameter in &parameters.0 {
                registry_parameters.push(self.clone_type_variable_for_retention(
                    parameter,
                    declaration.span(),
                    "effect parameter registry retention exceeded its type-work budget",
                )?);
            }
            let checkpoint = self.type_scopes.len();
            let syntax_checkpoint = self.syntax_type_scopes.len();
            self.push_prepared_type_scope(
                &[(&parameters.0, Some(declaration.parameters()))],
                declaration.span(),
                Some(("an effect type scope repeats a prepared binder", None)),
            )?;
            let operations = (|| {
                self.type_work
                    .charge(declaration.operation_count())
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            declaration.span(),
                            "effect operation retention exceeded its type-work budget",
                        )
                    })?;
                let mut resolved = ResolvedEffectOperationBuffer(Vec::new());
                resolved
                    .0
                    .try_reserve_exact(declaration.operation_count())
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            declaration.span(),
                            "effect operation storage could not be reserved",
                        )
                    })?;
                for (operation, id) in (0..declaration.operation_count())
                    .map(|index| {
                        declaration
                            .operation(index)
                            .expect("source operation index is in range")
                    })
                    .zip(identity.operations)
                {
                    if !matches!(
                        &operation.annotation.kind,
                        SurfaceTypeKind::Function(function) if function.effects.is_none()
                    ) {
                        return Err(error(
                            ResolveReason::EffectOperationShape,
                            operation.annotation.span,
                            "an effect operation must have one outer function arrow with a pure result",
                        ));
                    }
                    self.type_work
                        .charge(operation.spelling.len())
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                operation.span,
                                "effect operation spelling exceeded its type-work budget",
                            )
                        })?;
                    let spelling = try_clone_resolution_string(
                        operation.spelling,
                        operation.span,
                        "effect operation spelling could not be retained",
                    )?;
                    let annotation = ResolvedTypeOccurrenceOwner::new(
                        self.resolve_type_mode(operation.annotation, true)?,
                    );
                    let shape = annotation
                        .0
                        .as_ref()
                        .expect("a resolved annotation is retained")
                        .ty
                        .function_view();
                    if shape.is_none_or(|view| view.effects().is_some_and(|row| !row.is_empty())) {
                        return Err(error(
                            ResolveReason::EffectOperationShape,
                            operation.annotation.span,
                            "an effect operation must have one outer function arrow with a pure result",
                        ));
                    }
                    let origin = if matches!(declaration, EffectSource::Foreign { .. }) {
                        // Pay for inspecting the issued name context and retaining
                        // the two inline spans before constructing its origin.
                        self.type_work.charge(3).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                operation.name.span,
                                "foreign operation origin exceeded its type-work budget",
                            )
                        })?;
                        if operation.name.introduction != 0 {
                            let invocation = operation.name.introduced_at.ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    operation.name.span,
                                    "introduced foreign symbol has no invocation origin",
                                )
                            })?;
                            Origin::Expansion {
                                invocation,
                                definition: operation.name.span,
                            }
                        } else {
                            Origin::Source(operation.name.span)
                        }
                    } else {
                        Origin::Source(operation.name.span)
                    };
                    resolved.0.push(ResolvedEffectOperation {
                        id,
                        spelling,
                        annotation: annotation.into_inner(),
                        origin,
                        span: operation.span,
                    });
                }
                Ok::<_, ResolveError>(resolved)
            })();
            self.type_scopes.truncate(checkpoint);
            self.syntax_type_scopes.truncate(syntax_checkpoint);
            let operations = operations?;
            self.type_work
                .charge(declaration.name().text.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span(),
                        "effect declaration spelling exceeded its type-work budget",
                    )
                })?;
            let spelling = try_clone_resolution_string(
                &declaration.name().text,
                declaration.span(),
                "effect declaration spelling could not be retained",
            )?;
            resolved_effects.0.push(ResolvedEffectDeclaration {
                native_contract: None,
                id: identity.id,
                public: declaration.public(),
                spelling,
                parameters: parameters.into_boxed_slice(),
                operations: operations.into_boxed_slice(),
                origin: Origin::Source(declaration.origin_span()),
                span: declaration.span(),
            });
        }
        Ok((resolved_effects.into_vec(), registry_parameters.into_vec()))
    }

    fn prepare_interface_type_parameters(
        &mut self,
        declaration: &SurfaceInterfaceDeclaration,
    ) -> Result<PendingInterfaceTypeParameters, ResolveError> {
        if declaration.parameters.is_empty() {
            return Err(error(
                ResolveReason::InternalState,
                declaration.span,
                "the projected interface parameter vector is empty",
            )
            .with_context(ResolveContext::WorkState {
                part: "interface-parameters",
                problem: "empty",
            }));
        }
        validate_interface_type_parameters(
            &declaration.parameters,
            declaration.span,
            &mut self.type_work,
        )?;
        let mut parameters = Vec::new();
        parameters
            .try_reserve_exact(declaration.parameters.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span,
                    "interface type-parameter storage could not be reserved",
                )
            })?;
        for parameter in &declaration.parameters {
            parameters.push(self.allocate_type_variable(
                &parameter.name,
                parameter.kind.as_ref(),
                Kind::Type,
            )?);
        }
        let first_parameter = declaration.parameters.first().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                declaration.span,
                "the projected interface parameter vector is empty",
            )
            .with_context(ResolveContext::WorkState {
                part: "interface-parameters",
                problem: "empty",
            })
        })?;
        let mut methods = Vec::new();
        methods
            .try_reserve_exact(declaration.methods.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span,
                    "interface type-parameter preparation storage could not be reserved",
                )
            })?;
        for method in &declaration.methods {
            let explicit = method.type_parameters.as_deref();
            let mut names = Vec::new();
            let mut seen = HashMap::new();
            self.type_work
                .charge(declaration.parameters.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        method.span,
                        "method free-name owner installation exceeded its type-work budget",
                    )
                })?;
            seen.try_reserve(declaration.parameters.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        first_parameter.name.span,
                        "method free-name storage could not reserve interface parameters",
                    )
                })?;
            for parameter in &declaration.parameters {
                seen.insert(parameter.name.text.as_str(), None);
            }
            let declared = validate_method_type_parameters(
                &declaration.parameters,
                explicit,
                declaration.span,
                &mut self.type_work,
            )?;
            self.collect_free_type_names(
                &method.annotation,
                &declared,
                &mut seen,
                &mut names,
                false,
            )?;
            let type_parameters =
                self.allocate_declaration_type_parameters(explicit, &names, false)?;
            methods.push(type_parameters);
        }
        Ok(PendingInterfaceTypeParameters {
            parameters,
            methods,
        })
    }

    fn resolve_interface_declarations(
        &mut self,
        declarations: &[SurfaceInterfaceDeclaration],
        identities: Vec<InterfaceDeclarationIdentity>,
        parameters: Vec<PendingInterfaceTypeParameters>,
        module_span: crate::source::Span,
    ) -> Result<(Vec<ResolvedInterfaceDeclaration>, Vec<ResolvedTypeVariable>), ResolveError> {
        if declarations.len() != identities.len() || declarations.len() != parameters.len() {
            return Err(error(
                ResolveReason::InternalState,
                declarations
                    .last()
                    .map_or(module_span, |declaration| declaration.span),
                "the resolver retained mismatched interface preparation records",
            )
            .with_context(ResolveContext::WorkState {
                part: "interface-preparation",
                problem: "mismatch",
            }));
        }

        let mut resolved = ResolvedInterfaceBuffer(Vec::with_capacity(declarations.len()));
        let retained_type_variables = Vec::new();
        for ((declaration, identity), pending) in
            declarations.iter().zip(identities).zip(parameters)
        {
            if declaration.methods.len() != identity.methods.len()
                || declaration.methods.len() != pending.methods.len()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    declaration.span,
                    "the resolver retained mismatched interface method preparation records",
                )
                .with_context(ResolveContext::WorkState {
                    part: "interface-method-preparation",
                    problem: "mismatch",
                }));
            }
            let mut methods =
                ResolvedInterfaceMethodBuffer(Vec::with_capacity(declaration.methods.len()));
            for ((method, method_id), type_parameters) in declaration
                .methods
                .iter()
                .zip(identity.methods)
                .zip(pending.methods)
            {
                let checkpoint = self.type_scopes.len();
                let syntax_checkpoint = self.syntax_type_scopes.len();
                self.push_prepared_type_scope(
                    &[
                        (&pending.parameters, Some(&declaration.parameters)),
                        (&type_parameters, method.type_parameters.as_deref()),
                    ],
                    method.span,
                    Some((
                        "an interface method type scope repeats a prepared binder",
                        Some("prepared-method-binder"),
                    )),
                )?;
                let annotation = self.resolve_type(&method.annotation);
                self.type_scopes.truncate(checkpoint);
                self.syntax_type_scopes.truncate(syntax_checkpoint);
                let annotation = ResolvedTypeOccurrenceOwner::new(annotation?);
                let type_parameters = if type_parameters.is_empty() {
                    crate::resolved::SharedOwnerParameters::default()
                } else {
                    crate::resolved::SharedOwnerParameters::from_boxed_with_budget(
                        type_parameters.into_boxed_slice(),
                        &mut self.type_work,
                    )
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            method.span,
                            "shared method parameter retention exceeded its type-work budget",
                        )
                    })?
                };
                methods.0.push(ResolvedInterfaceMethod {
                    id: method_id,
                    spelling: method.name.text.clone(),
                    annotation: annotation.into_inner(),
                    type_parameters,
                    has_explicit_type_parameters: method.type_parameters.is_some(),
                    origin: Origin::Source(method.span),
                    span: method.span,
                });
            }
            let determination = declaration
                .determination
                .as_ref()
                .map(|determination| {
                    self.resolve_interface_determination(determination, &pending.parameters)
                })
                .transpose()?;
            let parameters = crate::resolved::SharedOwnerParameters::from_boxed_with_budget(
                pending.parameters.into_boxed_slice(),
                &mut self.type_work,
            )
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span,
                    "shared defining interface parameters exceeded their type-work budget",
                )
            })?;
            let implications = if declaration.implications.is_empty() {
                Box::new([])
            } else {
                let checkpoint = self.type_scopes.len();
                let syntax_checkpoint = self.syntax_type_scopes.len();
                self.push_prepared_type_scope(
                    &[(&parameters, Some(&declaration.parameters))],
                    declaration.span,
                    Some((
                        "an interface implication repeats a prepared binder",
                        Some("prepared-interface-binder"),
                    )),
                )?;
                let mut applications = Vec::new();
                let result = declaration.implications.iter().try_for_each(|application| {
                    applications.push(self.resolve_interface_application(application)?);
                    Ok::<(), ResolveError>(())
                });
                self.type_scopes.truncate(checkpoint);
                self.syntax_type_scopes.truncate(syntax_checkpoint);
                if let Err(error) = result {
                    for application in applications {
                        crate::resolved::discard_resolved_interface_application(application);
                    }
                    return Err(error);
                }
                applications.into_boxed_slice()
            };
            resolved.0.push(ResolvedInterfaceDeclaration {
                id: identity.id,
                public: declaration.public,
                spelling: declaration.name.text.clone(),
                parameters,
                determination,
                implications,
                methods: methods.into_vec().into_boxed_slice(),
                origin: Origin::Source(declaration.span),
                span: declaration.span,
            });
        }
        Ok((resolved.into_vec(), retained_type_variables))
    }

    fn prepare_implementation(
        &mut self,
        index: usize,
        implementation: &SurfaceImplementation,
    ) -> Result<PendingImplementation, ResolveError> {
        let index = u32::try_from(index).map_err(|_| {
            error(
                ResolveReason::InternalState,
                implementation.span,
                "the file contains too many implementation declarations",
            )
            .with_context(ResolveContext::IdentityExhaustion(
                ResolveIdentitySpace::Implementation,
            ))
        })?;
        let id = ImplId::new(self.module, index);

        let declared =
            validate_explicit_type_parameters(implementation.type_parameters.as_deref())?;
        let mut seen = HashMap::new();
        let mut head_names = Vec::new();
        if implementation.head.arguments.is_empty() {
            return Err(error(
                ResolveReason::InternalState,
                implementation.head.span,
                "the projected implementation head argument vector is empty",
            )
            .with_context(ResolveContext::WorkState {
                part: "implementation-head-arguments",
                problem: "empty",
            }));
        }
        for head_argument in &implementation.head.arguments {
            self.collect_free_type_names(
                head_argument,
                &declared,
                &mut seen,
                &mut head_names,
                false,
            )?;
        }
        let head_parameters = self.allocate_declaration_type_parameters(
            implementation.type_parameters.as_deref(),
            &head_names,
            false,
        )?;

        let mut prerequisite_only_names = Vec::new();
        for prerequisite in &implementation.prerequisites {
            for argument in &prerequisite.arguments {
                self.collect_free_type_names(
                    argument,
                    &declared,
                    &mut seen,
                    &mut prerequisite_only_names,
                    false,
                )?;
            }
        }
        let prerequisite_only_parameters = prerequisite_only_names
            .into_iter()
            .map(|free| self.allocate_type_variable(&free.name, None, Kind::Type))
            .collect::<Result<Vec<_>, _>>()?;

        let mut method_groups = Vec::new();
        let mut start = 0;
        while let Some(first) = implementation.equations.get(start) {
            let mut end = start + 1;
            while implementation
                .equations
                .get(end)
                .is_some_and(|equation| equation.name.text == first.name.text)
            {
                end += 1;
            }
            method_groups.push(PendingImplementationMethodGroup {
                equations: start..end,
                binder: None,
            });
            start = end;
        }

        Ok(PendingImplementation {
            id,
            head_parameters,
            prerequisite_only_parameters,
            method_groups,
        })
    }

    fn install_imports(
        &mut self,
        surface: &SurfaceModule,
        dependencies: &[DependencyExports<'_>],
    ) -> Result<(), ResolveError> {
        for dependency in dependencies.iter().filter(|dependency| {
            dependency.edge.is_compiler_private()
                && dependency.edge.target().is_builtin_compiler_syntax()
        }) {
            let module = dependency.edge.target();
            self.retain_dependency_interface_facts(dependency.summary, module, surface.span)?;
            let mut visits = CaptureGraphVisits::default();
            let _ = self.clone_summary_namespaces(dependency.summary, surface.span, &mut visits)?;
        }
        for (dependency_summary_order, (import, dependency)) in surface
            .imports
            .iter()
            .zip(
                dependencies
                    .iter()
                    .filter(|dependency| !dependency.edge.is_compiler_private()),
            )
            .enumerate()
        {
            let mut retained_constructor_owners = HashSet::new();
            let mut capture_graph_visits = CaptureGraphVisits::default();
            self.retain_dependency_interface_facts(
                dependency.summary,
                dependency.edge.target(),
                import.span,
            )?;
            match &import.selection {
                SurfaceImportSelection::Qualified { alias } => {
                    if self.file_name_is_bound(&alias.text) {
                        return Err(import_conflict(alias.span, &alias.text));
                    }
                    let namespaces = self.clone_summary_namespaces(
                        dependency.summary,
                        import.span,
                        &mut capture_graph_visits,
                    )?;
                    self.module_aliases.insert(alias.text.clone(), namespaces);
                }
                SurfaceImportSelection::Targeted(items) => {
                    for (selector_source_order, item) in items.iter().enumerate() {
                        if let SurfaceImportItem::Syntax { .. } = item {
                            continue;
                        }
                        if let SurfaceImportItem::Implementation { interface, span } = item {
                            let route_rank = ImplementationRouteRank::new(
                                dependency_summary_order,
                                dependency_summary_order,
                                selector_source_order,
                            );
                            self.select_imported_implementations(
                                dependency.summary,
                                interface,
                                ImplementationImportSelection {
                                    direct_dependency: dependency.edge.target(),
                                    selector_span: *span,
                                    import_span: import.span,
                                    public: import.public,
                                    route_rank,
                                },
                                &mut capture_graph_visits,
                            )?;
                            continue;
                        }
                        let SurfaceImportItem::Name { name, alias, span } = item else {
                            continue;
                        };
                        let local = alias.as_ref().unwrap_or(name);
                        if self.module_aliases.contains_key(&local.text) {
                            return Err(import_conflict(local.span, &local.text));
                        }
                        let mut selected = false;
                        if let Some(exported) = dependency.summary.term(&name.text) {
                            selected = true;
                            self.check_written_term_name(local)?;
                            if self.constructor_names.contains_key(&local.text)
                                || self.method_names.contains_key(&local.text)
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            let scope = self.scopes.first_mut().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    *span,
                                    "the resolver lost the file scope",
                                )
                                .with_context(ResolveContext::MissingFileScope)
                            })?;
                            if scope.contains_key(&(local.text.clone(), 0)) {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            scope.insert(
                                (local.text.clone(), 0),
                                ResolvedTermBinding::imported(
                                    ResolvedTermName::Global(exported.binder),
                                    *span,
                                ),
                            );
                            self.retain_imported_global(
                                exported,
                                dependency.summary,
                                *span,
                                &mut capture_graph_visits,
                            )?;
                            if import.public {
                                self.public_import_candidate.try_insert_term(
                                    local.text.clone(),
                                    CandidateGlobal {
                                        binder: exported.binder,
                                        source: CandidateFactSource::Imported,
                                        origin: exported.origin.clone(),
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                            }
                        }
                        if let Some(method) = dependency.summary.method(&name.text) {
                            selected = true;
                            self.check_written_term_name(local)?;
                            if self.constructor_names.contains_key(&local.text)
                                || self.method_names.contains_key(&local.text)
                                || self.scopes.first().is_some_and(|scope| {
                                    scope.contains_key(&(local.text.clone(), 0))
                                })
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            self.method_names.insert(
                                local.text.clone(),
                                ResolvedTermBinding::imported(
                                    ResolvedTermName::Method(method),
                                    *span,
                                ),
                            );
                            if import.public {
                                self.public_import_candidate.try_insert_method(
                                    local.text.clone(),
                                    CandidateMethod {
                                        id: method,
                                        source: CandidateFactSource::Imported,
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                            }
                        }
                        if let Some(exported) = dependency.summary.nominal(&name.text) {
                            selected = true;
                            if self.type_names.contains_key(&local.text)
                                || self.interface_names.contains_key(&local.text)
                                || self.effect_names.contains_key(&local.text)
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            self.type_names.insert(local.text.clone(), exported.id);
                            self.nominal_parameter_counts
                                .insert(exported.id, exported.parameter_count);
                            self.retain_imported_nominal(
                                exported,
                                dependency.summary,
                                Some(&name.text),
                                *span,
                                &mut retained_constructor_owners,
                            )?;
                            if import.public {
                                self.public_import_candidate.try_insert_nominal(
                                    local.text.clone(),
                                    CandidateNominal {
                                        id: exported.id,
                                        access: exported.access,
                                        source: CandidateFactSource::Imported,
                                        origin: exported.origin.clone(),
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                                if exported.access == ExportedTypeAccess::Opaque {
                                    self.type_work
                                        .charge(dependency.summary.withheld_count())
                                        .map_err(|()| {
                                            export_candidate_resource_error(
                                                *span,
                                                "opaque constructor-family scan exceeded its type-work budget",
                                            )
                                        })?;
                                    for (spelling, withheld) in
                                        dependency.summary.opaque_constructors(exported.id)
                                    {
                                        let spelling = if spelling == name.text {
                                            local.text.clone()
                                        } else {
                                            spelling.to_owned()
                                        };
                                        self.public_import_candidate.try_insert_withheld(
                                            WithheldNamespace::Constructor,
                                            spelling,
                                            withheld.clone(),
                                            &mut self.type_work,
                                        ).map_err(|()| export_candidate_resource_error(
                                            *span,
                                            "public import candidate retention exceeded its type-work budget",
                                        ))?;
                                    }
                                }
                            }
                        }
                        if let Some(exported) = dependency.summary.interface(&name.text) {
                            selected = true;
                            if self.type_names.contains_key(&local.text)
                                || self.interface_names.contains_key(&local.text)
                                || self.effect_names.contains_key(&local.text)
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            self.interface_names.insert(local.text.clone(), exported.id);
                            if import.public {
                                self.public_import_candidate.try_insert_interface(
                                    local.text.clone(),
                                    CandidateInterface {
                                        id: exported.id,
                                        source: CandidateFactSource::Imported,
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                            }
                        }
                        if let Some(effect) = dependency.summary.effect(&name.text) {
                            selected = true;
                            if self.type_names.contains_key(&local.text)
                                || self.interface_names.contains_key(&local.text)
                                || self.effect_names.contains_key(&local.text)
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            self.effect_names.insert(local.text.clone(), effect.id);
                            for operation in &effect.operations {
                                self.retain_type_nominals(
                                    &operation.annotation.ty,
                                    dependency.summary,
                                    *span,
                                )?;
                            }
                            self.retain_imported_effect(effect, dependency.summary, *span)?;
                            if import.public {
                                self.public_import_candidate
                                    .try_insert_effect(
                                        local.text.clone(),
                                        CandidateEffect {
                                            id: effect.id,
                                            source: CandidateFactSource::Imported,
                                        },
                                        &mut self.type_work,
                                    )
                                    .map_err(|()| {
                                        export_candidate_resource_error(
                                            *span,
                                            "public import candidate retention exceeded its type-work budget",
                                        )
                                    })?;
                            }
                        }
                        if let Some(exported) = dependency.summary.constructor(&name.text) {
                            selected = true;
                            if self.constructor_names.contains_key(&local.text)
                                || self.method_names.contains_key(&local.text)
                                || self.scopes.first().is_some_and(|scope| {
                                    scope.contains_key(&(local.text.clone(), 0))
                                })
                            {
                                return Err(import_conflict(local.span, &local.text));
                            }
                            self.constructor_names
                                .insert(local.text.clone(), exported.id);
                            self.retain_imported_constructor_once_per_route(
                                exported,
                                dependency.summary,
                                *span,
                                &mut retained_constructor_owners,
                            )?;
                            if import.public {
                                self.public_import_candidate.try_insert_constructor(
                                    local.text.clone(),
                                    CandidateConstructor {
                                        id: exported.id,
                                        source: CandidateFactSource::Imported,
                                        origin: exported.origin.clone(),
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                            }
                        }
                        if !selected {
                            let withheld = [
                                WithheldNamespace::Term,
                                WithheldNamespace::Nominal,
                                WithheldNamespace::Constructor,
                            ]
                            .into_iter()
                            .filter_map(|namespace| {
                                dependency.summary.withheld_export(namespace, &name.text)
                            })
                            .map(|withheld| WithheldImport {
                                kind: withheld.kind,
                                declaration: withheld
                                    .origin
                                    .as_ref()
                                    .map(crate::source::Origin::primary_span),
                            })
                            .min_by_key(|withheld| {
                                match withheld.kind {
                                    WithheldExportKind::Private => 0,
                                    WithheldExportKind::OpaqueConstructor => 1,
                                }
                            });
                            return Err(withheld_export_error(name.span, &name.text, withheld));
                        }
                        for namespace in [
                            WithheldNamespace::Term,
                            WithheldNamespace::Nominal,
                            WithheldNamespace::Constructor,
                        ] {
                            let Some(withheld) =
                                dependency.summary.withheld_export(namespace, &name.text)
                            else {
                                continue;
                            };
                            self.targeted_withheld.insert(
                                (local.text.clone(), namespace),
                                WithheldImport {
                                    kind: withheld.kind,
                                    declaration: withheld
                                        .origin
                                        .as_ref()
                                        .map(crate::source::Origin::primary_span),
                                },
                            );
                            if import.public {
                                self.public_import_candidate.try_insert_withheld(
                                    namespace,
                                    local.text.clone(),
                                    WithheldExport {
                                        kind: withheld.kind,
                                        owner: withheld.owner,
                                        origin: withheld.origin.clone(),
                                    },
                                    &mut self.type_work,
                                ).map_err(|()| export_candidate_resource_error(
                                    *span,
                                    "public import candidate retention exceeded its type-work budget",
                                ))?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn select_imported_implementations<'a>(
        &mut self,
        summary: &'a ExportSummary,
        interface: &crate::surface::SurfaceName,
        selection: ImplementationImportSelection,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
    ) -> Result<(), ResolveError> {
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                selection.selector_span,
                "implementation selector processing exceeded its work budget",
            )
        })?;
        self.charge_implementation_selector_summary_probe(selection.selector_span)?;
        let selected_interface = match summary.interface(&interface.text) {
            Some(exported) => exported.id,
            None => {
                self.charge_implementation_selector_summary_probe(selection.selector_span)?;
                if summary.nominal(&interface.text).is_some() {
                    return Err(interface_kind_error(interface.span, &interface.text));
                }
                self.charge_implementation_selector_summary_probe(selection.selector_span)?;
                if summary.constructor(&interface.text).is_some() {
                    return Err(interface_kind_error(interface.span, &interface.text));
                }
                self.charge_implementation_selector_summary_probe(selection.selector_span)?;
                if summary.term(&interface.text).is_some() {
                    return Err(interface_kind_error(interface.span, &interface.text));
                }
                self.charge_implementation_selector_summary_probe(selection.selector_span)?;
                if summary.method(&interface.text).is_some() {
                    return Err(interface_kind_error(interface.span, &interface.text));
                }
                self.charge_implementation_selector_summary_probe(selection.selector_span)?;
                let withheld = summary
                    .withheld_export(WithheldNamespace::Nominal, &interface.text)
                    .map(|withheld| WithheldImport {
                        kind: withheld.kind,
                        declaration: withheld
                            .origin
                            .as_ref()
                            .map(crate::source::Origin::primary_span),
                    });
                return Err(withheld_export_error(
                    interface.span,
                    &interface.text,
                    withheld,
                ));
            }
        };

        for implementation in summary.implementations() {
            self.constraint_work.charge(1).map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    selection.selector_span,
                    "implementation selector summary inspection exceeded its work budget",
                )
            })?;
            if implementation.fact().interface() == selected_interface {
                self.retain_imported_implementation_fact(
                    implementation,
                    summary,
                    selection,
                    capture_graph_visits,
                )?;
            }
        }
        Ok(())
    }

    fn charge_implementation_selector_summary_probe(
        &mut self,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "implementation selector summary lookup exceeded its work budget",
            )
        })
    }

    fn clone_summary_namespaces<'a>(
        &mut self,
        summary: &'a ExportSummary,
        import_span: crate::source::Span,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
    ) -> Result<ImportedNamespaces, ResolveError> {
        let mut namespaces = ImportedNamespaces::default();
        let mut retained_constructor_owners = HashSet::new();
        let entry_count = summary.namespace_entry_count().ok_or_else(|| {
            error(
                ResolveReason::TypeResourceExhausted,
                import_span,
                "imported namespace retention exceeded its work budget",
            )
        })?;
        self.type_work.charge(entry_count).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                import_span,
                "imported namespace retention exceeded its work budget",
            )
        })?;
        let (
            term_count,
            nominal_count,
            interface_count,
            effect_count,
            constructor_count,
            withheld_count,
        ) = summary.namespace_capacities().ok_or_else(|| {
            error(
                ResolveReason::TypeResourceExhausted,
                import_span,
                "imported namespace capacity exceeded its work budget",
            )
        })?;
        namespaces.terms.try_reserve(term_count).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                import_span,
                "imported term namespace storage exceeded its work budget",
            )
        })?;
        namespaces
            .nominals
            .try_reserve(nominal_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    import_span,
                    "imported nominal namespace storage exceeded its work budget",
                )
            })?;
        namespaces
            .interfaces
            .try_reserve(interface_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    import_span,
                    "imported interface namespace storage exceeded its work budget",
                )
            })?;
        namespaces.effects.try_reserve(effect_count).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                import_span,
                "imported effect namespace storage exceeded its work budget",
            )
        })?;
        namespaces
            .constructors
            .try_reserve(constructor_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    import_span,
                    "imported constructor namespace storage exceeded its work budget",
                )
            })?;
        namespaces
            .withheld
            .try_reserve(withheld_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    import_span,
                    "imported withheld namespace storage exceeded its work budget",
                )
            })?;

        for (spelling, exported) in summary.terms() {
            namespaces.terms.insert(
                spelling.to_owned(),
                ResolvedTermBinding::imported(
                    ResolvedTermName::Global(exported.binder),
                    import_span,
                ),
            );
            self.retain_imported_global(exported, summary, import_span, capture_graph_visits)?;
        }

        for (spelling, method) in summary.method_names() {
            if namespaces
                .terms
                .insert(
                    spelling.to_owned(),
                    ResolvedTermBinding::imported(ResolvedTermName::Method(method), import_span),
                )
                .is_some()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    import_span,
                    "an export summary contains duplicate term spellings",
                )
                .with_context(ResolveContext::WorkState {
                    part: "export-term-name",
                    problem: "duplicate",
                }));
            }
        }

        for (spelling, exported) in summary.nominals() {
            namespaces
                .nominals
                .insert(spelling.to_owned(), ImportedNominalName { id: exported.id });
            self.retain_imported_nominal(
                exported,
                summary,
                Some(spelling),
                import_span,
                &mut retained_constructor_owners,
            )?;
        }

        for (spelling, interface) in summary.interface_names() {
            if namespaces
                .interfaces
                .insert(spelling.to_owned(), interface)
                .is_some()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    import_span,
                    "an export summary contains duplicate interface spellings",
                )
                .with_context(ResolveContext::WorkState {
                    part: "export-interface-name",
                    problem: "duplicate",
                }));
            }
        }

        for (spelling, effect) in summary.effect_names() {
            if namespaces
                .effects
                .insert(spelling.to_owned(), effect)
                .is_some()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    import_span,
                    "an export summary contains duplicate effect spellings",
                )
                .with_context(ResolveContext::WorkState {
                    part: "export-effect-name",
                    problem: "duplicate",
                }));
            }
            let fact = summary.effect(spelling).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    import_span,
                    "an export summary lost an effect fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "export-effect-fact",
                    problem: "missing",
                })
            })?;
            for operation in &fact.operations {
                self.retain_type_nominals(&operation.annotation.ty, summary, import_span)?;
            }
            self.retain_imported_effect(fact, summary, import_span)?;
        }

        for (spelling, exported) in summary.constructors() {
            namespaces
                .constructors
                .insert(spelling.to_owned(), exported.id);
            self.retain_imported_constructor_once_per_route(
                exported,
                summary,
                import_span,
                &mut retained_constructor_owners,
            )?;
        }
        for (namespace, spelling, withheld) in summary.withheld() {
            namespaces
                .withheld
                .entry((spelling.to_owned(), namespace))
                .or_insert_with(|| WithheldImport {
                    kind: withheld.kind,
                    declaration: withheld
                        .origin
                        .as_ref()
                        .map(crate::source::Origin::primary_span),
                });
        }
        Ok(namespaces)
    }

    fn retain_imported_effect(
        &mut self,
        exported: &ResolvedEffectDeclaration,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_imported_effect_from_owner(exported, summary, span, None)
    }

    fn retain_imported_effect_from_owner(
        &mut self,
        exported: &ResolvedEffectDeclaration,
        summary: &ExportSummary,
        span: crate::source::Span,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        self.retain_imported_effect_fact(exported, span)?;
        for operation in &exported.operations {
            self.retain_type_nominals_with(&operation.annotation.ty, summary, span, false, owner)?;
        }
        Ok(())
    }

    fn retain_imported_effect_fact(
        &mut self,
        exported: &ResolvedEffectDeclaration,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        let retained =
            clone_resolved_effect_with_budget(exported, &mut self.type_work).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported effect retention exceeded its type-work budget",
                )
            })?;
        if let Some(existing) = self.imported.effect(exported.id) {
            let matches = existing == &retained;
            discard_resolved_effect_iteratively(retained);
            if !matches {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate effect routes disagree on the canonical fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "alternate-effect-fact",
                    problem: "mismatch",
                }));
            }
            return Ok(());
        }
        self.imported
            .insert_effect(retained, &mut self.type_work)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported effect storage exceeded its type-work budget",
                )
            })?;
        Ok(())
    }

    fn retain_dependency_interface_facts(
        &mut self,
        summary: &ExportSummary,
        direct_dependency: ModuleId,
        import_span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        for interface in summary.interfaces() {
            self.retain_imported_interface_fact(
                interface,
                summary,
                ImportedInterfaceAccess::PublicExport,
                direct_dependency,
                import_span,
            )?;
        }
        for interface in summary.hidden_interfaces() {
            self.retain_imported_interface_fact(
                interface,
                summary,
                ImportedInterfaceAccess::HiddenSummaryClosure,
                direct_dependency,
                import_span,
            )?;
        }

        for interface in summary.implemented_interfaces() {
            self.imported
                .retain_implemented_interface(interface, &mut self.type_work)
                .map_err(|failure| imported_fact_comparison_error(failure, import_span))?;
        }
        Ok(())
    }

    fn retain_imported_interface_fact(
        &mut self,
        exported: &CheckedInterfaceFact,
        summary: &ExportSummary,
        access: ImportedInterfaceAccess,
        direct_dependency: ModuleId,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_imported_interface_fact_from_owner(
            exported,
            summary,
            access,
            direct_dependency,
            span,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn retain_imported_interface_fact_from_owner(
        &mut self,
        exported: &CheckedInterfaceFact,
        summary: &ExportSummary,
        access: ImportedInterfaceAccess,
        direct_dependency: ModuleId,
        span: crate::source::Span,
        owner: Option<(
            &crate::resolved::SharedCheckedInterfaceFact,
            SyntaxOwnerLookup<'_>,
        )>,
    ) -> Result<(), ResolveError> {
        if let Some((original, lookup)) = owner
            && (exported.id.module() != lookup.owner.module()
                || !std::ptr::eq(original.as_ref(), exported)
                || !lookup
                    .owner
                    .interface_facts()
                    .iter()
                    .any(|fact| std::ptr::eq(fact.as_ref(), exported)))
        {
            return Err(error(
                ResolveReason::InternalState,
                span,
                "the syntax interface lost its checked defining owner",
            ));
        }
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported interface route retention exceeded its work budget",
            )
        })?;
        if let Some(existing) = self.imported.interface(exported.id) {
            let mut nominal_identities = MatchedNominalIdentities::default();
            let matches = same_checked_interface_fact_observing_nominals_with_budget(
                existing,
                exported,
                &mut self.type_work,
                &mut self.constraint_work,
                &mut nominal_identities,
            )
            .map_err(|failure| imported_fact_comparison_error(failure, span))?;
            if !matches {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate interface routes disagree on the checked fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "alternate-interface-fact",
                    problem: "mismatch",
                }));
            }
            self.compare_retained_nominal_closure_from_owner(
                &nominal_identities,
                summary,
                span,
                owner.map(|(_, lookup)| lookup),
            )?;
            self.imported.merge_interface_route(
                exported.id,
                direct_dependency,
                span,
                access == ImportedInterfaceAccess::PublicExport,
            );
            return Ok(());
        }
        self.imported.reserve_interface().map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported interface storage exceeded its work budget",
            )
        })?;
        let retained_fact_count = exported.methods.len().checked_add(1).ok_or_else(|| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported interface retention accounting overflowed",
            )
        })?;
        self.constraint_work
            .charge(retained_fact_count)
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported interface retention exceeded its work budget",
                )
            })?;
        let mut authority_method_indices: Vec<usize> = Vec::new();
        for (method_index, method) in exported.methods.iter().enumerate() {
            if method.id.interface() != exported.id {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an interface summary contains a method from another interface",
                )
                .with_context(ResolveContext::WorkState {
                    part: "method-interface-owner",
                    problem: "wrong",
                }));
            }
            let authority_work = method.authoritative_type_parameters().len();
            if authority_work != 0 {
                self.constraint_work.charge(1).map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported method authority index exceeded its work budget",
                    )
                })?;
                authority_method_indices.try_reserve(1).map_err(|_| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported method authority index exceeded its work budget",
                    )
                })?;
            }
            self.constraint_work.charge(authority_work).map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported method authority exceeded its work budget",
                )
            })?;
            self.constraint_work
                .charge_type(&method.value_type)
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported method signature exceeded its work budget",
                    )
                })?;
            self.retain_type_nominals_with(
                &method.value_type,
                summary,
                span,
                false,
                owner.map(|(_, lookup)| lookup),
            )?;
            if authority_work != 0 {
                authority_method_indices.push(method_index);
            }
        }
        for implication in &exported.implications {
            for argument in implication.arguments() {
                self.retain_argument_nominals_from_owner(
                    argument,
                    summary,
                    span,
                    owner.map(|(_, lookup)| lookup),
                )?;
            }
        }
        let retained = if let Some((original, _)) = owner {
            original.clone_with_budget(&mut self.type_work)
        } else {
            summary.retain_interface_original(exported, &mut self.type_work)
        }
        .map_err(|failure| imported_fact_comparison_error(failure, span))?;
        self.imported.insert_interface_with_authority_indices(
            retained,
            authority_method_indices.into_boxed_slice(),
            direct_dependency,
            span,
            access == ImportedInterfaceAccess::PublicExport,
        );
        Ok(())
    }

    fn clone_implementation_origin_for_retention(
        &mut self,
        origin: &Origin,
        span: Span,
    ) -> Result<Origin, ResolveError> {
        crate::resolved::clone_effect_origin_with_budget(origin, &mut self.type_work).map_err(
            |()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported implementation provenance exceeded its type-work budget",
                )
            },
        )
    }

    fn retain_imported_implementation_fact<'a>(
        &mut self,
        exported: &'a AuthorizedImplementationFact,
        summary: &ExportSummary,
        selection: ImplementationImportSelection,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
    ) -> Result<(), ResolveError> {
        let span = selection.selector_span;
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported implementation route retention exceeded its work budget",
            )
        })?;
        let fact = exported.fact();
        let authorization_is_well_formed = exported
            .authorization()
            .is_well_formed_for(summary.module(), fact, &mut self.constraint_work)
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "implementation authorization inspection exceeded its work budget",
                )
            })?;
        if selection.direct_dependency != summary.module() || !authorization_is_well_formed {
            return Err(error(
                ResolveReason::InternalState,
                span,
                "an implementation summary contains an invalid authorization route",
            )
            .with_context(ResolveContext::WorkState {
                part: "implementation-authorization",
                problem: "wrong",
            }));
        }
        if let Some(existing) = self.imported.implementation(fact.id) {
            if !matches!(
                (self.imported.implementation_import(fact.id).and_then(|entry| entry.publication.as_ref()), exported.publication()),
                (Some(left), Some(right)) if std::sync::Arc::ptr_eq(left, right)
            ) {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate implementation routes disagree on the completed original",
                ));
            }
            let mut nominal_identities = MatchedNominalIdentities::default();
            let matches = same_checked_implementation_fact_observing_nominals_with_budget(
                existing,
                fact,
                &mut self.type_work,
                &mut self.constraint_work,
                &mut nominal_identities,
            )
            .map_err(|failure| imported_fact_comparison_error(failure, span))?;
            if !matches {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate implementation routes disagree on the checked fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "alternate-implementation-fact",
                    problem: "mismatch",
                }));
            }
            self.compare_retained_nominal_closure(&nominal_identities, summary, span)?;
        }
        let authorization = ImplementationAuthorization::prepend(
            self.module,
            selection.direct_dependency,
            selection.import_span,
            exported.authorization(),
            &mut self.constraint_work,
        )
        .map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported implementation route retention exceeded its work budget",
            )
        })?;
        let mut public_authorization = selection
            .public
            .then(|| {
                ImplementationAuthorization::prepend(
                    self.module,
                    selection.direct_dependency,
                    selection.import_span,
                    exported.authorization(),
                    &mut self.constraint_work,
                )
            })
            .transpose()
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "public implementation route retention exceeded its work budget",
                )
            })?;
        let needs_public_order = public_authorization.is_some()
            && match self.imported.implementation_import(fact.id) {
                Some(existing) => existing.public_authorization().is_none(),
                None => true,
            };
        if needs_public_order {
            self.constraint_work.charge(1).map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "public implementation ordering exceeded its work budget",
                )
            })?;
            self.imported
                .reserve_public_implementation()
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "public implementation ordering exceeded its work budget",
                    )
                })?;
            self.public_implementation_route_ranks
                .try_reserve(1)
                .map_err(|_| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "public implementation route ordering exceeded its work budget",
                    )
                })?;
        }
        if self.imported.implementation(fact.id).is_some() {
            let existing_rank = self
                .implementation_route_ranks
                .get(&fact.id)
                .copied()
                .ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "an effective implementation route lost its transient ordering rank",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "effective-route-rank",
                        problem: "missing",
                    })
                })?;
            let existing_public_rank = self
                .public_implementation_route_ranks
                .get(&fact.id)
                .copied();
            let existing = self
                .imported
                .implementation_import(fact.id)
                .ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "an implementation route rank has no selected fact",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "route-selected-fact",
                        problem: "missing",
                    })
                })?;
            let replace_effective_rank = effective_implementation_route_precedes(
                &authorization,
                selection.route_rank,
                &existing.authorization,
                existing_rank,
                span,
                &mut self.constraint_work,
            )?;
            if existing.public_authorization.is_some() != existing_public_rank.is_some() {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "a public implementation route lost its transient ordering rank",
                )
                .with_context(ResolveContext::WorkState {
                    part: "public-route-rank",
                    problem: "missing",
                }));
            }
            let replace_public_rank = if let Some(candidate) = &public_authorization {
                match (&existing.public_authorization, existing_public_rank) {
                    (Some(selected), Some(selected_rank)) => public_implementation_route_precedes(
                        candidate,
                        selection.route_rank,
                        selected,
                        selected_rank,
                        span,
                        &mut self.constraint_work,
                    )?,
                    (None, None) => true,
                    (Some(_), None) | (None, Some(_)) => {
                        return Err(error(
                            ResolveReason::InternalState,
                            span,
                            "a public implementation route lost its transient ordering rank",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "public-route-rank",
                            problem: "missing",
                        }));
                    }
                }
            } else {
                false
            };
            let effective_replacement = replace_effective_rank.then_some(authorization);
            let public_replacement = replace_public_rank
                .then(|| public_authorization.take())
                .flatten();
            self.imported
                .commit_existing_implementation_routes(
                    fact.id,
                    effective_replacement,
                    public_replacement,
                    needs_public_order,
                )
                .map_err(|()| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "an implementation route rank has no selected fact",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "route-selected-fact",
                        problem: "missing",
                    })
                })?;
            if replace_effective_rank {
                self.implementation_route_ranks
                    .insert(fact.id, selection.route_rank);
            }
            if replace_public_rank {
                self.public_implementation_route_ranks
                    .insert(fact.id, selection.route_rank);
            }
            return Ok(());
        }
        self.constraint_work
            .charge(
                fact.head_parameters
                    .len()
                    .saturating_add(fact.prerequisites.len())
                    .saturating_add(fact.methods.len())
                    .saturating_add(1),
            )
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported implementation retention exceeded its work budget",
                )
            })?;
        for argument in fact.arguments() {
            self.constraint_work
                .charge_argument(argument)
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported implementation head exceeded its work budget",
                    )
                })?;
            self.retain_argument_nominals(argument, summary, span)?;
        }

        self.type_work
            .charge(fact.prerequisites.len().saturating_add(fact.methods.len()))
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported implementation retention exceeded its type-work budget",
                )
            })?;
        let mut prerequisites = Vec::new();
        prerequisites
            .try_reserve(fact.prerequisites.len())
            .map_err(|_| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported prerequisite retention exceeded its work budget",
                )
            })?;
        for (index, prerequisite) in fact.prerequisites.iter().enumerate() {
            if prerequisite.id.owner() != RequirementOwner::Impl(fact.id)
                || usize::try_from(prerequisite.id.declaration()) != Ok(index)
            {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an implementation summary contains an invalid prerequisite identity",
                )
                .with_context(ResolveContext::WorkState {
                    part: "implementation-prerequisite",
                    problem: "wrong",
                }));
            }
            for argument in prerequisite.arguments() {
                self.constraint_work
                    .charge_argument(argument)
                    .map_err(|()| {
                        error(
                            ResolveReason::ConstraintResourceExhausted,
                            span,
                            "imported prerequisite exceeded its work budget",
                        )
                    })?;
                self.retain_argument_nominals(argument, summary, span)?;
            }
            prerequisites.push(CheckedRequirement {
                id: prerequisite.id,
                application: prerequisite
                    .application()
                    .clone_with_budget(&mut self.type_work)
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "imported prerequisite exceeded its type-work budget",
                        )
                    })?,
                origin: self
                    .clone_implementation_origin_for_retention(&prerequisite.origin, span)?,
                span: prerequisite.span,
            });
        }
        let mut head_parameters = ImportedTypeVariableBuffer(Vec::new());
        head_parameters
            .try_reserve(fact.head_parameters.len())
            .map_err(|_| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported implementation parameters exceeded their work budget",
                )
            })?;
        for parameter in &fact.head_parameters {
            head_parameters.push(self.clone_type_variable_for_retention(
                parameter,
                span,
                "imported implementation parameters exceeded their type-work budget",
            )?);
        }
        let mut methods = Vec::new();
        methods.try_reserve(fact.methods.len()).map_err(|_| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported implementation methods exceeded their work budget",
            )
        })?;
        let defining_interface = summary
            .interfaces()
            .chain(summary.hidden_interfaces())
            .find(|interface| interface.id == fact.interface())
            .ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    span,
                    "an implementation summary has no defining interface fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "implementation-interface-fact",
                    problem: "missing",
                })
            })?;
        for (index, method) in fact.methods.iter().enumerate() {
            let method_retention_work = method
                .scheme
                .type_parameters
                .len()
                .checked_add(method.scheme.requirements.len())
                .and_then(|work| work.checked_add(1))
                .ok_or_else(|| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported implementation method accounting overflowed",
                    )
                })?;
            self.constraint_work
                .charge(method_retention_work)
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported implementation method exceeded its work budget",
                    )
                })?;
            let interface_method = defining_interface.methods.get(index).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    span,
                    "an implementation summary has an incomplete method relation",
                )
                .with_context(ResolveContext::WorkState {
                    part: "implementation-method-relation",
                    problem: "incomplete",
                })
            })?;
            let expected_parameter_count = fact
                .head_parameters
                .len()
                .checked_add(interface_method.authoritative_type_parameters().len())
                .ok_or_else(|| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported implementation method parameter accounting overflowed",
                    )
                })?;
            let method_identity_is_valid = method.id.implementation() == fact.id
                && method.id.method() == method.method
                && method.method.interface() == fact.interface()
                && usize::try_from(method.method.declaration()) == Ok(index)
                && interface_method.id == method.method
                && method.binder.module() == Some(fact.id.module())
                && method.head_type_parameter_count() == fact.head_parameters.len()
                && method.scheme.type_parameters.len() == expected_parameter_count;
            if !method_identity_is_valid {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an implementation summary contains an unauthenticated method scheme",
                )
                .with_context(ResolveContext::WorkState {
                    part: "implementation-method-scheme",
                    problem: "unvalidated",
                }));
            }
            let parameters_match = same_kinded_parameters_with_two_binder_slices(
                &method.scheme.type_parameters,
                &fact.head_parameters,
                interface_method.authoritative_type_parameters(),
                &mut self.constraint_work,
            )
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported implementation method binder authentication exceeded its work budget",
                )
            })?;
            let method_identity_is_valid = parameters_match
                && method.scheme.requirements.len() == fact.prerequisites.len()
                && method
                    .scheme
                    .requirements
                    .iter()
                    .zip(&fact.prerequisites)
                    .all(|(requirement, prerequisite)| {
                        requirement.id == prerequisite.id
                            && requirement.interface() == prerequisite.interface()
                            && requirement.arguments().len() == prerequisite.arguments().len()
                    });
            if !method_identity_is_valid {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an implementation summary contains an unauthenticated method scheme",
                )
                .with_context(ResolveContext::WorkState {
                    part: "implementation-method-scheme",
                    problem: "unvalidated",
                }));
            }
            self.constraint_work
                .charge_type(&method.scheme.value_type)
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported implementation method type exceeded its work budget",
                    )
                })?;
            for requirement in &method.scheme.requirements {
                for argument in requirement.arguments() {
                    self.constraint_work.charge_argument(argument).map_err(|()| {
                        error(
                            ResolveReason::ConstraintResourceExhausted,
                            span,
                            "imported implementation method requirement exceeded its work budget",
                        )
                    })?;
                }
            }
            self.retain_scheme_nominals(&method.scheme, summary, span)?;
            if capture_graph_visits
                .visit(&method.capture, &mut self.type_work)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "imported implementation capture graph tracking exceeded its work budget",
                    )
                })?
            {
                for ty in method.capture.types(&mut self.type_work).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "imported implementation capture type scan exceeded its work budget",
                    )
                })? {
                    self.retain_capture_type_metadata(ty, summary, span)?;
                }
                for effect in method.capture.effects(&mut self.type_work).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "imported implementation capture effect scan exceeded its work budget",
                    )
                })? {
                    let declaration = summary.effect_by_id(effect).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            span,
                            "an implementation capture graph references missing effect metadata",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "implementation-capture-effect",
                            problem: "missing",
                        })
                    })?;
                    self.retain_imported_effect(declaration, summary, span)?;
                }
            }
            methods.push(crate::resolved::CheckedImplementationMethodFact {
                capture: method
                    .capture
                    .clone_with_budget(&mut self.type_work)
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "imported implementation capture retention exceeded its work budget",
                        )
                    })?,
                id: method.id,
                method: method.method,
                binder: method.binder,
                scheme: method
                    .scheme
                    .clone_with_budget(&mut self.type_work)
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "imported implementation method scheme exceeded its type-work budget",
                        )
                    })?,
                head_type_parameter_count: method.head_type_parameter_count(),
                origin: self.clone_implementation_origin_for_retention(&method.origin, span)?,
                span: method.span,
            });
        }
        let application = fact
            .application()
            .clone_with_budget(&mut self.type_work)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported implementation head exceeded its type-work budget",
                )
            })?;
        // Preserve the iterative parameter/method buffers through the final fallible clone.
        let origin = self.clone_implementation_origin_for_retention(&fact.origin, span)?;
        let cloned_fact = CheckedImplementationFact {
            id: fact.id,
            application,
            head_parameters: head_parameters.into_boxed_slice(),
            prerequisites: prerequisites.into_boxed_slice(),
            methods: methods.into_boxed_slice(),
            origin,
            span: fact.span,
        };
        self.imported.reserve_implementation().map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "imported implementation storage exceeded its work budget",
            )
        })?;
        self.implementation_route_ranks
            .try_reserve(1)
            .map_err(|_| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "implementation route ordering exceeded its work budget",
                )
            })?;
        self.type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "completed implementation publication retention exceeded its type-work budget",
            )
        })?;
        let publication = std::sync::Arc::clone(exported.publication().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                span,
                "completed implementation publication is absent",
            )
        })?);
        if self
            .implementation_route_ranks
            .insert(fact.id, selection.route_rank)
            .is_some()
        {
            return Err(error(
                ResolveReason::InternalState,
                span,
                "an implementation route rank was retained twice",
            )
            .with_context(ResolveContext::WorkState {
                part: "implementation-route-rank",
                problem: "duplicate",
            }));
        }
        if public_authorization.is_some()
            && self
                .public_implementation_route_ranks
                .insert(fact.id, selection.route_rank)
                .is_some()
        {
            return Err(error(
                ResolveReason::InternalState,
                span,
                "a public implementation route rank was retained twice",
            )
            .with_context(ResolveContext::WorkState {
                part: "public-implementation-route-rank",
                problem: "duplicate",
            }));
        }
        self.imported.insert_implementation_with_publication(
            cloned_fact,
            publication,
            authorization,
            public_authorization,
        );
        if needs_public_order {
            self.imported
                .mark_implementation_public(fact.id)
                .map_err(|()| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "a public implementation lost its selected fact",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "public-implementation-fact",
                        problem: "missing",
                    })
                })?;
        }
        Ok(())
    }

    fn is_current_caller_quote(&mut self, name: &SurfaceName) -> Result<bool, ResolveError> {
        let Some(owner) = self
            .syntax_expansion
            .as_ref()
            .and_then(|expansion| expansion.owner(name.introduction))
        else {
            return Ok(false);
        };
        let Some(caller) = owner.caller_quote_owner.as_ref() else {
            return Ok(false);
        };
        self.type_work.charge(3).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "caller quote owner authentication exceeded its work budget",
            )
        })?;
        let valid = owner.owner.is_none()
            && self.current_caller.is_some_and(|loaded| {
                loaded.id() == caller.module
                    && Arc::ptr_eq(loaded.retained_source(), &caller.source)
                    && loaded
                        .caller_quote_owner()
                        .is_some_and(|completed| Arc::ptr_eq(completed, caller))
            });
        if !valid {
            return Err(error(
                ResolveReason::InternalState,
                name.span,
                "the caller quote lost its completed module owner",
            ));
        }
        Ok(true)
    }

    fn retain_syntax_reference(
        &mut self,
        reference: &SurfaceReference,
        namespace: crate::syntax::SyntaxNameNamespace,
    ) -> Result<(), ResolveError> {
        let name = reference.member();
        let context = reference.qualifier().unwrap_or(name);
        if context.introduction == 0 {
            return Ok(());
        }
        let Some(inputs) = self.syntax_inputs else {
            return Ok(());
        };
        let Some(owner) = self
            .syntax_expansion
            .as_ref()
            .and_then(|expansion| expansion.owner(context.introduction))
        else {
            return Ok(());
        };
        let Some(owner_index) = owner.owner else {
            return Ok(());
        };
        let usage = crate::syntax::SyntaxNameUse {
            name: name.clone(),
            qualifier: match reference {
                SurfaceReference::Qualified(qualified) => Some(qualified.qualifier.clone()),
                SurfaceReference::Unqualified(_) => None,
            },
            namespace,
            owner: owner_index,
            declaration: owner.declaration,
            import_span: owner.import_span,
        };
        self.install_syntax_terms(SyntaxInputs {
            uses: std::slice::from_ref(&usage),
            ..inputs
        })
    }

    fn install_syntax_terms(&mut self, syntax: SyntaxInputs<'_>) -> Result<(), ResolveError> {
        let mut capture_graph_visits = CaptureGraphVisits::default();
        for usage in syntax.uses {
            let invalid = || {
                error(
                    ResolveReason::InternalState,
                    usage.name.span,
                    "the syntax name lost its checked defining owner",
                )
            };
            let owner = syntax.owners.get(usage.owner).ok_or_else(invalid)?;
            let terms = syntax.terms.get(usage.owner).ok_or_else(invalid)?;
            let introduction = usage.qualifier.as_ref().unwrap_or(&usage.name).introduction;
            if introduction == 0
                || terms.module != owner.module()
                || usage.declaration.source() != owner.span().source()
            {
                return Err(invalid());
            }
            if usage.namespace == crate::syntax::SyntaxNameNamespace::Type {
                if let Some(qualifier) = &usage.qualifier {
                    let route = terms.qualified(&qualifier.text).ok_or_else(|| {
                        lookup_error(
                            ResolveContext::MissingModuleAlias,
                            qualifier.span,
                            &qualifier.text,
                            "this module alias is not bound in the syntax owner",
                        )
                        .with_name(qualifier, &self.diagnostic_frames)
                    })?;
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let exported =
                        dependency
                            .exports()
                            .nominal(&usage.name.text)
                            .ok_or_else(|| {
                                if dependency.exports().interface(&usage.name.text).is_some() {
                                    return type_kind_error(usage.name.span, &usage.name.text)
                                        .with_name(&usage.name, &self.diagnostic_frames);
                                }
                                withheld_export_error(
                                    usage.name.span,
                                    &usage.name.text,
                                    summary_withheld_import(
                                        dependency.exports(),
                                        WithheldNamespace::Nominal,
                                        &usage.name.text,
                                    ),
                                )
                                .with_name(&usage.name, &self.diagnostic_frames)
                            })?;
                    let nominal = dependency
                        .exports()
                        .nominal_fact(exported.id)
                        .ok_or_else(invalid)?;
                    self.retain_scheme_nominal_fact(nominal, usage.import_span)?;
                    self.syntax_qualified_nominals.insert(
                        (
                            qualifier.text.clone(),
                            usage.name.text.clone(),
                            introduction,
                        ),
                        nominal.id,
                    );
                    continue;
                }
                let local = owner
                    .registry()
                    .nominals()
                    .iter()
                    .find(|nominal| {
                        nominal.id.module() == owner.module()
                            && !nominal.id.is_lexical()
                            && nominal.spelling == usage.name.text
                    })
                    .map(|nominal| nominal.id);
                let (nominal, span) = if let Some(id) = local {
                    (
                        owner.syntax_nominal_fact(id).ok_or_else(invalid)?,
                        usage.import_span,
                    )
                } else if let Some((route, original, selector)) =
                    terms.targeted_nominal(&usage.name.text)
                {
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let exported = dependency.exports().nominal(original).ok_or_else(invalid)?;
                    (
                        dependency
                            .exports()
                            .nominal_fact(exported.id)
                            .ok_or_else(invalid)?,
                        selector,
                    )
                } else {
                    // A generated lexical nominal is resolved in its own scope.
                    continue;
                };
                self.retain_scheme_nominal_fact(nominal, span)?;
                self.syntax_nominals.insert(
                    (usage.name.text.clone(), usage.name.introduction),
                    nominal.id,
                );
                continue;
            }
            if usage.namespace == crate::syntax::SyntaxNameNamespace::Interface {
                if let Some(qualifier) = &usage.qualifier {
                    let route = terms.qualified(&qualifier.text).ok_or_else(|| {
                        lookup_error(
                            ResolveContext::MissingModuleAlias,
                            qualifier.span,
                            &qualifier.text,
                            "this module alias is not bound in the syntax owner",
                        )
                        .with_name(qualifier, &self.diagnostic_frames)
                    })?;
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let interface = dependency
                        .exports()
                        .interface(&usage.name.text)
                        .ok_or_else(|| {
                            if dependency.exports().nominal(&usage.name.text).is_some()
                                || dependency.exports().constructor(&usage.name.text).is_some()
                                || dependency.exports().term(&usage.name.text).is_some()
                                || dependency.exports().method(&usage.name.text).is_some()
                            {
                                return interface_kind_error(usage.name.span, &usage.name.text)
                                    .with_name(&usage.name, &self.diagnostic_frames);
                            }
                            withheld_export_error(
                                usage.name.span,
                                &usage.name.text,
                                summary_withheld_import(
                                    dependency.exports(),
                                    WithheldNamespace::Nominal,
                                    &usage.name.text,
                                ),
                            )
                            .with_name(&usage.name, &self.diagnostic_frames)
                        })?;
                    self.retain_imported_interface_fact(
                        interface,
                        dependency.exports(),
                        ImportedInterfaceAccess::HiddenSummaryClosure,
                        owner.module(),
                        usage.import_span,
                    )?;
                    self.syntax_qualified_interfaces.insert(
                        (
                            qualifier.text.clone(),
                            usage.name.text.clone(),
                            introduction,
                        ),
                        interface.id,
                    );
                    continue;
                }
                if let Some(original) = owner.interface_facts().iter().find(|fact| {
                    fact.id.module() == owner.module() && fact.spelling == usage.name.text
                }) {
                    let lookup = SyntaxOwnerLookup {
                        owner,
                        graph: syntax.owners,
                    };
                    self.retain_imported_interface_fact_from_owner(
                        original.as_ref(),
                        owner.exports(),
                        ImportedInterfaceAccess::HiddenSummaryClosure,
                        owner.module(),
                        usage.import_span,
                        Some((original, lookup)),
                    )?;
                    self.syntax_interfaces.insert(
                        (usage.name.text.clone(), usage.name.introduction),
                        original.id,
                    );
                } else if let Some((route, original, selector)) =
                    terms.targeted_interface(&usage.name.text)
                {
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let interface = dependency
                        .exports()
                        .interface(original)
                        .ok_or_else(invalid)?;
                    self.retain_imported_interface_fact(
                        interface,
                        dependency.exports(),
                        ImportedInterfaceAccess::HiddenSummaryClosure,
                        owner.module(),
                        selector,
                    )?;
                    self.syntax_interfaces.insert(
                        (usage.name.text.clone(), usage.name.introduction),
                        interface.id,
                    );
                }
                continue;
            }
            if usage.namespace == crate::syntax::SyntaxNameNamespace::Effect {
                if let Some(qualifier) = &usage.qualifier {
                    let route = terms.qualified(&qualifier.text).ok_or_else(|| {
                        lookup_error(
                            ResolveContext::MissingModuleAlias,
                            qualifier.span,
                            &qualifier.text,
                            "this module alias is not bound in the syntax owner",
                        )
                        .with_name(qualifier, &self.diagnostic_frames)
                    })?;
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let effect =
                        dependency
                            .exports()
                            .effect(&usage.name.text)
                            .ok_or_else(|| {
                                if dependency.exports().nominal(&usage.name.text).is_some()
                                    || dependency.exports().interface(&usage.name.text).is_some()
                                {
                                    return effect_kind_error(usage.name.span, &usage.name.text)
                                        .with_name(&usage.name, &self.diagnostic_frames);
                                }
                                lookup_error(
                                    ResolveContext::ExportedEffect,
                                    usage.name.span,
                                    &usage.name.text,
                                    "this effect is not exported by the selected module",
                                )
                                .with_name(&usage.name, &self.diagnostic_frames)
                            })?;
                    self.retain_imported_effect_from_owner(
                        effect,
                        dependency.exports(),
                        usage.import_span,
                        Some(SyntaxOwnerLookup {
                            owner: dependency,
                            graph: syntax.owners,
                        }),
                    )?;
                    self.syntax_qualified_effects.insert(
                        (
                            qualifier.text.clone(),
                            usage.name.text.clone(),
                            introduction,
                        ),
                        effect.id,
                    );
                    continue;
                }
                let local = owner.effects().iter().find(|effect| {
                    effect.id.module() == owner.module() && effect.spelling == usage.name.text
                });
                let (effect, effect_owner, span) = if let Some(effect) = local {
                    (effect, owner, usage.import_span)
                } else if let Some((route, original, selector)) =
                    terms.targeted_effect(&usage.name.text)
                {
                    if !owner.direct_dependencies().contains(&route) {
                        return Err(invalid());
                    }
                    let dependency = syntax
                        .owners
                        .iter()
                        .find(|candidate| candidate.module() == route.target())
                        .ok_or_else(invalid)?;
                    let effect = dependency.exports().effect(original).ok_or_else(invalid)?;
                    (effect, dependency, selector)
                } else {
                    continue;
                };
                self.retain_imported_effect_from_owner(
                    effect,
                    effect_owner.exports(),
                    span,
                    Some(SyntaxOwnerLookup {
                        owner: effect_owner,
                        graph: syntax.owners,
                    }),
                )?;
                self.syntax_effects.insert(
                    (usage.name.text.clone(), usage.name.introduction),
                    effect.id,
                );
                continue;
            }
            if let Some(qualifier) = &usage.qualifier {
                let route = terms.qualified(&qualifier.text).ok_or_else(|| {
                    lookup_error(
                        ResolveContext::MissingModuleAlias,
                        qualifier.span,
                        &qualifier.text,
                        "this module alias is not bound in the syntax owner",
                    )
                    .with_name(qualifier, &self.diagnostic_frames)
                })?;
                if !owner.direct_dependencies().contains(&route) {
                    return Err(invalid());
                }
                let dependency = syntax
                    .owners
                    .iter()
                    .find(|candidate| candidate.module() == route.target())
                    .ok_or_else(invalid)?;
                let key = (
                    qualifier.text.clone(),
                    usage.name.text.clone(),
                    introduction,
                );
                if let Some(exported) = dependency.exports().term(&usage.name.text) {
                    if !self.syntax_qualified_terms.contains_key(&key) {
                        self.retain_imported_global_from_owner(
                            exported,
                            dependency.exports(),
                            usage.import_span,
                            &mut capture_graph_visits,
                            Some(SyntaxOwnerLookup {
                                owner: dependency,
                                graph: syntax.owners,
                            }),
                        )?;
                        self.syntax_qualified_terms.insert(
                            key,
                            ResolvedTermBinding::imported(
                                ResolvedTermName::Global(exported.binder),
                                route.import_span(),
                            ),
                        );
                    }
                } else if let Some(method) = dependency.exports().method(&usage.name.text) {
                    if !self.syntax_qualified_terms.contains_key(&key) {
                        self.retain_syntax_exported_method(
                            method,
                            dependency.exports(),
                            owner.module(),
                            usage.import_span,
                            None,
                        )?;
                        self.syntax_qualified_terms.insert(
                            key,
                            ResolvedTermBinding::imported(
                                ResolvedTermName::Method(method),
                                route.import_span(),
                            ),
                        );
                    }
                } else if let Some(constructor) = dependency.exports().constructor(&usage.name.text)
                {
                    if !self.syntax_qualified_constructors.contains_key(&key) {
                        self.retain_syntax_exported_constructor(
                            constructor,
                            dependency.exports(),
                            usage.import_span,
                        )?;
                        self.syntax_qualified_constructors
                            .insert(key, constructor.id);
                    }
                } else {
                    return Err(withheld_export_error(
                        usage.name.span,
                        &usage.name.text,
                        summary_withheld_import(
                            dependency.exports(),
                            WithheldNamespace::Term,
                            &usage.name.text,
                        )
                        .or_else(|| {
                            summary_withheld_import(
                                dependency.exports(),
                                WithheldNamespace::Constructor,
                                &usage.name.text,
                            )
                        }),
                    )
                    .with_name(&usage.name, &self.diagnostic_frames));
                }
                continue;
            }
            self.retain_unqualified_syntax_term(
                &usage.name,
                owner,
                terms,
                syntax.owners,
                usage.import_span,
                &mut capture_graph_visits,
                false,
            )?;
        }
        Ok(())
    }

    fn charge_method_head(
        &mut self,
        name: &SurfaceName,
        amount: usize,
    ) -> Result<(), ResolveError> {
        self.type_work.charge(amount).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "contextual method-head lookup exceeded its type-work budget",
            )
        })
    }

    fn prepare_method_head_insertion<T>(
        map: &mut HashMap<(String, usize), T>,
        work: &mut TypeWorkBudget,
        span: Span,
    ) -> Result<(), ResolveError> {
        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "contextual method-head retention exceeded its type-work budget",
            )
        };
        if map.len() == map.capacity() {
            work.charge(map.capacity().saturating_mul(2).saturating_add(1))
                .map_err(|()| exhausted())?;
            let rehash = map.keys().fold(
                map.len().saturating_add(1).saturating_mul(4),
                |sum, (key, _)| sum.saturating_add(key.len()),
            );
            work.charge(rehash).map_err(|()| exhausted())?;
        } else {
            work.charge(1).map_err(|()| exhausted())?;
        }
        map.try_reserve(1).map_err(|_| exhausted())
    }

    // Both the ordinary syntax installer and implementation heads use this
    // exact term lookup. Pay for work newly reached by either caller.
    #[allow(clippy::too_many_arguments)]
    fn retain_unqualified_syntax_term<'a>(
        &mut self,
        name: &SurfaceName,
        owner: &'a crate::resolved::CheckedModule,
        terms: &'a crate::syntax::SyntaxOwnerBindings,
        owners: &'a [Arc<crate::resolved::CheckedModule>],
        import_span: Span,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
        charge_head: bool,
    ) -> Result<SyntaxTermOutcome, ResolveError> {
        let invalid = || {
            error(
                ResolveReason::InternalState,
                name.span,
                "the syntax name lost its checked defining owner",
            )
        };
        if charge_head {
            // Pay the owned key, initial owner lookup and cache probes.
            self.charge_method_head(name, name.text.len().saturating_mul(10).saturating_add(10))?;
        }
        let key = (name.text.clone(), name.introduction);
        let lookup = SyntaxOwnerLookup {
            owner,
            graph: owners,
        };
        if let Some(exported) = terms.get(&name.text) {
            if exported.binder.module() != Some(owner.module()) {
                return Err(invalid());
            }
            if !self.syntax_terms.contains_key(&key) {
                self.retain_imported_global_from_owner(
                    exported,
                    owner.exports(),
                    import_span,
                    capture_graph_visits,
                    Some(lookup),
                )?;
                if charge_head {
                    Self::prepare_method_head_insertion(
                        &mut self.syntax_terms,
                        &mut self.type_work,
                        name.span,
                    )?;
                }
                self.syntax_terms.insert(
                    key,
                    ResolvedTermBinding::imported(
                        ResolvedTermName::Global(exported.binder),
                        import_span,
                    ),
                );
            }
            return Ok(SyntaxTermOutcome::BoundNonMethod);
        }
        if charge_head {
            self.charge_method_head(name, name.text.len().saturating_add(2))?;
        }
        if let Some(method) = owner
            .exports()
            .method(&name.text)
            .filter(|method| method.interface().module() == owner.module())
        {
            if charge_head && !self.syntax_terms.contains_key(&key) {
                Self::prepare_method_head_insertion(
                    &mut self.syntax_terms,
                    &mut self.type_work,
                    name.span,
                )?;
            }
            if self.imported.interface(method.interface()).is_none() {
                self.retain_syntax_exported_method(
                    method,
                    owner.exports(),
                    owner.module(),
                    import_span,
                    Some(name),
                )?;
            }
            self.syntax_terms.entry(key).or_insert_with(|| {
                ResolvedTermBinding::imported(ResolvedTermName::Method(method), import_span)
            });
            return Ok(SyntaxTermOutcome::BoundMethod(method));
        }

        let mut local_method = None;
        for fact in owner.interface_facts() {
            if charge_head {
                self.charge_method_head(name, 1)?;
            }
            if fact.id.module() != owner.module() {
                continue;
            }
            for method in fact.methods.iter() {
                if charge_head {
                    self.charge_method_head(
                        name,
                        name.text.len().min(method.spelling.len()).saturating_add(1),
                    )?;
                }
                if method.spelling == name.text {
                    local_method = Some((fact, method.id));
                    break;
                }
            }
            if local_method.is_some() {
                break;
            }
        }
        if let Some((interface, method)) = local_method {
            if !self.syntax_terms.contains_key(&key) {
                self.retain_imported_interface_fact_from_owner(
                    interface.as_ref(),
                    owner.exports(),
                    ImportedInterfaceAccess::HiddenSummaryClosure,
                    owner.module(),
                    import_span,
                    Some((interface, lookup)),
                )?;
                if charge_head {
                    Self::prepare_method_head_insertion(
                        &mut self.syntax_terms,
                        &mut self.type_work,
                        name.span,
                    )?;
                }
                self.syntax_terms.insert(
                    key,
                    ResolvedTermBinding::imported(ResolvedTermName::Method(method), import_span),
                );
            }
            return Ok(SyntaxTermOutcome::BoundMethod(method));
        }
        if charge_head {
            self.charge_method_head(name, name.text.len().saturating_add(1))?;
        }
        if let Some(constructor) = terms.constructor(&name.text) {
            if constructor.id.owner().module() != owner.module() {
                return Err(invalid());
            }
            if !self.syntax_constructors.contains_key(&key) {
                let nominal = owner
                    .syntax_nominal_fact(constructor.id.owner())
                    .ok_or_else(invalid)?;
                self.retain_scheme_nominal_fact(nominal, import_span)?;
                let mut syntax_facts = self.imported.take_syntax_facts();
                std::mem::swap(&mut self.imported, &mut syntax_facts);
                let retained = self.retain_imported_constructor_family_from_syntax(
                    nominal,
                    owner.exports(),
                    import_span,
                    Some((terms, lookup)),
                );
                std::mem::swap(&mut self.imported, &mut syntax_facts);
                self.imported.set_syntax_facts(syntax_facts);
                retained?;
                if charge_head {
                    Self::prepare_method_head_insertion(
                        &mut self.syntax_constructors,
                        &mut self.type_work,
                        name.span,
                    )?;
                }
                self.syntax_constructors.insert(key, constructor.id);
            }
            return Ok(SyntaxTermOutcome::BoundNonMethod);
        }
        if charge_head {
            self.charge_method_head(name, name.text.len().saturating_add(1))?;
        }
        if let Some((route, original, selector_span)) = terms.targeted(&name.text) {
            if charge_head {
                self.charge_method_head(
                    name,
                    owner
                        .direct_dependencies()
                        .len()
                        .saturating_add(owners.len())
                        .saturating_add(original.len().saturating_mul(6))
                        .saturating_add(2),
                )?;
            }
            if !owner.direct_dependencies().contains(&route) {
                return Err(invalid());
            }
            let dependency = owners
                .iter()
                .find(|candidate| candidate.module() == route.target())
                .ok_or_else(invalid)?;
            if let Some(exported) = dependency.exports().term(original) {
                if !self.syntax_terms.contains_key(&key) {
                    self.retain_imported_global_from_owner(
                        exported,
                        dependency.exports(),
                        import_span,
                        capture_graph_visits,
                        Some(SyntaxOwnerLookup {
                            owner: dependency,
                            graph: owners,
                        }),
                    )?;
                    if charge_head {
                        Self::prepare_method_head_insertion(
                            &mut self.syntax_terms,
                            &mut self.type_work,
                            name.span,
                        )?;
                    }
                    self.syntax_terms.insert(
                        key,
                        ResolvedTermBinding::imported(
                            ResolvedTermName::Global(exported.binder),
                            selector_span,
                        ),
                    );
                }
                return Ok(SyntaxTermOutcome::BoundNonMethod);
            }
            if let Some(method) = dependency.exports().method(original) {
                if !self.syntax_terms.contains_key(&key) {
                    self.retain_syntax_exported_method(
                        method,
                        dependency.exports(),
                        owner.module(),
                        import_span,
                        charge_head.then_some(name),
                    )?;
                    if charge_head {
                        Self::prepare_method_head_insertion(
                            &mut self.syntax_terms,
                            &mut self.type_work,
                            name.span,
                        )?;
                    }
                    self.syntax_terms.insert(
                        key,
                        ResolvedTermBinding::imported(
                            ResolvedTermName::Method(method),
                            selector_span,
                        ),
                    );
                }
                return Ok(SyntaxTermOutcome::BoundMethod(method));
            }
            if let Some(constructor) = dependency.exports().constructor(original) {
                if !self.syntax_constructors.contains_key(&key) {
                    self.retain_syntax_exported_constructor(
                        constructor,
                        dependency.exports(),
                        import_span,
                    )?;
                    if charge_head {
                        Self::prepare_method_head_insertion(
                            &mut self.syntax_constructors,
                            &mut self.type_work,
                            name.span,
                        )?;
                    }
                    self.syntax_constructors.insert(key, constructor.id);
                }
                return Ok(SyntaxTermOutcome::BoundNonMethod);
            }
            return Err(invalid());
        }
        Ok(SyntaxTermOutcome::GenuineUnbound)
    }

    fn contextual_implementation_head(
        &mut self,
        name: &SurfaceName,
    ) -> Result<SyntaxTermOutcome, ResolveError> {
        self.charge_method_head(name, 3)?;
        if name.introduction == 0 {
            return Ok(SyntaxTermOutcome::Unavailable);
        }
        let Some(inputs) = self.syntax_inputs else {
            return Ok(SyntaxTermOutcome::Unavailable);
        };
        let Some(context) = self
            .syntax_expansion
            .as_ref()
            .and_then(|expansion| expansion.owner(name.introduction))
        else {
            return Ok(SyntaxTermOutcome::Unavailable);
        };
        let Some(index) = context.owner else {
            return Ok(SyntaxTermOutcome::Unavailable);
        };
        let declaration = context.declaration;
        let import_span = context.import_span;
        let (Some(owner), Some(terms)) = (inputs.owners.get(index), inputs.terms.get(index)) else {
            return Ok(SyntaxTermOutcome::Unavailable);
        };
        if terms.module != owner.module()
            || declaration.source() != owner.span().source()
            || terms.complete_source() != Some(owner.span().source())
        {
            return Ok(SyntaxTermOutcome::Unavailable);
        }
        self.retain_unqualified_syntax_term(
            name,
            owner,
            terms,
            inputs.owners,
            import_span,
            &mut CaptureGraphVisits::default(),
            true,
        )
    }

    fn unbound_implementation_member(
        &mut self,
        interface: InterfaceId,
        name: &SurfaceName,
    ) -> Result<Option<MethodId>, ResolveError> {
        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "contextual method-head lookup exceeded its type-work budget",
            )
        };
        if interface.module() == self.module {
            self.charge_method_head(name, self.resolved_interfaces.0.len())?;
            let Some(fact) = self
                .resolved_interfaces
                .0
                .iter()
                .find(|fact| fact.id == interface)
            else {
                return Ok(None);
            };
            self.type_work
                .charge(
                    fact.methods
                        .len()
                        .saturating_mul(name.text.len().saturating_add(1)),
                )
                .map_err(|()| exhausted())?;
            Ok(fact
                .methods
                .iter()
                .find(|method| method.spelling == name.text)
                .map(|method| method.id))
        } else {
            self.charge_method_head(name, 1)?;
            let Some(fact) = self.imported.interface(interface) else {
                return Ok(None);
            };
            self.type_work
                .charge(
                    fact.methods
                        .len()
                        .saturating_mul(name.text.len().saturating_add(1)),
                )
                .map_err(|()| exhausted())?;
            Ok(fact
                .methods
                .iter()
                .find(|method| method.spelling == name.text)
                .map(|method| method.id))
        }
    }

    fn retain_syntax_exported_constructor(
        &mut self,
        constructor: &ExportedConstructor,
        summary: &ExportSummary,
        span: Span,
    ) -> Result<(), ResolveError> {
        let nominal = summary
            .nominal_fact(constructor.id.owner())
            .ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    span,
                    "the syntax constructor lost its exported owner",
                )
            })?;
        let mut syntax_facts = self.imported.take_syntax_facts();
        std::mem::swap(&mut self.imported, &mut syntax_facts);
        let retained = self.retain_imported_constructor_family(nominal, summary, span);
        std::mem::swap(&mut self.imported, &mut syntax_facts);
        self.imported.set_syntax_facts(syntax_facts);
        retained
    }

    fn retain_syntax_exported_method(
        &mut self,
        method: MethodId,
        summary: &ExportSummary,
        owner: ModuleId,
        span: Span,
        charge_search: Option<&SurfaceName>,
    ) -> Result<(), ResolveError> {
        let mut found = None;
        for interface in summary.interfaces().chain(summary.hidden_interfaces()) {
            if let Some(name) = charge_search {
                self.charge_method_head(name, 1)?;
            }
            if interface.id != method.interface() {
                continue;
            }
            if let Some(name) = charge_search {
                self.charge_method_head(name, interface.methods.len())?;
            }
            if interface.method(method).is_some() {
                found = Some(interface);
                break;
            }
        }
        let interface = found.ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                span,
                "the syntax method lost its checked interface",
            )
        })?;
        self.retain_imported_interface_fact(
            interface,
            summary,
            ImportedInterfaceAccess::HiddenSummaryClosure,
            owner,
            span,
        )
    }

    fn retain_imported_global<'a>(
        &mut self,
        exported: &'a ExportedGlobal,
        summary: &ExportSummary,
        span: crate::source::Span,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
    ) -> Result<(), ResolveError> {
        self.retain_imported_global_from_owner(exported, summary, span, capture_graph_visits, None)
    }

    fn retain_imported_global_from_owner<'a>(
        &mut self,
        exported: &'a ExportedGlobal,
        summary: &ExportSummary,
        span: crate::source::Span,
        capture_graph_visits: &mut CaptureGraphVisits<'a>,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        #[cfg(test)]
        if let Some(owner) = owner {
            CHECKED_CAPTURE_OBSERVER.with(|observer| {
                if let Some(observe) = observer.get() {
                    observe(exported, owner, span);
                }
            });
        }
        let constrained = !exported.scheme.requirements.is_empty();
        if constrained {
            self.constraint_work.charge(1).map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "imported constraint route retention exceeded its work budget",
                )
            })?;
        }
        if let Some(existing) = self.imported.global(exported.binder) {
            let mut nominal_identities = MatchedNominalIdentities::default();
            let matches = same_imported_global_fact_observing_nominals_with_budget(
                existing,
                exported,
                &mut self.type_work,
                &mut self.constraint_work,
                &mut nominal_identities,
            )
            .map_err(|failure| imported_fact_comparison_error(failure, span))?;
            if !matches {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate global routes disagree on the checked fact",
                )
                .with_context(ResolveContext::WorkState {
                    part: "alternate-global-fact",
                    problem: "mismatch",
                }));
            }
            if let Some(owner) = owner {
                // This alternate checked-helper route can need the same
                // authenticated defining summary as first retention. Prepay
                // our preliminary probes and the subsequently reached scan.
                let identities = nominal_identities.identities();
                let charge = |work: &mut TypeWorkBudget, units| {
                    work.charge(units).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "checked global owner comparison exceeded its work budget",
                        )
                    })
                };
                charge(&mut self.type_work, identities.len())?;
                for id in identities {
                    charge(&mut self.type_work, 1)?;
                    charge(&mut self.type_work, 2)?;
                    if summary.nominal_fact(*id).is_some() {
                        continue;
                    }
                    let mut source = None;
                    let mut visited = 0usize;
                    for checked in owner.graph {
                        charge(&mut self.type_work, 1)?;
                        visited = visited.saturating_add(1);
                        if checked.module() == id.module() {
                            source = Some(checked.exports());
                            break;
                        }
                    }
                    // The comparator repeats this same checked-owner walk.
                    charge(&mut self.type_work, visited)?;
                    let source = source.unwrap_or(summary);
                    charge(&mut self.type_work, 2)?;
                    match source.nominal_fact(*id) {
                        Some(fact)
                            if fact.declaration_kind == ResolvedNominalDeclarationKind::Newtype
                                && fact.access == ImportedTypeAccess::Opaque =>
                        {
                            // canonical_nominal_fact reaches three summary maps.
                            charge(&mut self.type_work, 3)?;
                        }
                        None => {
                            // Both this preflight and private_nominal inspect
                            // the lexical flag and defining module.
                            charge(&mut self.type_work, 4)?;
                            if !id.is_lexical() && id.module() == owner.owner.module() {
                                // Existing private_nominal reaches the checked
                                // registry, parameter index and export summary.
                                charge(&mut self.type_work, 7)?;
                            }
                        }
                        _ => {}
                    }
                }
            }
            self.compare_retained_nominal_closure_from_owner(
                &nominal_identities,
                summary,
                span,
                owner,
            )?;
            return Ok(());
        }
        if constrained {
            self.constraint_work
                .charge(
                    exported
                        .scheme
                        .type_parameters
                        .len()
                        .saturating_add(exported.scheme.requirements.len())
                        .saturating_add(1),
                )
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported constrained scheme exceeded its work budget",
                    )
                })?;
            self.constraint_work
                .charge_type(&exported.scheme.value_type)
                .map_err(|()| {
                    error(
                        ResolveReason::ConstraintResourceExhausted,
                        span,
                        "imported constrained value type exceeded its work budget",
                    )
                })?;
            for requirement in &exported.scheme.requirements {
                for argument in requirement.arguments() {
                    self.constraint_work
                        .charge_argument(argument)
                        .map_err(|()| {
                            error(
                                ResolveReason::ConstraintResourceExhausted,
                                span,
                                "imported requirement type exceeded its work budget",
                            )
                        })?;
                }
            }
        }
        let scheme = exported
            .scheme
            .clone_with_budget(&mut self.type_work)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported type retention exceeded its work budget",
                )
            })?;
        self.imported
            .insert_global(
                ImportedGlobalScheme {
                    publication: exported.publication.as_ref().map(Arc::clone),

                    capture: exported
                        .capture
                        .clone_with_budget(&mut self.type_work)
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                span,
                                "imported capture summary retention exceeded its work budget",
                            )
                        })?,
                    binder: exported.binder,
                    scheme,
                    origin: exported.origin.clone(),
                },
                &mut self.type_work,
            )
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported global order retention exceeded its type-work budget",
                )
            })?;
        self.global_requirement_counts
            .insert(exported.binder, exported.scheme.requirements.len());
        self.retain_scheme_nominals_from_owner(&exported.scheme, summary, span, owner)?;
        if capture_graph_visits
            .visit(&exported.capture, &mut self.type_work)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported capture graph tracking exceeded its work budget",
                )
            })?
        {
            for ty in exported.capture.types(&mut self.type_work).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported capture type scan exceeded its work budget",
                )
            })? {
                self.retain_type_nominals_inner(
                    ty,
                    summary,
                    span,
                    true,
                    owner,
                    owner.map(|owner| owner.graph),
                )?;
            }
            for effect in exported
                .capture
                .effects(&mut self.type_work)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "imported capture effect scan exceeded its work budget",
                    )
                })?
            {
                let declaration = summary
                    .effect_by_id(effect)
                    .or_else(|| owner.and_then(|owner| owner.effect(effect)))
                    .ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            span,
                            "an exported capture graph references missing effect metadata",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "export-capture-effect",
                            problem: "missing",
                        })
                    })?;
                self.retain_imported_effect_from_owner(declaration, summary, span, owner)?;
            }
        }
        Ok(())
    }

    fn retain_scheme_nominals(
        &mut self,
        scheme: &ConstrainedScheme,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_scheme_nominals_from_owner(scheme, summary, span, None)
    }

    fn retain_scheme_nominals_from_owner(
        &mut self,
        scheme: &ConstrainedScheme,
        summary: &ExportSummary,
        span: crate::source::Span,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        self.retain_type_nominals_with(&scheme.value_type, summary, span, false, owner)?;
        for requirement in &scheme.requirements {
            for argument in requirement.arguments() {
                self.retain_argument_nominals_from_owner(argument, summary, span, owner)?;
            }
        }
        Ok(())
    }

    fn constructor_scheme_retention_type_work(scheme: &ConstrainedScheme) -> Result<usize, ()> {
        let mut work = TypeWorkBudget::unbounded();
        work.charge(scheme.requirements.len())?;
        work.charge(scheme.type_parameters.len())?;
        for (_, kind) in &scheme.type_parameters {
            charge_kind_nodes(kind, &mut work)?;
        }
        for requirement in &scheme.requirements {
            for argument in requirement.arguments() {
                crate::types::charge_kinded_argument_with_budget(argument, &mut work)?;
            }
        }
        charge_type_cells(scheme.value_type(), &mut work)?;
        Ok(work.used())
    }

    fn constructor_payload_retention_type_work(payload: Option<&Type>) -> Result<usize, ()> {
        let mut work = TypeWorkBudget::unbounded();
        if let Some(payload) = payload {
            charge_type_cells(payload, &mut work)?;
        }
        Ok(work.used())
    }

    fn collect_exported_constructor_nominal_identities(
        &mut self,
        exported: &ExportedConstructor,
        nominal_identities: &mut MatchedNominalIdentities,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        for requirement in &exported.scheme.requirements {
            for argument in requirement.arguments() {
                crate::interface::collect_argument_nominal_identities_with_constraint_budget(
                    argument,
                    &mut self.constraint_work,
                    nominal_identities,
                )
                .map_err(|()| {
                    imported_fact_comparison_error(ResolvedBuildFailure::ConstraintResource, span)
                })?;
            }
        }
        collect_type_nominal_identities_with_constraint_budget(
            exported.scheme.value_type(),
            &mut self.constraint_work,
            nominal_identities,
        )
        .map_err(|()| {
            imported_fact_comparison_error(ResolvedBuildFailure::ConstraintResource, span)
        })?;
        if let Some(payload) = exported.payload.as_ref() {
            collect_type_nominal_identities_with_constraint_budget(
                payload,
                &mut self.constraint_work,
                nominal_identities,
            )
            .map_err(|()| {
                imported_fact_comparison_error(ResolvedBuildFailure::ConstraintResource, span)
            })?;
        }
        Ok(())
    }

    fn clone_imported_string_after_precharge(
        value: &str,
        span: crate::source::Span,
    ) -> Result<String, ResolveError> {
        let mut cloned = String::new();
        cloned.try_reserve_exact(value.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported spelling retention could not reserve storage",
            )
        })?;
        cloned.push_str(value);
        Ok(cloned)
    }

    fn clone_imported_payload_with_budget(
        payload: &Type,
        span: crate::source::Span,
        type_work: &mut TypeWorkBudget,
    ) -> Result<IterativeTypeOwner, ResolveError> {
        crate::types::clone_type_with_budget(payload, type_work)
            .map(IterativeTypeOwner::new)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "imported constructor payload retention exceeded its type-work budget",
                )
            })
    }

    fn retain_argument_nominals(
        &mut self,
        argument: &crate::types::KindedArgument,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_argument_nominals_from_owner(argument, summary, span, None)
    }

    fn retain_argument_nominals_from_owner(
        &mut self,
        argument: &crate::types::KindedArgument,
        summary: &ExportSummary,
        span: crate::source::Span,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        let resource = || {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported argument traversal exceeded its type-work budget",
            )
        };
        let mut pending = Vec::new();
        self.type_work.charge(1).map_err(|()| resource())?;
        pending.try_reserve_exact(1).map_err(|_| resource())?;
        pending.push(argument);
        while let Some(argument) = pending.pop() {
            match argument {
                crate::types::KindedArgument::TypeArg(ty) => {
                    self.retain_type_nominals_with(ty, summary, span, false, owner)?
                }
                crate::types::KindedArgument::RowArg(row) => {
                    self.type_work
                        .charge(1 + usize::from(row.tail().is_some()))
                        .map_err(|()| resource())?;
                    for instance in row
                        .known()
                        .iter()
                        .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                    {
                        self.type_work.charge(1).map_err(|()| resource())?;
                        let effect = summary
                            .effect_by_id(instance.effect())
                            .or_else(|| owner.and_then(|owner| owner.effect(instance.effect())))
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    span,
                                    "an exported argument references missing effect metadata",
                                )
                            })?;
                        self.retain_imported_effect_from_owner(effect, summary, span, owner)?;
                        self.type_work
                            .charge(instance.arguments().len())
                            .map_err(|()| resource())?;
                        pending
                            .try_reserve(instance.arguments().len())
                            .map_err(|_| resource())?;
                        pending.extend(instance.arguments().iter().rev());
                    }
                }
            }
        }
        Ok(())
    }

    fn retain_type_nominals(
        &mut self,
        scheme: &Type,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_type_nominals_with(scheme, summary, span, false, None)
    }

    fn retain_capture_type_metadata(
        &mut self,
        ty: &Type,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_type_nominals_with(ty, summary, span, true, None)
    }

    fn retain_type_nominals_with(
        &mut self,
        scheme: &Type,
        summary: &ExportSummary,
        span: crate::source::Span,
        external_capture_facts: bool,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        self.retain_type_nominals_inner(scheme, summary, span, external_capture_facts, owner, None)
    }

    fn retain_type_nominals_inner(
        &mut self,
        scheme: &Type,
        summary: &ExportSummary,
        span: crate::source::Span,
        external_capture_facts: bool,
        owner: Option<SyntaxOwnerLookup<'_>>,
        checked_capture_graph: Option<&[Arc<crate::resolved::CheckedModule>]>,
    ) -> Result<(), ResolveError> {
        enum Task<'a> {
            Type(&'a Type),
            Argument(&'a crate::types::KindedArgument),
            Row(&'a EffectRow),
            Sequence(std::slice::Iter<'a, Type>),
        }

        let type_work_start = self.type_work.used();
        charge_type_cells(scheme, &mut self.type_work).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported nominal retention exceeded its work budget",
            )
        })?;
        let type_cells = self.type_work.used().saturating_sub(type_work_start);
        let mut frontier_bound = type_cells;
        let mut pending = Vec::new();
        pending.try_reserve(type_cells).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported nominal traversal could not reserve work storage",
            )
        })?;
        pending.push(Task::Type(scheme));
        let mut seen = Vec::new();
        seen.try_reserve(type_cells).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported nominal ordering could not reserve storage",
            )
        })?;
        let mut seen_effects = Vec::new();
        seen_effects.try_reserve(type_cells).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "imported effect ordering could not reserve storage",
            )
        })?;
        while let Some(task) = pending.pop() {
            let ty = match task {
                Task::Type(ty) => ty,
                Task::Sequence(mut remaining) => {
                    if let Some(next) = remaining.next() {
                        pending.push(Task::Sequence(remaining));
                        pending.push(Task::Type(next));
                    }
                    continue;
                }
                Task::Argument(crate::types::KindedArgument::TypeArg(ty)) => {
                    pending.push(Task::Type(ty));
                    continue;
                }
                Task::Argument(crate::types::KindedArgument::RowArg(row)) => {
                    pending.push(Task::Row(row));
                    continue;
                }
                Task::Row(row) => {
                    for instance in row
                        .known()
                        .iter()
                        .chain(row.tail().into_iter().flat_map(|tail| tail.lacks()))
                    {
                        let identity = instance.effect();
                        let mut already_seen = false;
                        for retained in &seen_effects {
                            self.type_work.charge(1).map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    span,
                                    "imported effect membership exceeded its type-work budget",
                                )
                            })?;
                            if *retained == identity {
                                already_seen = true;
                                break;
                            }
                        }
                        if !already_seen {
                            self.type_work.charge(1).map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    span,
                                    "imported effect ordering exceeded its type-work budget",
                                )
                            })?;
                            seen_effects.push(identity);
                            let declaration = summary
                                .effect_by_id(identity)
                                .or_else(|| owner.and_then(|owner| owner.effect(identity)))
                                .ok_or_else(|| {
                                    error(
                                        ResolveReason::InternalState,
                                        span,
                                        "an exported scheme references missing effect metadata",
                                    )
                                })?;
                            // Memoize the canonical fact before following operation rows.
                            // Keep transitive signatures on this iterative type frontier.
                            self.retain_imported_effect_fact(declaration, span)?;
                            for operation in &declaration.operations {
                                let start = self.type_work.used();
                                charge_type_cells(&operation.annotation.ty, &mut self.type_work)
                                    .map_err(|()| error(ResolveReason::TypeResourceExhausted, span,
                                        "imported effect signature closure exceeded its work budget"))?;
                                let cells = self.type_work.used().saturating_sub(start);
                                frontier_bound = frontier_bound.checked_add(cells).ok_or_else(|| {
                                    error(ResolveReason::TypeResourceExhausted, span,
                                        "imported effect signature frontier exceeded its storage bound")
                                })?;
                                pending.try_reserve(frontier_bound.saturating_sub(pending.len())).map_err(|_| error(
                                    ResolveReason::TypeResourceExhausted, span,
                                    "imported effect signature frontier could not reserve storage"))?;
                                seen.try_reserve(frontier_bound.saturating_sub(seen.len())).map_err(|_| error(
                                    ResolveReason::TypeResourceExhausted, span,
                                    "imported effect nominal ordering could not reserve storage"))?;
                                seen_effects
                                    .try_reserve(frontier_bound.saturating_sub(seen_effects.len()))
                                    .map_err(|_| {
                                        error(
                                            ResolveReason::TypeResourceExhausted,
                                            span,
                                            "imported effect ordering could not reserve storage",
                                        )
                                    })?;
                                pending.push(Task::Type(&operation.annotation.ty));
                            }
                        }
                        pending.extend(instance.arguments().iter().map(Task::Argument));
                    }
                    continue;
                }
            };
            match ty {
                Type::Qualified(shape, _, _) => {
                    // Summary admission authenticates the support contract and
                    // excludes escaping lexical Scope names. Ordinary nominal
                    // dependencies remain in this qualified value's shape.
                    pending.push(Task::Type(shape));
                }

                Type::Nominal(id) => {
                    // Only capture metadata may mention internal lexical IDs.
                    // Keep traversing its complete types, including embedded
                    // effect instances, but demand no ordinary fact for them.
                    if external_capture_facts && id.is_lexical() {
                        continue;
                    }
                    let mut already_seen = false;
                    for retained in &seen {
                        self.type_work.charge(1).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                span,
                                "imported nominal membership exceeded its type-work budget",
                            )
                        })?;
                        if retained == id {
                            already_seen = true;
                            break;
                        }
                    }
                    if !already_seen {
                        self.type_work.charge(1).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                span,
                                "imported nominal ordering exceeded its type-work budget",
                            )
                        })?;
                        seen.push(*id);
                    }
                }
                Type::Application(function, argument) => {
                    pending.push(Task::Type(argument));
                    pending.push(Task::Type(function));
                }
                Type::Tuple(elements) => pending.push(Task::Sequence(elements.iter())),
                Type::Function(domain, codomain) => {
                    pending.push(Task::Type(codomain));
                    pending.push(Task::Type(domain));
                }
                Type::EffectfulFunction(domain, codomain) => {
                    pending.push(Task::Row(codomain.effects()));
                    pending.push(Task::Type(codomain.value()));
                    pending.push(Task::Type(domain));
                }
                Type::Forall(_, body) => pending.push(Task::Type(body)),
                Type::Bytes
                | Type::String
                | Type::Int
                | Type::Bool
                | Type::Unit
                | Type::Variable(_)
                | Type::Inference(_) => {}
            }
        }
        for id in seen {
            let source = if summary.nominal_fact(id).is_some() {
                summary
            } else {
                owner
                    .and_then(|owner| owner.nominal_summary(id))
                    .unwrap_or(summary)
            };
            if source.nominal_fact(id).is_none() {
                if let Some(private) = owner.and_then(|owner| owner.private_nominal(id)) {
                    self.retain_scheme_nominal_fact(private, span)?;
                    continue;
                }
                // A checked helper's capture types can refer to private facts
                // of other already retained modules. This metadata-only path
                // never adds a source name or admits a constructor family.
                if let Some(graph) = checked_capture_graph {
                    let mut captured = None;
                    for checked in graph {
                        self.type_work.charge(1).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                span,
                                "checked capture owner scan exceeded its work budget",
                            )
                        })?;
                        if checked.module() == id.module() {
                            // The checked lookup reaches the nominal map and
                            // vector twice, the parameter map, and both export
                            // summary lookup alternatives.
                            self.type_work.charge(7).map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    span,
                                    "checked capture nominal lookup exceeded its work budget",
                                )
                            })?;
                            captured = checked.syntax_nominal_fact(id);
                            break;
                        }
                    }
                    if let Some(captured) = captured {
                        let prepared = self
                            .imported
                            .prepare_checked_capture_nominal_merge(
                                crate::resolved::ImportedNominalFactRef {
                                    constructors: &[],
                                    access: ImportedTypeAccess::Hidden,
                                    ..captured
                                },
                                &mut self.type_work,
                                &mut self.constraint_work,
                            )
                            .map_err(|failure| imported_nominal_merge_error(failure, span))?;
                        self.imported
                            .commit_nominal_merge(prepared)
                            .map_err(|failure| imported_nominal_merge_error(failure, span))?;
                        continue;
                    }
                }
            }
            self.retain_scheme_nominal_fact(Self::scheme_nominal_fact(source, id, span)?, span)?;
        }
        Ok(())
    }

    fn scheme_nominal_fact<'a>(
        summary: &'a ExportSummary,
        id: NominalTypeId,
        span: crate::source::Span,
    ) -> Result<crate::resolved::ImportedNominalFactRef<'a>, ResolveError> {
        let exported = summary.nominal_fact(id).ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                span,
                "an exported scheme references missing nominal metadata",
            )
            .with_context(ResolveContext::WorkState {
                part: "export-scheme-nominal",
                problem: "missing",
            })
        })?;
        if matches!(
            exported.declaration_kind,
            ResolvedNominalDeclarationKind::Newtype
                | ResolvedNominalDeclarationKind::ForeignAbstract
        ) && exported.access == ImportedTypeAccess::Opaque
        {
            return summary.canonical_nominal_fact(id).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    span,
                    "an opaque newtype scheme is missing its canonical representation",
                )
                .with_context(ResolveContext::WorkState {
                    part: "opaque-scheme-representation",
                    problem: "missing",
                })
            });
        }
        Ok(exported)
    }

    fn compare_retained_nominal_closure(
        &mut self,
        nominal_identities: &MatchedNominalIdentities,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.compare_retained_nominal_closure_from_owner(nominal_identities, summary, span, None)
    }

    fn compare_retained_nominal_closure_from_owner(
        &mut self,
        nominal_identities: &MatchedNominalIdentities,
        summary: &ExportSummary,
        span: crate::source::Span,
        owner: Option<SyntaxOwnerLookup<'_>>,
    ) -> Result<(), ResolveError> {
        for id in nominal_identities.identities() {
            let existing = self.imported.canonical_nominal_fact(*id).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    span,
                    "an alternate route lost its retained nominal closure",
                )
                .with_context(ResolveContext::WorkState {
                    part: "route-nominal-closure",
                    problem: "missing",
                })
            })?;
            let source = if summary.nominal_fact(*id).is_some() {
                summary
            } else {
                owner
                    .and_then(|owner| owner.nominal_summary(*id))
                    .unwrap_or(summary)
            };
            let candidate = if source.nominal_fact(*id).is_none()
                && let Some(private) = owner.and_then(|owner| owner.private_nominal(*id))
            {
                private
            } else {
                Self::scheme_nominal_fact(source, *id, span)?
            };
            let matches = same_imported_nominal_closure_with_constraint_budget(
                existing,
                candidate,
                &mut self.constraint_work,
            )
            .map_err(|failure| imported_fact_comparison_error(failure, span))?;
            if !matches {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "alternate routes disagree on retained nominal metadata",
                )
                .with_context(ResolveContext::WorkState {
                    part: "alternate-nominal-metadata",
                    problem: "mismatch",
                }));
            }
        }
        Ok(())
    }

    fn retain_scheme_nominal_fact(
        &mut self,
        exported: crate::resolved::ImportedNominalFactRef<'_>,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        let prepared = self
            .imported
            .prepare_nominal_merge(
                crate::resolved::ImportedNominalFactRef {
                    constructors: &[],
                    access: ImportedTypeAccess::Hidden,
                    ..exported
                },
                &mut self.type_work,
                &mut self.constraint_work,
            )
            .map_err(|failure| imported_nominal_merge_error(failure, span))?;
        self.imported
            .commit_nominal_merge(prepared)
            .map_err(|failure| imported_nominal_merge_error(failure, span))
    }

    fn retain_imported_nominal(
        &mut self,
        exported: &ExportedType,
        summary: &ExportSummary,
        display_spelling: Option<&str>,
        span: crate::source::Span,
        retained_constructor_owners: &mut HashSet<NominalTypeId>,
    ) -> Result<(), ResolveError> {
        let candidate = crate::resolved::ImportedNominalFactRef {
            id: exported.id,
            declaration_kind: exported.declaration_kind,
            usage: exported.usage,
            support: exported.support.as_ref(),
            parameter_count: exported.parameter_count,
            constructor_count: exported.constructor_count,
            parameters: &exported.parameters,
            representation: (exported.access == ExportedTypeAccess::Transparent)
                .then_some(exported.representation.as_ref())
                .flatten(),
            representation_provenance: (exported.access == ExportedTypeAccess::Transparent)
                .then_some(exported.representation_provenance.as_ref())
                .flatten(),
            constructors: &exported.constructors,
            access: exported.access.into(),
            display_spelling,
            display_is_private: false,
            origin: &exported.origin,
        };
        if exported.access == ExportedTypeAccess::Transparent {
            self.retain_imported_constructor_family_once_per_route(
                candidate,
                summary,
                span,
                retained_constructor_owners,
            )
        } else {
            let canonical_representation = summary
                .canonical_nominal_fact(exported.id)
                .and_then(|fact| Some((fact.representation?, fact.representation_provenance?)));
            if matches!(
                exported.declaration_kind,
                ResolvedNominalDeclarationKind::Newtype
                    | ResolvedNominalDeclarationKind::ForeignAbstract
            ) && canonical_representation.is_none()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an opaque newtype export is missing its canonical representation",
                )
                .with_context(ResolveContext::WorkState {
                    part: "opaque-export-representation",
                    problem: "missing",
                }));
            }
            if exported.declaration_kind == ResolvedNominalDeclarationKind::Data
                && canonical_representation.is_some()
            {
                return Err(error(
                    ResolveReason::InternalState,
                    span,
                    "an ordinary opaque type cannot retain a canonical representation",
                )
                .with_context(ResolveContext::WorkState {
                    part: "opaque-data-representation",
                    problem: "extra",
                }));
            }
            let candidate = crate::resolved::ImportedNominalFactRef {
                representation: canonical_representation.map(|(representation, _)| representation),
                representation_provenance: canonical_representation
                    .map(|(_, provenance)| provenance),
                ..candidate
            };
            let prepared = self
                .imported
                .prepare_nominal_merge(candidate, &mut self.type_work, &mut self.constraint_work)
                .map_err(|failure| imported_nominal_merge_error(failure, span))?;
            if let Some((representation, provenance)) = canonical_representation {
                self.imported
                    .retain_canonical_representation(
                        exported.id,
                        representation,
                        provenance,
                        &mut self.type_work,
                        &mut self.constraint_work,
                    )
                    .map_err(|failure| imported_nominal_merge_error(failure, span))?;
            }
            self.imported
                .commit_nominal_merge(prepared)
                .map_err(|failure| imported_nominal_merge_error(failure, span))
        }
    }

    #[cfg(test)]
    fn clone_type_variables_for_retention(
        &mut self,
        parameters: &[ResolvedTypeVariable],
        span: crate::source::Span,
        message: &'static str,
    ) -> Result<Box<[ResolvedTypeVariable]>, ResolveError> {
        let mut cloned = ImportedTypeVariableBuffer(Vec::new());
        cloned
            .try_reserve(parameters.len())
            .map_err(|_| error(ResolveReason::TypeResourceExhausted, span, message))?;
        for parameter in parameters {
            cloned.push(self.clone_type_variable_for_retention(parameter, span, message)?);
        }
        Ok(cloned.into_boxed_slice())
    }

    fn clone_global_type_parameters_for_registry(
        &mut self,
        parameters: &[Vec<ResolvedTypeVariable>],
        span: crate::source::Span,
    ) -> Result<Vec<ResolvedTypeVariable>, ResolveError> {
        const MESSAGE: &str = "global type-parameter registry retention exceeded its work budget";
        let retained_count = parameters
            .iter()
            .try_fold(0_usize, |count, parameters| {
                count.checked_add(parameters.len())
            })
            .ok_or_else(|| error(ResolveReason::TypeResourceExhausted, span, MESSAGE))?;
        let mut retained = ImportedTypeVariableBuffer(Vec::new());
        retained
            .try_reserve(retained_count)
            .map_err(|_| error(ResolveReason::TypeResourceExhausted, span, MESSAGE))?;
        for parameter in parameters.iter().flatten() {
            retained.push(self.clone_type_variable_for_retention(parameter, span, MESSAGE)?);
        }
        Ok(retained.into_vec())
    }

    fn retain_imported_constructor_family(
        &mut self,
        owner: crate::resolved::ImportedNominalFactRef<'_>,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        self.retain_imported_constructor_family_from_syntax(owner, summary, span, None)
    }

    fn retain_imported_constructor_family_from_syntax(
        &mut self,
        owner: crate::resolved::ImportedNominalFactRef<'_>,
        summary: &ExportSummary,
        span: crate::source::Span,
        syntax: Option<(&crate::syntax::SyntaxOwnerBindings, SyntaxOwnerLookup<'_>)>,
    ) -> Result<(), ResolveError> {
        let owner_was_retained = self.imported.nominal(owner.id).is_some();
        let validated_owner = self
            .imported
            .validate_nominal_merge_shape(owner, &mut self.constraint_work)
            .map_err(|failure| imported_nominal_merge_error(failure, span))?;
        self.constraint_work
            .charge(owner.constructors.len())
            .map_err(|()| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "constructor-family transaction planning exceeded its constraint-work budget",
                )
            })?;
        let mut constructor_routes = Vec::new();
        constructor_routes
            .try_reserve_exact(owner.constructors.len())
            .map_err(|_| {
                error(
                    ResolveReason::ConstraintResourceExhausted,
                    span,
                    "constructor-family transaction planning could not reserve storage",
                )
            })?;
        let mut nominal_identities = MatchedNominalIdentities::default();
        let mut new_constructor_count = 0_usize;
        for identity in owner.constructors {
            let exported = summary
                .constructor_by_id(*identity)
                .or_else(|| syntax.and_then(|(bindings, _)| bindings.constructor_by_id(*identity)))
                .ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "a transparent type summary lost one of its constructors",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "transparent-constructor",
                        problem: "missing",
                    })
                })?;
            if let Some(existing) = self.imported.constructor(*identity) {
                let matches = same_imported_constructor_fact_observing_nominals_with_budget(
                    existing,
                    exported,
                    &mut self.type_work,
                    &mut self.constraint_work,
                    &mut nominal_identities,
                )
                .map_err(|failure| imported_fact_comparison_error(failure, span))?;
                if !matches {
                    return Err(error(
                        ResolveReason::InternalState,
                        span,
                        "alternate constructor routes disagree on the checked fact",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "alternate-constructor-fact",
                        problem: "mismatch",
                    }));
                }
                constructor_routes.push(ValidatedImportedConstructorRoute {
                    exported,
                    requires_commit: false,
                });
            } else {
                self.collect_exported_constructor_nominal_identities(
                    exported,
                    &mut nominal_identities,
                    span,
                )?;
                new_constructor_count = new_constructor_count.checked_add(1).ok_or_else(|| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "constructor-family staging exceeded its type-work budget",
                    )
                })?;
                constructor_routes.push(ValidatedImportedConstructorRoute {
                    exported,
                    requires_commit: true,
                });
            }
        }

        let mut foreign_validated = Vec::<ValidatedImportedNominalMerge<'_>>::new();
        let mut owner_metadata_observed = false;
        for id in nominal_identities.identities() {
            let candidate = if *id == owner.id && syntax.is_some() {
                owner
            } else {
                let source = if summary.nominal_fact(*id).is_some() {
                    summary
                } else {
                    syntax
                        .and_then(|(_, lookup)| lookup.nominal_summary(*id))
                        .unwrap_or(summary)
                };
                if source.nominal_fact(*id).is_none()
                    && let Some(private) =
                        syntax.and_then(|(_, lookup)| lookup.private_nominal(*id))
                {
                    private
                } else {
                    Self::scheme_nominal_fact(source, *id, span)?
                }
            };
            if *id == owner.id {
                owner_metadata_observed = true;
                if owner_was_retained {
                    self.imported
                        .validate_nominal_merge_metadata(
                            &validated_owner,
                            &mut self.constraint_work,
                        )
                        .map_err(|failure| imported_nominal_merge_error(failure, span))?;
                }
            } else if let Some(existing) = self.imported.canonical_nominal_fact(*id) {
                let matches = same_imported_nominal_closure_with_constraint_budget(
                    existing,
                    candidate,
                    &mut self.constraint_work,
                )
                .map_err(|failure| imported_fact_comparison_error(failure, span))?;
                if !matches {
                    return Err(error(
                        ResolveReason::InternalState,
                        span,
                        "alternate constructor routes disagree on retained nominal metadata",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "constructor-route-nominal",
                        problem: "mismatch",
                    }));
                }
            } else {
                let validated = self
                    .imported
                    .validate_nominal_merge_shape(
                        crate::resolved::ImportedNominalFactRef {
                            constructors: &[],
                            access: ImportedTypeAccess::Hidden,
                            ..candidate
                        },
                        &mut self.constraint_work,
                    )
                    .map_err(|failure| imported_nominal_merge_error(failure, span))?;
                self.constraint_work.charge(1).map_err(|()| {
                    imported_fact_comparison_error(ResolvedBuildFailure::ConstraintResource, span)
                })?;
                foreign_validated.try_reserve(1).map_err(|_| {
                    imported_fact_comparison_error(ResolvedBuildFailure::ConstraintResource, span)
                })?;
                foreign_validated.push(validated);
            }
        }
        if owner_was_retained && !owner_metadata_observed {
            self.imported
                .validate_nominal_merge_metadata(&validated_owner, &mut self.constraint_work)
                .map_err(|failure| imported_nominal_merge_error(failure, span))?;
        }

        let prepared_count = foreign_validated
            .len()
            .checked_add(usize::from(validated_owner.requires_commit()))
            .ok_or_else(|| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "nominal transaction staging exceeded its type-work budget",
                )
            })?;
        let mut retention_work = validated_owner
            .retention_type_work()
            .map_err(|failure| imported_nominal_merge_error(failure, span))?
            .checked_add(prepared_count)
            .and_then(|work| work.checked_add(new_constructor_count))
            .ok_or_else(|| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "constructor-family retention exceeded its type-work budget",
                )
            })?;
        for validated in &foreign_validated {
            retention_work = retention_work
                .checked_add(
                    validated
                        .retention_type_work()
                        .map_err(|failure| imported_nominal_merge_error(failure, span))?,
                )
                .ok_or_else(|| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "nominal-closure retention exceeded its type-work budget",
                    )
                })?;
        }
        for route in &constructor_routes {
            if !route.requires_commit {
                continue;
            }
            let exported = route.exported;
            let constructor_work =
                Self::constructor_payload_retention_type_work(exported.payload.as_ref())
                    .and_then(|work| {
                        work.checked_add(Self::constructor_scheme_retention_type_work(
                            &exported.scheme,
                        )?)
                        .and_then(|work| work.checked_add(2)) // record plus original reference
                        .ok_or(())
                    })
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "constructor fact retention exceeded its type-work budget",
                        )
                    })?;
            retention_work = retention_work
                .checked_add(constructor_work)
                .ok_or_else(|| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "constructor-family retention exceeded its type-work budget",
                    )
                })?;
        }
        self.type_work.charge(retention_work).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                span,
                "constructor-family retention exceeded its type-work budget",
            )
        })?;

        let mut prepared_nominals = Vec::new();
        prepared_nominals
            .try_reserve_exact(prepared_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "nominal transaction staging could not reserve storage",
                )
            })?;
        if validated_owner.requires_commit() {
            prepared_nominals.push(
                self.imported
                    .materialize_nominal_merge_after_precharge(validated_owner)
                    .map_err(|failure| imported_nominal_merge_error(failure, span))?,
            );
        }
        for validated in foreign_validated {
            prepared_nominals.push(
                self.imported
                    .materialize_nominal_merge_after_precharge(validated)
                    .map_err(|failure| imported_nominal_merge_error(failure, span))?,
            );
        }

        let mut staged_constructors = ImportedConstructorFactBuffer(Vec::new());
        staged_constructors
            .try_reserve(new_constructor_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "constructor transaction staging could not reserve storage",
                )
            })?;
        for route in &constructor_routes {
            if !route.requires_commit {
                continue;
            }
            let exported = route.exported;
            let mut unbounded = TypeWorkBudget::unbounded();
            let payload = exported
                .payload
                .as_ref()
                .map(|payload| {
                    Self::clone_imported_payload_with_budget(payload, span, &mut unbounded)
                })
                .transpose()?;
            let scheme = exported
                .scheme
                .clone_with_budget(&mut unbounded)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "imported constructor scheme retention could not reserve storage",
                    )
                })?;
            let original = exported
                .original
                .as_ref()
                .ok_or_else(|| {
                    imported_fact_comparison_error(ResolvedBuildFailure::InvalidState, span)
                })?
                .retain(&mut TypeWorkBudget::with_limit(1))
                .map_err(|failure| imported_fact_comparison_error(failure, span))?;
            let origin = crate::resolved::clone_effect_origin_with_budget(
                &exported.origin,
                &mut self.type_work,
            )
            .map_err(|()| {
                imported_fact_comparison_error(ResolvedBuildFailure::TypeResource, span)
            })?;
            staged_constructors.push(ImportedConstructorFact {
                original: Some(original),
                id: exported.id,
                spelling: Self::clone_imported_string_after_precharge(&exported.spelling, span)?,
                payload: payload.map(IterativeTypeOwner::into_inner),
                scheme,
                origin,
            });
        }

        self.imported
            .reserve_prepared_nominal_merges(&prepared_nominals)
            .map_err(|failure| imported_nominal_merge_error(failure, span))?;
        self.imported
            .reserve_constructor_inserts(new_constructor_count)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "constructor transaction publication could not reserve storage",
                )
            })?;
        self.imported
            .commit_prepared_nominal_merges(&mut prepared_nominals);
        self.imported
            .commit_constructor_inserts(staged_constructors.into_vec());
        if summary.has_effect_facts() {
            for route in &constructor_routes {
                let exported = route.exported;
                if let Some(payload) = &exported.payload {
                    self.retain_type_nominals_with(
                        payload,
                        summary,
                        span,
                        false,
                        syntax.map(|(_, lookup)| lookup),
                    )?;
                }
                self.retain_scheme_nominals_from_owner(
                    &exported.scheme,
                    summary,
                    span,
                    syntax.map(|(_, lookup)| lookup),
                )?;
            }
        }
        Ok(())
    }

    fn retain_imported_constructor_family_once_per_route(
        &mut self,
        owner: crate::resolved::ImportedNominalFactRef<'_>,
        summary: &ExportSummary,
        span: crate::source::Span,
        retained_constructor_owners: &mut HashSet<NominalTypeId>,
    ) -> Result<(), ResolveError> {
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "constructor-family route lookup exceeded its constraint-work budget",
            )
        })?;
        if retained_constructor_owners.contains(&owner.id) {
            return Ok(());
        }
        self.constraint_work.charge(1).map_err(|()| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "constructor-family route retention exceeded its constraint-work budget",
            )
        })?;
        retained_constructor_owners.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::ConstraintResourceExhausted,
                span,
                "constructor-family route retention could not reserve storage",
            )
        })?;
        self.retain_imported_constructor_family(owner, summary, span)?;
        let inserted = retained_constructor_owners.insert(owner.id);
        debug_assert!(inserted);
        Ok(())
    }

    fn retain_imported_constructor_once_per_route(
        &mut self,
        exported: &ExportedConstructor,
        summary: &ExportSummary,
        span: crate::source::Span,
        retained_constructor_owners: &mut HashSet<NominalTypeId>,
    ) -> Result<(), ResolveError> {
        let owner = summary.nominal_fact(exported.id.owner()).ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                span,
                "an exported constructor references missing owner metadata",
            )
            .with_context(ResolveContext::WorkState {
                part: "constructor-owner-metadata",
                problem: "missing",
            })
        })?;
        self.retain_imported_constructor_family_once_per_route(
            owner,
            summary,
            span,
            retained_constructor_owners,
        )
    }

    #[cfg(test)]
    fn retain_imported_constructor(
        &mut self,
        exported: &ExportedConstructor,
        summary: &ExportSummary,
        span: crate::source::Span,
    ) -> Result<(), ResolveError> {
        let owner = summary.nominal_fact(exported.id.owner()).ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                span,
                "an exported constructor references missing owner metadata",
            )
            .with_context(ResolveContext::WorkState {
                part: "constructor-owner-metadata",
                problem: "missing",
            })
        })?;
        self.retain_imported_constructor_family(owner, summary, span)
    }

    fn file_name_is_bound(&self, spelling: &str) -> bool {
        self.module_aliases.contains_key(spelling)
            || self.type_names.contains_key(spelling)
            || self.interface_names.contains_key(spelling)
            || self.constructor_names.contains_key(spelling)
            || self.method_names.contains_key(spelling)
            || self
                .scopes
                .first()
                .is_some_and(|scope| scope.contains_key(&(spelling.to_owned(), 0)))
    }

    fn expression_name_is_bound(&self, spelling: &str) -> bool {
        self.module_aliases.contains_key(spelling)
            || self.constructor_names.contains_key(spelling)
            || self.method_names.contains_key(spelling)
            || self
                .scopes
                .first()
                .is_some_and(|scope| scope.contains_key(&(spelling.to_owned(), 0)))
    }

    fn imported_namespace(
        &self,
        reference: &SurfaceReference,
    ) -> Result<Option<&ImportedNamespaces>, ResolveError> {
        let SurfaceReference::Qualified(qualified) = reference else {
            return Ok(None);
        };
        self.module_aliases
            .get(&qualified.qualifier.text)
            .map(Some)
            .ok_or_else(|| {
                lookup_error(
                    ResolveContext::MissingModuleAlias,
                    qualified.qualifier.span,
                    &qualified.qualifier.text,
                    "this module alias is not bound",
                )
                .with_name(&qualified.qualifier, &self.diagnostic_frames)
            })
    }

    fn nominal_reference(
        &mut self,
        reference: &SurfaceReference,
    ) -> Result<ImportedNominalName, ResolveError> {
        if let SurfaceReference::Qualified(name) = reference
            && name.qualifier.introduction != 0
            && !self.is_current_caller_quote(&name.qualifier)?
        {
            self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Type)?;
            return self
                .syntax_qualified_nominals
                .get(&(
                    name.qualifier.text.clone(),
                    name.member.text.clone(),
                    name.qualifier.introduction,
                ))
                .copied()
                .map(|id| ImportedNominalName { id })
                .ok_or_else(|| {
                    contextual_unknown_name(
                        ResolveReason::UnknownType,
                        ResolveContext::Type,
                        name.span,
                        "this qualified nominal type is not available in the syntax context",
                        &name.member,
                        &self.diagnostic_frames,
                        &mut self.type_work,
                    )
                });
        }
        if let Some(namespace) = self.imported_namespace(reference)? {
            if namespace.interfaces.contains_key(&reference.member().text) {
                return Err(
                    type_kind_error(reference.member().span, &reference.member().text)
                        .with_name(reference.member(), &self.diagnostic_frames),
                );
            }
            return namespace
                .nominals
                .get(&reference.member().text)
                .copied()
                .ok_or_else(|| {
                    withheld_export_error(
                        reference.member().span,
                        &reference.member().text,
                        namespace
                            .withheld
                            .get(&(reference.member().text.clone(), WithheldNamespace::Nominal))
                            .copied(),
                    )
                    .with_name(reference.member(), &self.diagnostic_frames)
                });
        }
        let name = reference.member();
        if let Some(id) = charged_lexical_scope_lookup(
            &self.lexical_nominal_scopes,
            name,
            &mut self.type_work,
            "lexical nominal lookup exceeded its type-work budget",
        )? {
            return Ok(ImportedNominalName { id });
        }
        if name.introduction != 0 && !self.is_current_caller_quote(name)? {
            self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Type)?;
            return self
                .syntax_nominals
                .get(&(name.text.clone(), name.introduction))
                .copied()
                .map(|id| ImportedNominalName { id })
                .ok_or_else(|| {
                    contextual_unknown_name(
                        ResolveReason::UnknownType,
                        ResolveContext::Type,
                        name.span,
                        "this nominal type is not declared in the syntax context",
                        name,
                        &self.diagnostic_frames,
                        &mut self.type_work,
                    )
                });
        }
        if self.interface_names.contains_key(&name.text) {
            return Err(
                type_kind_error(name.span, &name.text).with_name(name, &self.diagnostic_frames)
            );
        }
        let id = self.type_names.get(&name.text).copied().ok_or_else(|| {
            if let Some(withheld) = self
                .targeted_withheld
                .get(&(name.text.clone(), WithheldNamespace::Nominal))
                .copied()
            {
                return withheld_export_error(name.span, &name.text, Some(withheld))
                    .with_name(name, &self.diagnostic_frames);
            }
            let mut diagnostic = Diagnostic::new(
                ResolveReason::UnknownType,
                SourceLabel::new(name.span, "this nominal type is not declared"),
            );
            diagnostic.found = Some(name.text.clone());
            ResolveError::new(diagnostic, Some(ResolveContext::Type))
                .with_name(name, &self.diagnostic_frames)
        })?;
        Ok(ImportedNominalName { id })
    }

    fn interface_reference(
        &mut self,
        reference: &SurfaceReference,
    ) -> Result<ResolvedInterfaceOccurrence, ResolveError> {
        let member = reference.member();
        let context = reference.qualifier().unwrap_or(member);
        if context.introduction != 0 && !self.is_current_caller_quote(context)? {
            self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Interface)?;
            let id = match reference {
                SurfaceReference::Unqualified(_) => self
                    .syntax_interfaces
                    .get(&(member.text.clone(), member.introduction))
                    .copied(),
                SurfaceReference::Qualified(qualified) => self
                    .syntax_qualified_interfaces
                    .get(&(
                        qualified.qualifier.text.clone(),
                        member.text.clone(),
                        qualified.qualifier.introduction,
                    ))
                    .copied(),
            }
            .ok_or_else(|| {
                unknown_interface_error(member.span, &member.text)
                    .with_name(member, &self.diagnostic_frames)
            })?;
            return Ok(ResolvedInterfaceOccurrence {
                id,
                spelling: member.text.clone(),
                origin: Origin::Source(reference.span()),
            });
        }
        if let Some(namespace) = self.imported_namespace(reference)? {
            if let Some(id) = namespace.interfaces.get(&member.text).copied() {
                return Ok(ResolvedInterfaceOccurrence {
                    id,
                    spelling: member.text.clone(),
                    origin: Origin::Source(reference.span()),
                });
            }
            if namespace.nominals.contains_key(&member.text)
                || namespace.constructors.contains_key(&member.text)
                || namespace.terms.contains_key(&member.text)
            {
                return Err(interface_kind_error(member.span, &member.text)
                    .with_name(member, &self.diagnostic_frames));
            }
            return Err(withheld_export_error(
                member.span,
                &member.text,
                namespace
                    .withheld
                    .get(&(member.text.clone(), WithheldNamespace::Nominal))
                    .copied(),
            )
            .with_name(member, &self.diagnostic_frames));
        }
        if let Some(id) = self.interface_names.get(&member.text).copied() {
            return Ok(ResolvedInterfaceOccurrence {
                id,
                spelling: member.text.clone(),
                origin: Origin::Source(reference.span()),
            });
        }
        let bound_as_type = if self.file_name_is_bound(&member.text) {
            true
        } else if member.introduction == 0 {
            self.contextual_type_variable(member).is_some()
        } else {
            let message = "caller quote interface type-scope lookup exceeded its type-work budget";
            self.type_work
                .charge(member.text.len())
                .map_err(|()| error(ResolveReason::TypeResourceExhausted, member.span, message))?;
            let key = (
                try_clone_resolution_string(&member.text, member.span, message)?,
                member.introduction,
            );
            let mut found = false;
            for scope in self.syntax_type_scopes.iter().rev() {
                // Pay for the reached hash, comparison, and scope visit first.
                self.type_work
                    .charge(member.text.len().saturating_mul(2).saturating_add(1))
                    .map_err(|()| {
                        error(ResolveReason::TypeResourceExhausted, member.span, message)
                    })?;
                if scope.contains_key(&key) {
                    found = true;
                    break;
                }
            }
            found
        };
        if bound_as_type {
            return Err(interface_kind_error(member.span, &member.text)
                .with_name(member, &self.diagnostic_frames));
        }
        if let Some(withheld) = self
            .targeted_withheld
            .get(&(member.text.clone(), WithheldNamespace::Nominal))
            .copied()
        {
            return Err(
                withheld_export_error(member.span, &member.text, Some(withheld))
                    .with_name(member, &self.diagnostic_frames),
            );
        }
        Err(unknown_interface_error(member.span, &member.text)
            .with_name(member, &self.diagnostic_frames))
    }

    fn effect_reference(&mut self, reference: &SurfaceReference) -> Result<EffectId, ResolveError> {
        let member = reference.member();
        let context = reference.qualifier().unwrap_or(member);
        if context.introduction != 0 && !self.is_current_caller_quote(context)? {
            self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Effect)?;
            return match reference {
                SurfaceReference::Unqualified(_) => self
                    .syntax_effects
                    .get(&(member.text.clone(), member.introduction))
                    .copied(),
                SurfaceReference::Qualified(qualified) => self
                    .syntax_qualified_effects
                    .get(&(
                        qualified.qualifier.text.clone(),
                        member.text.clone(),
                        qualified.qualifier.introduction,
                    ))
                    .copied(),
            }
            .ok_or_else(|| {
                lookup_error(
                    ResolveContext::Effect,
                    member.span,
                    &member.text,
                    "this effect is not declared in the syntax context",
                )
                .with_name(member, &self.diagnostic_frames)
            });
        }
        if let Some(namespace) = self.imported_namespace(reference)? {
            if let Some(id) = namespace.effects.get(&member.text).copied() {
                return Ok(id);
            }
            if namespace.nominals.contains_key(&member.text)
                || namespace.interfaces.contains_key(&member.text)
            {
                return Err(effect_kind_error(member.span, &member.text)
                    .with_name(member, &self.diagnostic_frames));
            }
            return Err(lookup_error(
                ResolveContext::ExportedEffect,
                member.span,
                &member.text,
                "this effect is not exported by the selected module",
            )
            .with_name(member, &self.diagnostic_frames));
        }
        if let Some(id) = self.effect_names.get(&member.text).copied() {
            return Ok(id);
        }
        if self.type_names.contains_key(&member.text)
            || self.interface_names.contains_key(&member.text)
        {
            return Err(effect_kind_error(member.span, &member.text)
                .with_name(member, &self.diagnostic_frames));
        }
        Err(lookup_error(
            ResolveContext::Effect,
            member.span,
            &member.text,
            "this effect is not declared",
        )
        .with_name(member, &self.diagnostic_frames))
    }

    fn retain_written_effect_arity(
        &mut self,
        effect: EffectId,
        owner: Span,
        application: Span,
        supplied: usize,
        first_argument_root: Option<usize>,
    ) -> Result<(), ResolveError> {
        self.type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                application,
                "written effect-header lookup exceeded its type-work budget",
            )
        })?;
        let header = if effect.module() == self.module {
            self.local_effect_headers
                .get(effect.declaration() as usize)
                .copied()
        } else {
            self.imported
                .effect(effect)
                .map(|declaration| (declaration.parameters.len(), declaration.span))
        };
        let Some((expected, declaration)) = header else {
            return Ok(());
        };
        if expected == supplied {
            return Ok(());
        }
        self.type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                application,
                "written effect-arity origin exceeded its type-work budget",
            )
        })?;
        self.written_effect_arities.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                application,
                "written effect-arity origin could not reserve storage",
            )
        })?;
        self.written_effect_arities.push(WrittenEffectArity {
            effect,
            owner,
            application,
            declaration,
            expected,
            supplied,
            first_argument_root,
        });
        Ok(())
    }

    #[allow(clippy::type_complexity)]
    fn resolve_effect_row(
        &mut self,
        row: &crate::surface::SurfaceEffectRow,
        owner: Span,
    ) -> Result<(EffectRow, Box<[ResolvedTypeProvenance]>, Box<[usize]>), ResolveError> {
        let argument_count = row.effects.iter().try_fold(0usize, |count, instance| {
            count.checked_add(instance.arguments.len())
        });
        let argument_count = argument_count.ok_or_else(|| {
            error(
                ResolveReason::TypeResourceExhausted,
                row.span,
                "effect-argument provenance exceeded its type-work budget",
            )
        })?;
        self.type_work.charge(argument_count).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                row.span,
                "effect-argument provenance exceeded its type-work budget",
            )
        })?;
        let mut argument_provenance = Vec::new();
        argument_provenance
            .try_reserve_exact(argument_count)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    row.span,
                    "effect-argument provenance could not reserve storage",
                )
            })?;
        self.type_work.charge(row.effects.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                row.span,
                "effect-row storage exceeded its type-work budget",
            )
        })?;
        let mut resolved_instances = Vec::new();
        resolved_instances
            .try_reserve_exact(row.effects.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    row.span,
                    "effect-row storage exceeded its type-work budget",
                )
            })?;
        for written in &row.effects {
            let effect = self.effect_reference(&written.effect)?;
            self.type_work
                .charge(written.arguments.len().checked_mul(2).ok_or_else(|| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        written.span,
                        "effect-argument storage exceeded its type-work budget",
                    )
                })?)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        written.span,
                        "effect-argument storage exceeded its type-work budget",
                    )
                })?;
            let mut arguments = Vec::new();
            let mut roots = Vec::new();
            arguments
                .try_reserve_exact(written.arguments.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        written.span,
                        "effect-argument storage exceeded its type-work budget",
                    )
                })?;
            roots
                .try_reserve_exact(written.arguments.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        written.span,
                        "effect-argument provenance could not reserve storage",
                    )
                })?;
            for argument in &written.arguments {
                let crate::resolved::ResolvedOwnerArgument { ty, provenance, .. } =
                    self.resolve_owner_argument(argument)?;
                roots.push(argument_provenance.len());
                argument_provenance.push(provenance);
                arguments.push(crate::types::IterativeArgumentOwner::new(ty));
            }
            let mut retained = Vec::new();
            retained.try_reserve_exact(arguments.len()).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    written.span,
                    "effect argument retention could not reserve storage",
                )
            })?;
            for argument in arguments {
                retained.push(argument.into_inner());
            }
            self.retain_written_effect_arity(
                effect,
                owner,
                written.span,
                retained.len(),
                roots.first().copied(),
            )?;
            let instance = EffectInstance::new_kinded(effect, retained.into_boxed_slice());
            resolved_instances.push((instance, written.span, roots.into_boxed_slice()));
        }
        let tail = row
            .tail
            .as_ref()
            .map(|tail| {
                self.type_scopes
                    .iter()
                    .rev()
                    .find_map(|scope| scope.get(&tail.text))
                    .copied()
                    .map(EffectRowVariable::rigid)
                    .ok_or_else(|| {
                        lookup_error(
                            ResolveContext::EffectRowParameter,
                            tail.span,
                            &tail.text,
                            "this effect-row tail parameter is not declared",
                        )
                        .with_name(tail, &self.diagnostic_frames)
                    })
            })
            .transpose()?;
        let (row, roots) = build_source_effect_row_with_provenance(
            resolved_instances,
            tail,
            row.span,
            &mut self.type_work,
        )?;
        Ok((row, argument_provenance.into_boxed_slice(), roots))
    }

    fn resolve_requirements(
        &mut self,
        owner: RequirementOwner,
        requirements: &[SurfaceRequirement],
    ) -> Result<Box<[ResolvedRequirement]>, ResolveError> {
        let Some(first) = requirements.first() else {
            return Ok(Box::new([]));
        };
        let mut resolved = ResolvedRequirementBuffer(Vec::new());
        resolved.0.try_reserve(requirements.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                first.span,
                "requirement storage exceeded its work budget",
            )
        })?;
        for (index, requirement) in requirements.iter().enumerate() {
            let index = u32::try_from(index).map_err(|_| {
                error(
                    ResolveReason::InternalState,
                    requirement.span,
                    "the declaration contains too many interface requirements",
                )
                .with_context(ResolveContext::IdentityExhaustion(
                    ResolveIdentitySpace::Requirement,
                ))
            })?;
            let application = self.resolve_interface_application(requirement)?;
            resolved.0.push(ResolvedRequirement {
                id: RequirementId::new(owner, index),
                application,
            });
        }
        Ok(resolved.into_boxed_slice())
    }

    fn resolve_interface_application(
        &mut self,
        application: &SurfaceInterfaceApplication,
    ) -> Result<ResolvedInterfaceApplication, ResolveError> {
        let interface = self.interface_reference(&application.interface)?;
        if application.arguments.is_empty() {
            return Err(error(
                ResolveReason::InternalState,
                application.span,
                "the projected interface argument vector is empty",
            )
            .with_context(ResolveContext::WorkState {
                part: "interface-arguments",
                problem: "empty",
            }));
        }
        let mut arguments = ResolvedOwnerOccurrenceBuffer(Vec::new());
        arguments
            .0
            .try_reserve_exact(application.arguments.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    application.span,
                    "interface argument storage could not be reserved",
                )
            })?;
        for argument in &application.arguments {
            arguments.0.push(self.resolve_owner_argument(argument)?);
        }
        Ok(ResolvedInterfaceApplication {
            interface,
            arguments: arguments.into_vec().into_boxed_slice(),
            span: application.span,
        })
    }

    fn resolve_interface_determination(
        &mut self,
        determination: &SurfaceInterfaceDetermination,
        parameters: &[ResolvedTypeVariable],
    ) -> Result<ResolvedInterfaceDetermination, ResolveError> {
        self.type_work.charge(parameters.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                determination.span,
                "interface determination parameter indexing exceeded its type-work budget",
            )
        })?;

        let mut identities = HashMap::new();
        identities.try_reserve(parameters.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                determination.span,
                "interface determination identity storage could not be reserved",
            )
        })?;
        for parameter in parameters {
            identities.insert(parameter.spelling.as_str(), parameter.id);
        }

        let mut resolve_side = |side: &crate::surface::SurfaceDeterminationSide| {
            let mut resolved = ResolvedDeterminationParameterBuffer(Vec::new());
            resolved
                .0
                .try_reserve_exact(side.parameters.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        side.span,
                        "interface determination side storage could not be reserved",
                    )
                })?;
            for name in &side.parameters {
                self.type_work.charge(1).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        name.span,
                        "interface determination lookup exceeded its type-work budget",
                    )
                })?;
                let id = identities
                    .get(name.text.as_str())
                    .copied()
                    .ok_or_else(|| unknown_determination_parameter_error(name))?;
                self.type_work.charge(1).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        name.span,
                        "interface determination occurrence retention exceeded its type-work budget",
                    )
                })?;
                resolved.0.push(ResolvedDeterminationParameter {
                    id,
                    spelling: try_clone_resolution_string(
                        &name.text,
                        name.span,
                        "interface determination spelling could not be retained",
                    )?,
                    origin: Origin::Source(name.span),
                });
            }
            Ok::<_, ResolveError>(resolved)
        };

        let determinant = resolve_side(&determination.determinant)?;
        let dependent = resolve_side(&determination.dependent)?;
        Ok(ResolvedInterfaceDetermination {
            determinant: ResolvedDeterminationSide {
                parameters: determinant.into_boxed_slice(),
                span: determination.determinant.span,
            },
            dependent: ResolvedDeterminationSide {
                parameters: dependent.into_boxed_slice(),
                span: determination.dependent.span,
            },
            span: determination.span,
        })
    }

    fn constructor_reference(
        &mut self,
        reference: &SurfaceReference,
    ) -> Result<ConstructorId, ResolveError> {
        let member = reference.member();
        if let SurfaceReference::Qualified(name) = reference
            && name.qualifier.introduction != 0
            && !self.is_current_caller_quote(&name.qualifier)?
        {
            self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Term)?;
            let selected = self
                .syntax_qualified_constructors
                .get(&(
                    name.qualifier.text.clone(),
                    member.text.clone(),
                    name.qualifier.introduction,
                ))
                .copied();
            return selected.ok_or_else(|| {
                contextual_unknown_name(
                    ResolveReason::UnknownConstructor,
                    ResolveContext::Constructor,
                    member.span,
                    "this constructor is not exported through the syntax owner's alias",
                    member,
                    &self.diagnostic_frames,
                    &mut self.type_work,
                )
            });
        }
        let mut checked_contextual_lexical = false;
        if matches!(reference, SurfaceReference::Unqualified(_)) && member.introduction != 0 {
            if let Some(id) = charged_lexical_scope_lookup(
                &self.lexical_constructor_scopes,
                member,
                &mut self.type_work,
                "lexical constructor lookup exceeded its type-work budget",
            )? {
                return Ok(id);
            }
            if !self.is_current_caller_quote(member)? {
                self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Term)?;
                return self
                    .syntax_constructors
                    .get(&(member.text.clone(), member.introduction))
                    .copied()
                    .ok_or_else(|| {
                        contextual_unknown_name(
                            ResolveReason::UnknownConstructor,
                            ResolveContext::Constructor,
                            member.span,
                            "this constructor is not declared in the syntax owner",
                            member,
                            &self.diagnostic_frames,
                            &mut self.type_work,
                        )
                    });
            }
            checked_contextual_lexical = true;
        }
        if let Some(namespace) = self.imported_namespace(reference)? {
            return namespace
                .constructors
                .get(&reference.member().text)
                .copied()
                .ok_or_else(|| {
                    withheld_export_error(
                        reference.member().span,
                        &reference.member().text,
                        namespace
                            .withheld
                            .get(&(
                                reference.member().text.clone(),
                                WithheldNamespace::Constructor,
                            ))
                            .copied(),
                    )
                    .with_name(reference.member(), &self.diagnostic_frames)
                });
        }
        let lexical = if checked_contextual_lexical {
            None
        } else {
            charged_lexical_scope_lookup(
                &self.lexical_constructor_scopes,
                reference.member(),
                &mut self.type_work,
                "lexical constructor lookup exceeded its type-work budget",
            )?
        };
        if let Some(constructor) = lexical.or_else(|| {
            self.constructor_names
                .get(&reference.member().text)
                .copied()
        }) {
            return Ok(constructor);
        }
        if let Some(kind) = self
            .targeted_withheld
            .get(&(
                reference.member().text.clone(),
                WithheldNamespace::Constructor,
            ))
            .copied()
        {
            return Err(withheld_export_error(
                reference.member().span,
                &reference.member().text,
                Some(kind),
            )
            .with_name(reference.member(), &self.diagnostic_frames));
        }
        let mut diagnostic = Diagnostic::new(
            ResolveReason::UnknownConstructor,
            SourceLabel::new(reference.member().span, "this constructor is not declared"),
        );
        diagnostic.found = Some(reference.member().text.clone());
        Err(
            ResolveError::new(diagnostic, Some(ResolveContext::Constructor))
                .with_name(reference.member(), &self.diagnostic_frames),
        )
    }

    fn allocate_global_binder(
        &mut self,
        definition: &SurfaceDefinition,
    ) -> Result<Binder, ResolveError> {
        let global_name = match &definition.kind {
            SurfaceDefinitionKind::Equational(equational) => {
                if equational.equations.is_empty() {
                    return Err(error(
                        ResolveReason::InternalState,
                        definition.span,
                        "the equational definition has no clause",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "definition-clause",
                        problem: "missing",
                    }));
                }
                for equation in &equational.equations {
                    if equational.interface.name.text != equation.name.text {
                        let mut diagnostic = Diagnostic::new(
                            ResolveReason::EquationNameMismatch,
                            SourceLabel::new(
                                equation.name.span,
                                "this equation name does not match its interface",
                            ),
                        );
                        diagnostic.related.push(SourceLabel::new(
                            equational.interface.name.span,
                            "the external interface declares this name",
                        ));
                        diagnostic.expected = Some(equational.interface.name.text.clone());
                        diagnostic.found = Some(equation.name.text.clone());
                        diagnostic.help = Some(format!(
                            "rename the equation head to `{}`",
                            equational.interface.name.text
                        ));
                        return Err(diagnostic.into());
                    }
                }
                &equational.interface.name
            }
            SurfaceDefinitionKind::InlineOperational(operational) => &operational.header.name,
        };
        let requirement_count = match &definition.kind {
            SurfaceDefinitionKind::Equational(global) => global.interface.requirements.len(),
            SurfaceDefinitionKind::InlineOperational(global) => global.header.requirements.len(),
        };
        let mut binder = self.allocate_global_name(
            &global_name.text,
            global_name.span,
            definition.span,
            requirement_count,
        )?;
        if global_name.introduction != 0 {
            let invocation = global_name.introduced_at.ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    global_name.span,
                    "introduced binder has no invocation origin",
                )
            })?;
            binder.origin = Origin::Expansion {
                invocation,
                definition: global_name.span,
            };
        }
        Ok(binder)
    }

    fn allocate_global_name(
        &mut self,
        global_name: &str,
        global_name_span: Span,
        definition_span: Span,
        requirement_count: usize,
    ) -> Result<Binder, ResolveError> {
        self.check_global_name(global_name, global_name_span)?;
        let global = self.allocate_binder(global_name, global_name_span)?;
        self.global_requirement_counts
            .insert(global.id, requirement_count);
        let Some(file_scope) = self.scopes.first_mut() else {
            return Err(error(
                ResolveReason::InternalState,
                definition_span,
                "the resolver lost the file scope",
            )
            .with_context(ResolveContext::MissingFileScope));
        };
        file_scope.insert(
            (global.spelling.clone(), 0),
            ResolvedTermBinding::local(ResolvedTermName::Global(global.id)),
        );
        self.globals.insert(
            global_name.to_owned(),
            GlobalFact {
                name_span: global_name_span,
                definition_span,
            },
        );
        Ok(global)
    }

    fn check_global_name(
        &self,
        global_name: &str,
        global_name_span: Span,
    ) -> Result<(), ResolveError> {
        if let Some(first) = self.globals.get(global_name) {
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateGlobal,
                SourceLabel::new(global_name_span, "this global name is already defined"),
            );
            diagnostic.related.push(SourceLabel::new(
                first.name_span,
                "the first global name is here",
            ));
            diagnostic.related.push(SourceLabel::new(
                first.definition_span,
                "the first complete definition is here",
            ));
            diagnostic.found = Some(global_name.to_owned());
            return Err(diagnostic.into());
        }
        if self.expression_name_is_bound(global_name) {
            return Err(import_conflict(global_name_span, global_name));
        }
        Ok(())
    }

    fn prepare_declaration_setup(
        &mut self,
        surface: &SurfaceModule,
        loaded: DeclarationEffectOwner<'_>,
    ) -> Result<PreparedDeclarationSetup, ResolveError> {
        let nominal_identities = self.install_nominal_identities(&surface.type_declarations)?;
        let interface_identities = self.install_interface_identities(&surface.interfaces)?;
        let effect_sources = self.effect_sources(surface)?;
        match loaded {
            DeclarationEffectOwner::Admitted { loaded, retained } => {
                if loaded.id() != self.module || !std::ptr::eq(loaded.surface(), surface) {
                    return Err(error(
                        ResolveReason::InternalState,
                        surface.span,
                        "effect syntax source does not match the admitted module",
                    ));
                }
                *retained = Some(
                    crate::core::validate::AdmittedEffectCoordinates::from_admitted(
                        loaded,
                        &effect_sources,
                        &mut self.type_work,
                    )
                    .map_err(|failure| {
                        error(
                            if failure.reason() == crate::core::ValidationReason::Resource {
                                ResolveReason::TypeResourceExhausted
                            } else {
                                ResolveReason::InternalState
                            },
                            surface.span,
                            "effect syntax provenance could not be prepared",
                        )
                    })?,
                );
            }
            #[cfg(test)]
            DeclarationEffectOwner::Synthetic => {}
        }
        let effect_identities = self.install_effect_identities(&effect_sources)?;

        let mut nominal_type_parameters = Vec::new();
        nominal_type_parameters
            .try_reserve_exact(surface.type_declarations.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "nominal type-parameter preparation storage could not be reserved",
                )
            })?;
        let mut interface_type_parameters = Vec::new();
        interface_type_parameters
            .try_reserve_exact(surface.interfaces.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "interface type-parameter preparation storage could not be reserved",
                )
            })?;
        let mut global_type_parameters = Vec::new();
        global_type_parameters
            .try_reserve_exact(surface.definitions.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "global type-parameter preparation storage could not be reserved",
                )
            })?;
        let mut effect_type_parameters = Vec::new();
        effect_type_parameters
            .try_reserve_exact(effect_sources.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "effect type-parameter preparation storage could not be reserved",
                )
            })?;
        let mut pending_implementations = Vec::new();
        pending_implementations
            .try_reserve_exact(surface.implementations.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "implementation type-parameter preparation storage could not be reserved",
                )
            })?;

        let mut foreign_callable_parameters = Vec::new();
        let mut next_foreign_library = 0;
        for declaration in &surface.declaration_order {
            match *declaration {
                SurfaceDeclarationIndex::ForeignLibrary(index) => {
                    let library = surface.foreign_libraries.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid foreign library index",
                        )
                    })?;
                    if index != next_foreign_library {
                        return Err(error(
                            ResolveReason::InternalState,
                            library.span,
                            "the surface declaration order repeats, skips or reorders a foreign library",
                        ));
                    }
                    self.type_work.charge(library.members.len()).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            library.span,
                            "foreign parameter-source classification exceeded its work budget",
                        )
                    })?;
                    for member in &library.members {
                        if let crate::surface::SurfaceForeignMember::Symbol(symbol) = member {
                            effect_type_parameters.push(self.allocate_effect_type_parameters(
                                &EffectSource::Foreign {
                                    public: library.public,
                                    symbol,
                                },
                            )?);
                            if symbol.callable.is_some() {
                                self.type_work.charge(1).map_err(|()| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        symbol.span,
                                        "foreign callable parameter work exhausted",
                                    )
                                })?;
                                foreign_callable_parameters.try_reserve(1).map_err(|_| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        symbol.span,
                                        "foreign callable parameter storage exhausted",
                                    )
                                })?;
                                foreign_callable_parameters.push(
                                    self.allocate_effect_type_parameters(&EffectSource::Foreign {
                                        public: library.public,
                                        symbol,
                                    })?,
                                );
                            }
                        }
                    }
                    next_foreign_library += 1;
                }

                SurfaceDeclarationIndex::Type(index) => {
                    let source = surface.type_declarations.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid type index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "nominal",
                            problem: "invalid-index",
                        })
                    })?;
                    if index < nominal_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order repeats or reorders a nominal declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "nominal", problem: "repeated-or-reordered" }));
                    }
                    if index > nominal_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order skips or reorders a nominal declaration",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "nominal",
                            problem: "skipped-or-reordered",
                        }));
                    }
                    let identity = nominal_identities.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            source.span,
                            "the resolver lost a nominal declaration identity",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "nominal-identity",
                            problem: "missing",
                        })
                    })?;
                    nominal_type_parameters
                        .push((identity.id, self.allocate_nominal_type_parameters(source)?));
                }
                SurfaceDeclarationIndex::Interface(index) => {
                    let source = surface.interfaces.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid interface index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "interface",
                            problem: "invalid-index",
                        })
                    })?;
                    if index < interface_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order repeats or reorders an interface declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "interface", problem: "repeated-or-reordered" }));
                    }
                    if index > interface_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order skips or reorders an interface declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "interface", problem: "skipped-or-reordered" }));
                    }
                    interface_type_parameters.push(self.prepare_interface_type_parameters(source)?);
                }

                SurfaceDeclarationIndex::Global(index) => {
                    let source = surface.definitions.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid global index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "global",
                            problem: "invalid-index",
                        })
                    })?;
                    if index < global_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order repeats or reorders a global declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "global", problem: "repeated-or-reordered" }));
                    }
                    if index > global_type_parameters.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order skips or reorders a global declaration",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "global",
                            problem: "skipped-or-reordered",
                        }));
                    }
                    global_type_parameters.push(self.allocate_global_type_parameters(source)?);
                }
                SurfaceDeclarationIndex::Implementation(index) => {
                    let source = surface.implementations.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid impl index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "implementation",
                            problem: "invalid-index",
                        })
                    })?;
                    if index < pending_implementations.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order repeats or reorders an implementation declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "implementation", problem: "repeated-or-reordered" }));
                    }
                    if index > pending_implementations.len() {
                        return Err(error(
                            ResolveReason::InternalState,
                            source.span,
                            "the surface declaration order skips or reorders an implementation declaration",
                        ).with_context(ResolveContext::DeclarationOrder { kind: "implementation", problem: "skipped-or-reordered" }));
                    }
                    pending_implementations.push(self.prepare_implementation(index, source)?);
                }
            }
        }

        if nominal_type_parameters.len() != surface.type_declarations.len() {
            return Err(error(
                ResolveReason::InternalState,
                surface
                    .type_declarations
                    .get(nominal_type_parameters.len())
                    .map_or(surface.span, |declaration| declaration.span),
                "the surface declaration order omits a nominal declaration",
            )
            .with_context(ResolveContext::DeclarationOrder {
                kind: "nominal",
                problem: "omitted",
            }));
        }
        if interface_type_parameters.len() != surface.interfaces.len() {
            return Err(error(
                ResolveReason::InternalState,
                surface
                    .interfaces
                    .get(interface_type_parameters.len())
                    .map_or(surface.span, |declaration| declaration.span),
                "the surface declaration order omits an interface declaration",
            )
            .with_context(ResolveContext::DeclarationOrder {
                kind: "interface",
                problem: "omitted",
            }));
        }
        if global_type_parameters.len() != surface.definitions.len() {
            return Err(error(
                ResolveReason::InternalState,
                surface
                    .definitions
                    .get(global_type_parameters.len())
                    .map_or(surface.span, |declaration| declaration.span),
                "the surface declaration order omits a global declaration",
            )
            .with_context(ResolveContext::DeclarationOrder {
                kind: "global",
                problem: "omitted",
            }));
        }
        if pending_implementations.len() != surface.implementations.len() {
            return Err(error(
                ResolveReason::InternalState,
                surface
                    .implementations
                    .get(pending_implementations.len())
                    .map_or(surface.span, |declaration| declaration.span),
                "the surface declaration order omits an implementation declaration",
            )
            .with_context(ResolveContext::DeclarationOrder {
                kind: "implementation",
                problem: "omitted",
            }));
        }

        if next_foreign_library != surface.foreign_libraries.len()
            || effect_type_parameters.len() != effect_sources.len()
        {
            return Err(error(
                ResolveReason::InternalState,
                surface.span,
                "the surface declaration order omits a foreign effect group",
            ));
        }

        let (registry, constructor_payload_provenance) = self.resolve_registry_with_prepared(
            &surface.type_declarations,
            nominal_identities,
            nominal_type_parameters,
        )?;
        let (interfaces, interface_type_parameters) = self.resolve_interface_declarations(
            &surface.interfaces,
            interface_identities,
            interface_type_parameters,
            surface.span,
        )?;
        self.resolved_interfaces = ResolvedInterfaceBuffer(interfaces);
        let (effects, effect_registry_parameters) = self.resolve_effect_declarations(
            &effect_sources,
            effect_identities,
            effect_type_parameters,
            surface.span,
        )?;
        let effects = ResolvedEffectBuffer(effects);
        let effect_registry_parameters = ImportedTypeVariableBuffer(effect_registry_parameters);
        let mut registry_effects = ResolvedEffectBuffer(Vec::new());
        registry_effects
            .0
            .try_reserve_exact(effects.0.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "effect registry storage could not be reserved",
                )
            })?;
        for effect in &effects.0 {
            registry_effects.0.push(
                clone_resolved_effect_with_budget(effect, &mut self.type_work).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        effect.span,
                        "effect registry retention exceeded its type-work budget",
                    )
                })?,
            );
        }
        let surface_definitions = &surface.definitions;
        let mut implementation_type_parameters = Vec::new();
        for (implementation, pending) in
            surface.implementations.iter().zip(&pending_implementations)
        {
            for parameter in pending
                .head_parameters
                .iter()
                .chain(&pending.prerequisite_only_parameters)
            {
                implementation_type_parameters.push(self.clone_type_variable_for_retention(
                    parameter,
                    implementation.span,
                    "implementation parameter retention exceeded its type-work budget",
                )?);
            }
        }
        let global_registry_type_parameters =
            self.clone_global_type_parameters_for_registry(&global_type_parameters, surface.span)?;
        let foreign_registry_type_parameters = self.clone_global_type_parameters_for_registry(
            &foreign_callable_parameters,
            surface.span,
        )?;
        let mut foreign_callable_parameters =
            ImportedTypeVariableRows(foreign_callable_parameters.into_iter());
        let registry = registry
            .with_additional_type_variables(
                interface_type_parameters
                    .into_iter()
                    .chain(effect_registry_parameters.into_vec())
                    .chain(global_registry_type_parameters)
                    .chain(foreign_registry_type_parameters)
                    .chain(implementation_type_parameters),
            )
            .with_effects_with_budget(registry_effects.into_vec(), &mut self.type_work)
            .and_then(|registry| {
                registry.with_interface_owner_signatures(
                    &self.resolved_interfaces.0,
                    &mut self.type_work,
                )
            })
            .map_err(|failure| {
                error(
                    if matches!(failure, crate::resolved::ResolvedBuildFailure::TypeResource) {
                        ResolveReason::TypeResourceExhausted
                    } else {
                        ResolveReason::InternalState
                    },
                    surface.span,
                    "effect-argument storage exceeded its type-work budget",
                )
            })?;
        let mut global_binders = vec![None; surface_definitions.len()];
        let mut foreign_callables = ResolvedDefinitionBuffer(Vec::new());
        for declaration in &surface.declaration_order {
            match *declaration {
                SurfaceDeclarationIndex::ForeignLibrary(index) => {
                    let library = surface.foreign_libraries.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "missing foreign library source",
                        )
                    })?;
                    self.type_work.charge(library.members.len()).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            library.span,
                            "foreign callable binding work exhausted",
                        )
                    })?;
                    for member in &library.members {
                        let crate::surface::SurfaceForeignMember::Symbol(symbol) = member else {
                            continue;
                        };
                        let Some(name) = &symbol.callable else {
                            continue;
                        };
                        let parameters = ImportedTypeVariableBuffer(
                            foreign_callable_parameters.0.next().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    symbol.span,
                                    "missing foreign callable parameters",
                                )
                            })?,
                        );
                        let effect_id = self
                            .effect_names
                            .get(&symbol.name.text)
                            .copied()
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    symbol.span,
                                    "missing foreign operation identity",
                                )
                            })?;
                        let effect = effects
                            .0
                            .get(effect_id.declaration() as usize)
                            .filter(|effect| effect.id == effect_id)
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    symbol.span,
                                    "mismatched foreign operation declaration",
                                )
                            })?;
                        let operation = effect
                            .operations
                            .first()
                            .filter(|_| effect.operations.len() == 1)
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    symbol.span,
                                    "mismatched foreign operation shape",
                                )
                            })?
                            .id;
                        self.type_work
                            .charge(effect.parameters.len().saturating_add(1))
                            .map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    symbol.span,
                                    "foreign callable correspondence work exhausted",
                                )
                            })?;
                        let mut operation_parameters = Vec::new();
                        operation_parameters
                            .try_reserve_exact(effect.parameters.len())
                            .map_err(|_| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    symbol.span,
                                    "foreign callable correspondence storage exhausted",
                                )
                            })?;
                        operation_parameters
                            .extend(effect.parameters.iter().map(|parameter| parameter.id));
                        foreign_callables.0.try_reserve(1).map_err(|_| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                symbol.span,
                                "foreign callable definition storage exhausted",
                            )
                        })?;
                        let binder =
                            self.allocate_global_name(&name.text, name.span, symbol.span, 0)?;
                        foreign_callables.0.push(ResolvedDefinition {
                            kind: ResolvedDefinitionKind::ForeignCallable(
                                crate::resolved::ResolvedForeignCallable {
                                    name: binder,
                                    type_parameters: parameters.into_vec().into_boxed_slice(),
                                    operation,
                                    operation_parameters: operation_parameters.into_boxed_slice(),
                                    span: name.span,
                                },
                            ),
                            span: symbol.span,
                        });
                    }
                }
                SurfaceDeclarationIndex::Global(index) => {
                    let definition = surface_definitions.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid global index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "global",
                            problem: "invalid-index",
                        })
                    })?;
                    let binder = self.allocate_global_binder(definition)?;
                    let slot = global_binders.get_mut(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost a global binder slot",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "global-binder-slot",
                            problem: "missing",
                        })
                    })?;
                    *slot = Some(binder);
                }
                SurfaceDeclarationIndex::Implementation(index) => {
                    let implementation = surface.implementations.get(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the surface declaration order contains an invalid impl index",
                        )
                        .with_context(ResolveContext::DeclarationOrder {
                            kind: "implementation",
                            problem: "invalid-index",
                        })
                    })?;
                    let pending = pending_implementations.get_mut(index).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost an implementation plan",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "implementation-plan",
                            problem: "missing",
                        })
                    })?;
                    for group in &mut pending.method_groups {
                        let first = implementation
                            .equations
                            .get(group.equations.start)
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    implementation.span,
                                    "an implementation method group is empty",
                                )
                                .with_context(
                                    ResolveContext::WorkState {
                                        part: "implementation-method-group",
                                        problem: "empty",
                                    },
                                )
                            })?;
                        group.binder =
                            Some(self.allocate_binder(&first.name.text, first.name.span)?);
                    }
                }

                SurfaceDeclarationIndex::Type(_) | SurfaceDeclarationIndex::Interface(_) => {}
            }
        }

        let global_binders = global_binders
            .into_iter()
            .enumerate()
            .map(|(index, binder)| {
                binder.ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        surface_definitions[index].span,
                        "the resolver did not allocate a global binder",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "global-binder",
                        problem: "missing",
                    })
                })
            })
            .collect::<Result<Vec<_>, _>>()?;

        Ok(PreparedDeclarationSetup {
            registry,
            constructor_payload_provenance,
            effects,
            global_type_parameters: ImportedTypeVariableRows(global_type_parameters.into_iter()),
            global_binders: ResolvedBinderIterator(global_binders.into_iter()),
            pending_implementations: PendingImplementationBuffer(pending_implementations),
            foreign_callables,
        })
    }

    fn resolve_loaded_declarations(
        &mut self,
        loaded: &LoadedModule,
    ) -> Result<
        (
            ResolvedDeclarations,
            Arc<crate::core::validate::AdmittedEffectCoordinates>,
        ),
        ResolveError,
    > {
        let mut retained = None;
        let declarations = self.resolve_declarations_inner(
            loaded.surface(),
            DeclarationEffectOwner::Admitted {
                loaded,
                retained: &mut retained,
            },
        )?;
        let retained = retained.ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                loaded.surface().span,
                "effect syntax provenance was not prepared",
            )
        })?;
        Ok((declarations, retained))
    }

    // Existing resolver unit fixtures construct synthetic surfaces, including
    // malformed ones. They do not produce a loaded module or a summary.
    #[cfg(test)]
    #[inline(always)]
    fn resolve_declarations(
        &mut self,
        surface: &SurfaceModule,
    ) -> Result<ResolvedDeclarations, ResolveError> {
        let mut declarations =
            self.resolve_declarations_inner(surface, DeclarationEffectOwner::Synthetic)?;
        match declarations.rejected_contract.take() {
            Some(error) => Err(error),
            None => Ok(declarations),
        }
    }

    fn resolve_declarations_inner(
        &mut self,
        surface: &SurfaceModule,
        loaded: DeclarationEffectOwner<'_>,
    ) -> Result<ResolvedDeclarations, ResolveError> {
        let checked_span = if self.module.is_builtin_machine() {
            match &loaded {
                DeclarationEffectOwner::Admitted { loaded, .. } => Some(
                    crate::machine_scalar::checked_effect::source_span(loaded.source()).map_err(
                        |_| {
                            error(
                                ResolveReason::InternalState,
                                surface.span,
                                "checked machine source span is invalid",
                            )
                        },
                    )?,
                ),
                #[cfg(test)]
                DeclarationEffectOwner::Synthetic => None,
            }
        } else {
            None
        };
        let PreparedDeclarationSetup {
            mut registry,
            constructor_payload_provenance,
            mut effects,
            mut global_type_parameters,
            mut global_binders,
            pending_implementations,
            mut foreign_callables,
        } = self.prepare_declaration_setup(surface, loaded)?;
        if let Some(span) = checked_span {
            let resource = || {
                error(
                    ResolveReason::TypeResourceExhausted,
                    span,
                    "checked machine effect declaration exceeded its budget",
                )
            };
            self.type_work.charge(16).map_err(|()| resource())?;
            let effect = crate::machine_scalar::checked_effect::declaration(self.module, span);
            self.effect_names.insert(effect.spelling.clone(), effect.id);
            self.local_effect_headers.push((0, span));
            registry = registry
                .with_effects_with_budget(vec![effect.clone()], &mut self.type_work)
                .map_err(|_| resource())?;
            effects.0.push(effect);
        }
        let surface_definitions = &surface.definitions;

        let mut definitions =
            ResolvedDefinitionBuffer(Vec::with_capacity(surface_definitions.len()));
        for ((definition, global), type_parameters) in surface_definitions
            .iter()
            .zip(global_binders.0.by_ref())
            .zip(global_type_parameters.0.by_ref())
        {
            let type_parameters = ImportedTypeVariableBuffer(type_parameters);
            let type_scope_checkpoint = self.type_scopes.len();
            let syntax_type_scope_checkpoint = self.syntax_type_scopes.len();
            let explicit = match &definition.kind {
                SurfaceDefinitionKind::Equational(equational) => {
                    equational.interface.type_parameters.as_deref()
                }
                SurfaceDefinitionKind::InlineOperational(operational) => {
                    operational.header.type_parameters.as_deref()
                }
            };
            self.push_prepared_type_scope(
                &[(&type_parameters.0, explicit)],
                definition.span,
                None,
            )?;
            let kind = (|| -> Result<ResolvedDefinitionKind, ResolveError> {
                let kind = match &definition.kind {
                    SurfaceDefinitionKind::Equational(equational) => {
                        let annotation = ResolvedTypeOccurrenceOwner::new(self.resolve_type_mode(
                            &equational.interface.annotation,
                            (self.module.is_builtin_bytes() || self.module.is_builtin_string())
                                && matches!(
                                    global.spelling.as_str(),
                                    "length" | "equal" | "byte_length"
                                ),
                        )?);
                        let requirements = ResolvedRequirementBuffer(
                            self.resolve_requirements(
                                RequirementOwner::Global(global.id),
                                &equational.interface.requirements,
                            )?
                            .into_vec(),
                        );
                        let mut equations =
                            ResolvedEquationBuffer(Vec::with_capacity(equational.equations.len()));
                        for equation in &equational.equations {
                            let scope_checkpoint = self.scopes.len();
                            let (patterns, binders) =
                                self.resolve_pattern_vector(&equation.patterns)?;
                            let patterns = ResolvedPatternBuffer(patterns);
                            self.push_binder_scope_many(&binders);
                            let advance_start = self.pending_advance_bindings.len();
                            let resolved_body = self
                                .resolve_expr(&equation.body)
                                .map(ResolvedExpressionOwner::new);
                            self.scopes.truncate(scope_checkpoint);
                            let resolved_body = resolved_body?;
                            let count = self
                                .pending_advance_bindings
                                .len()
                                .checked_sub(advance_start)
                                .ok_or_else(|| {
                                    error(
                                        ResolveReason::InternalState,
                                        definition.span,
                                        "advance-site owner range is invalid",
                                    )
                                })?;
                            let association_work = count.checked_mul(2).ok_or_else(|| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    definition.span,
                                    "advance-site owner association exceeded its work budget",
                                )
                            })?;
                            self.type_work.charge(association_work).map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    definition.span,
                                    "advance-site owner association exceeded its work budget",
                                )
                            })?;
                            for binders in self.pending_advance_bindings.drain(advance_start..) {
                                self.advance_sites.push(crate::syntax::ResolvedAdvanceSite {
                                    owner: global.id,
                                    binders,
                                });
                            }
                            equations.0.push(ResolvedEquation {
                                name: crate::resolved::ResolvedEquationHead {
                                    binder: global.id,
                                    spelling: equation.name.text.clone(),
                                    origin: Origin::Source(equation.name.span),
                                },
                                patterns: patterns.into_vec(),
                                body: resolved_body.into_inner(),
                                span: equation.span,
                            });
                        }
                        if equations.is_empty() {
                            return Err(error(
                                ResolveReason::InternalState,
                                definition.span,
                                "the resolver produced no equation",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "equation",
                                problem: "missing",
                            }));
                        }
                        ResolvedDefinitionKind::Equational(ResolvedEquationalGlobal {
                            interface: ResolvedExternalInterface {
                                name: global.clone(),
                                annotation: annotation.into_inner(),
                                requirements: requirements.into_boxed_slice(),
                                type_parameters: type_parameters.into_boxed_slice(),
                                span: equational.interface.span,
                            },
                            equations: equations.into_vec(),
                        })
                    }
                    SurfaceDefinitionKind::InlineOperational(operational) => {
                        let (result_authority, result_authority_provenance) = self
                            .resolve_authority_contract(
                                operational.header.result_authority.as_ref(),
                            )?;

                        let requirements = ResolvedRequirementBuffer(
                            self.resolve_requirements(
                                RequirementOwner::Global(global.id),
                                &operational.header.requirements,
                            )?
                            .into_vec(),
                        );
                        let surface_patterns = operational
                            .header
                            .parameters
                            .iter()
                            .map(|parameter| parameter.pattern.clone())
                            .collect::<Vec<_>>();
                        let (patterns, binders) = self.resolve_pattern_vector(&surface_patterns)?;
                        let mut patterns = ResolvedPatternBuffer(patterns);
                        let scope_checkpoint = self.scopes.len();
                        self.push_binder_scope_many(&binders);
                        let resolved_body = self.resolve_block(&operational.body).map(|body| {
                            ResolvedExpressionOwner::new(ResolvedExpr {
                                diagnostic: None,
                                kind: ResolvedExprKind::Block(body),
                                span: operational.body.span,
                            })
                        });
                        self.scopes.truncate(scope_checkpoint);
                        let body = resolved_body?;
                        let mut parameters = ResolvedTypedPatternBuffer(Vec::new());
                        parameters.0.try_reserve(patterns.0.len()).map_err(|_| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                operational.header.span,
                                "operational parameter storage exceeded its work budget",
                            )
                        })?;
                        patterns.0.reverse();
                        for parameter in &operational.header.parameters {
                            let pattern = patterns.pop().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    parameter.span,
                                    "the resolver lost an operational parameter pattern",
                                )
                                .with_context(
                                    ResolveContext::WorkState {
                                        part: "operational-pattern",
                                        problem: "missing",
                                    },
                                )
                            })?;
                            let pattern = ResolvedPatternOwner::new(pattern);
                            let annotation = ResolvedTypeOccurrenceOwner::new(
                                self.resolve_type(&parameter.annotation)?,
                            );
                            parameters.0.push(ResolvedTypedPattern {
                                pattern: pattern.into_inner(),
                                annotation: annotation.into_inner(),
                                span: parameter.span,
                            });
                        }
                        if !patterns.0.is_empty() {
                            return Err(error(
                                ResolveReason::InternalState,
                                operational.header.span,
                                "the resolver retained an extra operational parameter pattern",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "operational-pattern",
                                problem: "extra",
                            }));
                        }
                        if parameters.is_empty() {
                            return Err(error(
                                ResolveReason::InternalState,
                                operational.header.span,
                                "the resolver produced no operational parameter",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "operational-parameter",
                                problem: "missing",
                            }));
                        }
                        let result_type = ResolvedTypeOccurrenceOwner::new(
                            self.resolve_type(&operational.header.result_type)?,
                        );
                        let (
                            result_effects,
                            result_effect_argument_provenance,
                            result_effect_argument_roots,
                        ) = operational
                            .header
                            .result_effects
                            .as_ref()
                            .map(|effects| {
                                self.resolve_effect_row(
                                    effects,
                                    operational.header.result_type.span,
                                )
                            })
                            .transpose()?
                            .unwrap_or_else(|| {
                                (
                                    EffectRow::empty(),
                                    Vec::new().into_boxed_slice(),
                                    Vec::new().into_boxed_slice(),
                                )
                            });
                        if !matches!(body.kind, ResolvedExprKind::Block(_)) {
                            return Err(error(
                                ResolveReason::InternalState,
                                operational.body.span,
                                "the resolver produced the wrong operational body payload",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "operational-body",
                                problem: "wrong",
                            }));
                        }
                        let ResolvedExprKind::Block(body) = body.into_inner().kind else {
                            unreachable!("the operational body shape was checked")
                        };
                        ResolvedDefinitionKind::InlineOperational(ResolvedInlineOperationalGlobal {
                            header: ResolvedInlineOperationalHeader {
                                name: global.clone(),
                                parameters: parameters.into_vec(),
                                result_type: result_type.into_inner(),
                                result_effects,
                                result_effect_argument_provenance,
                                result_effect_argument_roots,
                                result_authority,
                                result_authority_provenance,
                                requirements: requirements.into_boxed_slice(),
                                type_parameters: type_parameters.into_boxed_slice(),
                                span: operational.header.span,
                            },
                            body,
                        })
                    }
                };
                Ok(kind)
            })();
            self.type_scopes.truncate(type_scope_checkpoint);
            self.syntax_type_scopes
                .truncate(syntax_type_scope_checkpoint);
            let kind = kind?;
            definitions.0.push(ResolvedDefinition {
                kind,
                span: definition.span,
            });
        }

        self.type_work
            .charge(foreign_callables.0.len())
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "foreign callable publication work exhausted",
                )
            })?;
        definitions
            .0
            .try_reserve(foreign_callables.0.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "foreign callable publication storage exhausted",
                )
            })?;
        definitions.0.append(&mut foreign_callables.0);
        foreign::order_definitions(surface, &mut definitions, &mut self.type_work)?;

        let mut implementations = ResolvedImplementationBuffer(self.resolve_implementations(
            &surface.implementations,
            pending_implementations.into_vec(),
            surface.span,
        )?);

        let lexical_nominals = std::mem::replace(
            &mut self.lexical_nominals,
            ResolvedNominalOwnerBuffer(Vec::new()),
        );
        let lexical_constructors = std::mem::replace(
            &mut self.lexical_constructors,
            ResolvedConstructorOwnerBuffer(Vec::new()),
        );
        let lexical_parameters = std::mem::replace(
            &mut self.lexical_nominal_parameters,
            ResolvedNominalParameterOwnerBuffer(Vec::new()),
        );
        let lexical_method_parameters = std::mem::replace(
            &mut self.lexical_method_parameters,
            ImportedTypeVariableBuffer(Vec::new()),
        )
        .into_vec();
        let mut registry = registry
            .with_additional_type_variables(lexical_method_parameters)
            .with_lexical_nominals_with_budget(
                lexical_nominals.into_vec(),
                lexical_constructors.into_vec(),
                lexical_parameters.into_vec(),
                &mut self.type_work,
            )
            .and_then(|registry| {
                registry.with_generated_parameter_orders(std::mem::take(
                    &mut self.generated_parameter_orders,
                ))
            })
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "lexical nominal registry publication exceeded its type-work budget",
                )
            })?;
        let mut interfaces = std::mem::replace(
            &mut self.resolved_interfaces,
            ResolvedInterfaceBuffer(Vec::new()),
        );
        let rejected_contract = match self.complete_source_contracts(
            &mut registry,
            &constructor_payload_provenance,
            &mut interfaces.0,
            &mut effects.0,
            &mut implementations.0,
            &mut definitions.0,
            surface.span,
        ) {
            Ok(()) => None,
            Err(error) if error.diagnostic().reason == ResolveReason::TypeKind => Some(error),
            Err(error) => return Err(error),
        };
        if self.module.is_builtin_compiler_syntax() && rejected_contract.is_none() {
            if !definitions.0.is_empty() || !effects.0.is_empty() {
                return Err(error(
                    ResolveReason::InternalState,
                    surface.span,
                    "canonical Syntax primitives require a types-only source",
                ));
            }
            let effect = crate::compiler_syntax::declaration(
                &registry,
                self.module,
                surface.span,
                &mut self.type_work,
            )
            .map_err(|why| {
                error(
                    if why == crate::resolved::ResolvedBuildFailure::TypeResource {
                        ResolveReason::TypeResourceExhausted
                    } else {
                        ResolveReason::InternalState
                    },
                    surface.span,
                    "canonical Syntax primitive assembly failed",
                )
            })?;
            self.type_work
                .charge(crate::compiler_syntax::OPERATIONS.len().saturating_add(1))
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "canonical Syntax primitive publication work exhausted",
                    )
                })?;
            definitions
                .0
                .try_reserve_exact(crate::compiler_syntax::OPERATIONS.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "canonical Syntax callable storage exhausted",
                    )
                })?;
            effects.0.try_reserve_exact(1).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "canonical Syntax operation storage exhausted",
                )
            })?;
            let retained = clone_resolved_effect_with_budget(&effect, &mut self.type_work)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "canonical Syntax operation retention exhausted",
                    )
                })?;
            registry = registry
                .with_effects_with_budget(vec![retained], &mut self.type_work)
                .map_err(|why| {
                    error(
                        if why == crate::resolved::ResolvedBuildFailure::TypeResource {
                            ResolveReason::TypeResourceExhausted
                        } else {
                            ResolveReason::InternalState
                        },
                        surface.span,
                        "canonical Syntax operation registry failed",
                    )
                })?;
            for (ordinal, (name, _, _)) in crate::compiler_syntax::OPERATIONS.iter().enumerate() {
                self.type_work.charge(2).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "canonical Syntax callable provenance work exhausted",
                    )
                })?;
                let mut name = self.allocate_global_name(name, surface.span, surface.span, 0)?;
                name.origin = crate::compiler_syntax::origin(surface.span);
                definitions.0.push(ResolvedDefinition {
                    kind: ResolvedDefinitionKind::CompilerSyntaxCallable(
                        crate::resolved::ResolvedCompilerSyntaxCallable {
                            name,
                            operation: OperationId::new(effect.id, ordinal as u32),
                            span: surface.span,
                        },
                    ),
                    span: surface.span,
                });
            }
            effects.0.push(effect);
        }
        let registry = Arc::new(registry);

        Ok(ResolvedDeclarations {
            registry,
            constructor_payload_provenance,
            interfaces: interfaces.into_vec(),
            effects: effects.into_vec(),

            rejected_contract,

            implementations: implementations.into_vec(),
            definitions: definitions.into_vec(),
        })
    }

    fn resolve_implementations(
        &mut self,
        declarations: &[SurfaceImplementation],
        pending: Vec<PendingImplementation>,
        module_span: crate::source::Span,
    ) -> Result<Vec<ResolvedImplementation>, ResolveError> {
        if declarations.len() != pending.len() {
            return Err(error(
                ResolveReason::InternalState,
                module_span,
                "the resolver retained mismatched implementation plans",
            )
            .with_context(ResolveContext::WorkState {
                part: "implementation-plans",
                problem: "mismatch",
            }));
        }

        let mut implementations =
            ResolvedImplementationBuffer(Vec::with_capacity(declarations.len()));
        for (implementation, pending) in declarations.iter().zip(pending) {
            let type_scope_checkpoint = self.type_scopes.len();
            let syntax_type_scope_checkpoint = self.syntax_type_scopes.len();
            self.push_prepared_type_scope(
                &[
                    (
                        &pending.head_parameters,
                        implementation.type_parameters.as_deref(),
                    ),
                    (&pending.prerequisite_only_parameters, None),
                ],
                implementation.span,
                None,
            )?;

            let result = (|| -> Result<ResolvedImplementation, ResolveError> {
                let head = self.resolve_interface_application(&implementation.head)?;
                let prerequisites = ResolvedRequirementBuffer(
                    self.resolve_requirements(
                        RequirementOwner::Impl(pending.id),
                        &implementation.prerequisites,
                    )?
                    .into_vec(),
                );
                let mut method_groups = ResolvedImplementationMethodGroupBuffer(Vec::new());
                method_groups
                    .0
                    .try_reserve(pending.method_groups.len())
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            implementation.span,
                            "implementation method-group storage exceeded its work budget",
                        )
                    })?;
                for group in pending.method_groups {
                    let equations = implementation
                        .equations
                        .get(group.equations.clone())
                        .ok_or_else(|| {
                            error(
                                ResolveReason::InternalState,
                                implementation.span,
                                "the resolver retained an invalid method-group range",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "method-group-range",
                                problem: "wrong",
                            })
                        })?;
                    let first = equations.first().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            implementation.span,
                            "the resolver retained an empty method group",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "method-group",
                            problem: "empty",
                        })
                    })?;
                    let last = equations.last().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            implementation.span,
                            "the resolver retained an empty method group",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "method-group",
                            problem: "empty",
                        })
                    })?;
                    let span = first.span.cover(last.span).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            implementation.span,
                            "one implementation method group crosses source files",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "method-group-source",
                            problem: "mismatch",
                        })
                    })?;
                    let binder = group.binder.ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            first.span,
                            "the resolver did not allocate a hidden method binder",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "hidden-method-binder",
                            problem: "missing",
                        })
                    })?;
                    let method = if first.name.introduction == 0 {
                        self.method_names.get(&first.name.text).and_then(|binding| {
                            match binding.term {
                                ResolvedTermName::Method(method) => Some(method),
                                ResolvedTermName::Global(_) => None,
                            }
                        })
                    } else {
                        match self.contextual_implementation_head(&first.name)? {
                            SyntaxTermOutcome::BoundMethod(method) => Some(method),
                            SyntaxTermOutcome::GenuineUnbound => {
                                self.unbound_implementation_member(head.interface.id, &first.name)?
                            }
                            SyntaxTermOutcome::BoundNonMethod | SyntaxTermOutcome::Unavailable => {
                                None
                            }
                        }
                    };
                    let identity = method.map(|method| ImplMethodId::new(pending.id, method));
                    let mut resolved_equations =
                        ResolvedEquationBuffer(Vec::with_capacity(equations.len()));
                    for equation in equations {
                        let scope_checkpoint = self.scopes.len();
                        let (patterns, binders) =
                            self.resolve_pattern_vector(&equation.patterns)?;
                        let patterns = ResolvedPatternBuffer(patterns);
                        self.push_binder_scope_many(&binders);
                        let body = self
                            .resolve_expr(&equation.body)
                            .map(ResolvedExpressionOwner::new);
                        self.scopes.truncate(scope_checkpoint);
                        let body = body?;
                        resolved_equations.0.push(ResolvedEquation {
                            name: crate::resolved::ResolvedEquationHead {
                                binder: binder.id,
                                spelling: equation.name.text.clone(),
                                origin: Origin::Source(equation.name.span),
                            },
                            patterns: patterns.into_vec(),
                            body: body.into_inner(),
                            span: equation.span,
                        });
                    }
                    method_groups.0.push(ResolvedImplementationMethodGroup {
                        contextual_parameters: Box::new([]),
                        method,
                        identity,
                        binder,
                        equations: resolved_equations.into_boxed_slice(),
                        span,
                    });
                }

                Ok(ResolvedImplementation {
                    id: pending.id,
                    public: implementation.public,
                    head,
                    head_parameters: pending.head_parameters.into_boxed_slice(),
                    prerequisite_only_parameters: pending
                        .prerequisite_only_parameters
                        .into_boxed_slice(),
                    prerequisites: prerequisites.into_boxed_slice(),
                    method_groups: method_groups.into_boxed_slice(),
                    span: implementation.span,
                })
            })();

            self.type_scopes.truncate(type_scope_checkpoint);
            self.syntax_type_scopes
                .truncate(syntax_type_scope_checkpoint);
            implementations.0.push(result?);
        }
        Ok(implementations.into_vec())
    }

    fn install_nominal_identities(
        &mut self,
        type_declarations: &[SurfaceTypeDeclaration],
    ) -> Result<Vec<NominalDeclarationIdentity>, ResolveError> {
        let mut first_types = HashMap::new();
        let mut nominal_ids = Vec::with_capacity(type_declarations.len());
        let mut introduced_nominal_count = 0usize;
        let mut introduced_nominal_bytes = 0usize;
        let mut introduced_nominal_anchor = None;
        for (index, declaration) in type_declarations.iter().enumerate() {
            if let Some(first) =
                first_types.insert(declaration.name.text.as_str(), &declaration.name)
            {
                let mut diagnostic = Diagnostic::new(
                    ResolveReason::DuplicateType,
                    SourceLabel::new(
                        declaration.name.span,
                        "this nominal type name is already defined",
                    )
                    .with_location_preserving_span(declaration.name.diagnostic.as_deref()),
                );
                diagnostic.related.push(
                    SourceLabel::new(first.span, "the first nominal type is here")
                        .with_location_preserving_span(first.diagnostic.as_deref()),
                );
                diagnostic.found = Some(declaration.name.text.clone());
                return Err(diagnostic.into());
            }
            if self.module_aliases.contains_key(&declaration.name.text)
                || self.type_names.contains_key(&declaration.name.text)
                || self.interface_names.contains_key(&declaration.name.text)
            {
                return Err(import_conflict(
                    declaration.name.span,
                    &declaration.name.text,
                ));
            }
            let index = u32::try_from(index).map_err(|_| {
                error(
                    ResolveReason::InternalState,
                    declaration.span,
                    "the file contains too many type declarations",
                )
                .with_context(ResolveContext::IdentityExhaustion(
                    ResolveIdentitySpace::Nominal,
                ))
            })?;
            let id = NominalTypeId::new(self.module, index);
            self.type_names.insert(declaration.name.text.clone(), id);
            nominal_ids.push(id);
            if declaration.name.introduction != 0 {
                introduced_nominal_count = introduced_nominal_count.saturating_add(1);
                introduced_nominal_bytes =
                    introduced_nominal_bytes.saturating_add(declaration.name.text.len());
                introduced_nominal_anchor.get_or_insert(declaration.name.span);
            }
        }

        let mut first_constructors = HashMap::new();
        let mut identities = Vec::with_capacity(type_declarations.len());
        let mut constructor_count = 0usize;
        let mut introduced_count = 0usize;
        let mut introduced_bytes = 0usize;
        let mut introduced_anchor = None;
        for (declaration, owner) in type_declarations.iter().zip(&nominal_ids) {
            if declaration.declaration_kind == SurfaceNominalDeclarationKind::Newtype {
                let _ = validate_newtype_shape(declaration, &mut self.type_work)?;
            }
            let mut owned = Vec::with_capacity(declaration.constructors.len());
            for (index, constructor) in declaration.constructors.iter().enumerate() {
                if let Some(first) =
                    first_constructors.insert(constructor.name.text.as_str(), &constructor.name)
                {
                    let mut diagnostic = Diagnostic::new(
                        ResolveReason::DuplicateConstructor,
                        SourceLabel::new(
                            constructor.name.span,
                            "this constructor name is already defined",
                        )
                        .with_location_preserving_span(constructor.name.diagnostic.as_deref()),
                    );
                    diagnostic.related.push(
                        SourceLabel::new(first.span, "the first constructor is here")
                            .with_location_preserving_span(first.diagnostic.as_deref()),
                    );
                    diagnostic.found = Some(constructor.name.text.clone());
                    return Err(diagnostic.into());
                }
                if self.module_aliases.contains_key(&constructor.name.text)
                    || self.constructor_names.contains_key(&constructor.name.text)
                    || self.method_names.contains_key(&constructor.name.text)
                    || self.scopes.first().is_some_and(|scope| {
                        scope.contains_key(&(constructor.name.text.clone(), 0))
                    })
                {
                    return Err(import_conflict(
                        constructor.name.span,
                        &constructor.name.text,
                    ));
                }
                let index = u32::try_from(index).map_err(|_| {
                    error(
                        ResolveReason::InternalState,
                        constructor.span,
                        "the declaration contains too many constructors",
                    )
                    .with_context(ResolveContext::IdentityExhaustion(
                        ResolveIdentitySpace::Constructor,
                    ))
                })?;
                let id = ConstructorId::new(*owner, index);
                self.constructor_names
                    .insert(constructor.name.text.clone(), id);
                owned.push(id);
                constructor_count = constructor_count.saturating_add(1);
                if constructor.name.introduction != 0 {
                    introduced_count = introduced_count.saturating_add(1);
                    introduced_bytes = introduced_bytes.saturating_add(constructor.name.text.len());
                    introduced_anchor.get_or_insert(constructor.name.span);
                }
            }
            identities.push(NominalDeclarationIdentity {
                id: *owner,
                constructors: owned,
            });
        }
        if let Some(anchor) = introduced_anchor.or(introduced_nominal_anchor) {
            // Module installation precedes all block-local frames. Stage both
            // bases before publishing either, using only already admitted names
            // and their existing IDs after the ordinary conflict checks.
            let constructor_work = if introduced_anchor.is_some() {
                let live = self.lexical_constructor_scopes.len();
                let frame = if live == self.lexical_constructor_scopes.capacity() {
                    live.saturating_mul(2).saturating_add(1)
                } else {
                    1
                };
                type_declarations
                    .len()
                    .saturating_add(constructor_count)
                    .saturating_add(introduced_count.saturating_mul(4))
                    .saturating_add(introduced_bytes.saturating_mul(2))
                    .saturating_add(frame)
            } else {
                0
            };
            let nominal_work = if introduced_nominal_anchor.is_some() {
                let live = self.lexical_nominal_scopes.len();
                let frame = if live == self.lexical_nominal_scopes.capacity() {
                    live.saturating_mul(2).saturating_add(1)
                } else {
                    1
                };
                type_declarations
                    .len()
                    .saturating_add(introduced_nominal_count.saturating_mul(4))
                    .saturating_add(introduced_nominal_bytes.saturating_mul(2))
                    .saturating_add(frame)
            } else {
                0
            };
            let work = constructor_work.saturating_add(nominal_work);
            self.type_work.charge(work).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    anchor,
                    "introduced module identity retention exceeded its type-work budget",
                )
            })?;
            let constructor_scope = if introduced_anchor.is_some() {
                let mut scope = HashMap::new();
                scope.try_reserve(introduced_count).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        anchor,
                        "introduced module constructor storage could not be reserved",
                    )
                })?;
                for (declaration, identity) in type_declarations.iter().zip(&identities) {
                    for (constructor, id) in
                        declaration.constructors.iter().zip(&identity.constructors)
                    {
                        let name = &constructor.name;
                        if name.introduction != 0 {
                            let spelling = try_clone_resolution_string(
                                &name.text,
                                name.span,
                                "introduced module constructor name storage could not be reserved",
                            )?;
                            scope.insert((spelling, name.introduction), *id);
                        }
                    }
                }
                Some(scope)
            } else {
                None
            };
            let nominal_scope = if introduced_nominal_anchor.is_some() {
                let mut scope = HashMap::new();
                scope.try_reserve(introduced_nominal_count).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        anchor,
                        "introduced module nominal storage could not be reserved",
                    )
                })?;
                for (declaration, id) in type_declarations.iter().zip(&nominal_ids) {
                    let name = &declaration.name;
                    if name.introduction != 0 {
                        let spelling = try_clone_resolution_string(
                            &name.text,
                            name.span,
                            "introduced module nominal name storage could not be reserved",
                        )?;
                        scope.insert((spelling, name.introduction), *id);
                    }
                }
                Some(scope)
            } else {
                None
            };
            if constructor_scope.is_some() {
                debug_assert!(self.lexical_constructor_scopes.is_empty());
                self.lexical_constructor_scopes
                    .try_reserve(1)
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            anchor,
                            "module constructor scope storage could not be reserved",
                        )
                    })?;
            }
            if nominal_scope.is_some() {
                debug_assert!(self.lexical_nominal_scopes.is_empty());
                self.lexical_nominal_scopes.try_reserve(1).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        anchor,
                        "module nominal scope storage could not be reserved",
                    )
                })?;
            }
            if let Some(scope) = constructor_scope {
                self.lexical_constructor_scopes.push(scope);
            }
            if let Some(scope) = nominal_scope {
                self.lexical_nominal_scopes.push(scope);
            }
        }
        Ok(identities)
    }

    fn allocate_nominal_type_parameters(
        &mut self,
        declaration: &SurfaceTypeDeclaration,
    ) -> Result<Vec<ResolvedTypeVariable>, ResolveError> {
        validate_explicit_type_parameters(Some(&declaration.parameters))?;
        let mut parameters = Vec::with_capacity(declaration.parameters.len());
        for parameter in &declaration.parameters {
            parameters.push(self.allocate_type_variable(
                &parameter.name,
                parameter.kind.as_ref(),
                Kind::Type,
            )?);
        }
        Ok(parameters)
    }

    fn resolve_newtype_representation(
        &mut self,
        representation: &SurfaceType,
    ) -> Result<(IterativeTypeOwner, ResolvedTypeProvenance), ResolveError> {
        let ResolvedType {
            ty,
            provenance,
            origin,
            ..
        } = self.resolve_type(representation)?;
        discard_origin_iteratively(origin);
        Ok((IterativeTypeOwner::new(ty), provenance))
    }

    fn resolve_local_newtype(
        &mut self,
        declaration: &SurfaceTypeDeclaration,
    ) -> Result<NominalTypeId, ResolveError> {
        if declaration.declaration_kind != SurfaceNominalDeclarationKind::Newtype {
            return Err(error(
                ResolveReason::InternalState,
                declaration.span,
                "a block-local nominal is not a newtype",
            )
            .with_context(ResolveContext::WorkState {
                part: "local-nominal-kind",
                problem: "wrong",
            }));
        }
        let (constructor, representation) =
            validate_newtype_shape(declaration, &mut self.type_work)?;

        let parameters = self.allocate_nominal_type_parameters(declaration)?;
        let type_scope_checkpoint = self.type_scopes.len();
        self.type_scopes.push(
            parameters
                .iter()
                .zip(&declaration.parameters)
                .filter(|(_, source)| source.name.introduction == 0)
                .map(|(parameter, _)| (parameter.spelling.clone(), parameter.id))
                .collect(),
        );
        self.syntax_type_scopes.push(
            parameters
                .iter()
                .zip(&declaration.parameters)
                .filter(|(_, source)| source.name.introduction != 0)
                .map(|(parameter, source)| {
                    (
                        (parameter.spelling.clone(), source.name.introduction),
                        parameter.id,
                    )
                })
                .collect(),
        );
        let resolved = self.resolve_newtype_representation(representation);
        let _ = self.syntax_type_scopes.pop();
        self.type_scopes.truncate(type_scope_checkpoint);
        let (representation, provenance) = resolved?;

        self.type_work.charge(6).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local newtype fact retention exceeded its type-work budget",
            )
        })?;
        self.lexical_nominals.0.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local nominal fact storage could not be reserved",
            )
        })?;
        self.lexical_constructors.0.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local constructor fact storage could not be reserved",
            )
        })?;
        self.lexical_nominal_parameters
            .0
            .try_reserve(1)
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    declaration.span,
                    "local nominal parameter storage could not be reserved",
                )
            })?;
        self.nominal_parameter_counts.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local nominal arity storage could not be reserved",
            )
        })?;
        let nominal_scope = self.lexical_nominal_scopes.last_mut().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                declaration.span,
                "the resolver lost the local nominal scope",
            )
            .with_context(ResolveContext::MissingNominalScope)
        })?;
        nominal_scope.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local nominal name storage could not be reserved",
            )
        })?;
        let constructor_scope = self.lexical_constructor_scopes.last_mut().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                declaration.span,
                "the resolver lost the local constructor scope",
            )
            .with_context(ResolveContext::MissingConstructorScope)
        })?;
        constructor_scope.try_reserve(1).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                declaration.span,
                "local constructor name storage could not be reserved",
            )
        })?;

        let nominal_name = try_clone_resolution_string(
            &declaration.name.text,
            declaration.name.span,
            "local nominal name storage could not be reserved",
        )?;
        let constructor_name = try_clone_resolution_string(
            &constructor.name.text,
            constructor.name.span,
            "local constructor name storage could not be reserved",
        )?;
        let id = NominalTypeId::lexical(self.module, self.next_lexical_nominal);
        let constructor_id = ConstructorId::new(id, 0);
        let next = self.next_lexical_nominal.checked_add(1).ok_or_else(|| {
            identity_error(
                ResolveIdentitySpace::LocalNominal,
                declaration.span,
                "the program contains too many lexical nominal declarations",
            )
        })?;

        if let Some(syntax) = &declaration.generated_parameters {
            let order = GeneratedParameterOrder::bind(Arc::clone(syntax), id, &parameters)
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span,
                        "generated parameter-order storage could not be retained",
                    )
                })?;
            self.generated_parameter_orders
                .try_reserve(1)
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span,
                        "generated parameter-order storage could not be reserved",
                    )
                })?;
            self.generated_parameter_orders.push(order);
        }

        let (nominal, constructor_fact) = resolved_newtype_fact_pair(
            declaration,
            constructor,
            id,
            constructor_id,
            representation,
            provenance,
        )?;
        self.lexical_nominals.0.push(nominal);
        self.lexical_constructors.0.push(constructor_fact);
        let parameter_count = parameters.len();
        self.lexical_nominal_parameters.0.push((id, parameters));
        self.nominal_parameter_counts.insert(id, parameter_count);
        self.lexical_nominal_scopes
            .last_mut()
            .expect("the local nominal scope was reserved")
            .insert((nominal_name, declaration.name.introduction), id);
        self.lexical_constructor_scopes
            .last_mut()
            .expect("the local constructor scope was reserved")
            .insert(
                (constructor_name, constructor.name.introduction),
                constructor_id,
            );
        self.next_lexical_nominal = next;
        Ok(id)
    }

    #[cfg(test)]
    fn resolve_registry(
        &mut self,
        type_declarations: &[SurfaceTypeDeclaration],
    ) -> Result<(ResolvedRegistry, Vec<Vec<ConstructorPayloadProvenance>>), ResolveError> {
        let identities = self.install_nominal_identities(type_declarations)?;
        let mut parameters = Vec::new();
        if let Some(last) = type_declarations.last() {
            parameters
                .try_reserve_exact(type_declarations.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        last.span,
                        "nominal type-parameter preparation storage could not be reserved",
                    )
                })?;
        }
        for (declaration, identity) in type_declarations.iter().zip(&identities) {
            parameters.push((
                identity.id,
                self.allocate_nominal_type_parameters(declaration)?,
            ));
        }
        self.resolve_registry_with_prepared(type_declarations, identities, parameters)
    }

    fn resolve_registry_with_prepared(
        &mut self,
        type_declarations: &[SurfaceTypeDeclaration],
        identities: Vec<NominalDeclarationIdentity>,
        nominal_parameters: Vec<(NominalTypeId, Vec<ResolvedTypeVariable>)>,
    ) -> Result<(ResolvedRegistry, Vec<Vec<ConstructorPayloadProvenance>>), ResolveError> {
        debug_assert_eq!(type_declarations.len(), identities.len());
        debug_assert_eq!(type_declarations.len(), nominal_parameters.len());
        self.nominal_parameter_counts.extend(
            nominal_parameters
                .iter()
                .map(|(owner, parameters)| (*owner, parameters.len())),
        );

        let mut nominals = type_declarations
            .iter()
            .zip(&identities)
            .map(|(declaration, identity)| ResolvedNominalType {
                id: identity.id,
                declaration_kind: match declaration.declaration_kind {
                    SurfaceNominalDeclarationKind::ForeignAbstract => {
                        ResolvedNominalDeclarationKind::ForeignAbstract
                    }
                    SurfaceNominalDeclarationKind::Data => ResolvedNominalDeclarationKind::Data,
                    SurfaceNominalDeclarationKind::Newtype => {
                        ResolvedNominalDeclarationKind::Newtype
                    }
                },
                usage: declaration.usage,
                support: None,
                spelling: declaration.name.text.clone(),
                constructors: identity.constructors.clone().into_boxed_slice(),
                representation: None,
                representation_provenance: None,
                origin: match (declaration.declaration_kind, declaration.name.introduced_at) {
                    (SurfaceNominalDeclarationKind::Data, Some(invocation)) => Origin::Expansion {
                        invocation,
                        definition: declaration.span,
                    },
                    _ => Origin::Source(declaration.span),
                },
            })
            .collect::<Vec<_>>();
        let discard_nominals = |nominals: &mut Vec<ResolvedNominalType>| {
            for nominal in nominals.drain(..) {
                if let Some(representation) = nominal.representation {
                    discard_type_iteratively(representation);
                }
                discard_origin_iteratively(nominal.origin);
            }
        };
        let mut constructors = ResolvedConstructorOwnerBuffer(Vec::new());
        let mut constructor_payload_provenance = Vec::new();
        if let Some(last) = type_declarations.last() {
            self.type_work
                .charge(type_declarations.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        last.span,
                        "nominal payload-provenance retention exceeded its type-work budget",
                    )
                })?;
            constructor_payload_provenance
                .try_reserve(type_declarations.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        last.span,
                        "nominal payload-provenance retention could not reserve storage",
                    )
                })?;
        }
        for (nominal_index, ((declaration, identity), (_, parameters))) in type_declarations
            .iter()
            .zip(&identities)
            .zip(&nominal_parameters)
            .enumerate()
        {
            let mut nominal_payload_provenance = Vec::new();
            self.type_work
                .charge(declaration.constructors.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span,
                        "constructor payload-provenance retention exceeded its type-work budget",
                    )
                })?;
            nominal_payload_provenance
                .try_reserve(declaration.constructors.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        declaration.span,
                        "constructor payload-provenance retention could not reserve storage",
                    )
                })?;
            let type_scope_checkpoint = self.type_scopes.len();
            let syntax_type_scope_checkpoint = self.syntax_type_scopes.len();
            if let Err(error) = self.push_prepared_type_scope(
                &[(parameters, Some(&declaration.parameters))],
                declaration.span,
                None,
            ) {
                discard_nominals(&mut nominals);
                return Err(error);
            }
            let result = (|| -> Result<(), ResolveError> {
                if declaration.declaration_kind == SurfaceNominalDeclarationKind::ForeignAbstract {
                    if !declaration.constructors.is_empty() || !identity.constructors.is_empty() {
                        return Err(error(
                            ResolveReason::ForeignContract,
                            declaration.span,
                            "a foreign abstract declaration cannot publish constructors",
                        ));
                    }
                    let representation = declaration.foreign_representation.as_ref().ok_or_else(|| {
                        error(ResolveReason::ForeignContract, declaration.span,
                            "a foreign abstract declaration requires its authenticated representation")
                    })?;
                    let ResolvedType {
                        ty,
                        provenance,
                        origin,
                        ..
                    } = self.resolve_type(representation)?;
                    discard_origin_iteratively(origin);
                    nominals[nominal_index].representation = Some(ty);
                    nominals[nominal_index].representation_provenance = Some(provenance);
                }
                for (constructor, id) in declaration.constructors.iter().zip(&identity.constructors)
                {
                    let mut field_provenance = Vec::new();
                    self.type_work
                        .charge(constructor.fields.len())
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                constructor.span,
                                "constructor field-provenance retention exceeded its type-work budget",
                            )
                        })?;
                    field_provenance
                        .try_reserve(constructor.fields.len())
                        .map_err(|_| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                constructor.span,
                                "constructor field provenance could not reserve storage",
                            )
                        })?;
                    let payload = match constructor.fields.as_slice() {
                        [] => None,
                        [field] => {
                            if declaration.declaration_kind
                                == SurfaceNominalDeclarationKind::Newtype
                            {
                                let (representation, provenance) =
                                    self.resolve_newtype_representation(field)?;
                                field_provenance.push(provenance);
                                Some(representation)
                            } else {
                                let ResolvedType {
                                    ty,
                                    provenance,
                                    origin,
                                    ..
                                } = self.resolve_type(field)?;
                                field_provenance.push(provenance);
                                discard_origin_iteratively(origin);
                                Some(IterativeTypeOwner::new(ty))
                            }
                        }
                        fields => {
                            self.type_work.charge(1).map_err(|()| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    constructor.span,
                                    "constructor payload synthesis exceeded its type-work budget",
                                )
                            })?;
                            let mut elements = Vec::new();
                            elements.try_reserve(fields.len()).map_err(|_| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    constructor.span,
                                    "constructor payload storage exceeded its type-work budget",
                                )
                            })?;
                            for field in fields {
                                let ResolvedType {
                                    ty,
                                    provenance,
                                    origin,
                                    ..
                                } = self.resolve_type(field)?;
                                field_provenance.push(provenance);
                                discard_origin_iteratively(origin);
                                elements.push(IterativeTypeOwner::new(ty));
                            }
                            Some(IterativeTypeOwner::new(Type::Tuple(
                                elements
                                    .into_iter()
                                    .map(IterativeTypeOwner::into_inner)
                                    .collect::<Vec<_>>()
                                    .into_boxed_slice(),
                            )))
                        }
                    };
                    let constructor_payload = if declaration.declaration_kind
                        == SurfaceNominalDeclarationKind::Newtype
                    {
                        let representation = payload.ok_or_else(|| {
                            error(
                                ResolveReason::InternalState,
                                constructor.span,
                                "a resolved newtype has no representation",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "newtype-representation",
                                problem: "missing",
                            })
                        })?;
                        let representation_provenance =
                            field_provenance.first().cloned().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    constructor.span,
                                    "a resolved newtype has no representation provenance",
                                )
                                .with_context(
                                    ResolveContext::WorkState {
                                        part: "newtype-representation-origin",
                                        problem: "missing",
                                    },
                                )
                            })?;
                        let (nominal, constructor_fact) = resolved_newtype_fact_pair(
                            declaration,
                            constructor,
                            identity.id,
                            *id,
                            representation,
                            representation_provenance,
                        )?;
                        let displaced = std::mem::replace(&mut nominals[nominal_index], nominal);
                        discard_origin_iteratively(displaced.origin);
                        constructors.0.push(constructor_fact);
                        nominal_payload_provenance.push(ConstructorPayloadProvenance {
                            constructor: *id,
                            fields: field_provenance,
                        });
                        continue;
                    } else {
                        payload.map(IterativeTypeOwner::into_inner)
                    };
                    constructors.0.push(ResolvedConstructor {
                        id: *id,
                        owner: identity.id,
                        spelling: constructor.name.text.clone(),
                        payload: constructor_payload,
                        origin: match constructor.name.introduced_at {
                            Some(invocation) => Origin::Expansion {
                                invocation,
                                definition: constructor.span,
                            },
                            None => Origin::Source(constructor.span),
                        },
                    });
                    nominal_payload_provenance.push(ConstructorPayloadProvenance {
                        constructor: *id,
                        fields: field_provenance,
                    });
                }
                Ok(())
            })();
            self.type_scopes.truncate(type_scope_checkpoint);
            self.syntax_type_scopes
                .truncate(syntax_type_scope_checkpoint);
            if let Err(error) = result {
                discard_nominals(&mut nominals);
                return Err(error);
            }
            constructor_payload_provenance.push(nominal_payload_provenance);
        }
        let registry = ResolvedRegistry::new(nominals, constructors.into_vec())
            .with_type_parameters_with_budget(nominal_parameters, &mut self.type_work)
            .map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    type_declarations
                        .last()
                        .expect("nonempty nominal parameters have a declaration")
                        .span,
                    "nominal parameter retention exceeded its type-work budget",
                )
            })?;
        Ok((registry, constructor_payload_provenance))
    }

    fn push_binder_scope_many(&mut self, binders: &[Binder]) {
        self.scopes.push(
            binders
                .iter()
                .map(|binder| {
                    (
                        (
                            binder.spelling.clone(),
                            self.binder_introductions
                                .get(&binder.id)
                                .copied()
                                .unwrap_or(0),
                        ),
                        ResolvedTermBinding::local(ResolvedTermName::Global(binder.id)),
                    )
                })
                .collect(),
        );
    }

    fn resolve_type(&mut self, surface: &SurfaceType) -> Result<ResolvedType, ResolveError> {
        self.resolve_type_mode(surface, false)
    }

    fn resolve_scope_reference(
        &mut self,
        source: &SurfaceReference,
    ) -> Result<crate::types::ScopeAtom, ResolveError> {
        self.type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                source.span(),
                "scope name resolution exceeded its work budget",
            )
        })?;
        if matches!(source, SurfaceReference::Unqualified(_))
            && let Some(scope) = self.fresh_scope_nominal(source.member())?
        {
            return Ok(crate::types::ScopeAtom::Nominal(scope));
        }
        if matches!(source, SurfaceReference::Unqualified(_))
            && let Some(variable) = self.contextual_type_variable(source.member())
        {
            return Ok(crate::types::ScopeAtom::Variable(variable));
        }
        Ok(crate::types::ScopeAtom::Nominal(
            self.nominal_reference(source)?.id,
        ))
    }

    fn resolve_authority_contract(
        &mut self,
        source: Option<&crate::surface::SurfaceAuthorityContract>,
    ) -> Result<
        (
            crate::types::AuthorityContract,
            Box<[crate::resolved::ResolvedAuthorityOccurrence]>,
        ),
        ResolveError,
    > {
        let Some(source) = source else {
            return Ok((crate::types::AuthorityContract::identity(), Box::new([])));
        };
        self.type_work.charge(source.steps.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                source.span,
                "authority metadata exceeded its work budget",
            )
        })?;
        let mut occurrences = Vec::new();
        occurrences
            .try_reserve_exact(source.steps.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    source.span,
                    "authority metadata storage was refused",
                )
            })?;
        for step in &source.steps {
            let scope = self.resolve_scope_reference(&step.scope)?;
            occurrences.push(crate::resolved::ResolvedAuthorityOccurrence {
                step: crate::types::AuthorityStep::new(scope, step.before, step.after),
                span: step.span,
                before_span: step.before_span,
                after_span: step.after_span,
            });
        }
        let contract = crate::types::AuthorityContract::with_apartness_with_budget(
            occurrences.iter().map(|occurrence| occurrence.step),
            [],
            &mut self.type_work,
        )
        .map_err(|failure| qualification_error(failure, source.span))?;
        Ok((contract, occurrences.into_boxed_slice()))
    }

    fn resolve_type_mode(
        &mut self,
        surface: &SurfaceType,
        operation_outer: bool,
    ) -> Result<ResolvedType, ResolveError> {
        let argument = self.resolve_owner_argument_mode(surface, operation_outer)?;
        match argument.ty {
            crate::types::KindedArgument::TypeArg(ty) => Ok(ResolvedType {
                ty,
                provenance: argument.provenance,
                origin: argument.origin,
                span: argument.span,
            }),
            wrong => {
                crate::types::discard_kinded_argument_iteratively(wrong);
                Err(error(
                    ResolveReason::TypeKind,
                    surface.span,
                    "a row argument cannot occupy an ordinary value-type position",
                ))
            }
        }
    }

    fn contextual_type_variable(&self, name: &SurfaceName) -> Option<TypeVariableId> {
        if name.introduction == 0 {
            self.type_scopes
                .iter()
                .rev()
                .find_map(|scope| scope.get(&name.text).copied())
        } else {
            self.syntax_type_scopes
                .iter()
                .rev()
                .find_map(|scope| scope.get(&(name.text.clone(), name.introduction)).copied())
        }
    }

    fn resolve_effect_row_tail(
        &self,
        tail: Option<&SurfaceName>,
        message: &str,
    ) -> Result<Option<EffectRowVariable>, ResolveError> {
        let Some(tail) = tail else {
            return Ok(None);
        };
        if let Some(variable) = self.contextual_type_variable(tail) {
            return Ok(Some(EffectRowVariable::rigid(variable)));
        }
        Err(lookup_error(
            ResolveContext::EffectRowParameter,
            tail.span,
            &tail.text,
            message,
        )
        .with_name(tail, &self.diagnostic_frames))
    }

    fn resolve_owner_argument(
        &mut self,
        surface: &SurfaceType,
    ) -> Result<crate::resolved::ResolvedOwnerArgument, ResolveError> {
        self.resolve_owner_argument_mode(surface, false)
    }

    fn resolve_owner_argument_mode(
        &mut self,
        surface: &SurfaceType,
        _operation_outer: bool,
    ) -> Result<crate::resolved::ResolvedOwnerArgument, ResolveError> {
        fn retain_diagnostic(
            location: Option<Box<crate::syntax::DiagnosticLocation>>,
            frames: &[Arc<crate::syntax::ExpansionFrame>],
            diagnostics: &mut Vec<(usize, Box<crate::syntax::DiagnosticLocation>)>,
        ) -> Option<usize> {
            let mut location = location?;
            let own_frames = std::mem::take(&mut location.frames);
            for frame in frames.iter().chain(&own_frames) {
                location.add_frame(frame);
            }
            let slot = diagnostics.len();
            diagnostics.push((usize::MAX, location));
            Some(slot)
        }

        enum ApplicationHead {
            Nominal(NominalTypeId),
            Variable(TypeVariableId),
        }
        enum Task<'a> {
            Visit(&'a SurfaceType),
            Qualified(
                &'a SurfaceType,
                Option<crate::types::ValueUsage>,
                Option<&'a crate::surface::SurfaceScopeSupport>,
            ),
            Row(&'a crate::surface::SurfaceEffectRow, usize),
            Sequence(std::slice::Iter<'a, SurfaceType>),
            Tuple(usize, crate::source::Span),
            Function(
                crate::source::Span,
                Option<&'a crate::surface::SurfaceEffectRow>,
                usize,
                Option<&'a crate::surface::SurfaceAuthorityContract>,
            ),
            EffectInstances(std::slice::Iter<'a, crate::surface::SurfaceEffectInstance>),
            EffectArguments(std::slice::Iter<'a, SurfaceType>),
            Application(
                ApplicationHead,
                &'a [SurfaceType],
                crate::source::Span,
                crate::source::Span,
                Option<usize>,
            ),
        }
        let mut tasks = vec![Task::Visit(surface)];
        let mut completed = ResolvedTypeBuffer(Vec::new());
        let mut provenance = Vec::new();
        let mut diagnostics = Vec::new();
        while let Some(task) = tasks.pop() {
            #[cfg(test)]
            {
                self.max_type_pending_tasks = self.max_type_pending_tasks.max(tasks.len() + 1);
            }
            match task {
                Task::Visit(current) => {
                    self.type_work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            current.span,
                            "source type resolution exceeded its work budget",
                        )
                    })?;
                    match &current.kind {
                        SurfaceTypeKind::Qualified { ty, usage, support } => {
                            if usage.is_none() && support.is_none() {
                                return Err(error(
                                    ResolveReason::TypeKind,
                                    current.span,
                                    "a qualified type has no written bounds",
                                ));
                            }
                            tasks.push(Task::Qualified(current, *usage, support.as_ref()));
                            tasks.push(Task::Visit(ty));
                        }

                        SurfaceTypeKind::RowArgument(row) => {
                            let count = row
                                .effects
                                .iter()
                                .try_fold(0usize, |count, member| {
                                    count.checked_add(member.arguments.len())
                                })
                                .ok_or_else(|| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        current.span,
                                        "row argument size exceeded the work budget",
                                    )
                                })?;
                            tasks.push(Task::Row(row, count));
                            tasks.push(Task::EffectInstances(row.effects.iter()));
                        }
                        SurfaceTypeKind::Bytes
                        | SurfaceTypeKind::String
                        | SurfaceTypeKind::Int
                        | SurfaceTypeKind::Bool
                        | SurfaceTypeKind::Unit => {
                            let ty = match current.kind {
                                SurfaceTypeKind::Bytes => Type::Bytes,
                                SurfaceTypeKind::String => Type::String,
                                SurfaceTypeKind::Int => Type::Int,
                                SurfaceTypeKind::Bool => Type::Bool,
                                SurfaceTypeKind::Unit => Type::Unit,
                                _ => unreachable!("the arm contains only primitive types"),
                            };
                            provenance.push(ResolvedTypeProvenanceNode::Fact(current.span));
                            let root = provenance.len() - 1;
                            if let Some(slot) = retain_diagnostic(
                                current.diagnostic.clone(),
                                &self.diagnostic_frames,
                                &mut diagnostics,
                            ) {
                                diagnostics[slot].0 = root;
                            }
                            completed.push((ty, root));
                        }
                        SurfaceTypeKind::Named(name) => {
                            let ty = if matches!(name, SurfaceReference::Unqualified(_))
                                && let Some(scope) = self.fresh_scope_nominal(name.member())?
                            {
                                Type::Nominal(scope)
                            } else if matches!(name, SurfaceReference::Unqualified(_))
                                && let Some(variable) = self.contextual_type_variable(name.member())
                            {
                                Type::Variable(variable)
                            } else {
                                Type::Nominal(self.nominal_reference(name)?.id)
                            };
                            provenance.push(ResolvedTypeProvenanceNode::Fact(current.span));
                            let root = provenance.len() - 1;
                            if let Some(slot) = retain_diagnostic(
                                name.diagnostic_location(),
                                &self.diagnostic_frames,
                                &mut diagnostics,
                            ) {
                                diagnostics[slot].0 = root;
                            }
                            completed.push((ty, root));
                        }
                        SurfaceTypeKind::Application {
                            constructor,
                            arguments,
                        } => {
                            let head = if matches!(constructor, SurfaceReference::Unqualified(_))
                                && let Some(scope) =
                                    self.fresh_scope_nominal(constructor.member())?
                            {
                                ApplicationHead::Nominal(scope)
                            } else if matches!(constructor, SurfaceReference::Unqualified(_))
                                && let Some(variable) =
                                    self.contextual_type_variable(constructor.member())
                            {
                                ApplicationHead::Variable(variable)
                            } else {
                                let family = self.nominal_reference(constructor)?.id;
                                self.type_work.charge(1).map_err(|_| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        current.span,
                                        "source owner selection exceeded its budget",
                                    )
                                })?;
                                ApplicationHead::Nominal(family)
                            };
                            let diagnostic = retain_diagnostic(
                                constructor.diagnostic_location(),
                                &self.diagnostic_frames,
                                &mut diagnostics,
                            );
                            tasks.push(Task::Application(
                                head,
                                arguments,
                                current.span,
                                constructor.span(),
                                diagnostic,
                            ));
                            tasks.push(Task::Sequence(arguments.iter()));
                        }
                        SurfaceTypeKind::Tuple(elements) => {
                            tasks.push(Task::Tuple(elements.len(), current.span));
                            tasks.push(Task::Sequence(elements.iter()));
                        }
                        SurfaceTypeKind::Function(function) => {
                            let effect_argument_count = function
                                .effects
                                .iter()
                                .flat_map(|row| row.effects.iter())
                                .try_fold(0usize, |count, instance| {
                                    count.checked_add(instance.arguments.len())
                                })
                                .ok_or_else(|| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        current.span,
                                        "effect-argument provenance exceeded its type-work budget",
                                    )
                                })?;
                            tasks.push(Task::Function(
                                current.span,
                                function.effects.as_ref(),
                                effect_argument_count,
                                function.authority.as_ref(),
                            ));
                            if let Some(effects) = &function.effects {
                                tasks.push(Task::EffectInstances(effects.effects.iter()));
                            }
                            tasks.push(Task::Visit(&function.codomain));
                            tasks.push(Task::Visit(&function.domain));
                        }
                    }
                }
                Task::Sequence(mut remaining) => {
                    if let Some(next) = remaining.next() {
                        tasks.push(Task::Sequence(remaining));
                        tasks.push(Task::Visit(next));
                    }
                }
                Task::EffectInstances(mut remaining) => {
                    if let Some(next) = remaining.next() {
                        tasks.push(Task::EffectInstances(remaining));
                        tasks.push(Task::EffectArguments(next.arguments.iter()));
                    }
                }
                Task::EffectArguments(mut remaining) => {
                    if let Some(next) = remaining.next() {
                        tasks.push(Task::EffectArguments(remaining));
                        tasks.push(Task::Visit(next));
                    }
                }
                Task::Tuple(count, span) => {
                    let split = completed.len().checked_sub(count).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost a tuple type element",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "tuple-type-element",
                            problem: "missing",
                        })
                    })?;
                    let elements = completed.split_off(split);
                    let roots = elements
                        .iter()
                        .map(|(_, root)| *root)
                        .collect::<Vec<_>>()
                        .into_boxed_slice();
                    provenance.push(ResolvedTypeProvenanceNode::Tuple {
                        span,
                        elements: roots,
                    });
                    completed.push((
                        Type::Tuple(
                            elements
                                .into_vec()
                                .into_iter()
                                .map(|(ty, _)| {
                                    let crate::types::KindedArgument::TypeArg(ty) = ty else {
                                        unreachable!("tuple elements are ordinary types")
                                    };
                                    ty
                                })
                                .collect::<Vec<_>>()
                                .into_boxed_slice(),
                        ),
                        provenance.len() - 1,
                    ));
                }
                Task::Qualified(current, usage, written_support) => {
                    let (shape, root) = completed.pop_owned().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            current.span,
                            "qualified type shape is missing",
                        )
                    })?;
                    let mut scopes = Vec::new();
                    if let Some(bound) = written_support {
                        self.type_work.charge(bound.atoms.len()).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                current.span,
                                "support metadata exceeded its work budget",
                            )
                        })?;
                        scopes.try_reserve_exact(bound.atoms.len()).map_err(|_| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                current.span,
                                "support metadata storage was refused",
                            )
                        })?;
                        for atom in &bound.atoms {
                            let (atom, span) = match atom {
                                crate::surface::SurfaceSupportAtom::Scope(scope) => (
                                    crate::types::SupportAtom::Scope(
                                        self.resolve_scope_reference(scope)?,
                                    ),
                                    scope.span(),
                                ),
                                crate::surface::SurfaceSupportAtom::TypeParameter {
                                    name,
                                    span,
                                } => {
                                    self.type_work.charge(1).map_err(|()| error(ResolveReason::TypeResourceExhausted, *span, "support projection resolution exhausted its work budget"))?;
                                    let id = self.contextual_type_variable(name).ok_or_else(||
                                        error(ResolveReason::TypeKind, *span, "support projection requires an already-bound Type formal"))?;
                                    (crate::types::SupportAtom::TypeParameter(id), *span)
                                }
                            };
                            scopes.push(crate::resolved::ResolvedSupportOccurrence { atom, span });
                        }
                    }
                    let bound = crate::types::ScopeSupport::new_with_budget(
                        scopes.iter().map(|occurrence| occurrence.atom),
                        &mut self.type_work,
                    )
                    .map_err(|failure| qualification_error(failure, current.span))?;
                    provenance.push(ResolvedTypeProvenanceNode::Qualified {
                        span: current.span,
                        ty: root,
                        usage,
                        support: written_support.map(|_| scopes.into_boxed_slice()),
                    });
                    // These are private candidates. Final formation derives omitted
                    // bounds from completed nominal facts before publication.
                    completed.push((
                        Type::Qualified(
                            Box::new(shape.into_inner()),
                            usage.unwrap_or_default(),
                            bound,
                        ),
                        provenance.len() - 1,
                    ));
                }
                Task::Function(span, effects, effect_argument_count, authority) => {
                    let mut effect_arguments = completed.split_off(
                        completed
                            .len()
                            .checked_sub(effect_argument_count)
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    surface.span,
                                    "the resolver lost an effect-row type argument",
                                )
                                .with_context(
                                    ResolveContext::WorkState {
                                        part: "effect-row-argument",
                                        problem: "missing",
                                    },
                                )
                            })?,
                    );
                    let (codomain, codomain_root) = completed.pop_owned().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost a function codomain",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "function-codomain",
                            problem: "missing",
                        })
                    })?;
                    let (domain, domain_root) = completed.pop_owned().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost a function domain",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "function-domain",
                            problem: "missing",
                        })
                    })?;
                    let (ty, effect_argument_roots) = if let Some(effects) = effects {
                        self.type_work.charge(effects.effects.len()).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                effects.span,
                                "effect-row storage exceeded its type-work budget",
                            )
                        })?;
                        let mut written = Vec::new();
                        written
                            .try_reserve_exact(effects.effects.len())
                            .map_err(|_| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    effects.span,
                                    "effect-row storage exceeded its type-work budget",
                                )
                            })?;
                        for source_instance in effects.effects.iter().rev() {
                            let count = source_instance.arguments.len();
                            self.type_work
                                .charge(count.checked_mul(2).ok_or_else(|| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        source_instance.span,
                                        "effect-argument provenance exceeded its type-work budget",
                                    )
                                })?)
                                .map_err(|()| {
                                    error(
                                        ResolveReason::TypeResourceExhausted,
                                        source_instance.span,
                                        "effect-argument storage exceeded its type-work budget",
                                    )
                                })?;
                            let mut arguments = Vec::new();
                            let mut roots = Vec::new();
                            arguments.try_reserve_exact(count).map_err(|_| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    source_instance.span,
                                    "effect-argument storage exceeded its type-work budget",
                                )
                            })?;
                            roots.try_reserve_exact(count).map_err(|_| {
                                error(
                                    ResolveReason::TypeResourceExhausted,
                                    source_instance.span,
                                    "effect-argument provenance could not reserve storage",
                                )
                            })?;
                            for _ in source_instance.arguments.iter().rev() {
                                let (argument, root) =
                                    effect_arguments.pop_argument().ok_or_else(|| {
                                        error(
                                            ResolveReason::InternalState,
                                            source_instance.span,
                                            "the resolver lost an effect-row type argument",
                                        )
                                        .with_context(
                                            ResolveContext::WorkState {
                                                part: "effect-row-argument",
                                                problem: "missing",
                                            },
                                        )
                                    })?;
                                arguments.push(argument);
                                roots.push(root);
                            }
                            arguments.reverse();
                            roots.reverse();
                            let effect = self.effect_reference(&source_instance.effect)?;
                            self.retain_written_effect_arity(
                                effect,
                                span,
                                source_instance.span,
                                count,
                                roots.first().copied(),
                            )?;
                            written.push((
                                EffectInstance::new_kinded(
                                    effect,
                                    arguments
                                        .into_iter()
                                        .map(|argument| argument.into_inner())
                                        .collect(),
                                ),
                                source_instance.span,
                                roots.into_boxed_slice(),
                            ));
                        }
                        written.reverse();
                        if !effect_arguments.is_empty() {
                            return Err(error(
                                ResolveReason::InternalState,
                                effects.span,
                                "the resolver retained an extra effect-row type argument",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "effect-row-argument",
                                problem: "extra",
                            }));
                        }
                        let tail = self.resolve_effect_row_tail(
                            effects.tail.as_ref(),
                            "this effect-row tail parameter is not declared",
                        )?;
                        let (row, roots) = build_source_effect_row_with_provenance(
                            written,
                            tail,
                            effects.span,
                            &mut self.type_work,
                        )?;
                        (
                            Type::function_computation(
                                domain.into_inner(),
                                ComputationType::new(codomain.into_inner(), row),
                            ),
                            roots,
                        )
                    } else {
                        if effect_argument_count != 0 || !effect_arguments.is_empty() {
                            return Err(error(
                                ResolveReason::InternalState,
                                span,
                                "a pure function retained effect-argument provenance",
                            )
                            .with_context(ResolveContext::WorkState {
                                part: "pure-effect-origin",
                                problem: "extra",
                            }));
                        }
                        let row = EffectRow::empty();
                        (
                            Type::function_computation(
                                domain.into_inner(),
                                ComputationType::new(codomain.into_inner(), row),
                            ),
                            Vec::<usize>::new().into_boxed_slice(),
                        )
                    };
                    let (authority, authority_provenance) =
                        self.resolve_authority_contract(authority)?;
                    let ty = match ty {
                        Type::Function(domain, value) => Type::function_computation(
                            *domain,
                            ComputationType::with_authority(*value, EffectRow::empty(), authority),
                        ),
                        Type::EffectfulFunction(domain, mut computation) => {
                            computation.authority = authority;
                            Type::EffectfulFunction(domain, computation)
                        }
                        _ => unreachable!("the function task constructs a callable"),
                    };
                    provenance.push(ResolvedTypeProvenanceNode::Function {
                        span,
                        domain: domain_root,
                        codomain: codomain_root,
                        effect_arguments: effect_argument_roots,
                        authority: authority_provenance,
                    });
                    completed.push((ty, provenance.len() - 1));
                }
                Task::Row(row, count) => {
                    let split = completed.len().checked_sub(count).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            row.span,
                            "missing row arguments",
                        )
                    })?;
                    let mut arguments = completed.split_off(split);
                    let mut written = Vec::new();
                    for member in row.effects.iter().rev() {
                        let mut args = Vec::new();
                        let mut roots = Vec::new();
                        for _ in 0..member.arguments.len() {
                            let (argument, root) = arguments.pop_argument().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    row.span,
                                    "missing member argument",
                                )
                            })?;
                            args.push(argument);
                            roots.push(root);
                        }
                        args.reverse();
                        roots.reverse();
                        let effect = self.effect_reference(&member.effect)?;
                        self.retain_written_effect_arity(
                            effect,
                            row.span,
                            member.span,
                            args.len(),
                            roots.first().copied(),
                        )?;
                        written.push((
                            EffectInstance::new_kinded(
                                effect,
                                args.into_iter()
                                    .map(|argument| argument.into_inner())
                                    .collect(),
                            ),
                            member.span,
                            roots.into_boxed_slice(),
                        ));
                    }
                    written.reverse();
                    let tail = self.resolve_effect_row_tail(
                        row.tail.as_ref(),
                        "this row tail parameter is not declared",
                    )?;
                    let (effects, argument_roots) = build_source_effect_row_with_provenance(
                        written,
                        tail,
                        row.span,
                        &mut self.type_work,
                    )?;
                    provenance.push(ResolvedTypeProvenanceNode::Row {
                        span: row.span,
                        argument_roots,
                    });
                    completed.push_argument((
                        crate::types::KindedArgument::RowArg(effects),
                        provenance.len() - 1,
                    ));
                }
                Task::Application(head, source_arguments, span, constructor_span, diagnostic) => {
                    let count = source_arguments.len();
                    self.type_work.charge(count).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "source type resolution exceeded its work budget",
                        )
                    })?;
                    let split = completed.len().checked_sub(count).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            surface.span,
                            "the resolver lost a type argument",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "type-argument",
                            problem: "missing",
                        })
                    })?;
                    let arguments = completed.split_off(split);
                    provenance.push(ResolvedTypeProvenanceNode::Fact(constructor_span));
                    if let Some(slot) = diagnostic {
                        diagnostics[slot].0 = provenance.len() - 1;
                    }
                    let mut function = match head {
                        ApplicationHead::Nominal(owner) => Type::Nominal(owner),
                        ApplicationHead::Variable(variable) => Type::Variable(variable),
                    };
                    let mut function_root = provenance.len() - 1;
                    for ((argument, argument_root), source_argument) in
                        arguments.into_vec().into_iter().zip(source_arguments)
                    {
                        provenance.push(ResolvedTypeProvenanceNode::Application {
                            span,
                            function: function_root,
                            argument: argument_root,
                            argument_span: source_argument.span,
                        });
                        let crate::types::KindedArgument::TypeArg(argument) = argument else {
                            return Err(error(
                                ResolveReason::TypeKind,
                                source_argument.span,
                                "an ordinary Type constructor cannot accept a row argument",
                            ));
                        };
                        function = Type::Application(Box::new(function), Box::new(argument));
                        function_root = provenance.len() - 1;
                    }
                    completed.push((function, function_root));
                }
            }
        }
        if completed.len() != 1 {
            return Err(error(
                ResolveReason::InternalState,
                surface.span,
                "the resolver retained incomplete type state",
            )
            .with_context(ResolveContext::WorkState {
                part: "type",
                problem: "incomplete",
            }));
        }
        let (ty, root) = completed.pop_argument().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                surface.span,
                "the resolver produced no type",
            )
            .with_context(ResolveContext::WorkState {
                part: "type",
                problem: "missing",
            })
        })?;
        Ok(crate::resolved::ResolvedOwnerArgument {
            ty: ty.into_inner(),
            provenance: ResolvedTypeProvenance::new(provenance, root).with_diagnostics(diagnostics),
            origin: Origin::Source(surface.span),
            span: surface.span,
        })
    }

    fn resolve_pattern_vector(
        &mut self,
        patterns: &[SurfacePattern],
    ) -> Result<(Vec<ResolvedPattern>, Vec<Binder>), ResolveError> {
        let mut seen = HashMap::new();
        let mut binders = Vec::new();
        let patterns = patterns
            .iter()
            .map(|pattern| self.resolve_pattern(pattern, &mut seen, &mut binders))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((patterns, binders))
    }

    fn resolve_pattern(
        &mut self,
        pattern: &SurfacePattern,
        seen: &mut HashMap<(String, usize), crate::source::Span>,
        binders: &mut Vec<Binder>,
    ) -> Result<ResolvedPattern, ResolveError> {
        let kind = match &pattern.kind {
            SurfacePatternKind::TemplateSplice(_) => {
                return Err(error(
                    ResolveReason::InternalState,
                    pattern.span,
                    "unexpanded template pattern",
                ));
            }
            SurfacePatternKind::Binder(surface) => {
                self.check_written_term_name(&surface.name)?;
                if let Some(first) = seen.insert(
                    (surface.name.text.clone(), surface.name.introduction),
                    surface.name.span,
                ) {
                    let mut diagnostic = Diagnostic::new(
                        ResolveReason::DuplicatePatternBinder,
                        SourceLabel::new(
                            surface.name.span,
                            "this pattern binder is already defined",
                        ),
                    );
                    diagnostic
                        .related
                        .push(SourceLabel::new(first, "the first pattern binder is here"));
                    diagnostic.found = Some(surface.name.text.clone());
                    return Err(diagnostic.into());
                }
                let binder = self.allocate_contextual_binder(&surface.name)?;
                binders.push(binder.clone());
                ResolvedPatternKind::Binder(binder)
            }
            SurfacePatternKind::Wildcard => ResolvedPatternKind::Wildcard,
            SurfacePatternKind::Boolean(value) => ResolvedPatternKind::Boolean(*value),
            SurfacePatternKind::Unit => ResolvedPatternKind::Unit,
            SurfacePatternKind::Tuple(elements) => ResolvedPatternKind::Tuple(
                elements
                    .iter()
                    .map(|element| self.resolve_pattern(element, seen, binders))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            SurfacePatternKind::Constructor { name, payload } => {
                let constructor = self.constructor_reference(name)?;
                ResolvedPatternKind::Constructor {
                    constructor,
                    occurrence: ResolvedConstructorOccurrence {
                        constructor,
                        spelling: name.member().text.clone(),
                        origin: Origin::Source(name.span()),
                    },
                    payload: payload
                        .as_deref()
                        .map(|payload| self.resolve_pattern(payload, seen, binders).map(Box::new))
                        .transpose()?,
                }
            }
        };
        let mut diagnostic = pattern.diagnostic.clone();
        if !self.diagnostic_frames.is_empty() {
            let location = diagnostic.get_or_insert_with(|| {
                Box::new(crate::syntax::DiagnosticLocation::new(pattern.span.into()))
            });
            let own_frames = std::mem::take(&mut location.frames);
            for frame in &self.diagnostic_frames {
                location.add_frame(frame);
            }
            for frame in &own_frames {
                location.add_frame(frame);
            }
        }
        Ok(ResolvedPattern {
            diagnostic,
            kind,
            span: pattern.span,
        })
    }

    fn resolve_block(&mut self, block: &SurfaceBlock) -> Result<ResolvedBlock, ResolveError> {
        let resolved = self.resolve_work(ResolveTask::VisitBlock(block))?;
        let ResolvedExprKind::Block(block) = resolved.kind else {
            return Err(error(
                ResolveReason::InternalState,
                block.span,
                "the resolver produced the wrong block payload",
            )
            .with_context(ResolveContext::WorkState {
                part: "block",
                problem: "wrong",
            }));
        };
        Ok(block)
    }

    fn allocate_contextual_binder(&mut self, name: &SurfaceName) -> Result<Binder, ResolveError> {
        let mut binder = self.allocate_binder(&name.text, name.span)?;
        if name.introduction != 0 {
            let invocation = name.introduced_at.ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    name.span,
                    "introduced binder has no invocation origin",
                )
            })?;
            binder.origin = Origin::Expansion {
                invocation,
                definition: name.span,
            };
            self.binder_introductions
                .insert(binder.id, name.introduction);
        }
        Ok(binder)
    }

    fn allocate_binder(
        &mut self,
        spelling: &str,
        span: crate::source::Span,
    ) -> Result<Binder, ResolveError> {
        self.allocate_binder_with_spelling(spelling.to_owned(), span)
    }

    fn allocate_binder_with_spelling(
        &mut self,
        spelling: String,
        span: Span,
    ) -> Result<Binder, ResolveError> {
        let id = BinderId::resolved(self.module, self.next_binder);
        self.next_binder = self.next_binder.checked_add(1).ok_or_else(|| {
            identity_error(
                ResolveIdentitySpace::TermBinder,
                span,
                "the program contains too many binders",
            )
        })?;
        Ok(Binder {
            id,
            spelling,
            origin: Origin::Source(span),
        })
    }

    fn clone_type_variable_for_retention(
        &mut self,
        parameter: &ResolvedTypeVariable,
        span: crate::source::Span,
        message: &'static str,
    ) -> Result<ResolvedTypeVariable, ResolveError> {
        clone_resolved_type_variable_with_budget(parameter, &mut self.type_work)
            .map_err(|()| error(ResolveReason::TypeResourceExhausted, span, message))
    }

    fn allocate_type_variable(
        &mut self,
        name: &SurfaceName,
        surface_kind: Option<&SurfaceKind>,
        implicit_kind: Kind,
    ) -> Result<ResolvedTypeVariable, ResolveError> {
        let kind = match surface_kind {
            Some(kind) => surface_kind_to_kind(kind, &mut self.type_work),
            None => self.type_work.charge(1).map(|()| implicit_kind),
        }
        .map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "type-parameter kind retention exceeded its type-work budget",
            )
        })?;
        self.type_work.charge(1).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "type-parameter record retention exceeded its type-work budget",
            )
        })?;
        let spelling = try_clone_resolution_string(
            &name.text,
            name.span,
            "type-parameter spelling storage could not be reserved",
        )?;
        let local = self.next_type_variable;
        let id = TypeVariableId::resolved(self.module, local);
        self.next_type_variable = local
            .checked_add(1)
            .map(|next| self.next_type_variable.max(next))
            .ok_or_else(|| {
                identity_error(
                    ResolveIdentitySpace::TypeBinder,
                    name.span,
                    "the program contains too many type binders",
                )
            })?;
        Ok(ResolvedTypeVariable {
            id,
            spelling,
            kind,
            origin: if name.introduction == 0 {
                Origin::Source(name.span)
            } else {
                Origin::Expansion {
                    invocation: name.introduced_at.ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            name.span,
                            "introduced type parameter has no invocation origin",
                        )
                    })?,
                    definition: name.span,
                }
            },
        })
    }

    fn allocate_declaration_type_parameters(
        &mut self,
        explicit: Option<&[SurfaceTypeParameter]>,
        free_names: &[FreeTypeName],
        infer_effect_row_tails: bool,
    ) -> Result<Vec<ResolvedTypeVariable>, ResolveError> {
        let Some(explicit) = explicit else {
            return free_names
                .iter()
                .map(|free| {
                    let kind = if infer_effect_row_tails && free.role == FreeTypeNameRole::EffectRow
                    {
                        Kind::EffectRow
                    } else {
                        Kind::Type
                    };
                    self.allocate_type_variable(&free.name, None, kind)
                })
                .collect();
        };

        let free = free_names
            .iter()
            .map(|free| free.name.text.as_str())
            .collect::<HashSet<_>>();
        let mut parameters = Vec::with_capacity(explicit.len());
        for parameter in explicit {
            if !free.contains(parameter.name.text.as_str()) {
                let mut diagnostic = Diagnostic::new(
                    ResolveReason::UnusedTypeParameter,
                    SourceLabel::new(
                        parameter.name.span,
                        "this explicit type parameter is not used in the declaration header",
                    ),
                );
                diagnostic.found = Some(parameter.name.text.clone());
                return Err(diagnostic.into());
            }
            parameters.push(self.allocate_type_variable(
                &parameter.name,
                parameter.kind.as_ref(),
                Kind::Type,
            )?);
        }
        Ok(parameters)
    }

    fn allocate_global_type_parameters(
        &mut self,
        definition: &crate::surface::SurfaceDefinition,
    ) -> Result<Vec<ResolvedTypeVariable>, ResolveError> {
        let explicit = match &definition.kind {
            SurfaceDefinitionKind::Equational(equational) => {
                equational.interface.type_parameters.as_deref()
            }
            SurfaceDefinitionKind::InlineOperational(operational) => {
                operational.header.type_parameters.as_deref()
            }
        };
        let infer_implicit_effect_rows = explicit.is_none();
        let declared = validate_explicit_type_parameters(explicit)?;
        let mut names = Vec::new();
        let mut seen = HashMap::new();
        match &definition.kind {
            SurfaceDefinitionKind::Equational(equational) => {
                self.collect_free_type_names(
                    &equational.interface.annotation,
                    &declared,
                    &mut seen,
                    &mut names,
                    infer_implicit_effect_rows,
                )?;
                for requirement in &equational.interface.requirements {
                    for argument in &requirement.arguments {
                        self.collect_free_type_names(
                            argument,
                            &declared,
                            &mut seen,
                            &mut names,
                            infer_implicit_effect_rows,
                        )?;
                    }
                }
            }
            SurfaceDefinitionKind::InlineOperational(operational) => {
                for parameter in &operational.header.parameters {
                    self.collect_free_type_names(
                        &parameter.annotation,
                        &declared,
                        &mut seen,
                        &mut names,
                        infer_implicit_effect_rows,
                    )?;
                }
                self.collect_free_type_names(
                    &operational.header.result_type,
                    &declared,
                    &mut seen,
                    &mut names,
                    infer_implicit_effect_rows,
                )?;
                for requirement in &operational.header.requirements {
                    for argument in &requirement.arguments {
                        self.collect_free_type_names(
                            argument,
                            &declared,
                            &mut seen,
                            &mut names,
                            infer_implicit_effect_rows,
                        )?;
                    }
                }
            }
        }
        self.allocate_declaration_type_parameters(explicit, &names, infer_implicit_effect_rows)
    }

    fn resolve_lexical_method_group(
        &mut self,
        source: &crate::surface::SurfaceLexicalEvidence,
        start: usize,
        selected_interface: Option<InterfaceId>,
    ) -> Result<(ResolvedImplementationMethodGroup, usize), ResolveError> {
        let first = &source.equations[start];
        let mut end = start + 1;
        while end < source.equations.len() && source.equations[end].name.text == first.name.text {
            end += 1;
        }
        let binder = self.allocate_contextual_binder(&first.name)?;
        let ordinary_method =
            self.method_names
                .get(&first.name.text)
                .and_then(|binding| match binding.term {
                    ResolvedTermName::Method(method) => Some(method),
                    ResolvedTermName::Global(_) => None,
                });
        let contextual_method = if first.name.introduction == 0 {
            ordinary_method
        } else {
            let reference = SurfaceReference::Unqualified(first.name.clone());
            self.retain_syntax_reference(&reference, crate::syntax::SyntaxNameNamespace::Term)?;
            self.syntax_terms
                .get(&(first.name.text.clone(), first.name.introduction))
                .and_then(|binding| match binding.term {
                    ResolvedTermName::Method(method) => Some(method),
                    ResolvedTermName::Global(_) => None,
                })
        };
        let method = if let Some(interface) = selected_interface {
            contextual_method.or_else(|| {
                if interface.module() == self.module {
                    self.resolved_interfaces
                        .0
                        .iter()
                        .find(|fact| fact.id == interface)?
                        .methods
                        .iter()
                        .find(|method| method.spelling == first.name.text)
                        .map(|method| method.id)
                } else {
                    self.imported
                        .interface(interface)?
                        .methods
                        .iter()
                        .find(|method| method.spelling == first.name.text)
                        .map(|method| method.id)
                }
            })
        } else {
            ordinary_method
        };
        let mut contextual_parameters = ImportedTypeVariableBuffer(Vec::new());
        if let Some(method) = method {
            let parameters = if method.interface().module() == self.module {
                self.type_work
                    .charge(self.resolved_interfaces.0.len())
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            first.span,
                            "lexical interface lookup exceeded its budget",
                        )
                    })?;
                let interface = self
                    .resolved_interfaces
                    .0
                    .iter()
                    .find(|interface| interface.id == method.interface())
                    .ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            first.span,
                            "method parameters are unavailable",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "method-parameters",
                            problem: "missing",
                        })
                    })?;
                self.type_work
                    .charge(interface.methods.len())
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            first.span,
                            "lexical method lookup exceeded its budget",
                        )
                    })?;
                interface
                    .methods
                    .iter()
                    .find(|candidate| candidate.id == method)
                    .map(|method| method.type_parameters.as_ref())
            } else {
                let interface = self.imported.interface(method.interface()).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        first.span,
                        "method parameters are unavailable",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "method-parameters",
                        problem: "missing",
                    })
                })?;
                self.type_work
                    .charge(interface.methods.len())
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            first.span,
                            "lexical method lookup exceeded its budget",
                        )
                    })?;
                interface
                    .method(method)
                    .map(|method| method.authoritative_type_parameters())
            }
            .ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    first.span,
                    "method parameters are unavailable",
                )
                .with_context(ResolveContext::WorkState {
                    part: "method-parameters",
                    problem: "missing",
                })
            })?;
            self.type_work.charge(parameters.len()).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    first.span,
                    "lexical method parameter retention exceeded its budget",
                )
            })?;
            contextual_parameters
                .try_reserve(parameters.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        first.span,
                        "lexical method parameter storage could not be reserved",
                    )
                })?;
            for parameter in parameters {
                let mut fresh =
                    clone_resolved_type_variable_with_budget(parameter, &mut self.type_work)
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                first.span,
                                "lexical method parameter retention exceeded its budget",
                            )
                        })?;
                fresh.id = TypeVariableId::resolved(self.module, self.next_type_variable);
                fresh.origin = Origin::Source(first.span);
                self.next_type_variable =
                    self.next_type_variable.checked_add(1).ok_or_else(|| {
                        identity_error(
                            ResolveIdentitySpace::TypeBinder,
                            first.span,
                            "lexical method parameter identities exhausted",
                        )
                    })?;
                contextual_parameters.push(fresh);
            }
            self.type_work
                .charge(contextual_parameters.0.len())
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        first.span,
                        "lexical method registry retention exceeded its budget",
                    )
                })?;
            self.lexical_method_parameters
                .try_reserve(contextual_parameters.0.len())
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        first.span,
                        "lexical method registry storage could not be reserved",
                    )
                })?;
            for parameter in &contextual_parameters.0 {
                self.lexical_method_parameters.push(
                    clone_resolved_type_variable_with_budget(parameter, &mut self.type_work)
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                first.span,
                                "lexical method registry retention exceeded its budget",
                            )
                        })?,
                );
            }
        }
        let span = first
            .span
            .cover(source.equations[end - 1].span)
            .ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    source.span,
                    "method equations cross source files",
                )
                .with_context(ResolveContext::WorkState {
                    part: "method-equation-source",
                    problem: "mismatch",
                })
            })?;
        Ok((
            ResolvedImplementationMethodGroup {
                contextual_parameters: contextual_parameters.into_boxed_slice(),
                method,
                identity: None,
                binder,
                equations: Box::new([]),
                span,
            },
            end,
        ))
    }

    // Keep window-only lookup temporaries off ordinary expression frames.

    fn resolve_expr(&mut self, expression: &SurfaceExpr) -> Result<ResolvedExpr, ResolveError> {
        self.resolve_work(ResolveTask::VisitExpr(expression))
    }

    fn resolve_work<'a>(&mut self, initial: ResolveTask<'a>) -> Result<ResolvedExpr, ResolveError> {
        let scope_checkpoint = self.scopes.len();
        let type_scope_checkpoint = self.type_scopes.len();
        let syntax_type_scope_checkpoint = self.syntax_type_scopes.len();
        let nominal_scope_checkpoint = self.lexical_nominal_scopes.len();
        let constructor_scope_checkpoint = self.lexical_constructor_scopes.len();
        let diagnostic_checkpoint = self.diagnostic_frames.len();
        let mut result = self.resolve_work_inner(initial);
        if let Err(error) = &mut result {
            error
                .0
                .diagnostic
                .primary
                .inherit_frames(&self.diagnostic_frames);
        }
        self.diagnostic_frames.truncate(diagnostic_checkpoint);
        if result.is_err() {
            self.scopes.truncate(scope_checkpoint);
            self.type_scopes.truncate(type_scope_checkpoint);
            self.syntax_type_scopes
                .truncate(syntax_type_scope_checkpoint);
            self.lexical_nominal_scopes
                .truncate(nominal_scope_checkpoint);
            self.lexical_constructor_scopes
                .truncate(constructor_scope_checkpoint);
        }
        result
    }

    // Keep task-construction scratch off the expression driver stack, which
    // handler and match bodies reenter while the same buffers remain owned.
    #[inline(never)]
    fn resolve_work_step<'a>(
        &mut self,
        task: ResolveTask<'a>,
        tasks: &mut ResolveTaskBuffer<'a>,
        expressions: &mut ResolvedExpressionBuffer,
        declarations: &mut ResolvedDeclarationBuffer,
    ) -> Result<(), ResolveError> {
        match task {
            ResolveTask::VisitExpr(_) => {
                unreachable!("expression visits use the resolver driver's reentry path")
            }
            ResolveTask::FinishDiagnostic {
                expression,
                checkpoint,
            } => {
                let resolved = expressions.0.last_mut().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        expression.span,
                        "the resolver lost an expression",
                    )
                })?;
                let location = resolved
                    .diagnostic
                    .take()
                    .or_else(|| expression.diagnostic.clone());
                if location.is_some() || !self.diagnostic_frames.is_empty() {
                    let mut location = location.unwrap_or_else(|| {
                        Box::new(crate::syntax::DiagnosticLocation::new(
                            expression.span.into(),
                        ))
                    });
                    let own_frames = std::mem::take(&mut location.frames);
                    for frame in &self.diagnostic_frames {
                        location.add_frame(frame);
                    }
                    for frame in &own_frames {
                        location.add_frame(frame);
                    }
                    resolved.diagnostic = Some(location);
                }
                self.diagnostic_frames.truncate(checkpoint);
            }

            ResolveTask::VisitBlock(block) => {
                let scope_checkpoint = self.scopes.len();
                let nominal_scope_checkpoint = self.lexical_nominal_scopes.len();
                let constructor_scope_checkpoint = self.lexical_constructor_scopes.len();
                self.scopes.push(HashMap::new());
                self.lexical_nominal_scopes.push(HashMap::new());
                self.lexical_constructor_scopes.push(HashMap::new());
                let declaration_start = declarations.len();
                tasks.push(ResolveTask::FinishBlock {
                    declaration_start,
                    scope_checkpoint,
                    nominal_scope_checkpoint,
                    constructor_scope_checkpoint,
                    span: block.span,
                });
                tasks.push(ResolveTask::VisitExpr(&block.result));
                for declaration in block.declarations.iter().rev() {
                    match declaration {
                        SurfaceLocalDeclaration::Evidence(source) => {
                            tasks.push(ResolveTask::VisitLexicalEvidence(source));
                        }
                        SurfaceLocalDeclaration::Binding(binding) => {
                            tasks.push(ResolveTask::FinishBinding(binding));
                            tasks.push(ResolveTask::VisitExpr(&binding.initializer));
                        }
                        SurfaceLocalDeclaration::Recursive(group) => {
                            tasks.push(ResolveTask::VisitRecursiveGroup(group));
                        }
                        SurfaceLocalDeclaration::Newtype(declaration) => {
                            tasks.push(ResolveTask::FinishLocalNewtype(declaration));
                        }
                    }
                }
            }

            ResolveTask::VisitRecursiveGroup(group) => {
                let mut first_members = HashMap::with_capacity(group.members.len());
                let mut binders = ResolvedBinderBuffer(Vec::with_capacity(group.members.len()));
                for member in &group.members {
                    self.check_written_term_name(&member.binder.name)?;
                    let key = (
                        member.binder.name.text.as_str(),
                        member.binder.name.introduction,
                    );
                    if let Some(first_span) = first_members.get(&key).copied() {
                        let mut diagnostic = Diagnostic::new(
                            ResolveReason::DuplicateRecursiveMember,
                            SourceLabel::new(
                                member.binder.name.span,
                                "this recursive member name is already defined",
                            ),
                        );
                        diagnostic.related.push(SourceLabel::new(
                            first_span,
                            "the first recursive member is here",
                        ));
                        diagnostic.found = Some(member.binder.name.text.clone());
                        return Err(diagnostic.into());
                    }
                    first_members.insert(key, member.binder.name.span);
                    binders.push(self.allocate_contextual_binder(&member.binder.name)?);
                }
                let Some(scope) = self.scopes.last_mut() else {
                    return Err(error(
                        ResolveReason::InternalState,
                        group.span,
                        "the resolver lost the current lexical scope",
                    )
                    .with_context(ResolveContext::MissingLexicalScope));
                };
                for binder in binders.iter() {
                    scope.insert(
                        (
                            binder.spelling.clone(),
                            self.binder_introductions
                                .get(&binder.id)
                                .copied()
                                .unwrap_or(0),
                        ),
                        ResolvedTermBinding::local(ResolvedTermName::Global(binder.id)),
                    );
                }
                tasks.push(ResolveTask::FinishRecursiveGroup { group, binders });
                for member in group.members.iter().rev() {
                    tasks.push(ResolveTask::VisitExpr(&member.initializer));
                }
            }
            ResolveTask::FinishApplication { span, quote_site } => {
                let (function, argument) = take_expression_pair(expressions, span)?;
                let retained_quote = if let Some(index) = quote_site {
                    let source = match index {
                        SurfaceQuoteSiteIndex::Module(index) => self.surface_quote_sites.get(index),
                        SurfaceQuoteSiteIndex::Replacement(index) => {
                            self.replacement_quote_sites.get(index)
                        }
                    }
                    .ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            span,
                            "the quote site was lost",
                        )
                    })?;
                    let ResolvedExprKind::Constructor(occurrence) = &function.kind else {
                        return Err(error(
                            ResolveReason::InternalState,
                            span,
                            "the quote constructor was not resolved",
                        ));
                    };
                    if !occurrence
                        .constructor
                        .owner()
                        .module()
                        .is_builtin_compiler_syntax()
                        || occurrence.spelling != "HiddenExpressionFragment"
                    {
                        return Err(error(
                            ResolveReason::InternalState,
                            span,
                            "the quote constructor has the wrong owner",
                        ));
                    }
                    let live = self.quote_sites.len();
                    let work = if live == self.quote_sites.capacity() {
                        live.saturating_mul(2).saturating_add(2)
                    } else {
                        1
                    };
                    self.syntax_expansion
                        .as_deref_mut()
                        .ok_or_else(|| {
                            error(
                                ResolveReason::InternalState,
                                span,
                                "the quote budget was lost",
                            )
                        })?
                        .charge_quote_work(work, span)
                        .map_err(|()| {
                            error(
                                ResolveReason::InternalState,
                                span,
                                "the quote budget was exhausted",
                            )
                        })?;
                    if live == self.quote_sites.capacity() {
                        self.quote_sites.reserve_exact(1);
                    }
                    Some((occurrence.constructor, Arc::clone(&source.template)))
                } else {
                    None
                };
                let function = Box::new(function);
                if let Some((constructor, template)) = retained_quote {
                    self.quote_sites.push(crate::syntax::ResolvedQuoteSite {
                        callee: std::ptr::from_ref(function.as_ref()) as usize,
                        constructor,
                        template,
                    });
                }
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::Apply(ResolvedApplicationExpr {
                        function,
                        argument: Box::new(argument),
                    }),
                    span,
                });
            }
            ResolveTask::FinishBinary {
                kind,
                operator_span,
                span,
            } => {
                let (left, right) = take_expression_pair(expressions, span)?;
                let binary = ResolvedBinaryExpr {
                    left: Box::new(left),
                    right: Box::new(right),
                    operator_span,
                };
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: kind.finish(binary),
                    span,
                });
            }
            ResolveTask::FinishBinding(binding) => {
                let (patterns, binders) =
                    self.resolve_pattern_vector(std::slice::from_ref(&binding.pattern))?;
                let mut patterns = ResolvedPatternBuffer(patterns);
                let pattern = patterns.pop().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        binding.pattern.span,
                        "the resolver produced no binding pattern",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "binding-pattern",
                        problem: "missing",
                    })
                })?;
                let mut matched = None;
                if let Some(inputs) = self.syntax_inputs {
                    for (index, site) in inputs.advance_sites.iter().enumerate() {
                        self.type_work.charge(2).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                binding.span,
                                "advance-site matching exceeded its work budget",
                            )
                        })?;
                        if site.binding == std::ptr::from_ref(binding) as usize
                            && matched.replace(index).is_some()
                        {
                            return Err(error(
                                ResolveReason::InternalState,
                                binding.span,
                                "an advance binding was issued more than once",
                            ));
                        }
                    }
                }
                if let Some(index) = matched {
                    self.type_work.charge(3).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            binding.span,
                            "advance-site tuple inspection exceeded its work budget",
                        )
                    })?;
                    let ResolvedPatternKind::Tuple(elements) = &pattern.kind else {
                        return Err(error(
                            ResolveReason::InternalState,
                            binding.span,
                            "an advance binding lost its tuple pattern",
                        ));
                    };
                    let [first, second] = elements.as_slice() else {
                        return Err(error(
                            ResolveReason::InternalState,
                            binding.span,
                            "an advance binding has the wrong tuple arity",
                        ));
                    };
                    let (ResolvedPatternKind::Binder(first), ResolvedPatternKind::Binder(second)) =
                        (&first.kind, &second.kind)
                    else {
                        return Err(error(
                            ResolveReason::InternalState,
                            binding.span,
                            "an advance binding lost its tuple binders",
                        ));
                    };
                    if first.id == second.id || self.advance_seen[index] {
                        return Err(error(
                            ResolveReason::InternalState,
                            binding.span,
                            "an advance binding was duplicated",
                        ));
                    }
                    self.type_work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            binding.span,
                            "advance-site retention exceeded its work budget",
                        )
                    })?;
                    self.advance_seen[index] = true;
                    self.pending_advance_bindings.push([first.id, second.id]);
                }
                let pattern = ResolvedPatternOwner::new(pattern);
                let annotation = binding
                    .annotation
                    .as_ref()
                    .map(|annotation| self.resolve_type(annotation))
                    .transpose()?
                    .map(ResolvedTypeOccurrenceOwner::new);
                let initializer = expressions.pop_owned().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        binding.span,
                        "the resolver lost a binding initializer",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "binding-initializer",
                        problem: "missing",
                    })
                })?;
                let Some(scope) = self.scopes.last_mut() else {
                    return Err(error(
                        ResolveReason::InternalState,
                        binding.span,
                        "the resolver lost the current lexical scope",
                    )
                    .with_context(ResolveContext::MissingLexicalScope));
                };
                for binder in binders {
                    scope.insert(
                        (
                            binder.spelling.clone(),
                            self.binder_introductions
                                .get(&binder.id)
                                .copied()
                                .unwrap_or(0),
                        ),
                        ResolvedTermBinding::local(ResolvedTermName::Global(binder.id)),
                    );
                }
                declarations.push(ResolvedLocalDeclaration::Binding(Box::new(
                    ResolvedBinding {
                        pattern: pattern.into_inner(),
                        annotation: annotation.map(ResolvedTypeOccurrenceOwner::into_inner),
                        initializer: initializer.into_inner(),

                        span: binding.span,
                    },
                )));
            }
            ResolveTask::FinishLocalNewtype(declaration) => {
                let owner = self.resolve_local_newtype(declaration)?;
                declarations.push(ResolvedLocalDeclaration::Newtype(owner));
            }
            ResolveTask::VisitLexicalEvidence(source) => {
                let id = crate::interface::LexicalEvidenceId::new(
                    self.module,
                    self.next_lexical_evidence,
                );
                self.next_lexical_evidence =
                    self.next_lexical_evidence.checked_add(1).ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            source.span,
                            "lexical evidence identity space is exhausted",
                        )
                        .with_context(ResolveContext::IdentityExhaustion(
                            ResolveIdentitySpace::LexicalEvidence,
                        ))
                    })?;
                self.constraint_work.charge(1).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        source.span,
                        "lexical evidence storage exceeded its budget",
                    )
                })?;
                let application = self.resolve_interface_application(&source.application)?;
                let mut state = Box::new(PendingLexicalResolution {
                    source,
                    id,
                    application: Some(application),
                    groups: ResolvedImplementationMethodGroupBuffer(Vec::new()),
                    equations: ResolvedEquationBuffer(Vec::new()),
                    next: 0,
                    group_end: 0,
                });
                self.constraint_work
                    .charge(source.equations.len())
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            source.span,
                            "lexical evidence storage exceeded its budget",
                        )
                    })?;
                state
                    .groups
                    .0
                    .try_reserve(source.equations.len())
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            source.span,
                            "lexical evidence storage could not be reserved",
                        )
                    })?;
                tasks.push(ResolveTask::ContinueLexicalEvidence(state));
            }
            ResolveTask::ContinueLexicalEvidence(mut state) => {
                if state.next == state.group_end {
                    if let Some(group) = state.groups.0.last_mut() {
                        group.equations = std::mem::replace(
                            &mut state.equations,
                            ResolvedEquationBuffer(Vec::new()),
                        )
                        .into_boxed_slice();
                    }
                    if state.next == state.source.equations.len() {
                        let evidence = crate::resolved::ResolvedLexicalEvidence {
                            checked: crate::interface::LexicalEvidenceSlot::default(),
                            id: state.id,
                            application: state.application.take().ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    state.source.span,
                                    "lexical evidence application is missing",
                                )
                                .with_context(
                                    ResolveContext::WorkState {
                                        part: "lexical-evidence-application",
                                        problem: "missing",
                                    },
                                )
                            })?,
                            method_groups: std::mem::replace(
                                &mut state.groups,
                                ResolvedImplementationMethodGroupBuffer(Vec::new()),
                            )
                            .into_boxed_slice(),
                            span: state.source.span,
                        };
                        declarations.push(ResolvedLocalDeclaration::Evidence(Box::new(evidence)));
                        return Ok(());
                    }
                    let selected = state
                        .application
                        .as_ref()
                        .map(|application| application.interface.id);
                    let (group, end) =
                        self.resolve_lexical_method_group(state.source, state.next, selected)?;
                    state.groups.0.push(group);
                    state.group_end = end;
                    state
                        .equations
                        .0
                        .try_reserve(end - state.next)
                        .map_err(|_| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                state.source.span,
                                "lexical method equation storage could not be reserved",
                            )
                        })?;
                }
                let equation = &state.source.equations[state.next];
                let scope_checkpoint = self.scopes.len();
                let (patterns, binders) = self.resolve_pattern_vector(&equation.patterns)?;
                let patterns = ResolvedPatternBuffer(patterns);
                self.push_binder_scope_many(&binders);
                tasks.push(ResolveTask::FinishLexicalEquation {
                    state,
                    patterns,
                    scope_checkpoint,
                });
                tasks.push(ResolveTask::VisitExpr(&equation.body));
            }
            ResolveTask::FinishLexicalEquation {
                mut state,
                patterns,
                scope_checkpoint,
            } => {
                self.scopes.truncate(scope_checkpoint);
                let equation = &state.source.equations[state.next];
                let body = expressions.pop_owned().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        equation.span,
                        "lexical method body is missing",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "lexical-method-body",
                        problem: "missing",
                    })
                })?;
                let binder = state
                    .groups
                    .0
                    .last()
                    .ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            equation.span,
                            "lexical method group is missing",
                        )
                        .with_context(ResolveContext::WorkState {
                            part: "lexical-method-group",
                            problem: "missing",
                        })
                    })?
                    .binder
                    .id;
                state.equations.0.push(ResolvedEquation {
                    name: crate::resolved::ResolvedEquationHead {
                        binder,
                        spelling: equation.name.text.clone(),
                        origin: Origin::Source(equation.name.span),
                    },
                    patterns: patterns.into_vec(),
                    body: body.into_inner(),
                    span: equation.span,
                });
                state.next += 1;
                tasks.push(ResolveTask::ContinueLexicalEvidence(state));
            }
            ResolveTask::FinishRecursiveGroup { group, binders } => {
                if binders.len() != group.members.len() || expressions.len() < group.members.len() {
                    return Err(error(
                        ResolveReason::InternalState,
                        group.span,
                        "the resolver lost a recursive group member",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "recursive-member",
                        problem: "missing",
                    }));
                }
                let mut annotations = ResolvedTypeOccurrenceBuffer(Vec::new());
                annotations
                    .0
                    .try_reserve(group.members.len())
                    .map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            group.span,
                            "recursive annotation storage exceeded its work budget",
                        )
                    })?;
                for member in &group.members {
                    annotations.0.push(self.resolve_type(&member.annotation)?);
                }
                let expression_start = expressions.len() - group.members.len();
                let initializers = expressions.split_off(expression_start).into_vec();
                let members = group
                    .members
                    .iter()
                    .zip(binders.into_vec())
                    .zip(annotations.into_vec())
                    .zip(initializers)
                    .map(
                        |(((member, binder), annotation), initializer)| ResolvedRecursiveMember {
                            introducer_span: member.introducer_span,
                            binder,
                            annotation,
                            initializer,
                            span: member.span,
                        },
                    )
                    .collect::<Vec<_>>();
                declarations.push(ResolvedLocalDeclaration::Recursive(
                    ResolvedRecursiveGroup {
                        members,
                        span: group.span,
                    },
                ));
            }
            ResolveTask::FinishFreshScope {
                identity,
                checkpoint,
                span,
            } => {
                let body = expressions.pop_owned().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "fresh scope body is missing",
                    )
                })?;
                if !matches!(body.kind, ResolvedExprKind::Block(_)) {
                    return Err(error(
                        ResolveReason::InternalState,
                        span,
                        "fresh scope body is not a block",
                    ));
                }
                let ResolvedExprKind::Block(mut block) = body.into_inner().kind else {
                    unreachable!("the block shape was checked");
                };
                self.type_work
                    .charge(block.declarations.len().saturating_add(1))
                    .map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            span,
                            "fresh scope marker exceeded its work budget",
                        )
                    })?;
                block.declarations.try_reserve(1).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        span,
                        "fresh scope marker could not reserve storage",
                    )
                })?;
                block
                    .declarations
                    .insert(0, ResolvedLocalDeclaration::Scope(identity));
                block.span = span;
                self.lexical_nominal_scopes.truncate(checkpoint);
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::Block(block),
                    span,
                });
            }
            ResolveTask::FinishBlock {
                declaration_start,
                scope_checkpoint,
                nominal_scope_checkpoint,
                constructor_scope_checkpoint,
                span,
            } => {
                let result = expressions.pop_owned().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "the resolver lost a block result",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "block-result",
                        problem: "missing",
                    })
                })?;
                if declaration_start > declarations.len() {
                    return Err(error(
                        ResolveReason::InternalState,
                        span,
                        "the resolver lost a block binding",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "block-binding",
                        problem: "missing",
                    }));
                }
                let block_declarations = declarations.split_off(declaration_start).into_vec();
                self.scopes.truncate(scope_checkpoint);
                self.lexical_nominal_scopes
                    .truncate(nominal_scope_checkpoint);
                self.lexical_constructor_scopes
                    .truncate(constructor_scope_checkpoint);
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::Block(ResolvedBlock {
                        declarations: block_declarations,
                        result: Box::new(result.into_inner()),
                        span,
                    }),
                    span,
                });
            }
            ResolveTask::FinishFunction {
                parameter: pattern,
                scope_checkpoint,
                span,
            } => {
                let body_expression = expressions.pop_owned().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "the resolver lost a function body",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "function-body",
                        problem: "missing",
                    })
                })?;
                if !matches!(body_expression.kind, ResolvedExprKind::Block(_)) {
                    return Err(error(
                        ResolveReason::InternalState,
                        span,
                        "the resolver produced the wrong function body payload",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "function-body",
                        problem: "wrong",
                    }));
                }
                let ResolvedExprKind::Block(body) = body_expression.into_inner().kind else {
                    unreachable!("the function body shape was checked")
                };
                self.scopes.truncate(scope_checkpoint);
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::Function(ResolvedFunctionExpr {
                        pattern: pattern.into_inner(),
                        body,
                    }),
                    span,
                });
            }
            ResolveTask::FinishTuple { count, span } => {
                let split = expressions.len().checked_sub(count).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        span,
                        "the resolver lost a tuple element",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "tuple-element",
                        problem: "missing",
                    })
                })?;
                let elements = expressions.split_off(split).into_vec();
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::Tuple(elements),
                    span,
                });
            }
        }
        Ok(())
    }

    fn resolve_work_inner<'a>(
        &mut self,
        initial: ResolveTask<'a>,
    ) -> Result<ResolvedExpr, ResolveError> {
        let initial_span = initial.span();
        let mut tasks = ResolveTaskBuffer(vec![initial]);
        let mut expressions = ResolvedExpressionBuffer(Vec::new());
        let mut declarations = ResolvedDeclarationBuffer(Vec::new());

        while let Some(task) = tasks.pop() {
            match task {
                ResolveTask::VisitExpr(expression) => {
                    let checkpoint = self.diagnostic_frames.len();
                    if let Some(location) = &expression.diagnostic {
                        for frame in &location.frames {
                            if !self
                                .diagnostic_frames
                                .iter()
                                .any(|existing| Arc::ptr_eq(existing, frame))
                            {
                                self.diagnostic_frames.push(Arc::clone(frame));
                            }
                        }
                    }
                    if expression.diagnostic.is_some() || checkpoint != 0 {
                        tasks.push(ResolveTask::FinishDiagnostic {
                            expression,
                            checkpoint,
                        });
                    }
                    if let SurfaceExprKind::Match(match_expression) = &expression.kind {
                        self.visit_match_expression(
                            match_expression,
                            expression.span,
                            &mut expressions,
                        )?;
                    } else {
                        self.visit_expression(expression, &mut tasks, &mut expressions)
                            .map_err(|failure| {
                                if matches!(
                                    &expression.kind,
                                    SurfaceExprKind::Name(SurfaceReference::Unqualified(_))
                                ) {
                                    failure.with_fallback_diagnostic(
                                        expression.diagnostic.as_deref(),
                                        &self.diagnostic_frames,
                                    )
                                } else {
                                    failure
                                }
                            })?;
                    }
                }
                task => {
                    self.resolve_work_step(task, &mut tasks, &mut expressions, &mut declarations)?;
                }
            }
        }

        let result = expressions.pop_owned().ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                initial_span,
                "the resolver produced no expression",
            )
            .with_context(ResolveContext::WorkState {
                part: "expression",
                problem: "missing",
            })
        })?;
        if !expressions.is_empty() || !declarations.is_empty() {
            return Err(error(
                ResolveReason::InternalState,
                initial_span,
                "the resolver retained incomplete expression state",
            )
            .with_context(ResolveContext::WorkState {
                part: "expression",
                problem: "incomplete",
            }));
        }
        Ok(result.into_inner())
    }

    // Keep recursive match resolution outside the ordinary expression dispatch frame.
    fn visit_match_expression(
        &mut self,
        match_expression: &crate::surface::SurfaceMatchExpr,
        span: Span,
        expressions: &mut ResolvedExpressionBuffer,
    ) -> Result<(), ResolveError> {
        let scrutinee =
            ResolvedExpressionOwner::new(self.resolve_expr(&match_expression.scrutinee)?);
        let mut arms = ResolvedMatchArmBuffer(Vec::with_capacity(match_expression.arms.len()));
        for arm in &match_expression.arms {
            let scope_checkpoint = self.scopes.len();
            let (patterns, binders) =
                self.resolve_pattern_vector(std::slice::from_ref(&arm.pattern))?;
            let mut patterns = ResolvedPatternBuffer(patterns);
            let pattern = patterns.pop().ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    arm.span,
                    "the resolver produced no match pattern",
                )
                .with_context(ResolveContext::WorkState {
                    part: "match-pattern",
                    problem: "missing",
                })
            })?;
            let pattern = ResolvedPatternOwner::new(pattern);
            self.push_binder_scope_many(&binders);
            let body = self
                .resolve_expr(&arm.body)
                .map(ResolvedExpressionOwner::new);
            self.scopes.truncate(scope_checkpoint);
            let body = body?;
            arms.0.push(ResolvedMatchArm {
                pattern: pattern.into_inner(),
                body: body.into_inner(),
                span: arm.span,
            });
        }
        expressions.push(ResolvedExpr {
            diagnostic: None,
            kind: ResolvedExprKind::Match(ResolvedMatchExpr {
                scrutinee: Box::new(scrutinee.into_inner()),
                arms: arms.into_vec(),
            }),
            span,
        });
        Ok(())
    }

    fn visit_expression<'a>(
        &mut self,
        expression: &'a SurfaceExpr,
        tasks: &mut ResolveTaskBuffer<'a>,
        expressions: &mut ResolvedExpressionBuffer,
    ) -> Result<(), ResolveError> {
        match &expression.kind {
            SurfaceExprKind::Scope(source) => {
                let checkpoint = self.lexical_nominal_scopes.len();
                let identity = self.install_fresh_scope(&source.identity, expression.span)?;
                self.type_work.charge(2).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        expression.span,
                        "fresh scope scheduling exceeded its work budget",
                    )
                })?;
                tasks.0.try_reserve(2).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        expression.span,
                        "fresh scope scheduling could not reserve storage",
                    )
                })?;
                tasks.push(ResolveTask::FinishFreshScope {
                    identity,
                    checkpoint,
                    span: expression.span,
                });
                tasks.push(ResolveTask::VisitBlock(&source.body));
            }

            SurfaceExprKind::SyntaxInvocation { name, captures } => {
                if self.active_expansions >= crate::parser::STRUCTURAL_DEPTH_LIMIT {
                    let definition = if crate::syntax::has_quoted_capture(captures) {
                        self.syntax_expansion
                            .as_deref_mut()
                            .ok_or_else(|| {
                                error(
                                    ResolveReason::InternalState,
                                    expression.span,
                                    "the syntax expansion is unavailable",
                                )
                            })?
                            .quoted_selection_span(name, captures, expression.span)
                            .map_err(|()| {
                                error(
                                    ResolveReason::InternalState,
                                    expression.span,
                                    "the quote budget was exhausted",
                                )
                            })?
                    } else {
                        self.syntax_expansion
                            .as_ref()
                            .and_then(|expansion| expansion.selected(name))
                            .map(|selection| selection.declaration.span)
                    }
                    .ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            expression.span,
                            "the syntax expansion lost its selected definition",
                        )
                    })?;
                    let invocation = name.introduced_at.unwrap_or(expression.span);
                    let mut diagnostic = Diagnostic::new(
                        ResolveReason::InternalState,
                        SourceLabel::new(
                            invocation,
                            "syntax expansion exceeded the structural depth limit",
                        ),
                    );
                    diagnostic.related.push(SourceLabel::new(
                        definition,
                        "the selected syntax definition",
                    ));
                    return Err(ResolveError::from(diagnostic).with_context(
                        ResolveContext::WorkState {
                            part: "syntax-expansion",
                            problem: "structural-depth",
                        },
                    ));
                }
                let expansion = self.syntax_expansion.take().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        expression.span,
                        "syntax expansion is unavailable",
                    )
                })?;
                let replacement =
                    expansion.expand(name, captures, expression.span, &mut self.constraint_work);
                self.syntax_expansion = Some(expansion);
                let replacement = replacement.map_err(unsupported_syntax_template)?;
                let previous_sites =
                    std::mem::replace(&mut self.replacement_quote_sites, replacement.quote_sites);
                self.active_expansions += 1;
                let resolved = self.resolve_expr(&replacement.expression);
                self.active_expansions -= 1;
                self.replacement_quote_sites = previous_sites;
                expressions.push(resolved?);
            }
            SurfaceExprKind::TemplateSplice(_) => {
                return Err(error(
                    ResolveReason::InternalState,
                    expression.span,
                    "unexpanded template splice",
                ));
            }

            SurfaceExprKind::String(value) => expressions.push(ResolvedExpr {
                diagnostic: None,
                kind: ResolvedExprKind::String(value.clone()),
                span: expression.span,
            }),
            SurfaceExprKind::FloatLiteral(value) => {
                self.type_work.charge(value.len()).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        expression.span,
                        "floating-point literal storage exceeds the type-work budget",
                    )
                })?;
                expressions.push(ResolvedExpr {
                    diagnostic: None,
                    kind: ResolvedExprKind::FloatLiteral(value.clone()),
                    span: expression.span,
                });
            }
            SurfaceExprKind::Integer(value) => expressions.push(ResolvedExpr {
                diagnostic: None,
                kind: ResolvedExprKind::Integer(value.clone()),
                span: expression.span,
            }),
            SurfaceExprKind::Boolean(value) => expressions.push(ResolvedExpr {
                diagnostic: None,
                kind: ResolvedExprKind::Boolean(*value),
                span: expression.span,
            }),
            SurfaceExprKind::Unit => expressions.push(ResolvedExpr {
                diagnostic: None,
                kind: ResolvedExprKind::Unit,
                span: expression.span,
            }),
            SurfaceExprKind::Name(name) => {
                if let SurfaceReference::Unqualified(name) = name {
                    self.check_written_term_name(name)?;
                }
                let member = name.member();
                let is_qualified = matches!(name, SurfaceReference::Qualified(_));
                let context = name.qualifier().unwrap_or(member);
                let lexical_key = (member.text.clone(), member.introduction);
                let needs_syntax = context.introduction != 0
                    && (is_qualified
                        || (!self
                            .scopes
                            .iter()
                            .rev()
                            .any(|scope| scope.contains_key(&lexical_key))
                            && !self
                                .lexical_constructor_scopes
                                .iter()
                                .rev()
                                .any(|scope| scope.contains_key(&lexical_key))));
                let current_caller = if needs_syntax {
                    self.is_current_caller_quote(context)?
                } else {
                    false
                };
                if needs_syntax && !current_caller {
                    self.retain_syntax_reference(name, crate::syntax::SyntaxNameNamespace::Term)?;
                }
                let (qualified_binding, qualified_constructor, qualified_withheld) =
                    if let SurfaceReference::Qualified(qualified) = name
                        && qualified.qualifier.introduction != 0
                        && !current_caller
                    {
                        (
                            self.syntax_qualified_terms
                                .get(&(
                                    qualified.qualifier.text.clone(),
                                    member.text.clone(),
                                    qualified.qualifier.introduction,
                                ))
                                .copied(),
                            self.syntax_qualified_constructors
                                .get(&(
                                    qualified.qualifier.text.clone(),
                                    member.text.clone(),
                                    qualified.qualifier.introduction,
                                ))
                                .copied(),
                            None,
                        )
                    } else if let Some(namespace) = self.imported_namespace(name)? {
                        (
                            namespace.terms.get(&member.text).copied(),
                            namespace.constructors.get(&member.text).copied(),
                            namespace
                                .withheld
                                .get(&(member.text.clone(), WithheldNamespace::Term))
                                .or_else(|| {
                                    namespace
                                        .withheld
                                        .get(&(member.text.clone(), WithheldNamespace::Constructor))
                                })
                                .copied(),
                        )
                    } else {
                        (None, None, None)
                    };
                let current_file_binding = if current_caller && !is_qualified {
                    self.type_work
                        .charge(member.text.len().saturating_mul(2).saturating_add(1))
                        .map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                member.span,
                                "caller quote file lookup exceeded its work budget",
                            )
                        })?;
                    self.scopes
                        .first()
                        .and_then(|scope| scope.get(&(member.text.clone(), 0)).copied())
                } else {
                    None
                };
                let binding = if is_qualified {
                    qualified_binding
                } else {
                    self.scopes
                        .iter()
                        .rev()
                        .find_map(|scope| scope.get(&(member.text.clone(), member.introduction)))
                        .copied()
                        .or_else(|| {
                            self.syntax_terms
                                .get(&(member.text.clone(), member.introduction))
                                .copied()
                        })
                        .or(current_file_binding)
                        .or_else(|| {
                            (member.introduction == 0 || current_caller)
                                .then(|| self.method_names.get(&member.text).copied())
                                .flatten()
                        })
                };
                let unqualified_constructor = if binding.is_none() && !is_qualified {
                    charged_lexical_scope_lookup(
                        &self.lexical_constructor_scopes,
                        member,
                        &mut self.type_work,
                        "inline lexical constructor lookup exceeded its type-work budget",
                    )?
                    .or_else(|| {
                        if member.introduction != 0 && !current_caller {
                            self.syntax_constructors
                                .get(&(member.text.clone(), member.introduction))
                                .copied()
                        } else {
                            self.constructor_names.get(&member.text).copied()
                        }
                    })
                } else {
                    None
                };
                if let Some(binding) = binding {
                    let term = binding.term;
                    let evidence_count = match term {
                        ResolvedTermName::Global(binder) => self
                            .global_requirement_counts
                            .get(&binder)
                            .copied()
                            .unwrap_or(0),
                        ResolvedTermName::Method(_) => 1,
                    };
                    self.constraint_work.charge(evidence_count).map_err(|()| {
                        error(
                            ResolveReason::ConstraintResourceExhausted,
                            expression.span,
                            "occurrence evidence slots exceeded the graph work budget",
                        )
                    })?;
                    let mut evidence = Vec::new();
                    evidence.try_reserve(evidence_count).map_err(|_| {
                        error(
                            ResolveReason::ConstraintResourceExhausted,
                            expression.span,
                            "occurrence evidence-slot storage exceeded the graph work budget",
                        )
                    })?;
                    evidence.extend((0..evidence_count).map(|_| EvidenceSlot::empty()));
                    expressions.push(ResolvedExpr {
                        diagnostic: None,
                        kind: ResolvedExprKind::Occurrence(ResolvedOccurrence {
                            term,
                            spelling: member.text.clone(),
                            origin: Origin::Source(name.span()),
                            import_span: binding.import_span,
                            expanded_evidence: std::sync::OnceLock::new(),
                            evidence: evidence.into_boxed_slice(),
                        }),
                        span: expression.span,
                    });
                } else if let Some(constructor) = qualified_constructor.or(unqualified_constructor)
                {
                    expressions.push(ResolvedExpr {
                        diagnostic: None,
                        kind: ResolvedExprKind::Constructor(ResolvedConstructorOccurrence {
                            constructor,
                            spelling: member.text.clone(),
                            origin: Origin::Source(name.span()),
                        }),
                        span: expression.span,
                    });
                } else if is_qualified {
                    return Err(withheld_export_error(
                        member.span,
                        &member.text,
                        qualified_withheld,
                    )
                    .with_name(member, &self.diagnostic_frames));
                } else {
                    if let Some(kind) = self
                        .targeted_withheld
                        .get(&(member.text.clone(), WithheldNamespace::Term))
                        .or_else(|| {
                            self.targeted_withheld
                                .get(&(member.text.clone(), WithheldNamespace::Constructor))
                        })
                        .copied()
                    {
                        return Err(withheld_export_error(member.span, &member.text, Some(kind)));
                    }
                    return Err(
                        if member.text.chars().next().is_some_and(char::is_uppercase) {
                            let mut diagnostic = Diagnostic::new(
                                ResolveReason::UnknownConstructor,
                                SourceLabel::new(member.span, "this constructor is not declared"),
                            );
                            diagnostic.found = Some(member.text.clone());
                            ResolveError::new(diagnostic, Some(ResolveContext::Constructor))
                        } else {
                            lookup_error(
                                ResolveContext::Term,
                                member.span,
                                &member.text,
                                "this name is not in scope",
                            )
                        },
                    );
                }
            }
            SurfaceExprKind::Apply(application) => {
                let mut quote_site = None;
                if !self.surface_quote_sites.is_empty() || !self.replacement_quote_sites.is_empty()
                {
                    let pointer = std::ptr::from_ref(application.function.as_ref()) as usize;
                    let expansion = self.syntax_expansion.as_deref_mut().ok_or_else(|| {
                        error(
                            ResolveReason::InternalState,
                            expression.span,
                            "the quote budget was lost",
                        )
                    })?;
                    let sites = self
                        .surface_quote_sites
                        .iter()
                        .enumerate()
                        .map(|(index, site)| (SurfaceQuoteSiteIndex::Module(index), site))
                        .chain(self.replacement_quote_sites.iter().enumerate().map(
                            |(index, site)| (SurfaceQuoteSiteIndex::Replacement(index), site),
                        ));
                    for (index, site) in sites {
                        expansion
                            .charge_quote_work(1, expression.span)
                            .map_err(|()| {
                                error(
                                    ResolveReason::InternalState,
                                    expression.span,
                                    "the quote budget was exhausted",
                                )
                            })?;
                        if site.callee == pointer {
                            quote_site = Some(index);
                            break;
                        }
                    }
                }
                tasks.push(ResolveTask::FinishApplication {
                    span: expression.span,
                    quote_site,
                });
                tasks.push(ResolveTask::VisitExpr(&application.argument));
                tasks.push(ResolveTask::VisitExpr(&application.function));
            }
            SurfaceExprKind::Add(binary) => {
                schedule_binary(BinaryKind::Add, expression.span, binary, tasks);
            }
            SurfaceExprKind::Multiply(binary) => {
                schedule_binary(BinaryKind::Multiply, expression.span, binary, tasks);
            }
            SurfaceExprKind::Equal(binary) => {
                schedule_binary(BinaryKind::Equal, expression.span, binary, tasks);
            }
            SurfaceExprKind::Block(block) => tasks.push(ResolveTask::VisitBlock(block)),
            SurfaceExprKind::Function(function) => {
                let (patterns, binders) =
                    self.resolve_pattern_vector(std::slice::from_ref(&function.parameter))?;
                let mut patterns = ResolvedPatternBuffer(patterns);
                let parameter = patterns.pop().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        function.parameter.span,
                        "the resolver produced no function pattern",
                    )
                    .with_context(ResolveContext::WorkState {
                        part: "function-pattern",
                        problem: "missing",
                    })
                })?;
                let scope_checkpoint = self.scopes.len();
                self.push_binder_scope_many(&binders);
                tasks.push(ResolveTask::FinishFunction {
                    parameter: ResolvedPatternOwner::new(parameter),
                    scope_checkpoint,
                    span: expression.span,
                });
                tasks.push(ResolveTask::VisitBlock(&function.body));
            }
            SurfaceExprKind::Tuple(elements) => {
                tasks.push(ResolveTask::FinishTuple {
                    count: elements.len(),
                    span: expression.span,
                });
                tasks.extend(elements.iter().rev().map(ResolveTask::VisitExpr));
            }
            SurfaceExprKind::Match(match_expression) => {
                self.visit_match_expression(match_expression, expression.span, expressions)?;
            }
        }
        Ok(())
    }
}

struct ResolvedBinderBuffer(Vec<Binder>);

impl Deref for ResolvedBinderBuffer {
    type Target = [Binder];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl ResolvedBinderBuffer {
    fn push(&mut self, binder: Binder) {
        self.0.push(binder);
    }

    fn into_vec(mut self) -> Vec<Binder> {
        std::mem::take(&mut self.0)
    }
}

impl Drop for ResolvedBinderBuffer {
    fn drop(&mut self) {
        for binder in self.0.drain(..) {
            discard_origin_iteratively(binder.origin);
        }
    }
}

struct PendingLexicalResolution<'a> {
    source: &'a crate::surface::SurfaceLexicalEvidence,
    id: crate::interface::LexicalEvidenceId,
    application: Option<ResolvedInterfaceApplication>,
    groups: ResolvedImplementationMethodGroupBuffer,
    equations: ResolvedEquationBuffer,
    next: usize,
    group_end: usize,
}

impl Drop for PendingLexicalResolution<'_> {
    fn drop(&mut self) {
        if let Some(application) = self.application.take() {
            discard_origin_iteratively(application.interface.origin);
            for argument in application.arguments.into_vec() {
                argument.discard_iteratively();
            }
        }
    }
}

enum SurfaceQuoteSiteIndex {
    Module(usize),
    Replacement(usize),
}

enum ResolveTask<'a> {
    FinishFreshScope {
        identity: NominalTypeId,
        checkpoint: usize,
        span: Span,
    },
    VisitExpr(&'a SurfaceExpr),
    FinishDiagnostic {
        expression: &'a SurfaceExpr,
        checkpoint: usize,
    },
    VisitBlock(&'a SurfaceBlock),
    VisitRecursiveGroup(&'a SurfaceRecursiveGroup),
    FinishApplication {
        span: crate::source::Span,
        quote_site: Option<SurfaceQuoteSiteIndex>,
    },
    FinishBinary {
        kind: BinaryKind,
        operator_span: crate::source::Span,
        span: crate::source::Span,
    },
    FinishBinding(&'a SurfaceBinding),
    FinishLocalNewtype(&'a SurfaceTypeDeclaration),
    VisitLexicalEvidence(&'a crate::surface::SurfaceLexicalEvidence),
    ContinueLexicalEvidence(Box<PendingLexicalResolution<'a>>),
    FinishLexicalEquation {
        state: Box<PendingLexicalResolution<'a>>,
        patterns: ResolvedPatternBuffer,
        scope_checkpoint: usize,
    },
    FinishRecursiveGroup {
        group: &'a SurfaceRecursiveGroup,
        binders: ResolvedBinderBuffer,
    },
    FinishBlock {
        declaration_start: usize,
        scope_checkpoint: usize,
        nominal_scope_checkpoint: usize,
        constructor_scope_checkpoint: usize,
        span: crate::source::Span,
    },
    FinishFunction {
        parameter: ResolvedPatternOwner,
        scope_checkpoint: usize,
        span: crate::source::Span,
    },
    FinishTuple {
        count: usize,
        span: crate::source::Span,
    },
}

struct ResolveTaskBuffer<'a>(Vec<ResolveTask<'a>>);

impl<'a> Deref for ResolveTaskBuffer<'a> {
    type Target = Vec<ResolveTask<'a>>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<'a> ResolveTaskBuffer<'a> {
    fn push(&mut self, task: ResolveTask<'a>) {
        self.0.push(task);
    }

    fn pop(&mut self) -> Option<ResolveTask<'a>> {
        self.0.pop()
    }

    fn extend(&mut self, tasks: impl IntoIterator<Item = ResolveTask<'a>>) {
        self.0.extend(tasks);
    }
}

impl Drop for ResolveTaskBuffer<'_> {
    fn drop(&mut self) {
        self.0.clear();
    }
}

impl ResolveTask<'_> {
    fn span(&self) -> crate::source::Span {
        match self {
            Self::VisitExpr(expression) => expression.span,
            Self::FinishDiagnostic { expression, .. } => expression.span,
            Self::VisitBlock(block) => block.span,
            Self::VisitRecursiveGroup(group) => group.span,
            Self::FinishApplication { span, .. }
            | Self::FinishBinary { span, .. }
            | Self::FinishBlock { span, .. }
            | Self::FinishFreshScope { span, .. }
            | Self::FinishFunction { span, .. }
            | Self::FinishTuple { span, .. } => *span,
            Self::FinishBinding(binding) => binding.span,
            Self::FinishLocalNewtype(declaration) => declaration.span,
            Self::VisitLexicalEvidence(source) => source.span,
            Self::ContinueLexicalEvidence(state) | Self::FinishLexicalEquation { state, .. } => {
                state.source.span
            }
            Self::FinishRecursiveGroup { group, .. } => group.span,
        }
    }
}

#[derive(Clone, Copy)]
enum BinaryKind {
    Add,
    Multiply,
    Equal,
}

impl BinaryKind {
    fn finish(self, binary: ResolvedBinaryExpr) -> ResolvedExprKind {
        match self {
            Self::Add => ResolvedExprKind::Add(binary),
            Self::Multiply => ResolvedExprKind::Multiply(binary),
            Self::Equal => ResolvedExprKind::Equal(binary),
        }
    }
}

fn schedule_binary<'a>(
    kind: BinaryKind,
    span: crate::source::Span,
    binary: &'a BinaryExpr,
    tasks: &mut ResolveTaskBuffer<'a>,
) {
    tasks.push(ResolveTask::FinishBinary {
        kind,
        operator_span: binary.operator_span,
        span,
    });
    tasks.push(ResolveTask::VisitExpr(&binary.right));
    tasks.push(ResolveTask::VisitExpr(&binary.left));
}

fn take_expression_pair(
    expressions: &mut ResolvedExpressionBuffer,
    span: crate::source::Span,
) -> Result<(ResolvedExpr, ResolvedExpr), ResolveError> {
    let right = expressions.pop_owned().ok_or_else(|| {
        error(
            ResolveReason::InternalState,
            span,
            "the resolver lost a right operand",
        )
        .with_context(ResolveContext::WorkState {
            part: "right-operand",
            problem: "missing",
        })
    })?;
    let left = expressions.pop_owned().ok_or_else(|| {
        error(
            ResolveReason::InternalState,
            span,
            "the resolver lost a left operand",
        )
        .with_context(ResolveContext::WorkState {
            part: "left-operand",
            problem: "missing",
        })
    })?;
    Ok((left.into_inner(), right.into_inner()))
}

fn identity_error(space: ResolveIdentitySpace, span: Span, message: &str) -> ResolveError {
    let mut failure = error(ResolveReason::BinderIdExhausted, span, message);
    failure.0.context = Some(ResolveContext::IdentityExhaustion(space));
    failure
}

fn kind_context_error(
    context: crate::kind::KindFailureContext,
    span: crate::source::Span,
    message: &str,
) -> ResolveError {
    let mut failure = error(ResolveReason::InternalState, span, message);
    failure.0.context = Some(ResolveContext::Kind(context));
    failure
}

fn error(reason: ResolveReason, span: crate::source::Span, message: &str) -> ResolveError {
    Diagnostic::new(reason, SourceLabel::new(span, message)).into()
}

fn qualification_error(failure: crate::types::QualificationFailure, span: Span) -> ResolveError {
    error(
        if failure == crate::types::QualificationFailure::Resource {
            ResolveReason::TypeResourceExhausted
        } else {
            ResolveReason::TypeKind
        },
        span,
        "invalid or exhausted value qualification metadata",
    )
}

fn contextual_unknown_name(
    reason: ResolveReason,
    context: ResolveContext,
    span: Span,
    message: &str,
    name: &SurfaceName,
    frames: &[Arc<crate::syntax::ExpansionFrame>],
    work: &mut TypeWorkBudget,
) -> ResolveError {
    const RESOURCE_MESSAGE: &str = "contextual name diagnostic exceeded its type-work budget";
    if work.charge(name.text.len()).is_err() {
        return error(ResolveReason::TypeResourceExhausted, span, RESOURCE_MESSAGE);
    }
    let found = match try_clone_resolution_string(&name.text, span, RESOURCE_MESSAGE) {
        Ok(found) => found,
        Err(failure) => return failure,
    };
    let mut diagnostic = Diagnostic::new(reason, SourceLabel::new(span, message));
    diagnostic.found = Some(found);
    ResolveError::new(diagnostic, Some(context)).with_name(name, frames)
}

pub(crate) fn unavailable_syntax_export(name: &SurfaceName) -> ResolveError {
    lookup_error(
        ResolveContext::MissingExport,
        name.span,
        &name.text,
        "this syntax declaration is not exported by the selected module",
    )
}

pub(crate) fn invalid_syntax_transformer(span: Span) -> ResolveError {
    error(
        ResolveReason::InvalidSyntaxTransformer,
        span,
        "the syntax transformer must be a local monomorphic Input -> MacroResult function with only permitted effects",
    )
}

pub(crate) fn unsupported_syntax_template(span: Span) -> ResolveError {
    error(
        ResolveReason::InternalState,
        span,
        "this syntax template is not implemented yet",
    )
}

pub(crate) fn duplicate_syntax_import(
    name: &SurfaceName,
    work: &mut TypeWorkBudget,
) -> ResolveError {
    syntax_import_conflict(&name.text, name.span, None, work)
}

pub(crate) fn conflicting_infix_import(
    spelling: &str,
    span: Span,
    related: Span,
    implicit: bool,
    work: &mut TypeWorkBudget,
) -> ResolveError {
    syntax_import_conflict(spelling, span, Some((related, implicit)), work)
}

fn syntax_import_conflict(
    spelling: &str,
    span: Span,
    related: Option<(Span, bool)>,
    work: &mut TypeWorkBudget,
) -> ResolveError {
    const RESOURCE_MESSAGE: &str = "syntax import diagnostic exceeded its type-work budget";
    if work.charge(spelling.len()).is_err() {
        return error(ResolveReason::TypeResourceExhausted, span, RESOURCE_MESSAGE);
    }
    let found = match try_clone_resolution_string(spelling, span, RESOURCE_MESSAGE) {
        Ok(found) => found,
        Err(failure) => return failure,
    };
    let mut diagnostic = Diagnostic::new(
        ResolveReason::ImportConflict,
        SourceLabel::new(span, "this syntax spelling is already imported"),
    );
    if let Some((related, implicit)) = related {
        let label = if implicit {
            "this module implicitly selects the prelude operator"
        } else {
            "the other operator is selected here"
        };
        diagnostic.related.push(SourceLabel::new(related, label));
        diagnostic.found = Some(found);
        return ResolveError::from(diagnostic)
            .with_context(ResolveContext::InfixSyntaxConflict { implicit });
    }
    diagnostic.found = Some(found);
    diagnostic.into()
}

fn lookup_error(
    scope: ResolveContext,
    span: crate::source::Span,
    name: &str,
    message: &str,
) -> ResolveError {
    let reason = match scope {
        ResolveContext::Term => ResolveReason::UnknownName,
        ResolveContext::Type
        | ResolveContext::EffectRowParameter
        | ResolveContext::InterfaceParameter => ResolveReason::UnknownType,
        ResolveContext::Constructor => ResolveReason::UnknownConstructor,
        ResolveContext::Interface => ResolveReason::UnknownInterface,
        ResolveContext::Effect | ResolveContext::ExportedEffect => ResolveReason::UnknownEffect,
        ResolveContext::MixedTypeRowRoles => ResolveReason::TypeKind,
        ResolveContext::SyntaxNameReservation | ResolveContext::InfixSyntaxConflict { .. } => {
            ResolveReason::ImportConflict
        }
        ResolveContext::IdentityExhaustion(_) => ResolveReason::BinderIdExhausted,
        ResolveContext::Kind(_)
        | ResolveContext::DependencySummaryMismatch
        | ResolveContext::DeclarationOrder { .. }
        | ResolveContext::WorkState { .. }
        | ResolveContext::MissingFileScope
        | ResolveContext::MissingLexicalScope
        | ResolveContext::MissingNominalScope
        | ResolveContext::MissingConstructorScope
        | ResolveContext::ForeignContract(_) => ResolveReason::InternalState,
        ResolveContext::PrivateExport
        | ResolveContext::MissingExport
        | ResolveContext::MissingModuleAlias => ResolveReason::UnavailableExport,
    };
    let mut diagnostic = Diagnostic::new(reason, SourceLabel::new(span, message));
    diagnostic.found = Some(name.to_owned());
    ResolveError::new(diagnostic, Some(scope))
}

fn imported_nominal_merge_error(
    failure: ImportedNominalMergeFailure,
    span: crate::source::Span,
) -> ResolveError {
    match failure {
        ImportedNominalMergeFailure::Kind(context) => kind_context_error(
            context,
            span,
            "imported routes disagree about nominal metadata",
        )
        .with_context(ResolveContext::WorkState {
            part: "imported-nominal-metadata",
            problem: "mismatch",
        }),
        ImportedNominalMergeFailure::Conflict => error(
            ResolveReason::InternalState,
            span,
            "imported routes disagree about nominal metadata",
        )
        .with_context(ResolveContext::WorkState {
            part: "imported-nominal-metadata",
            problem: "mismatch",
        }),
        ImportedNominalMergeFailure::TypeResource => error(
            ResolveReason::TypeResourceExhausted,
            span,
            "imported nominal authentication exceeded its type-work budget",
        ),
        ImportedNominalMergeFailure::ConstraintResource => error(
            ResolveReason::ConstraintResourceExhausted,
            span,
            "imported nominal authentication exceeded its constraint-work budget",
        ),
    }
}

fn imported_fact_comparison_error(
    failure: ResolvedBuildFailure,
    span: crate::source::Span,
) -> ResolveError {
    match failure {
        ResolvedBuildFailure::Kind(context) => kind_context_error(
            context,
            span,
            "alternate imported-fact comparison encountered invalid retained state",
        )
        .with_context(ResolveContext::WorkState {
            part: "imported-fact-comparison",
            problem: "wrong",
        }),
        ResolvedBuildFailure::TypeResource => error(
            ResolveReason::TypeResourceExhausted,
            span,
            "alternate imported-fact comparison exceeded its type-work budget",
        ),
        ResolvedBuildFailure::ConstraintResource => error(
            ResolveReason::ConstraintResourceExhausted,
            span,
            "alternate imported-fact comparison exceeded its constraint-work budget",
        ),
        ResolvedBuildFailure::InvalidState => error(
            ResolveReason::InternalState,
            span,
            "alternate imported-fact comparison encountered invalid retained state",
        )
        .with_context(ResolveContext::WorkState {
            part: "imported-fact-comparison",
            problem: "wrong",
        }),
    }
}

#[cfg(test)]
fn same_kinded_parameters_with_constraint_budget(
    parameters: &[(TypeVariableId, Kind)],
    binders: &[ResolvedTypeVariable],
    budget: &mut InterfaceConstraintBudget,
) -> Result<bool, ()> {
    if parameters.len() != binders.len() {
        return Ok(false);
    }
    for ((parameter, kind), binder) in parameters.iter().zip(binders) {
        budget.charge(1)?;
        if *parameter != binder.id {
            return Ok(false);
        }
        if !same_kind_with_charge(kind, &binder.kind, || budget.charge(1))? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_kinded_parameters_with_two_binder_slices(
    parameters: &[(TypeVariableId, Kind)],
    first: &[ResolvedTypeVariable],
    second: &[ResolvedTypeVariable],
    budget: &mut InterfaceConstraintBudget,
) -> Result<bool, ()> {
    let expected = first.len().checked_add(second.len()).ok_or(())?;
    if parameters.len() != expected {
        return Ok(false);
    }
    for ((parameter, kind), binder) in parameters.iter().zip(first.iter().chain(second)) {
        budget.charge(1)?;
        if *parameter != binder.id {
            return Ok(false);
        }
        if !same_kind_with_charge(kind, &binder.kind, || budget.charge(1))? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn import_conflict(span: crate::source::Span, spelling: &str) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::ImportConflict,
        SourceLabel::new(span, "this file-wide name is already bound"),
    );
    diagnostic.found = Some(spelling.to_owned());
    diagnostic.into()
}

fn summary_withheld_import(
    summary: &ExportSummary,
    namespace: WithheldNamespace,
    spelling: &str,
) -> Option<WithheldImport> {
    summary
        .withheld_export(namespace, spelling)
        .map(|withheld| WithheldImport {
            kind: withheld.kind,
            declaration: withheld
                .origin
                .as_ref()
                .map(crate::source::Origin::primary_span),
        })
}

fn withheld_export_error(
    span: crate::source::Span,
    spelling: &str,
    withheld: Option<WithheldImport>,
) -> ResolveError {
    let (reason, message, context) = match withheld.map(|withheld| withheld.kind) {
        Some(WithheldExportKind::Private) => (
            ResolveReason::UnavailableExport,
            "this declaration is private to its defining module",
            Some(ResolveContext::PrivateExport),
        ),
        Some(WithheldExportKind::OpaqueConstructor) => (
            ResolveReason::OpaqueConstructor,
            "this constructor belongs to an opaque type",
            None,
        ),
        None => (
            ResolveReason::UnavailableExport,
            "the dependency exports no declaration with this spelling",
            Some(ResolveContext::MissingExport),
        ),
    };
    let mut diagnostic = Diagnostic::new(reason, SourceLabel::new(span, message));
    if let Some(declaration) = withheld.and_then(|withheld| withheld.declaration) {
        diagnostic.related.push(SourceLabel::new(
            declaration,
            "the inaccessible declaration is here",
        ));
    }
    diagnostic.found = Some(spelling.to_owned());
    ResolveError::new(diagnostic, context)
}

fn unknown_interface_error(span: crate::source::Span, spelling: &str) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::UnknownInterface,
        SourceLabel::new(span, "this interface is not declared"),
    );
    diagnostic.found = Some(spelling.to_owned());
    ResolveError::new(diagnostic, Some(ResolveContext::Interface))
}

fn unknown_determination_parameter_error(name: &SurfaceName) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::UnknownType,
        SourceLabel::new(
            name.span,
            "this name is not a parameter of the owning interface",
        ),
    );
    diagnostic.expected = Some("interface parameter".to_owned());
    diagnostic.found = Some(name.text.clone());
    ResolveError::new(diagnostic, Some(ResolveContext::InterfaceParameter))
}

fn interface_kind_error(span: crate::source::Span, spelling: &str) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::InterfaceKind,
        SourceLabel::new(span, "this name does not denote an interface"),
    );
    diagnostic.expected = Some("interface".to_owned());
    diagnostic.found = Some(spelling.to_owned());
    diagnostic.into()
}

fn effect_kind_error(span: crate::source::Span, spelling: &str) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::EffectKind,
        SourceLabel::new(span, "this uppercase name does not denote an effect"),
    );
    diagnostic.expected = Some("effect".to_owned());
    diagnostic.found = Some(spelling.to_owned());
    diagnostic.into()
}

fn type_kind_error(span: crate::source::Span, spelling: &str) -> ResolveError {
    let mut diagnostic = Diagnostic::new(
        ResolveReason::TypeKind,
        SourceLabel::new(span, "an interface cannot be used as a value type"),
    );
    diagnostic.expected = Some("type".to_owned());
    diagnostic.found = Some(spelling.to_owned());
    diagnostic.into()
}

fn charged_lexical_scope_lookup<Identity: Copy>(
    scopes: &[HashMap<(String, usize), Identity>],
    name: &SurfaceName,
    budget: &mut TypeWorkBudget,
    message: &'static str,
) -> Result<Option<Identity>, ResolveError> {
    let key = (name.text.clone(), name.introduction);
    for scope in scopes.iter().rev() {
        budget
            .charge(1)
            .map_err(|()| error(ResolveReason::TypeResourceExhausted, name.span, message))?;
        if let Some(identity) = scope.get(&key).copied() {
            return Ok(Some(identity));
        }
    }
    Ok(None)
}

fn try_clone_resolution_string(
    value: &str,
    span: crate::source::Span,
    message: &'static str,
) -> Result<String, ResolveError> {
    let mut retained = String::new();
    retained
        .try_reserve_exact(value.len())
        .map_err(|_| error(ResolveReason::TypeResourceExhausted, span, message))?;
    retained.push_str(value);
    Ok(retained)
}

fn validate_interface_type_parameters(
    parameters: &[SurfaceTypeParameter],
    owner_span: crate::source::Span,
    budget: &mut TypeWorkBudget,
) -> Result<(), ResolveError> {
    budget.charge(parameters.len()).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "interface type-parameter validation exceeded its type-work budget",
        )
    })?;
    let mut first = HashMap::new();
    first.try_reserve(parameters.len()).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "interface type-parameter validation could not reserve duplicate storage",
        )
    })?;
    for parameter in parameters {
        if let Some(first_span) = first.insert(parameter.name.text.as_str(), parameter.name.span) {
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateTypeParameter,
                SourceLabel::new(
                    parameter.name.span,
                    "this type parameter is already declared",
                ),
            );
            diagnostic.related.push(SourceLabel::new(
                first_span,
                "the first type parameter is here",
            ));
            diagnostic.found = Some(parameter.name.text.clone());
            return Err(diagnostic.into());
        }
    }
    Ok(())
}

fn validate_explicit_type_parameters(
    parameters: Option<&[SurfaceTypeParameter]>,
) -> Result<HashSet<&str>, ResolveError> {
    let Some(parameters) = parameters else {
        return Ok(HashSet::new());
    };
    let mut declared = HashSet::with_capacity(parameters.len());
    let mut first = HashMap::with_capacity(parameters.len());
    for parameter in parameters {
        if let Some(first_span) = first.insert(
            (parameter.name.text.as_str(), parameter.name.introduction),
            parameter.name.span,
        ) {
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateTypeParameter,
                SourceLabel::new(
                    parameter.name.span,
                    "this type parameter is already declared",
                ),
            );
            diagnostic.related.push(SourceLabel::new(
                first_span,
                "the first type parameter is here",
            ));
            diagnostic.found = Some(parameter.name.text.clone());
            return Err(diagnostic.into());
        }
        declared.insert(parameter.name.text.as_str());
    }
    Ok(declared)
}

fn validate_method_type_parameters<'a>(
    owners: &'a [SurfaceTypeParameter],
    parameters: Option<&'a [SurfaceTypeParameter]>,
    owner_span: crate::source::Span,
    budget: &mut TypeWorkBudget,
) -> Result<HashSet<&'a str>, ResolveError> {
    let Some(parameters) = parameters else {
        budget.charge(owners.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                owner_span,
                "method type-parameter owner validation exceeded its type-work budget",
            )
        })?;
        let mut declared = HashSet::new();
        declared.try_reserve(owners.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                owner_span,
                "method type-parameter validation could not reserve owner storage",
            )
        })?;
        for owner in owners {
            declared.insert(owner.name.text.as_str());
        }
        return Ok(declared);
    };
    let entry_count = parameters.len().checked_add(owners.len()).ok_or_else(|| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "method type-parameter validation size is not representable",
        )
    })?;
    let validation_work = entry_count.checked_mul(2).ok_or_else(|| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "method type-parameter validation size is not representable",
        )
    })?;
    budget.charge(validation_work).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "method type-parameter validation exceeded its type-work budget",
        )
    })?;
    let mut declared = HashSet::new();
    declared.try_reserve(entry_count).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "method type-parameter validation could not reserve declaration storage",
        )
    })?;
    let mut first = HashMap::new();
    first.try_reserve(entry_count).map_err(|_| {
        error(
            ResolveReason::TypeResourceExhausted,
            owner_span,
            "method type-parameter validation could not reserve duplicate storage",
        )
    })?;
    for owner in owners {
        declared.insert(owner.name.text.as_str());
        first.insert(owner.name.text.as_str(), owner.name.span);
    }
    for parameter in parameters {
        if let Some(first_span) = first.insert(parameter.name.text.as_str(), parameter.name.span) {
            let mut diagnostic = Diagnostic::new(
                ResolveReason::DuplicateTypeParameter,
                SourceLabel::new(
                    parameter.name.span,
                    "this type parameter is already declared",
                ),
            );
            diagnostic.related.push(SourceLabel::new(
                first_span,
                "the first type parameter is here",
            ));
            diagnostic.found = Some(parameter.name.text.clone());
            return Err(diagnostic.into());
        }
        declared.insert(parameter.name.text.as_str());
    }
    Ok(declared)
}

#[cfg(test)]
thread_local! {
    static SURFACE_KIND_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static SURFACE_KIND_ARROWS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static SURFACE_KIND_REBUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn reset_surface_kind_conversion_counts() {
    SURFACE_KIND_VISITS.set(0);
    SURFACE_KIND_ARROWS.set(0);
    SURFACE_KIND_REBUILT.set(0);
}

#[cfg(test)]
fn surface_kind_conversion_counts() -> (usize, usize, usize) {
    (
        SURFACE_KIND_VISITS.get(),
        SURFACE_KIND_ARROWS.get(),
        SURFACE_KIND_REBUILT.get(),
    )
}

fn surface_kind_to_kind(root: &SurfaceKind, budget: &mut TypeWorkBudget) -> Result<Kind, ()> {
    enum Task<'a> {
        Visit(&'a SurfaceKind),
        Arrow,
    }

    // Every source node has one lifecycle slot. A leaf moves from `Visit` to
    // one rebuilt `Kind::Type`; a function node moves from `Visit` through one
    // `Arrow` continuation to one rebuilt `Kind::Arrow`. Only `Visit` is new
    // semantic work and is charged exactly once. Therefore D source arrows and
    // D+1 leaves have the complete boundary N=2D+1; continuation and rebuilt
    // states do not add a second traversal charge.
    let mut work = vec![Task::Visit(root)];
    let mut rebuilt = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            Task::Visit(kind) => {
                #[cfg(test)]
                SURFACE_KIND_VISITS.set(SURFACE_KIND_VISITS.get().saturating_add(1));
                budget.charge(1)?;
                match &kind.kind {
                    SurfaceKindKind::Scope => {
                        rebuilt.push(Kind::Scope);
                        #[cfg(test)]
                        SURFACE_KIND_REBUILT.set(SURFACE_KIND_REBUILT.get().saturating_add(1));
                    }

                    SurfaceKindKind::Type => {
                        rebuilt.push(Kind::Type);
                        #[cfg(test)]
                        SURFACE_KIND_REBUILT.set(SURFACE_KIND_REBUILT.get().saturating_add(1));
                    }
                    SurfaceKindKind::EffectRow => {
                        rebuilt.push(Kind::EffectRow);
                        #[cfg(test)]
                        SURFACE_KIND_REBUILT.set(SURFACE_KIND_REBUILT.get().saturating_add(1));
                    }
                    SurfaceKindKind::Function { domain, codomain } => {
                        work.push(Task::Arrow);
                        work.push(Task::Visit(codomain));
                        work.push(Task::Visit(domain));
                    }
                }
            }
            Task::Arrow => {
                #[cfg(test)]
                SURFACE_KIND_ARROWS.set(SURFACE_KIND_ARROWS.get().saturating_add(1));
                let codomain = rebuilt.pop().ok_or(())?;
                let domain = rebuilt.pop().ok_or(())?;
                rebuilt.push(Kind::Arrow(Box::new(domain), Box::new(codomain)));
                #[cfg(test)]
                SURFACE_KIND_REBUILT.set(SURFACE_KIND_REBUILT.get().saturating_add(1));
            }
        }
    }
    rebuilt.pop().ok_or(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FreeTypeNameRole {
    Type,
    EffectRow,
}

struct FreeTypeName {
    name: SurfaceName,
    role: FreeTypeNameRole,
}

fn retain_free_type_name<'a>(
    name: &'a SurfaceName,
    role: FreeTypeNameRole,
    seen: &mut HashMap<&'a str, Option<FreeTypeNameRole>>,
    output: &mut Vec<FreeTypeName>,
    reject_mixed_roles: bool,
) -> Result<(), ResolveError> {
    match seen.entry(name.text.as_str()) {
        std::collections::hash_map::Entry::Vacant(entry) => {
            entry.insert(Some(role));
            output.push(FreeTypeName {
                name: name.clone(),
                role,
            });
            Ok(())
        }
        std::collections::hash_map::Entry::Occupied(entry) => match entry.get() {
            Some(existing) if reject_mixed_roles && *existing != role => Err(lookup_error(
                ResolveContext::MixedTypeRowRoles,
                name.span,
                &name.text,
                "this parameter name is used both as an ordinary type and as an effect-row tail",
            )),
            None | Some(_) => Ok(()),
        },
    }
}

impl Resolver<'_, '_> {
    fn is_free_type_name(
        &mut self,
        reference: &SurfaceReference,
        declared: &HashSet<&str>,
    ) -> Result<bool, ResolveError> {
        let SurfaceReference::Unqualified(name) = reference else {
            return Ok(false);
        };
        if declared.contains(name.text.as_str()) {
            return Ok(true);
        }
        if self.type_names.contains_key(&name.text) || self.interface_names.contains_key(&name.text)
        {
            return Ok(false);
        }
        if name.introduction == 0 {
            return Ok(true);
        }

        let exhausted = || {
            error(
                ResolveReason::TypeResourceExhausted,
                name.span,
                "contextual free type discovery exceeded its work budget",
            )
        };
        // Copy, hash, and compare the key before probing the authenticated facts.
        self.type_work
            .charge(name.text.len().saturating_mul(3).saturating_add(1))
            .map_err(|()| exhausted())?;
        let key = (name.text.clone(), name.introduction);
        if self.syntax_nominals.contains_key(&key) {
            return Ok(false);
        }

        self.type_work.charge(1).map_err(|()| exhausted())?;
        let Some(inputs) = self.syntax_inputs else {
            return Ok(true);
        };
        let Some(owner) = self
            .syntax_expansion
            .as_ref()
            .and_then(|expansion| expansion.owner(name.introduction))
        else {
            return Ok(true);
        };
        let Some(owner_index) = owner.owner else {
            return Ok(true);
        };
        let checked = inputs.owners.get(owner_index);
        let terms = inputs.terms.get(owner_index);

        // This lookup sizes the existing retention route; it does not decide which
        // owner or nominal is valid. The retention call below remains authoritative.
        self.type_work
            .charge(name.text.len().saturating_mul(2).saturating_add(1))
            .map_err(|()| exhausted())?;
        let original_len = terms
            .and_then(|terms| terms.targeted_nominal(&name.text))
            .map_or(0, |(_, original, _)| original.len());
        let nominal_count = checked.map_or(0, |owner| owner.registry().nominals().len());
        let route_count = checked.map_or(0, |owner| owner.direct_dependencies().len());
        let diagnostic_copies = name.diagnostic.as_ref().map_or(0, |location| {
            location
                .related
                .len()
                .saturating_mul(3)
                .saturating_add(location.frames.len().saturating_mul(2))
                .saturating_add(6)
        });

        // Insertion may rehash every existing owned key. Charge the sizing scan
        // before it starts, then charge key hashing and the grown table before the
        // existing retention path can mutate the map.
        let growth_work = if self.syntax_nominals.len() == self.syntax_nominals.capacity() {
            let count = self.syntax_nominals.len();
            self.type_work
                .charge(
                    self.syntax_nominals
                        .capacity()
                        .saturating_mul(2)
                        .saturating_add(1),
                )
                .map_err(|()| exhausted())?;
            self.syntax_nominals.keys().fold(
                count.saturating_add(1).saturating_mul(4),
                |work, (text, _)| work.saturating_add(text.len()),
            )
        } else {
            1
        };
        let retention_work = nominal_count
            .saturating_mul(name.text.len().saturating_add(1))
            .saturating_add(name.text.len().saturating_mul(8))
            .saturating_add(original_len.saturating_mul(2))
            .saturating_add(route_count)
            .saturating_add(inputs.owners.len())
            .saturating_add(diagnostic_copies)
            .saturating_add(growth_work)
            .saturating_add(8);
        self.type_work
            .charge(retention_work)
            .map_err(|()| exhausted())?;
        self.retain_syntax_reference(reference, crate::syntax::SyntaxNameNamespace::Type)?;
        Ok(!self.syntax_nominals.contains_key(&key))
    }

    fn collect_free_type_names<'a>(
        &mut self,
        root: &'a SurfaceType,
        declared: &HashSet<&str>,
        seen: &mut HashMap<&'a str, Option<FreeTypeNameRole>>,
        output: &mut Vec<FreeTypeName>,
        reject_mixed_roles: bool,
    ) -> Result<(), ResolveError> {
        enum Task<'a> {
            Visit(&'a SurfaceType),
            Slice(std::slice::Iter<'a, SurfaceType>),
            RowTail(&'a SurfaceName),
            Scope(&'a SurfaceReference),
        }

        let mut work = vec![Task::Visit(root)];
        while let Some(task) = work.pop() {
            let ty = match task {
                Task::Visit(ty) => ty,
                Task::Slice(mut remaining) => {
                    if let Some(next) = remaining.next() {
                        work.push(Task::Slice(remaining));
                        work.push(Task::Visit(next));
                    }
                    continue;
                }
                Task::Scope(reference) => {
                    self.type_work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            reference.span(),
                            "scope discovery exceeded its work budget",
                        )
                    })?;
                    if let SurfaceReference::Unqualified(name) = reference
                        && self.is_free_type_name(reference, declared)?
                    {
                        retain_free_type_name(
                            name,
                            FreeTypeNameRole::Type,
                            seen,
                            output,
                            reject_mixed_roles,
                        )?;
                    }
                    continue;
                }
                Task::RowTail(tail) => {
                    self.type_work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            tail.span,
                            "free type discovery exceeded its work budget",
                        )
                    })?;
                    retain_free_type_name(
                        tail,
                        FreeTypeNameRole::EffectRow,
                        seen,
                        output,
                        reject_mixed_roles,
                    )?;
                    continue;
                }
            };
            self.type_work.charge(1).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    ty.span,
                    "free type discovery exceeded its work budget",
                )
            })?;
            match &ty.kind {
                SurfaceTypeKind::Qualified { ty, support, .. } => {
                    if let Some(support) = support {
                        for atom in support.atoms.iter().rev() {
                            if let crate::surface::SurfaceSupportAtom::Scope(scope) = atom {
                                work.push(Task::Scope(scope));
                            }
                            // A projection never introduces or kind-infers a formal.
                        }
                    }
                    work.push(Task::Visit(ty));
                }
                SurfaceTypeKind::RowArgument(row) => {
                    if let Some(tail) = &row.tail {
                        work.push(Task::RowTail(tail));
                    }
                    for effect in row.effects.iter().rev() {
                        work.push(Task::Slice(effect.arguments.iter()));
                    }
                }
                SurfaceTypeKind::Named(reference) => {
                    if let SurfaceReference::Unqualified(name) = reference
                        && self.is_free_type_name(reference, declared)?
                    {
                        retain_free_type_name(
                            name,
                            FreeTypeNameRole::Type,
                            seen,
                            output,
                            reject_mixed_roles,
                        )?;
                    }
                }
                SurfaceTypeKind::Application {
                    constructor,
                    arguments,
                } => {
                    if let SurfaceReference::Unqualified(name) = constructor
                        && self.is_free_type_name(constructor, declared)?
                    {
                        retain_free_type_name(
                            name,
                            FreeTypeNameRole::Type,
                            seen,
                            output,
                            reject_mixed_roles,
                        )?;
                    }
                    work.push(Task::Slice(arguments.iter()));
                }
                SurfaceTypeKind::Tuple(elements) => work.push(Task::Slice(elements.iter())),
                SurfaceTypeKind::Function(function) => {
                    if let Some(authority) = &function.authority {
                        for step in authority.steps.iter().rev() {
                            work.push(Task::Scope(&step.scope));
                        }
                    }
                    if let Some(effects) = &function.effects {
                        if let Some(tail) = &effects.tail {
                            work.push(Task::RowTail(tail));
                        }
                        for effect in effects.effects.iter().rev() {
                            work.push(Task::Slice(effect.arguments.iter()));
                        }
                    }
                    work.push(Task::Visit(&function.codomain));
                    work.push(Task::Visit(&function.domain));
                }
                SurfaceTypeKind::Bytes
                | SurfaceTypeKind::String
                | SurfaceTypeKind::Int
                | SurfaceTypeKind::Bool
                | SurfaceTypeKind::Unit => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod module_tests;
mod qualified;

#[cfg(test)]
mod qualified_tests;

#[cfg(test)]
mod tests {
    #[test]
    fn written_effect_arity_origins_are_exact_atomic_and_retryable() {
        use crate::source::{ByteRange, SourceFile};
        let source = SourceFile::new("written-effect-origin.ash", "origin").unwrap();
        let span = source.span(ByteRange::new(0, 6).unwrap()).unwrap();
        let module = ModuleId::new(0);
        let effect = EffectId::new(module, 0);
        const HEADER_LOOKUP: usize = 1;
        const ORIGIN_RECORD: usize = 1;
        const EXACT_WORK: usize = HEADER_LOOKUP + ORIGIN_RECORD;
        let mut resolver =
            Resolver::with_type_work(module, TypeWorkBudget::with_limit(EXACT_WORK - 1));
        resolver.local_effect_headers.push((1, span));
        let failure = resolver
            .retain_written_effect_arity(effect, span, span, 2, Some(7))
            .expect_err("the origin record must be charged before retention");
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert!(resolver.written_effect_arities.is_empty());
        assert_eq!(resolver.type_work.used(), HEADER_LOOKUP);

        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        resolver
            .retain_written_effect_arity(effect, span, span, 2, Some(7))
            .expect("the exact source-origin budget must be retryable");
        assert_eq!(resolver.type_work.used(), EXACT_WORK);
        let [origin] = resolver.written_effect_arities.as_slice() else {
            panic!("exactly one malformed written application")
        };
        assert_eq!(origin.effect, effect);
        assert_eq!(origin.owner, span);
        assert_eq!(origin.application, span);
        assert_eq!(origin.declaration, span);
        assert_eq!((origin.expected, origin.supplied), (1, 2));
        assert_eq!(origin.first_argument_root, Some(7));

        resolver.written_effect_arities.clear();
        resolver.type_work = TypeWorkBudget::with_limit(HEADER_LOOKUP);
        resolver
            .retain_written_effect_arity(effect, span, span, 1, Some(7))
            .expect("an arity-correct application retains no diagnostic record");
        assert!(resolver.written_effect_arities.is_empty());
        assert_eq!(resolver.type_work.used(), HEADER_LOOKUP);
    }

    #[test]
    fn imported_kind_context_reaches_presentation() {
        use crate::{
            message::{Catalogue, Locale},
            presentation::{compile_resolve_diagnostic, write_human, write_json},
        };
        let declaration = crate::source::SourceFile::new("declaration.ash", "binder").unwrap();
        let importer = crate::source::SourceFile::new("importer.ash", "import").unwrap();
        let origin = declaration
            .span(crate::source::ByteRange::new(0, 6).unwrap())
            .unwrap();
        let import = importer
            .span(crate::source::ByteRange::new(0, 6).unwrap())
            .unwrap();
        let kind = Kind::Type;
        let mut environments = crate::kind::KindEnvironments::new();
        let identity = TypeVariableId::new(0);
        environments
            .insert_declared(identity, &kind, origin, &mut TypeWorkBudget::with_limit(1))
            .unwrap();
        let failure = environments
            .insert_declared(identity, &kind, origin, &mut TypeWorkBudget::with_limit(1))
            .unwrap_err();
        let context = failure.internal_context().unwrap();
        for span in [origin, import] {
            for failure in [
                imported_fact_comparison_error(ResolvedBuildFailure::Kind(context), span),
                imported_nominal_merge_error(ImportedNominalMergeFailure::Kind(context), span),
                kind_context_error(context, span, "ignored legacy description"),
            ] {
                assert_eq!(failure.reason, ResolveReason::InternalState);
                assert_eq!(failure.kind_context(), Some(context));
                let view =
                    compile_resolve_diagnostic(&failure, &[&declaration, &importer]).unwrap();
                for locale in [Locale::English, Locale::Bulgarian] {
                    let mut output = Vec::new();
                    write_human(&mut output, &view, &Catalogue::new(locale).unwrap()).unwrap();
                    if locale == Locale::English {
                        assert!(
                            String::from_utf8(output)
                                .unwrap()
                                .contains("duplicate type-variable identity")
                        );
                    }
                }
                let mut output = Vec::new();
                write_json(&mut output, &view).unwrap();
                let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
                assert_eq!(json["responsibility"], "compiler");
                assert_eq!(json["facts"][0]["name"], "kind_cause");
                assert_eq!(json["facts"][0]["value"], "duplicate-binder");
                let labels = json["labels"].as_array().unwrap();
                assert_eq!(labels.len(), if span == origin { 1 } else { 2 });
                if span != origin {
                    assert_eq!(labels[1]["relationship"], "kind_failure_origin");
                }
                assert!(compile_resolve_diagnostic(&failure, &[&importer]).is_err());
            }
        }
    }
    use std::{
        fs,
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
    };

    use super::*;
    use crate::elaborate::check_module;
    use crate::module::{ModuleRoots, load_module_graph};
    use crate::source::{ByteRange, SourceFile};
    use crate::surface::{
        SurfaceDefinitionKind, SurfaceExprKind, SurfaceLocalDeclaration, SurfaceName,
        SurfaceTypeKind,
    };
    use crate::types::{TYPE_WORK_LIMIT, kind_node_charge_visits, reset_kind_node_charge_visits};
    use crate::{
        lexer::lex,
        parser::{parse, project_module},
    };

    static IMPORT_BUDGET_FIXTURE_IDS: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn capture_type_metadata_excludes_only_lexical_fact_demand_and_retries_exactly() {
        let source = SourceFile::new("capture-metadata", "x").unwrap();
        let span = source.span(ByteRange::new(0, 1).unwrap()).unwrap();
        let module = ModuleId::new(9_093);
        let lexical = NominalTypeId::lexical(module, 0);
        let missing = NominalTypeId::new(module, 0);
        let summary =
            ExportSummary::test_fixture(module, Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let root = Type::Tuple(Box::new([Type::Nominal(lexical), Type::Int]));
        let run = |budget| {
            let mut resolver = Resolver::with_type_work(ModuleId::new(9_094), budget);
            let result = resolver.retain_capture_type_metadata(&root, &summary, span);
            assert!(resolver.imported.nominal(lexical).is_none());
            (result, resolver.type_work.used())
        };
        let (result, exact) = run(TypeWorkBudget::unbounded());
        result.unwrap();
        assert!(exact >= 3);
        for limit in [0, exact - 1] {
            assert_eq!(
                run(TypeWorkBudget::with_limit(limit)).0.unwrap_err().reason,
                ResolveReason::TypeResourceExhausted
            );
        }
        for _ in 0..2 {
            let (result, used) = run(TypeWorkBudget::with_limit(exact));
            result.unwrap();
            assert_eq!(used, exact);
        }
        let mut resolver = Resolver::new(ModuleId::new(9_094));
        assert_eq!(
            resolver
                .retain_type_nominals(&root, &summary, span)
                .unwrap_err()
                .reason,
            ResolveReason::InternalState,
            "ordinary exported types must still require nominal facts"
        );
        assert_eq!(
            resolver
                .retain_capture_type_metadata(&Type::Nominal(missing), &summary, span)
                .unwrap_err()
                .reason,
            ResolveReason::InternalState,
            "a missing ordinary capture nominal is still invalid"
        );
        let effect_type = Type::function_computation(
            Type::Unit,
            crate::types::ComputationType::new(
                Type::Int,
                crate::types::EffectRow::singleton(crate::types::EffectInstance::new(
                    crate::types::EffectId::new(module, 0),
                    Box::new([]),
                )),
            ),
        );
        assert_eq!(
            resolver
                .retain_capture_type_metadata(&effect_type, &summary, span)
                .unwrap_err()
                .reason,
            ResolveReason::InternalState,
            "signature-only effects still require authenticated metadata"
        );
    }

    std::thread_local! {
        static OBSERVED_CHECKED_CAPTURE_WORK: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
        static OBSERVED_LATE_CHECKED_CAPTURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    fn observe_late_checked_capture(
        exported: &ExportedGlobal,
        _owner: SyntaxOwnerLookup<'_>,
        _span: Span,
    ) {
        if exported
            .publication
            .as_ref()
            .is_some_and(|fact| fact.spelling == "value")
        {
            OBSERVED_LATE_CHECKED_CAPTURE.set(true);
        }
    }

    fn observe_checked_capture(
        exported: &ExportedGlobal,
        owner: SyntaxOwnerLookup<'_>,
        span: Span,
    ) {
        let Some(publication) = &exported.publication else {
            return;
        };
        if publication.spelling != "is_first" {
            return;
        }
        // Exercise the exact live checked owner and graph synchronously. Keeping
        // any Arc beyond this callback would change their normal uniqueness.
        CHECKED_CAPTURE_OBSERVER.with(|observer| observer.set(None));
        let defining = owner
            .graph
            .iter()
            .find(|checked| {
                checked
                    .registry()
                    .nominals()
                    .iter()
                    .any(|nominal| nominal.spelling == "QuoteHoles")
            })
            .expect("the checked graph retains the genuine quote owner");
        let identity = defining
            .registry()
            .nominals()
            .iter()
            .find(|nominal| nominal.spelling == "QuoteHoles")
            .unwrap()
            .id;
        let original = defining.syntax_nominal_fact(identity).unwrap();
        assert!(owner.owner.exports().nominal_fact(identity).is_none());
        assert!(defining.exports().nominal_fact(identity).is_none());

        let run = |limit, graph: &[Arc<crate::resolved::CheckedModule>]| {
            let mut resolver = Resolver::with_budgets(
                ModuleId::new(90_311),
                TypeWorkBudget::with_limit(limit),
                InterfaceConstraintBudget::with_limit(usize::MAX),
            );
            resolver.type_work.charge(17).unwrap();
            let result = resolver.retain_imported_global_from_owner(
                exported,
                owner.owner.exports(),
                span,
                &mut CaptureGraphVisits::default(),
                Some(SyntaxOwnerLookup {
                    owner: owner.owner,
                    graph,
                }),
            );
            (result, resolver)
        };

        let (result, measured) = run(usize::MAX, owner.graph);
        result.expect("the real capture closure is retained");
        let used = measured.type_work.used();
        assert!(used > 17);

        // Observe every actually reached ordinary capture nominal whose fact
        // must come from its checked owner, not just the known QuoteHoles ID.
        let mut observed_work = TypeWorkBudget::unbounded();
        let mut referenced = HashSet::new();
        for ty in exported.capture.types(&mut observed_work).unwrap() {
            crate::resolved::collect_nominal_identities(ty, &mut referenced, &mut observed_work)
                .unwrap();
        }
        let mut checked_missing = HashSet::new();
        for id in referenced {
            if id.is_lexical() {
                continue;
            }
            let summary = if owner.owner.exports().nominal_fact(id).is_some() {
                owner.owner.exports()
            } else {
                owner.nominal_summary(id).unwrap_or(owner.owner.exports())
            };
            if summary.nominal_fact(id).is_some() || owner.private_nominal(id).is_some() {
                continue;
            }
            let checked = owner
                .graph
                .iter()
                .find(|checked| checked.module() == id.module())
                .expect("the reached ordinary nominal has its real checked module");
            let fact = checked
                .syntax_nominal_fact(id)
                .expect("the exact checked nominal exists");
            let retained = measured
                .imported
                .nominal(id)
                .expect("the reached fact is retained");
            assert_eq!(retained.id, id);
            assert_eq!(retained.access, ImportedTypeAccess::Hidden);
            assert!(retained.constructors.is_empty());
            assert_eq!(retained.declaration_kind, fact.declaration_kind);
            assert_eq!(retained.parameter_count, fact.parameter_count);
            assert_eq!(retained.constructor_count, fact.constructor_count);
            assert_eq!(retained.parameters.as_ref(), fact.parameters);
            assert_eq!(retained.representation.as_ref(), fact.representation);
            assert_eq!(
                retained.representation_provenance.as_ref(),
                fact.representation_provenance
            );
            assert_eq!(retained.display_spelling.as_deref(), fact.display_spelling);
            assert_eq!(retained.display_is_private, fact.display_is_private);
            assert_eq!(&retained.origin, fact.origin);
            assert!(!measured.type_names.values().any(|named| *named == id));
            assert!(
                fact.constructors
                    .iter()
                    .all(|constructor| measured.imported.constructor(*constructor).is_none())
            );

            assert_ne!(owner.owner.module(), id.module());
            assert!(owner.private_nominal(id).is_none());
            let mut ordinary = Resolver::new(ModuleId::new(90_312));
            let refusal = ordinary.retain_type_nominals_with(
                &Type::Nominal(id),
                owner.owner.exports(),
                span,
                false,
                Some(owner),
            );
            assert_eq!(refusal.unwrap_err().reason, ResolveReason::InternalState);
            assert!(ordinary.imported.nominal(id).is_none());
            checked_missing.insert(id);
        }
        assert!(checked_missing.contains(&identity));
        eprintln!(
            "actual checked capture missing nominal IDs: {}",
            checked_missing.len()
        );

        // Exercise the checked-capture merge itself with the actual borrowed
        // fact, including reached table growth and a conflicting origin.
        let candidate = crate::resolved::ImportedNominalFactRef {
            constructors: &[],
            access: ImportedTypeAccess::Hidden,
            ..original
        };
        let merge = |limit| {
            let mut facts = ImportedFacts::default();
            let mut work = TypeWorkBudget::with_limit(limit);
            let mut constraints = InterfaceConstraintBudget::with_limit(usize::MAX);
            work.charge(17).unwrap();
            let result = facts
                .prepare_checked_capture_nominal_merge(candidate, &mut work, &mut constraints)
                .and_then(|prepared| facts.commit_nominal_merge(prepared));
            (result, facts, work.used())
        };
        let (merged, mut facts, merge_work) = merge(usize::MAX);
        merged.expect("the actual hidden fact stages and commits");
        assert!(merge_work > 19, "the reached table growth is charged");
        assert_eq!(
            facts.nominal(identity).unwrap().access,
            ImportedTypeAccess::Hidden
        );
        let (short, untouched, _) = merge(merge_work - 1);
        assert!(matches!(
            short,
            Err(ImportedNominalMergeFailure::TypeResource)
        ));
        assert!(untouched.nominal(identity).is_none());
        for _ in 0..2 {
            let (retry, exact, actual_work) = merge(merge_work);
            retry.expect("an exact fresh retry commits the actual hidden fact");
            assert_eq!(actual_work, merge_work);
            assert_eq!(
                exact.nominal(identity).unwrap().access,
                ImportedTypeAccess::Hidden
            );
        }
        let changed_origin = Origin::Source(span);
        assert_ne!(candidate.origin, &changed_origin);
        let conflicting = crate::resolved::ImportedNominalFactRef {
            origin: &changed_origin,
            ..candidate
        };
        let conflict = |facts: &mut ImportedFacts, limit| {
            let mut work = TypeWorkBudget::unbounded();
            let mut constraints = InterfaceConstraintBudget::with_limit(limit);
            let result = facts.prepare_checked_capture_nominal_merge(
                conflicting,
                &mut work,
                &mut constraints,
            );
            (result.map(|_| ()), constraints.used())
        };
        let (failure, conflict_work) = conflict(&mut facts, usize::MAX);
        assert!(matches!(
            failure,
            Err(ImportedNominalMergeFailure::Conflict)
        ));
        assert!(conflict_work > 0);
        let (short, _) = conflict(&mut facts, conflict_work - 1);
        assert!(matches!(
            short,
            Err(ImportedNominalMergeFailure::ConstraintResource)
        ));
        for _ in 0..2 {
            let (failure, exact_work) = conflict(&mut facts, conflict_work);
            assert!(matches!(
                failure,
                Err(ImportedNominalMergeFailure::Conflict)
            ));
            assert_eq!(exact_work, conflict_work);
            assert_eq!(&facts.nominal(identity).unwrap().origin, original.origin);
        }

        let retained = measured.imported.nominal(identity).unwrap();
        assert_eq!(retained.id, identity);
        assert_eq!(retained.access, ImportedTypeAccess::Hidden);
        assert!(retained.constructors.is_empty());
        assert_eq!(retained.declaration_kind, original.declaration_kind);
        assert_eq!(retained.parameter_count, original.parameter_count);
        assert_eq!(retained.constructor_count, original.constructor_count);
        assert_eq!(retained.parameters.as_ref(), original.parameters);
        assert_eq!(retained.representation.as_ref(), original.representation);
        assert_eq!(
            retained.representation_provenance.as_ref(),
            original.representation_provenance
        );
        assert_eq!(
            retained.display_spelling.as_deref(),
            original.display_spelling
        );
        assert_eq!(retained.display_is_private, original.display_is_private);
        assert_eq!(&retained.origin, original.origin);
        assert!(!measured.type_names.contains_key("QuoteHoles"));
        assert!(measured.syntax_nominals.is_empty());
        assert!(
            original
                .constructors
                .iter()
                .all(|id| measured.imported.constructor(*id).is_none())
        );

        let (short, _) = run(used - 1, owner.graph);
        assert_eq!(
            short.unwrap_err().reason,
            ResolveReason::TypeResourceExhausted
        );
        for _ in 0..2 {
            let (exact, resolver) = run(used, owner.graph);
            exact.expect("a fresh exact-work replay retains the same checked fact");
            assert_eq!(resolver.type_work.used(), used);
            assert_eq!(
                resolver.imported.nominal(identity).unwrap().access,
                ImportedTypeAccess::Hidden
            );
        }
        {
            let missing = owner
                .graph
                .iter()
                .filter(|checked| checked.module() != defining.module())
                .cloned()
                .collect::<Vec<_>>();
            let (missing_result, _) = run(usize::MAX, &missing);
            assert_eq!(
                missing_result.unwrap_err().reason,
                ResolveReason::InternalState
            );
        }
        let repeat = |limit| {
            let (first, mut resolver) = run(usize::MAX, owner.graph);
            first.expect("the initial real helper route is retained");
            resolver.type_work = TypeWorkBudget::with_limit(limit);
            resolver.type_work.charge(17).unwrap();
            let result = resolver.retain_imported_global_from_owner(
                exported,
                owner.owner.exports(),
                span,
                &mut CaptureGraphVisits::default(),
                Some(owner),
            );
            (result, resolver)
        };
        let (again, repeated) = repeat(usize::MAX);
        again.expect("the repeated actual helper route retains equal metadata");
        let repeated_work = repeated.type_work.used();
        assert!(repeated_work > 17);
        let (short, _) = repeat(repeated_work - 1);
        assert_eq!(
            short.unwrap_err().reason,
            ResolveReason::TypeResourceExhausted
        );
        for _ in 0..2 {
            let (exact, resolver) = repeat(repeated_work);
            exact.expect("fresh exact retries retain the same repeated checked helper");
            assert_eq!(resolver.type_work.used(), repeated_work);
        }
        OBSERVED_CHECKED_CAPTURE_WORK.set(Some(used));
    }

    #[test]
    fn checked_helper_capture_retains_actual_hidden_nominal_with_shared_work() {
        use crate::driver::{RunConfiguration, compile_path, execute};

        OBSERVED_CHECKED_CAPTURE_WORK.set(None);
        CHECKED_CAPTURE_OBSERVER.with(|observer| observer.set(Some(observe_checked_capture)));
        let compiled = compile_path(RunConfiguration {
            entry: std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("docs/design/macros/fixtures/generators/main.ash"),
            roots: crate::module::ModuleRoots::empty(),
        })
        .expect("the original checked generator graph compiles");
        CHECKED_CAPTURE_OBSERVER.with(|observer| observer.set(None));
        assert_eq!(execute(&compiled).unwrap().value_display(), "310");
        assert!(
            OBSERVED_CHECKED_CAPTURE_WORK.get().is_some(),
            "the actual checked private helper was reached"
        );
    }

    #[test]
    fn checked_capture_then_late_resolution_failure_publishes_no_caller() {
        const ENTRY: &str =
            "import dependency (value)\nmain : Unit -> Int\nmain () = missing(())\n";
        let fixture =
            ImportBudgetFixture::create(ENTRY, "pub value : Unit -> Int\nvalue () = 42\n");
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty()).unwrap();
        let entry = graph.module(graph.entry()).unwrap();
        let checked = checked_import_dependencies(&graph)
            .into_iter()
            .map(Arc::new)
            .collect::<Vec<_>>();
        let dependencies = entry
            .dependencies()
            .iter()
            .map(|edge| {
                DependencyExports::new(
                    edge,
                    checked
                        .iter()
                        .find(|owner| owner.module() == edge.target())
                        .unwrap()
                        .exports(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let mut binding_work = TypeWorkBudget::unbounded();
        let terms = checked
            .iter()
            .map(|owner| {
                crate::syntax::SyntaxOwnerBindings::new(
                    owner,
                    graph.module(owner.module()).unwrap(),
                    &checked,
                    &mut binding_work,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let owner_index = checked
            .iter()
            .position(|owner| owner.exports().term("value").is_some())
            .unwrap();
        let owner = &checked[owner_index];
        let usage = crate::syntax::SyntaxNameUse {
            name: SurfaceName {
                text: "value".into(),
                span: owner.span(),
                introduction: 1,
                introduced_at: Some(entry.surface().span),
                written: false,
                diagnostic: None,
            },
            qualifier: None,
            namespace: crate::syntax::SyntaxNameNamespace::Term,
            owner: owner_index,
            declaration: owner.span(),
            import_span: entry
                .dependencies()
                .iter()
                .find(|edge| edge.target() == owner.module())
                .unwrap()
                .import_span(),
        };
        OBSERVED_LATE_CHECKED_CAPTURE.set(false);
        CHECKED_CAPTURE_OBSERVER.with(|observer| observer.set(Some(observe_late_checked_capture)));
        let result = resolve_module_with_syntax(
            entry,
            &dependencies,
            &mut TypeWorkBudget::unbounded(),
            &mut InterfaceConstraintBudget::with_limit(usize::MAX),
            &[usage],
            &checked,
            &terms,
            None,
        );
        CHECKED_CAPTURE_OBSERVER.with(|observer| observer.set(None));
        assert!(OBSERVED_LATE_CHECKED_CAPTURE.get());
        let Err(ResolveModuleError::Resolution(failure)) = result else {
            panic!("the later missing caller name must prevent a completed module");
        };
        assert_eq!(failure.reason, ResolveReason::UnknownName);
        let missing = ENTRY.find("missing").unwrap() as u32;
        assert_eq!(failure.primary.span().range().start(), missing);
        assert_eq!(failure.primary.span().range().end(), missing + 7);
    }

    #[test]
    fn opaque_newtype_value_scheme_retains_canonical_closure_without_constructor_access() {
        let source = SourceFile::new("opaque-newtype-scheme.ash", "Token")
            .expect("the source fixture should fit");
        let span = source
            .span(ByteRange::new(0, 5).expect("the Token span should be ordered"))
            .expect("the Token span should fit");
        let module = ModuleId::new(9_089);
        let owner = NominalTypeId::new(module, 0);
        let summary = || {
            let mut summary = ExportSummary::test_fixture_with_access(
                module,
                Vec::new(),
                vec![(
                    "Token",
                    owner,
                    ExportedTypeAccess::Opaque,
                    Origin::Source(span),
                )],
                Vec::new(),
                Vec::new(),
                vec![("Token", Origin::Source(span))],
                Vec::new(),
            );
            assert!(
                summary.configure_first_public_nominal_as_opaque_newtype_for_test(
                    Type::Int,
                    ResolvedTypeProvenance::new(vec![ResolvedTypeProvenanceNode::Fact(span)], 0),
                    crate::types::ScopeSupport::empty(),
                )
            );
            summary
                .authenticate(
                    &mut TypeWorkBudget::default(),
                    &mut InterfaceConstraintBudget::default(),
                )
                .expect("the opaque source summary should authenticate");
            summary
        };
        let scheme = Type::Function(Box::new(Type::Unit), Box::new(Type::Nominal(owner)));

        // Every exact retry uses the same immutable summary/provenance
        // allocation; independent arenas intentionally pay structural equality.
        let summary = summary();
        let mut measured = Resolver::new(ModuleId::new(9_090));
        measured
            .retain_type_nominals(&scheme, &summary, span)
            .expect("a selected value scheme should retain the opaque newtype closure");
        let exact_work = measured.type_work.used();
        let retained = measured
            .imported
            .nominal(owner)
            .expect("the hidden closure should retain Token");
        assert_eq!(retained.access, ImportedTypeAccess::Hidden);
        assert!(retained.constructors.is_empty());
        assert_eq!(retained.representation, Some(Type::Int));
        assert!(
            measured
                .imported
                .constructor(ConstructorId::new(owner, 0))
                .is_none()
        );

        let mut short = Resolver::with_type_work(
            ModuleId::new(9_091),
            TypeWorkBudget::with_limit(exact_work - 1),
        );
        let error = short
            .retain_type_nominals(&scheme, &summary, span)
            .expect_err("one missing closure-retention cell should fail atomically");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert!(short.imported.nominal(owner).is_none());

        for _ in 0..2 {
            let mut exact = Resolver::with_type_work(
                ModuleId::new(9_092),
                TypeWorkBudget::with_limit(exact_work),
            );
            exact
                .retain_type_nominals(&scheme, &summary, span)
                .expect("a fresh exact retry should retain the same hidden canonical closure");
            assert_eq!(exact.type_work.used(), exact_work);
            assert!(exact.imported.nominal(owner).is_some_and(|fact| {
                fact.access == ImportedTypeAccess::Hidden
                    && fact.representation == Some(Type::Int)
                    && fact.representation_provenance.is_some()
                    && fact.constructors.is_empty()
            }));
        }

        let retain_named = |resolver: &mut Resolver| {
            resolver.retain_imported_nominal(
                summary.nominal("Token").expect("the named export exists"),
                &summary,
                Some("Token"),
                span,
                &mut HashSet::new(),
            )
        };
        measured.type_work = TypeWorkBudget::default();
        measured.constraint_work = InterfaceConstraintBudget::default();
        retain_named(&mut measured).expect("the hidden closure can gain opaque source access");
        let promotion_work = measured.type_work.used();
        let promotion_constraints = measured.constraint_work.used();
        for short_type in [true, false] {
            let mut retry = Resolver::new(ModuleId::new(9_093));
            retry.retain_type_nominals(&scheme, &summary, span).unwrap();
            retry.type_work = TypeWorkBudget::with_limit(promotion_work - usize::from(short_type));
            retry.constraint_work = InterfaceConstraintBudget::with_limit(
                promotion_constraints - usize::from(!short_type),
            );
            let error =
                retain_named(&mut retry).expect_err("one missing work cell rejects promotion");
            assert_eq!(
                error.reason,
                if short_type {
                    ResolveReason::TypeResourceExhausted
                } else {
                    ResolveReason::ConstraintResourceExhausted
                }
            );
            let retained = retry.imported.nominal(owner).unwrap();
            assert_eq!(retained.access, ImportedTypeAccess::Hidden);
            assert_eq!(retained.representation, Some(Type::Int));
            assert!(retry.imported.canonical_representation(owner).is_none());
            retry.type_work = TypeWorkBudget::with_limit(promotion_work);
            retry.constraint_work = InterfaceConstraintBudget::with_limit(promotion_constraints);
            retain_named(&mut retry).expect("an exact retry completes promotion");
            let retained = retry.imported.nominal(owner).unwrap();
            assert_eq!(retained.access, ImportedTypeAccess::Opaque);
            assert!(retained.representation.is_none());
            assert!(retained.representation_provenance.is_none());
            assert!(retained.constructors.is_empty());
            assert_eq!(
                retry
                    .imported
                    .canonical_nominal_fact(owner)
                    .unwrap()
                    .representation,
                Some(&Type::Int)
            );
        }

        // Canonical comparison must still reject altered representation or
        // provenance, including when the source projection withholds both.
        let different_provenance = ResolvedTypeProvenance::new(
            vec![ResolvedTypeProvenanceNode::Fact(
                source.span(ByteRange::new(0, 4).unwrap()).unwrap(),
            )],
            0,
        );
        let canonical = Resolver::scheme_nominal_fact(&summary, owner, span).unwrap();
        for candidate in [
            crate::resolved::ImportedNominalFactRef {
                representation: Some(&Type::Bool),
                ..canonical
            },
            crate::resolved::ImportedNominalFactRef {
                representation_provenance: Some(&different_provenance),
                ..canonical
            },
        ] {
            measured.type_work = TypeWorkBudget::default();
            measured.constraint_work = InterfaceConstraintBudget::default();
            let error = measured
                .retain_scheme_nominal_fact(candidate, span)
                .expect_err("different canonical facts cannot merge through an opaque projection");
            assert_eq!(error.reason, ResolveReason::InternalState);
        }
        measured
            .retain_type_nominals(&scheme, &summary, span)
            .expect("the unchanged canonical scheme still merges after rejected candidates");
    }

    #[test]
    fn nullary_constructor_family_transaction_and_route_cache_are_exact_atomic_and_reusable() {
        const FIRST_CONSTRAINT_WORK: usize = 9;
        const FIRST_TYPE_WORK: usize = 13;
        const DUPLICATE_CONSTRAINT_WORK: usize = 16;

        let source = SourceFile::new("nullary-constructor-family.ash", "First Second")
            .expect("the constructor-family source should fit");
        let span = source
            .span(ByteRange::new(0, 5).expect("the constructor range should be ordered"))
            .expect("the constructor span should fit");
        let module = ModuleId::new(9_090);
        let owner = NominalTypeId::new(module, 0);
        let first = ConstructorId::new(owner, 0);
        let second = ConstructorId::new(owner, 1);
        let summary = ExportSummary::test_fixture(
            module,
            Vec::new(),
            vec![(
                "Pair",
                owner,
                ExportedTypeAccess::Transparent,
                Origin::Source(span),
            )],
            vec![
                ("First", first, None, Origin::Source(span)),
                ("Second", second, None, Origin::Source(span)),
            ],
            Vec::new(),
        );
        summary
            .authenticate(
                &mut TypeWorkBudget::default(),
                &mut InterfaceConstraintBudget::default(),
            )
            .expect("the immutable two-constructor summary should authenticate");
        let exported = summary
            .constructor("First")
            .expect("the first constructor should be public");

        let assert_snapshot = |resolver: &Resolver| {
            let nominal = resolver
                .imported
                .nominal(owner)
                .expect("the complete owner should be retained");
            assert_eq!(nominal.access, ImportedTypeAccess::Transparent);
            assert_eq!(nominal.constructors.as_ref(), [first, second]);
            assert!(resolver.imported.constructor(first).is_some());
            assert!(resolver.imported.constructor(second).is_some());
        };

        let mut constraint_short = Resolver::with_budgets(
            ModuleId::new(9_091),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
            InterfaceConstraintBudget::with_limit(FIRST_CONSTRAINT_WORK - 1),
        );
        let error = constraint_short
            .retain_imported_constructor(exported, &summary, span)
            .expect_err("one missing family-discovery cell must reject before retention");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            constraint_short.constraint_work.used(),
            FIRST_CONSTRAINT_WORK - 1
        );
        assert_eq!(constraint_short.type_work.used(), 0);
        assert!(constraint_short.imported.nominals().next().is_none());
        assert!(constraint_short.imported.constructor(first).is_none());
        assert!(constraint_short.imported.constructor(second).is_none());

        let mut type_short = Resolver::with_budgets(
            ModuleId::new(9_092),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK - 1),
            InterfaceConstraintBudget::with_limit(FIRST_CONSTRAINT_WORK),
        );
        let error = type_short
            .retain_imported_constructor(exported, &summary, span)
            .expect_err("one missing aggregate Type cell must reject before retention");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(type_short.constraint_work.used(), FIRST_CONSTRAINT_WORK);
        assert_eq!(type_short.type_work.used(), 0);
        assert!(type_short.imported.nominals().next().is_none());
        assert!(type_short.imported.constructor(first).is_none());
        assert!(type_short.imported.constructor(second).is_none());

        let mut duplicate_short = Resolver::with_budgets(
            ModuleId::new(9_093),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
            InterfaceConstraintBudget::with_limit(
                FIRST_CONSTRAINT_WORK + DUPLICATE_CONSTRAINT_WORK - 1,
            ),
        );
        duplicate_short
            .retain_imported_constructor(exported, &summary, span)
            .expect("the exact first route should publish the complete family");
        assert_snapshot(&duplicate_short);
        let error = duplicate_short
            .retain_imported_constructor(exported, &summary, span)
            .expect_err("one missing duplicate-route cell must preserve the first route");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            duplicate_short.constraint_work.used(),
            FIRST_CONSTRAINT_WORK + DUPLICATE_CONSTRAINT_WORK - 1,
        );
        assert_eq!(duplicate_short.type_work.used(), FIRST_TYPE_WORK);
        assert_snapshot(&duplicate_short);

        let mut exact = Resolver::with_budgets(
            ModuleId::new(9_094),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
            InterfaceConstraintBudget::with_limit(
                FIRST_CONSTRAINT_WORK + DUPLICATE_CONSTRAINT_WORK,
            ),
        );
        exact
            .retain_imported_constructor(exported, &summary, span)
            .expect("the exact first route should publish the complete family");
        exact
            .retain_imported_constructor(exported, &summary, span)
            .expect("the exact duplicate route should authenticate without retention");
        assert_eq!(exact.type_work.used(), FIRST_TYPE_WORK);
        assert_eq!(
            exact.constraint_work.used(),
            FIRST_CONSTRAINT_WORK + DUPLICATE_CONSTRAINT_WORK,
        );
        assert_snapshot(&exact);

        const FIRST_ROUTE_CONSTRAINT_WORK: usize = FIRST_CONSTRAINT_WORK + 2;
        const REPEATED_ROUTE_CONSTRAINT_WORK: usize = 1;

        let owner_fact = summary
            .nominal_fact(owner)
            .expect("the family owner metadata should exist");
        let mut route_short = Resolver::with_budgets(
            ModuleId::new(9_095),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
            InterfaceConstraintBudget::with_limit(FIRST_ROUTE_CONSTRAINT_WORK - 1),
        );
        let mut short_route_owners = HashSet::new();
        let error = route_short
            .retain_imported_constructor_family_once_per_route(
                owner_fact,
                &summary,
                span,
                &mut short_route_owners,
            )
            .expect_err("one missing family cell must leave the route cache and facts empty");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            route_short.constraint_work.used(),
            FIRST_ROUTE_CONSTRAINT_WORK - 1,
        );
        assert_eq!(route_short.type_work.used(), 0);
        assert!(short_route_owners.is_empty());
        assert!(route_short.imported.nominals().next().is_none());
        assert!(route_short.imported.constructor(first).is_none());
        assert!(route_short.imported.constructor(second).is_none());

        let mut route_exact = Resolver::with_budgets(
            ModuleId::new(9_096),
            TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
            InterfaceConstraintBudget::with_limit(
                FIRST_ROUTE_CONSTRAINT_WORK + REPEATED_ROUTE_CONSTRAINT_WORK,
            ),
        );
        let mut exact_route_owners = HashSet::new();
        route_exact
            .retain_imported_constructor_family_once_per_route(
                owner_fact,
                &summary,
                span,
                &mut exact_route_owners,
            )
            .expect("the exact first route should retain the complete family");
        assert_snapshot(&route_exact);
        route_exact
            .retain_imported_constructor_family_once_per_route(
                owner_fact,
                &summary,
                span,
                &mut exact_route_owners,
            )
            .expect("the exact repeated selector should consume only its route probe");
        assert_eq!(route_exact.type_work.used(), FIRST_TYPE_WORK);
        assert_eq!(
            route_exact.constraint_work.used(),
            FIRST_ROUTE_CONSTRAINT_WORK + REPEATED_ROUTE_CONSTRAINT_WORK,
        );
        assert_eq!(exact_route_owners, HashSet::from([owner]));
        assert_snapshot(&route_exact);

        let error = route_exact
            .retain_imported_constructor_family_once_per_route(
                owner_fact,
                &summary,
                span,
                &mut exact_route_owners,
            )
            .expect_err("one missing repeat probe must preserve the complete route snapshot");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(exact_route_owners, HashSet::from([owner]));
        assert_snapshot(&route_exact);
    }

    #[test]
    fn shared_foreign_nominal_constructor_family_transaction_is_exact_atomic_and_reusable() {
        const FIRST_CONSTRAINT_WORK: usize = 19;
        const FIRST_TYPE_WORK: usize = 22;
        const DUPLICATE_CONSTRAINT_WORK: usize = 32;
        const DEFERRED_FOREIGN_CONFLICT_WORK: usize = 31;
        const LATE_SIBLING_CONFLICT_WORK: usize = 19;

        std::thread::Builder::new()
            .name("shared-foreign-constructor-family".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new(
                    "shared-foreign-constructor-family.ash",
                    "First Second Foreign forged",
                )
                .expect("the shared-foreign source should fit");
                let span = source
                    .span(ByteRange::new(0, 5).expect("the clean range should be ordered"))
                    .expect("the clean span should fit");
                let forged_span = source
                    .span(ByteRange::new(21, 27).expect("the forged range should be ordered"))
                    .expect("the forged span should fit");
                let module = ModuleId::new(9_110);
                let owner = NominalTypeId::new(module, 0);
                let foreign = NominalTypeId::new(module, 1);
                let first = ConstructorId::new(owner, 0);
                let second = ConstructorId::new(owner, 1);
                let foreign_constructor = ConstructorId::new(foreign, 0);
                let make_summary = |foreign_origin, second_origin| {
                    ExportSummary::test_fixture(
                        module,
                        Vec::new(),
                        vec![
                            (
                                "Pair",
                                owner,
                                ExportedTypeAccess::Transparent,
                                Origin::Source(span),
                            ),
                            (
                                "Foreign",
                                foreign,
                                ExportedTypeAccess::Transparent,
                                foreign_origin,
                            ),
                        ],
                        vec![
                            (
                                "First",
                                first,
                                Some(Type::Nominal(foreign)),
                                Origin::Source(span),
                            ),
                            (
                                "Second",
                                second,
                                Some(Type::Nominal(foreign)),
                                second_origin,
                            ),
                            (
                                "ForeignValue",
                                foreign_constructor,
                                None,
                                Origin::Source(span),
                            ),
                        ],
                        Vec::new(),
                    )
                };
                let clean = make_summary(Origin::Source(span), Origin::Source(span));
                let mut foreign_conflicting =
                    make_summary(Origin::Source(forged_span), Origin::Source(span));
                let mut late_sibling_conflicting =
                    make_summary(Origin::Source(forged_span), Origin::Source(forged_span));
                // Unchanged sibling meanings retain their actual original;
                // only the conflicting second sibling has another witness.
                for id in [first, second] {
                    foreign_conflicting.share_constructor_original_for_test(&clean, id);
                }
                late_sibling_conflicting.share_constructor_original_for_test(&clean, first);
                for candidate in [&clean, &foreign_conflicting, &late_sibling_conflicting] {
                    candidate
                        .authenticate(
                            &mut TypeWorkBudget::default(),
                            &mut InterfaceConstraintBudget::default(),
                        )
                        .expect("each independently coherent family route should authenticate");
                }
                let clean_first = clean
                    .constructor("First")
                    .expect("the clean first constructor should exist");

                let assert_empty_snapshot = |resolver: &Resolver| {
                    assert!(resolver.imported.nominals().next().is_none());
                    assert!(resolver.imported.constructor(first).is_none());
                    assert!(resolver.imported.constructor(second).is_none());
                    assert!(resolver.imported.constructor(foreign_constructor).is_none());
                };
                let assert_clean_snapshot = |resolver: &Resolver| {
                    assert_eq!(
                        resolver
                            .imported
                            .nominals()
                            .map(|nominal| nominal.id)
                            .collect::<Vec<_>>(),
                        [owner, foreign],
                    );
                    let retained_owner = resolver
                        .imported
                        .nominal(owner)
                        .expect("the complete owner should be retained");
                    assert_eq!(retained_owner.access, ImportedTypeAccess::Transparent);
                    assert_eq!(retained_owner.constructors.as_ref(), [first, second]);
                    let retained_foreign = resolver
                        .imported
                        .nominal(foreign)
                        .expect("the shared foreign closure should be retained once");
                    assert_eq!(retained_foreign.access, ImportedTypeAccess::Hidden);
                    assert!(retained_foreign.constructors.is_empty());
                    assert_eq!(retained_foreign.constructor_count, 1);
                    for (identity, spelling) in [(first, "First"), (second, "Second")] {
                        let constructor = resolver
                            .imported
                            .constructor(identity)
                            .expect("both physical owner constructors should be retained");
                        assert_eq!(constructor.spelling, spelling);
                        assert_eq!(constructor.payload.as_ref(), Some(&Type::Nominal(foreign)));
                        assert_eq!(
                            constructor.scheme.value_type(),
                            &Type::Function(
                                Box::new(Type::Nominal(foreign)),
                                Box::new(Type::Nominal(owner)),
                            ),
                        );
                        assert_eq!(constructor.origin, Origin::Source(span));
                    }
                    assert!(resolver.imported.constructor(foreign_constructor).is_none());
                };

                // Shape and family planning cost five cells. The first sibling's
                // three-node scheme and one-node payload cost eight cells,
                // including two cells for each newly observed owner and foreign
                // identity. The second sibling costs four traversal cells because
                // the family-wide observer has already seen both identities. The
                // deferred foreign closure validation and staging record cost two.
                let mut constraint_short = Resolver::with_budgets(
                    ModuleId::new(9_111),
                    TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
                    InterfaceConstraintBudget::with_limit(FIRST_CONSTRAINT_WORK - 1),
                );
                let error = constraint_short
                    .retain_imported_constructor(clean_first, &clean, span)
                    .expect_err("one missing foreign-closure cell must reject atomically");
                assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                assert_eq!(
                    constraint_short.constraint_work.used(),
                    FIRST_CONSTRAINT_WORK - 1,
                );
                assert_eq!(constraint_short.type_work.used(), 0);
                assert_empty_snapshot(&constraint_short);

                let mut type_short = Resolver::with_budgets(
                    ModuleId::new(9_112),
                    TypeWorkBudget::with_limit(FIRST_TYPE_WORK - 1),
                    InterfaceConstraintBudget::with_limit(FIRST_CONSTRAINT_WORK),
                );
                let error = type_short
                    .retain_imported_constructor(clean_first, &clean, span)
                    .expect_err("one missing aggregate Type cell must reject atomically");
                assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
                assert_eq!(type_short.constraint_work.used(), FIRST_CONSTRAINT_WORK);
                assert_eq!(type_short.type_work.used(), 0);
                assert_empty_snapshot(&type_short);

                let mut resolver = Resolver::with_budgets(
                    ModuleId::new(9_113),
                    TypeWorkBudget::with_limit(FIRST_TYPE_WORK),
                    InterfaceConstraintBudget::with_limit(FIRST_CONSTRAINT_WORK),
                );
                resolver
                    .retain_imported_constructor(clean_first, &clean, span)
                    .expect("the exact family budget should retain both siblings and one closure");
                assert_eq!(resolver.constraint_work.used(), FIRST_CONSTRAINT_WORK);
                assert_eq!(resolver.type_work.used(), FIRST_TYPE_WORK);
                assert_clean_snapshot(&resolver);

                // Both sibling facts must compare before the shared foreign
                // closure. One short stops on that closure's Origin comparison;
                // exact reaches the semantic disagreement. Neither path retains
                // Type cells or changes the published family.
                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(DEFERRED_FOREIGN_CONFLICT_WORK - 1);
                let error = resolver
                    .retain_imported_constructor(
                        foreign_conflicting
                            .constructor("First")
                            .expect("the foreign-conflicting route should retain First"),
                        &foreign_conflicting,
                        span,
                    )
                    .expect_err("one missing deferred Origin cell must preserve the clean family");
                assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                assert_eq!(
                    resolver.constraint_work.used(),
                    DEFERRED_FOREIGN_CONFLICT_WORK - 1,
                );
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);

                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(DEFERRED_FOREIGN_CONFLICT_WORK);
                let error = resolver
                    .retain_imported_constructor(
                        foreign_conflicting
                            .constructor("First")
                            .expect("the foreign-conflicting route should retain First"),
                        &foreign_conflicting,
                        span,
                    )
                    .expect_err("the deferred foreign Origin disagreement must reject");
                assert_eq!(error.reason, ResolveReason::InternalState);
                assert_eq!(
                    resolver.constraint_work.used(),
                    DEFERRED_FOREIGN_CONFLICT_WORK,
                );
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);

                // A late second-sibling original-reference disagreement owns
                // failure before that route's foreign closure can run.
                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(LATE_SIBLING_CONFLICT_WORK - 1);
                let error = resolver
                    .retain_imported_constructor(
                        late_sibling_conflicting
                            .constructor("First")
                            .expect("the late-conflicting route should retain First"),
                        &late_sibling_conflicting,
                        span,
                    )
                    .expect_err(
                        "one missing late sibling comparison cell must preserve the family",
                    );
                assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                assert_eq!(
                    resolver.constraint_work.used(),
                    LATE_SIBLING_CONFLICT_WORK - 1,
                );
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);

                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(LATE_SIBLING_CONFLICT_WORK);
                let error = resolver
                    .retain_imported_constructor(
                        late_sibling_conflicting
                            .constructor("First")
                            .expect("the late-conflicting route should retain First"),
                        &late_sibling_conflicting,
                        span,
                    )
                    .expect_err("the late sibling disagreement must own deterministic rejection");
                assert_eq!(error.reason, ResolveReason::InternalState);
                assert_eq!(resolver.constraint_work.used(), LATE_SIBLING_CONFLICT_WORK,);
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);

                // A clean duplicate route performs only Constraint comparisons.
                // The first sibling observes both identities once for the whole
                // family; the second sibling reuses that observer, and D compares
                // the foreign closure before the already retained owner metadata.
                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(DUPLICATE_CONSTRAINT_WORK - 1);
                let error = resolver
                    .retain_imported_constructor(clean_first, &clean, span)
                    .expect_err("one missing duplicate owner-metadata cell must preserve state");
                assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                assert_eq!(
                    resolver.constraint_work.used(),
                    DUPLICATE_CONSTRAINT_WORK - 1,
                );
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);

                resolver.type_work = TypeWorkBudget::with_limit(0);
                resolver.constraint_work =
                    InterfaceConstraintBudget::with_limit(DUPLICATE_CONSTRAINT_WORK);
                resolver
                    .retain_imported_constructor(clean_first, &clean, span)
                    .expect("the clean duplicate route should remain reusable after every failure");
                assert_eq!(resolver.constraint_work.used(), DUPLICATE_CONSTRAINT_WORK);
                assert_eq!(resolver.type_work.used(), 0);
                assert_clean_snapshot(&resolver);
            })
            .expect("the shared-foreign family thread should start")
            .join()
            .expect("the shared-foreign family thread should finish");
    }

    #[test]
    fn constructor_family_transaction_rejects_a_late_sibling_conflict_before_owner_metadata() {
        const FIRST_CONSTRAINT_WORK: usize = 9;
        const LATE_CONFLICT_WORK: usize = 11;
        const CLEAN_RETRY_WORK: usize = 16;
        const TYPE_WORK: usize = 13;

        let source = SourceFile::new(
            "late-constructor-family-conflict.ash",
            "First Second forged",
        )
        .expect("the late-conflict source should fit");
        let span = source
            .span(ByteRange::new(0, 5).expect("the constructor range should be ordered"))
            .expect("the constructor span should fit");
        let forged_span = source
            .span(ByteRange::new(13, 19).expect("the forged range should be ordered"))
            .expect("the forged span should fit");
        let module = ModuleId::new(9_097);
        let owner = NominalTypeId::new(module, 0);
        let first = ConstructorId::new(owner, 0);
        let second = ConstructorId::new(owner, 1);
        let summary = |second_origin| {
            ExportSummary::test_fixture(
                module,
                Vec::new(),
                vec![(
                    "Pair",
                    owner,
                    ExportedTypeAccess::Transparent,
                    Origin::Source(span),
                )],
                vec![
                    ("First", first, None, Origin::Source(span)),
                    ("Second", second, None, second_origin),
                ],
                Vec::new(),
            )
        };
        let clean = summary(Origin::Source(span));
        let mut conflicting = summary(Origin::Source(forged_span));
        conflicting.share_constructor_original_for_test(&clean, first);
        for candidate in [&clean, &conflicting] {
            candidate
                .authenticate(
                    &mut TypeWorkBudget::default(),
                    &mut InterfaceConstraintBudget::default(),
                )
                .expect("each complete family route should authenticate independently");
        }

        let assert_clean_snapshot = |resolver: &Resolver| {
            assert_eq!(
                resolver
                    .imported
                    .nominals()
                    .map(|nominal| nominal.id)
                    .collect::<Vec<_>>(),
                [owner],
            );
            let nominal = resolver
                .imported
                .nominal(owner)
                .expect("the clean owner should remain retained");
            assert_eq!(nominal.access, ImportedTypeAccess::Transparent);
            assert_eq!(nominal.constructors.as_ref(), [first, second]);
            for (identity, spelling) in [(first, "First"), (second, "Second")] {
                let constructor = resolver
                    .imported
                    .constructor(identity)
                    .expect("the clean constructor fact should remain retained");
                assert_eq!(constructor.spelling, spelling);
                assert!(constructor.payload.is_none());
                assert_eq!(constructor.scheme.value_type(), &Type::Nominal(owner));
                assert_eq!(constructor.origin, Origin::Source(span));
            }
        };

        let mut resolver = Resolver::with_budgets(
            ModuleId::new(9_098),
            TypeWorkBudget::with_limit(TYPE_WORK),
            InterfaceConstraintBudget::with_limit(
                FIRST_CONSTRAINT_WORK + LATE_CONFLICT_WORK + CLEAN_RETRY_WORK,
            ),
        );
        resolver
            .retain_imported_constructor(
                clean
                    .constructor("First")
                    .expect("the clean first constructor should exist"),
                &clean,
                span,
            )
            .expect("the first complete family should publish");
        assert_eq!(resolver.constraint_work.used(), FIRST_CONSTRAINT_WORK);
        assert_eq!(resolver.type_work.used(), TYPE_WORK);
        assert_clean_snapshot(&resolver);

        let error = resolver
            .retain_imported_constructor(
                conflicting
                    .constructor("First")
                    .expect("the conflicting first constructor should exist"),
                &conflicting,
                span,
            )
            .expect_err("the late second-constructor original conflict must reject");
        assert_eq!(error.reason, ResolveReason::InternalState);
        assert_eq!(
            resolver.constraint_work.used(),
            FIRST_CONSTRAINT_WORK + LATE_CONFLICT_WORK,
            "owner metadata must not run before every constructor fact agrees",
        );
        assert_eq!(resolver.type_work.used(), TYPE_WORK);
        assert_clean_snapshot(&resolver);

        resolver
            .retain_imported_constructor(
                clean
                    .constructor("First")
                    .expect("the reusable clean constructor should exist"),
                &clean,
                span,
            )
            .expect("the clean family should remain reusable after the failed route");
        assert_eq!(
            resolver.constraint_work.used(),
            FIRST_CONSTRAINT_WORK + LATE_CONFLICT_WORK + CLEAN_RETRY_WORK,
        );
        assert_eq!(resolver.type_work.used(), TYPE_WORK);
        assert_clean_snapshot(&resolver);
    }

    #[test]
    fn constructor_family_transaction_rejects_a_late_missing_sibling_atomically_and_reuses_inputs()
    {
        const MISSING_CONSTRAINT_WORK: usize = 8;
        const CLEAN_RETRY_WORK: usize = 9;
        const TYPE_WORK: usize = 13;

        let source = SourceFile::new("late-missing-constructor-family.ash", "First Second")
            .expect("the late-missing source should fit");
        let span = source
            .span(ByteRange::new(0, 5).expect("the constructor range should be ordered"))
            .expect("the constructor span should fit");
        let module = ModuleId::new(9_102);
        let owner = NominalTypeId::new(module, 0);
        let first = ConstructorId::new(owner, 0);
        let second = ConstructorId::new(owner, 1);
        let make_summary = || {
            ExportSummary::test_fixture(
                module,
                Vec::new(),
                vec![(
                    "Pair",
                    owner,
                    ExportedTypeAccess::Transparent,
                    Origin::Source(span),
                )],
                vec![
                    ("First", first, None, Origin::Source(span)),
                    ("Second", second, None, Origin::Source(span)),
                ],
                Vec::new(),
            )
        };
        let clean = make_summary();
        let mut malformed = make_summary();
        for candidate in [&clean, &malformed] {
            candidate
                .authenticate(
                    &mut TypeWorkBudget::default(),
                    &mut InterfaceConstraintBudget::default(),
                )
                .expect("each complete family summary should authenticate before mutation");
        }
        assert!(
            malformed.remove_last_public_constructor_fact_preserving_family_for_test(),
            "the mutator should remove the late physical fact",
        );
        assert!(malformed.constructor("First").is_some());
        assert!(malformed.constructor("Second").is_none());
        assert_eq!(
            malformed
                .nominal_fact(owner)
                .expect("the malformed summary should retain owner metadata")
                .constructors,
            [first, second],
            "the malformed owner must still claim the complete family",
        );
        assert_eq!(
            malformed.authenticate(
                &mut TypeWorkBudget::default(),
                &mut InterfaceConstraintBudget::default(),
            ),
            Err(ResolvedBuildFailure::InvalidState),
            "raw authentication must reject a missing physical family member",
        );

        let mut resolver = Resolver::with_budgets(
            ModuleId::new(9_103),
            TypeWorkBudget::with_limit(TYPE_WORK),
            InterfaceConstraintBudget::with_limit(MISSING_CONSTRAINT_WORK + CLEAN_RETRY_WORK),
        );
        let error = resolver
            .retain_imported_constructor(
                malformed
                    .constructor("First")
                    .expect("the first physical fact should remain selectable"),
                &malformed,
                span,
            )
            .expect_err("the private family helper must reject the missing late sibling");
        assert_eq!(error.reason, ResolveReason::InternalState);
        assert_eq!(resolver.constraint_work.used(), MISSING_CONSTRAINT_WORK);
        assert_eq!(resolver.type_work.used(), 0);
        assert!(resolver.imported.nominals().next().is_none());
        assert!(resolver.imported.constructor(first).is_none());
        assert!(resolver.imported.constructor(second).is_none());

        resolver
            .retain_imported_constructor(
                clean
                    .constructor("First")
                    .expect("the clean first constructor should exist"),
                &clean,
                span,
            )
            .expect("the unchanged clean family should remain reusable after rejection");
        assert_eq!(
            resolver.constraint_work.used(),
            MISSING_CONSTRAINT_WORK + CLEAN_RETRY_WORK,
        );
        assert_eq!(resolver.type_work.used(), TYPE_WORK);
        assert_eq!(
            resolver
                .imported
                .nominals()
                .map(|nominal| nominal.id)
                .collect::<Vec<_>>(),
            [owner],
        );
        let nominal = resolver
            .imported
            .nominal(owner)
            .expect("the retry should retain the complete owner");
        assert_eq!(nominal.access, ImportedTypeAccess::Transparent);
        assert_eq!(nominal.constructors.as_ref(), [first, second]);
        assert!(resolver.imported.constructor(first).is_some());
        assert!(resolver.imported.constructor(second).is_some());
    }

    #[test]
    fn named_and_targeted_constructor_routes_share_one_family_transaction_in_both_orders() {
        const ROUTE_CONSTRAINT_WORK: usize = 12;
        const TYPE_WORK: usize = 13;

        let source = SourceFile::new("named-targeted-constructor-family.ash", "First Second")
            .expect("the named-targeted source should fit");
        let span = source
            .span(ByteRange::new(0, 5).expect("the constructor range should be ordered"))
            .expect("the constructor span should fit");
        let module = ModuleId::new(9_099);
        let owner = NominalTypeId::new(module, 0);
        let first = ConstructorId::new(owner, 0);
        let second = ConstructorId::new(owner, 1);
        let summary = ExportSummary::test_fixture(
            module,
            Vec::new(),
            vec![(
                "Pair",
                owner,
                ExportedTypeAccess::Transparent,
                Origin::Source(span),
            )],
            vec![
                ("First", first, None, Origin::Source(span)),
                ("Second", second, None, Origin::Source(span)),
            ],
            Vec::new(),
        );
        summary
            .authenticate(
                &mut TypeWorkBudget::default(),
                &mut InterfaceConstraintBudget::default(),
            )
            .expect("the shared family summary should authenticate");
        let exported_nominal = summary
            .nominal("Pair")
            .expect("the public Pair nominal should exist");
        let exported_constructor = summary
            .constructor("First")
            .expect("the public First constructor should exist");

        for named_first in [true, false] {
            let mut resolver = Resolver::with_budgets(
                ModuleId::new(if named_first { 9_100 } else { 9_101 }),
                TypeWorkBudget::with_limit(TYPE_WORK),
                InterfaceConstraintBudget::with_limit(ROUTE_CONSTRAINT_WORK),
            );
            let mut retained_constructor_owners = HashSet::new();
            let retain_named =
                |resolver: &mut Resolver,
                 retained_constructor_owners: &mut HashSet<NominalTypeId>| {
                    resolver.retain_imported_nominal(
                        exported_nominal,
                        &summary,
                        Some("Pair"),
                        span,
                        retained_constructor_owners,
                    )
                };
            let retain_targeted =
                |resolver: &mut Resolver,
                 retained_constructor_owners: &mut HashSet<NominalTypeId>| {
                    resolver.retain_imported_constructor_once_per_route(
                        exported_constructor,
                        &summary,
                        span,
                        retained_constructor_owners,
                    )
                };
            if named_first {
                retain_named(&mut resolver, &mut retained_constructor_owners)
                    .expect("the named route should retain the complete family");
                retain_targeted(&mut resolver, &mut retained_constructor_owners)
                    .expect("the targeted route should reuse the named family transaction");
            } else {
                retain_targeted(&mut resolver, &mut retained_constructor_owners)
                    .expect("the targeted route should retain the complete family");
                retain_named(&mut resolver, &mut retained_constructor_owners)
                    .expect("the named route should reuse the targeted family transaction");
            }

            assert_eq!(resolver.constraint_work.used(), ROUTE_CONSTRAINT_WORK);
            assert_eq!(resolver.type_work.used(), TYPE_WORK);
            assert_eq!(retained_constructor_owners, HashSet::from([owner]));
            assert_eq!(
                resolver
                    .imported
                    .nominals()
                    .map(|nominal| nominal.id)
                    .collect::<Vec<_>>(),
                [owner],
            );
            let nominal = resolver
                .imported
                .nominal(owner)
                .expect("the shared route should retain Pair");
            assert_eq!(nominal.access, ImportedTypeAccess::Transparent);
            assert_eq!(nominal.constructors.as_ref(), [first, second]);
            assert!(resolver.imported.constructor(first).is_some());
            assert!(resolver.imported.constructor(second).is_some());
        }
    }

    #[test]
    fn deep_constructor_scheme_import_lifecycle_is_exact_reusable_and_stack_safe() {
        const DEPTH: usize = 32_768;
        // Fused constructor and nominal name/order authentication contributes
        // two constraint
        // cells. The nominal-carrier pre-scan, family ordinal, withheld-owner
        // relation, physical fact, and canonical-family closure add five more;
        // the two public reverse-index records add two. Type authentication performs one fused body-free Kind walk
        // over the physical scheme and its independently retained payload,
        // collecting its exact owner-variable closure in that same walk.
        const RAW_CONSTRAINT_WORK: usize = 4 * DEPTH + 12;
        const RAW_CONSTRAINT_PRE_CLOSE: usize = 4 * DEPTH + 9;
        const RAW_CONSTRAINT_PRE_REVERSE: usize = 4 * DEPTH + 10;
        // The query header retains Deep at 3 inventory cells, four spelling
        // bytes and one Source origin (8). The fused scheme/payload-mirror
        // walk authenticates D arrows plus the outer constructor arrow (D+1).
        // The constructor's retained-payload premise query cuts at its outer
        // function: one seed plus one four-cell task (5).
        const RAW_TYPE_WORK: usize = 5 * DEPTH + 23 + 8 + DEPTH + 1 + 5;
        // First-route constraint work validates the two-cell owner shape,
        // retains one constructor-family transaction action, then discovers
        // nominal identities in the 2D+3-node physical scheme and independently
        // retained 2D+1-node payload. The first owner identity retains two
        // observer cells.
        const RETAIN_CONSTRAINT_WORK: usize = 4 * DEPTH + 9;
        // First-route Type work retains the three-cell owner, one prepared
        // nominal action, one staged constructor record, the 2D+1-node payload,
        // the 2D+3-node scheme, and one constructor-map record.
        const RETAIN_TYPE_WORK: usize = 4 * DEPTH + 11;
        // A repeated route validates the two-cell owner shape, retains one
        // constructor-family transaction action, compares one metadata and
        // Source-Origin cell, the 4D+6 scheme pair and 4D+2 payload pair,
        // observes the owner once, then compares the owner Source Origin. It
        // retains no Type cells.
        const MIRROR_CONSTRAINT_WORK: usize = 8 * DEPTH + 16;

        const { assert!(RAW_TYPE_WORK <= TYPE_WORK_LIMIT) };

        std::thread::Builder::new()
            .name("deep-constructor-scheme-lifecycle".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("deep-constructor-lifecycle.ash", "make")
                    .expect("the lifecycle source should fit");
                let span = source
                    .span(ByteRange::new(0, 4).expect("the lifecycle range should be ordered"))
                    .expect("the lifecycle span should fit");
                let module = ModuleId::new(9_100);
                let nominal = NominalTypeId::new(module, 0);
                let constructor = ConstructorId::new(nominal, 0);
                let deep_payload = || {
                    let mut ty = Type::Unit;
                    for _ in 0..DEPTH {
                        ty = Type::Function(Box::new(Type::Int), Box::new(ty));
                    }
                    ty
                };
                let summary = ExportSummary::test_fixture(
                    module,
                    Vec::new(),
                    vec![(
                        "Deep",
                        nominal,
                        ExportedTypeAccess::Transparent,
                        Origin::Source(span),
                    )],
                    vec![(
                        "Make",
                        constructor,
                        Some(deep_payload()),
                        Origin::Source(span),
                    )],
                    Vec::new(),
                );
                let mut raw_constraint_short =
                    InterfaceConstraintBudget::with_limit(RAW_CONSTRAINT_WORK - 1);
                let mut raw_constraint_short_type = TypeWorkBudget::with_limit(RAW_TYPE_WORK);
                assert_eq!(
                    summary
                        .authenticate(&mut raw_constraint_short_type, &mut raw_constraint_short,),
                    Err(ResolvedBuildFailure::ConstraintResource)
                );
                assert_eq!(raw_constraint_short.used(), RAW_CONSTRAINT_PRE_REVERSE);
                assert_eq!(raw_constraint_short_type.used(), RAW_TYPE_WORK);

                let mut raw_type_short = TypeWorkBudget::with_limit(RAW_TYPE_WORK - 1);
                let mut raw_type_short_constraint =
                    InterfaceConstraintBudget::with_limit(RAW_CONSTRAINT_WORK);
                assert_eq!(
                    summary.authenticate(&mut raw_type_short, &mut raw_type_short_constraint),
                    Err(ResolvedBuildFailure::TypeResource)
                );
                assert_eq!(raw_type_short.used(), RAW_TYPE_WORK - 1);
                assert_eq!(raw_type_short_constraint.used(), RAW_CONSTRAINT_PRE_CLOSE,);

                for _ in 0..2 {
                    let mut raw_type = TypeWorkBudget::with_limit(RAW_TYPE_WORK);
                    let mut raw_constraint =
                        InterfaceConstraintBudget::with_limit(RAW_CONSTRAINT_WORK);
                    summary
                        .authenticate(&mut raw_type, &mut raw_constraint)
                        .expect("the exact admissible constructor summary should authenticate");
                    assert_eq!(raw_type.used(), RAW_TYPE_WORK);
                    assert_eq!(raw_constraint.used(), RAW_CONSTRAINT_WORK);
                }
                summary
                    .authenticate(
                        &mut TypeWorkBudget::default(),
                        &mut InterfaceConstraintBudget::default(),
                    )
                    .expect("the deep constructor summary must fit the unchanged default limit");
                let exported = summary
                    .constructor("Make")
                    .expect("the authenticated summary should retain Make's physical scheme");

                {
                    let mut unbounded = TypeWorkBudget::unbounded();
                    let payload = exported
                        .payload
                        .as_ref()
                        .map(|payload| {
                            Resolver::clone_imported_payload_with_budget(
                                payload,
                                span,
                                &mut unbounded,
                            )
                        })
                        .transpose()
                        .expect("the staged deep payload should clone");
                    let scheme = exported
                        .scheme
                        .clone_with_budget(&mut unbounded)
                        .expect("the staged deep scheme should clone");
                    let mut abandoned = ImportedConstructorFactBuffer(Vec::new());
                    abandoned
                        .try_reserve(1)
                        .expect("the abandoned-fact guard should reserve one record");
                    abandoned.push(ImportedConstructorFact {
                        original: None,
                        id: exported.id,
                        spelling: exported.spelling.clone(),
                        payload: payload.map(IterativeTypeOwner::into_inner),
                        scheme,
                        origin: exported.origin.clone(),
                    });
                    drop(abandoned);
                }

                let mut constraint_short = Resolver::with_budgets(
                    ModuleId::new(9_101),
                    TypeWorkBudget::with_limit(RETAIN_TYPE_WORK),
                    InterfaceConstraintBudget::with_limit(RETAIN_CONSTRAINT_WORK - 1),
                );
                let error = constraint_short
                    .retain_imported_constructor(exported, &summary, span)
                    .expect_err("one missing discovery cell must reject before retention");
                assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                assert_eq!(
                    constraint_short.constraint_work.used(),
                    RETAIN_CONSTRAINT_WORK - 2,
                    "the final two-cell first-identity observation is atomic",
                );
                assert_eq!(constraint_short.type_work.used(), 0);
                assert!(constraint_short.imported.nominals().next().is_none());
                assert!(constraint_short.imported.constructor(constructor).is_none());
                drop(constraint_short);

                let mut type_short = Resolver::with_budgets(
                    ModuleId::new(9_102),
                    TypeWorkBudget::with_limit(RETAIN_TYPE_WORK - 1),
                    InterfaceConstraintBudget::with_limit(RETAIN_CONSTRAINT_WORK),
                );
                let error = type_short
                    .retain_imported_constructor(exported, &summary, span)
                    .expect_err("one missing aggregate Type cell must reject atomically");
                assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
                assert_eq!(type_short.type_work.used(), 0);
                assert_eq!(type_short.constraint_work.used(), RETAIN_CONSTRAINT_WORK);
                assert!(type_short.imported.nominals().next().is_none());
                assert!(type_short.imported.constructor(constructor).is_none());
                drop(type_short);

                let assert_imported_shape = |resolver: &Resolver| {
                    let imported = resolver
                        .imported
                        .constructor(constructor)
                        .expect("one authenticated ImportedConstructorFact should survive");
                    assert!(imported.scheme.type_parameters.is_empty());
                    assert!(imported.scheme.requirements.is_empty());
                    let Type::Function(domain, result) = imported.scheme.value_type() else {
                        panic!("the physical constructor scheme should retain payload -> result")
                    };
                    let mut payload = domain.as_ref();
                    for _ in 0..DEPTH {
                        let Type::Function(argument, codomain) = payload else {
                            panic!("the retained constructor payload lost a Function cell")
                        };
                        assert!(matches!(argument.as_ref(), Type::Int));
                        payload = codomain;
                    }
                    assert!(matches!(payload, Type::Unit));
                    assert!(matches!(result.as_ref(), Type::Nominal(id) if *id == nominal));
                };

                for consumer in [9_103, 9_104] {
                    let mut exact = Resolver::with_budgets(
                        ModuleId::new(consumer),
                        TypeWorkBudget::with_limit(RETAIN_TYPE_WORK),
                        InterfaceConstraintBudget::with_limit(
                            RETAIN_CONSTRAINT_WORK + MIRROR_CONSTRAINT_WORK - 1,
                        ),
                    );
                    exact
                        .retain_imported_constructor(exported, &summary, span)
                        .expect("the exact physical constructor-scheme lifecycle should fit");
                    assert_eq!(exact.type_work.used(), RETAIN_TYPE_WORK);
                    assert_eq!(exact.constraint_work.used(), RETAIN_CONSTRAINT_WORK);
                    assert_imported_shape(&exact);

                    let error = exact
                        .retain_imported_constructor(exported, &summary, span)
                        .expect_err("the one-short alternate route must reject before mutation");
                    assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
                    assert_eq!(exact.type_work.used(), RETAIN_TYPE_WORK);
                    assert_eq!(
                        exact.constraint_work.used(),
                        RETAIN_CONSTRAINT_WORK + MIRROR_CONSTRAINT_WORK - 1,
                    );
                    assert_imported_shape(&exact);
                    drop(exact);
                }

                let mut mirror_exact = Resolver::with_budgets(
                    ModuleId::new(9_105),
                    TypeWorkBudget::with_limit(RETAIN_TYPE_WORK),
                    InterfaceConstraintBudget::with_limit(
                        RETAIN_CONSTRAINT_WORK + MIRROR_CONSTRAINT_WORK,
                    ),
                );
                mirror_exact
                    .retain_imported_constructor(exported, &summary, span)
                    .expect("the first exact route should publish one constructor fact");
                mirror_exact
                    .retain_imported_constructor(exported, &summary, span)
                    .expect("the exact alternate route comparison should fit");
                assert_eq!(mirror_exact.type_work.used(), RETAIN_TYPE_WORK);
                assert_eq!(
                    mirror_exact.constraint_work.used(),
                    RETAIN_CONSTRAINT_WORK + MIRROR_CONSTRAINT_WORK,
                );
                drop(mirror_exact);
                drop(summary);
            })
            .expect("the lifecycle worker should spawn")
            .join()
            .expect("accepted and rejected deep constructor facts must tear down iteratively");
    }

    #[test]
    fn recursive_resolution_buffers_do_not_expose_broad_mutation() {
        let source = include_str!("resolve.rs");
        let broad_mutation_trait = ["Deref", "Mut"].concat();
        assert!(
            !source.contains(&broad_mutation_trait),
            "resolver-owned recursive buffers must not implement broad mutation",
        );
        for owner in [
            "ResolvedTypeBuffer",
            "ResolvedExpressionBuffer",
            "ResolvedDeclarationBuffer",
            "ResolveTaskBuffer",
        ] {
            assert!(
                source.contains(&format!("struct {owner}")),
                "the source guard must remain attached to {owner}",
            );
        }
    }

    struct HiddenInterfaceBudgetFixture(PathBuf);

    impl HiddenInterfaceBudgetFixture {
        fn create() -> Self {
            loop {
                let id = IMPORT_BUDGET_FIXTURE_IDS.fetch_add(1, Ordering::Relaxed);
                let directory = std::env::temp_dir().join(format!(
                    "ash-hidden-interface-budget-{}-{id}",
                    std::process::id()
                ));
                match fs::create_dir(&directory) {
                    Ok(()) => {
                        fs::write(directory.join("entry.ash"), "import middle as Middle\n")
                            .expect("the hidden-interface entry should be writable");
                        fs::write(
                            directory.join("middle.ash"),
                            concat!(
                                "import base as Base\n",
                                "pub apply : Int -> Int where Base.Render<Int>\n",
                                "apply value = Base.render((value, true))\n",
                            ),
                        )
                        .expect("the hidden-interface intermediary should be writable");
                        fs::write(
                            directory.join("base.ash"),
                            "pub interface Render<A> {\nrender<B> : (A, B) -> Int\n}\n",
                        )
                        .expect("the hidden-interface owner should be writable");
                        return Self(directory);
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(error) => {
                        panic!("the hidden-interface budget fixture should be creatable: {error}")
                    }
                }
            }
        }
    }

    impl Drop for HiddenInterfaceBudgetFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    struct HiddenInterfaceImportOutcome {
        result: Result<(), ResolveError>,
        constraint_used: usize,
        type_used: usize,
        interface: InterfaceId,
        middle: ModuleId,
        import_span: crate::source::Span,
        retained: Option<(InterfaceId, ModuleId, crate::source::Span)>,
    }

    fn retain_hidden_interface_import_with_limits(
        constraint_limit: usize,
        type_limit: usize,
    ) -> HiddenInterfaceImportOutcome {
        let fixture = HiddenInterfaceBudgetFixture::create();
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the hidden-interface import graph should load");
        let mut checked = Vec::new();
        let mut middle = None;
        for module in graph
            .modules()
            .iter()
            .filter(|module| module.id() != graph.entry())
        {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    let dependency = checked
                        .iter()
                        .find(|checked: &&crate::resolved::CheckedModule| {
                            checked.module() == edge.target()
                        })
                        .expect("dependencies should check before their importers");
                    DependencyExports::new(edge, dependency.exports()).unwrap()
                })
                .collect::<Vec<_>>();
            let checked_module = check_module(
                resolve_module(module, &dependencies)
                    .expect("the hidden-interface dependency should resolve"),
            )
            .expect("the hidden-interface dependency should check");
            if Path::new(module.source().display_path()).file_name() == Some("middle.ash".as_ref())
            {
                middle = Some(checked_module.module());
            }
            checked.push(checked_module);
        }
        let entry = graph
            .module(graph.entry())
            .expect("the hidden-interface entry should load");
        let middle = middle.expect("the intermediary should check");
        let summary = checked
            .iter()
            .find(|checked| checked.module() == middle)
            .expect("the checked intermediary should remain available")
            .exports();
        let base = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name() == Some("base.ash".as_ref())
            })
            .unwrap()
            .id();
        let interface = summary
            .hidden_interfaces()
            .find(|interface| interface.spelling == "Render" && interface.id.module() == base)
            .expect("the intermediary should retain the defining Render interface");
        let import_span = entry.surface().imports[0].span;
        let mut resolver = Resolver::with_budgets(
            entry.id(),
            TypeWorkBudget::with_limit(type_limit),
            InterfaceConstraintBudget::with_limit(constraint_limit),
        );
        let result = resolver.retain_imported_interface_fact(
            interface,
            summary,
            ImportedInterfaceAccess::HiddenSummaryClosure,
            middle,
            import_span,
        );
        let retained = resolver
            .imported
            .interface_imports()
            .next()
            .map(|imported| {
                (
                    imported.fact.id,
                    imported.direct_dependency,
                    imported.available_at,
                )
            });
        HiddenInterfaceImportOutcome {
            result,
            constraint_used: resolver.constraint_work.used(),
            type_used: resolver.type_work.used(),
            interface: interface.id,
            middle,
            import_span,
            retained,
        }
    }

    struct ImportBudgetFixture(PathBuf);

    impl ImportBudgetFixture {
        fn create(entry: &str, dependency: &str) -> Self {
            loop {
                let id = IMPORT_BUDGET_FIXTURE_IDS.fetch_add(1, Ordering::Relaxed);
                let directory = std::env::temp_dir()
                    .join(format!("ash-import-budget-{}-{id}", std::process::id()));
                match fs::create_dir(&directory) {
                    Ok(()) => {
                        fs::write(directory.join("entry.ash"), entry)
                            .expect("the import budget entry should be writable");
                        fs::write(directory.join("dependency.ash"), dependency)
                            .expect("the import budget dependency should be writable");
                        return Self(directory);
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(error) => panic!("the import budget fixture should be creatable: {error}"),
                }
            }
        }
    }

    impl Drop for ImportBudgetFixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn rejected_contract_diagnosis_keeps_the_spent_prefix_and_resource_failure() {
        let fixture = ImportBudgetFixture::create(
            concat!(
                "type Box<S: Scope> = Box(Int @ {S})\n",
                "f<S: Scope> : Box<S> @ {} -> Int\n",
                "f value = match value {\n    Box(n) => 1\n}\n",
                "main : Unit -> Int\nmain () = 0\n",
            ),
            "",
        );
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty()).unwrap();
        let checked = checked_import_dependencies(&graph);
        let entry = graph.module(graph.entry()).unwrap();
        let dependencies = entry
            .dependencies()
            .iter()
            .map(|edge| {
                DependencyExports::new(
                    edge,
                    checked
                        .iter()
                        .find(|module| module.module() == edge.target())
                        .unwrap()
                        .exports(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let names = |work: &mut TypeWorkBudget| {
            resolve_module_names_with_budget(
                entry,
                &dependencies,
                work,
                &mut InterfaceConstraintBudget::default(),
                None,
                None,
                None,
            )
            .unwrap()
        };
        let mut measured = TypeWorkBudget::unbounded();
        let admission = names(&mut measured);
        assert!(matches!(
            admission,
            ResolvedModuleAdmission::Rejected { .. }
        ));
        let prefix = measured.used();
        assert!(prefix > 0);
        drop(admission);

        let mut limited = TypeWorkBudget::with_limit(prefix);
        let admission = names(&mut limited);
        assert_eq!(limited.used(), prefix);
        let failure = finish_module_resolution(entry, &dependencies, &mut limited, admission)
            .expect_err("diagnostic work cannot reset the spent source prefix");
        assert!(matches!(
            failure,
            ResolveModuleError::Kind(crate::kind::KindFailure::Resource(_))
        ));
        assert_eq!(limited.used(), prefix);

        let mut retry = TypeWorkBudget::unbounded();
        let admission = names(&mut retry);
        let failure = finish_module_resolution(entry, &dependencies, &mut retry, admission)
            .expect_err("diagnostic success cannot publish a rejected contract");
        assert!(matches!(failure, ResolveModuleError::Resolution(error)
            if error.diagnostic().reason == ResolveReason::TypeKind));
        assert!(retry.used() > prefix);
    }

    fn resolve_import_fixture_with_limit(
        entry: &str,
        limit: usize,
    ) -> (Result<ResolvedModule, ResolveError>, usize) {
        resolve_import_fixture_with_dependency_and_limit(
            entry,
            concat!(
                "pub interface Equal<A> {\nequal : A -> A\n}\n",
                "pub impl Equal<Int> {\nequal value = value\n}\n",
            ),
            limit,
        )
    }

    fn checked_import_dependencies(
        graph: &crate::module::ModuleGraph,
    ) -> Vec<crate::resolved::CheckedModule> {
        let mut checked = Vec::<crate::resolved::CheckedModule>::new();
        for module in graph
            .modules()
            .iter()
            .filter(|module| module.id() != graph.entry())
        {
            let dependencies = module
                .dependencies()
                .iter()
                .map(|edge| {
                    DependencyExports::new(
                        edge,
                        checked
                            .iter()
                            .find(|dependency| dependency.module() == edge.target())
                            .unwrap()
                            .exports(),
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>();
            checked.push(
                check_module(
                    resolve_module(module, &dependencies)
                        .expect("fixture dependency should resolve with actual implicit services"),
                )
                .expect("fixture dependency should check"),
            );
        }
        checked
    }

    fn resolve_import_fixture_with_dependency_and_limit(
        entry: &str,
        dependency: &str,
        limit: usize,
    ) -> (Result<ResolvedModule, ResolveError>, usize) {
        let fixture = ImportBudgetFixture::create(entry, dependency);
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the import budget graph should load");
        let checked = checked_import_dependencies(&graph);
        let entry = graph
            .module(graph.entry())
            .expect("the import budget entry should load");
        let dependencies = entry
            .dependencies()
            .iter()
            .map(|edge| {
                DependencyExports::new(
                    edge,
                    checked
                        .iter()
                        .find(|dependency| dependency.module() == edge.target())
                        .unwrap()
                        .exports(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let mut type_work = TypeWorkBudget::default();
        let mut constraint_work = InterfaceConstraintBudget::with_limit(limit);
        let result = resolve_module_names_with_budget(
            entry,
            &dependencies,
            &mut type_work,
            &mut constraint_work,
            None,
            None,
            None,
        )
        .and_then(|admission| match admission {
            ResolvedModuleAdmission::Complete(candidate) => {
                Ok(ResolvedModule::new(candidate.parts))
            }
            ResolvedModuleAdmission::Rejected { error, .. } => Err(error),
        });
        (result, constraint_work.used())
    }

    fn resolve_import_fixture_with_type_limit(
        entry: &str,
        dependency: &str,
        limit: usize,
    ) -> (Result<ResolvedModule, ResolveError>, usize) {
        resolve_import_fixture_with_type_prefix(entry, dependency, limit, 0)
    }

    fn resolve_import_fixture_with_type_prefix(
        entry: &str,
        dependency: &str,
        limit: usize,
        prefix: usize,
    ) -> (Result<ResolvedModule, ResolveError>, usize) {
        let fixture = ImportBudgetFixture::create(entry, dependency);
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the import budget graph should load");
        let checked = checked_import_dependencies(&graph);
        let entry = graph
            .module(graph.entry())
            .expect("the import budget entry should load");
        let dependencies = entry
            .dependencies()
            .iter()
            .map(|edge| {
                DependencyExports::new(
                    edge,
                    checked
                        .iter()
                        .find(|dependency| dependency.module() == edge.target())
                        .unwrap()
                        .exports(),
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let mut type_work = TypeWorkBudget::with_limit(limit);
        type_work.charge(prefix).expect("the fixture prefix fits");
        let mut constraint_work = InterfaceConstraintBudget::default();
        let result = resolve_module_names_with_budget(
            entry,
            &dependencies,
            &mut type_work,
            &mut constraint_work,
            None,
            None,
            None,
        )
        .and_then(|admission| match admission {
            ResolvedModuleAdmission::Complete(candidate) => {
                Ok(ResolvedModule::new(candidate.parts))
            }
            ResolvedModuleAdmission::Rejected { error, .. } => Err(error),
        });
        (result, type_work.used())
    }

    // An empty admitted-effect view pays its weak source anchor and shared
    // coordinate record after candidate staging, before contract formation.
    const EMPTY_EFFECT_COORDINATE_WORK: usize = 2;

    fn import_only_contract_query_work(module: &ResolvedModule) -> usize {
        assert!(module.registry().nominals().is_empty());
        assert!(module.registry().lexical_nominals().is_empty());
        assert!(module.interfaces().is_empty());
        assert!(module.effects().is_empty());
        assert!(module.implementations().is_empty());
        assert!(module.definitions().is_empty());
        // With no declarations, support completion and the formation worklist
        // are empty. This independently paid query follows the empty effect
        // coordinate record accounted for separately above.
        let mut work = TypeWorkBudget::unbounded();
        module
            .registry()
            .qualification_view(module.imported_facts(), &mut work)
            .expect("the admitted import-only query view remains reusable");
        work.used()
    }

    fn resolve_local_fixture_with_constraint_limit(
        text: &str,
        limit: usize,
    ) -> (Result<(), ResolveError>, usize) {
        let source = SourceFile::new("local-constraint-budget.ash", text)
            .expect("the local constraint fixture should fit");
        let tree = parse(lex(&source).expect("the local constraint fixture should lex"));
        let module =
            project_module(&source, &tree).expect("the local constraint fixture should project");
        let mut resolver = Resolver::with_budgets(
            ModuleId::new(0),
            TypeWorkBudget::default(),
            InterfaceConstraintBudget::with_limit(limit),
        );
        let result = resolver
            .validate_local_namespaces(&module)
            .and_then(|()| resolver.resolve_declarations(&module))
            .map(|_| ());
        (result, resolver.constraint_work.used())
    }

    #[test]
    fn occurrence_evidence_slots_charge_the_exact_requirement_product() {
        const PREFIX: &str = concat!(
            "interface First<A> {\nfirst : A -> A\n}\n\n",
            "interface Second<A> {\nsecond : A -> A\n}\n\n",
            "interface Third<A> {\nthird : A -> A\n}\n\n",
            "interface Fourth<A> {\nfourth : A -> A\n}\n\n",
            "fan : Int -> Int where First<Int>, Second<Int>, Third<Int>, Fourth<Int>\n",
            "fan value = value\n\n",
            "main : Unit -> Int\n",
        );
        let one_occurrence = format!("{PREFIX}main () = fan 1\n");
        let four_occurrences = format!("{PREFIX}main () = fan (fan (fan (fan 1)))\n");

        let (one, one_used) = resolve_local_fixture_with_constraint_limit(&one_occurrence, 1_000);
        one.expect("one constrained occurrence should fit");
        let (four, four_used) =
            resolve_local_fixture_with_constraint_limit(&four_occurrences, 1_000);
        four.expect("four constrained occurrences should fit");

        assert_eq!(four_used - one_used, 3 * 4);

        let (exact, exact_used) =
            resolve_local_fixture_with_constraint_limit(&four_occurrences, four_used);
        exact.expect("the exact evidence-slot product budget should fit");
        assert_eq!(exact_used, four_used);

        let (short, short_used) =
            resolve_local_fixture_with_constraint_limit(&four_occurrences, four_used - 1);
        let error =
            short.expect_err("an incomplete final evidence-slot vector should reject resolution");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(short_used, four_used - 4);
    }

    fn assert_empty_function_row(ty: &Type) {
        assert!(ty.function_view().unwrap().effects().is_none());
    }

    #[test]
    fn duplicate_global_route_compares_nominal_closure_without_recloning_it() {
        const ENTRY: &str = "import dependency (lift)\n";
        const DEPENDENCY: &str = concat!(
            "pub type Token = Token\n",
            "pub lift<F : Type -> Type> : F<Token> -> F<Token>\n",
            "lift value = value\n",
        );
        // Fact comparison is metadata P+R+1 = 2, Source-Origin = 1, the
        // parameter record plus its Arrow Kind = 4, and the seven-node value
        // Type pair = 14. The fused read-only closure adds 2U=2 simultaneous
        // unique-ID indexes and Token header+Origin D=2.
        // The managed arrow has no effect row to compare.
        const DUPLICATE_CONSTRAINT_WORK: usize = 2 + 1 + 4 + 14 + 2 + 2;

        let fixture = ImportBudgetFixture::create(ENTRY, DEPENDENCY);
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the duplicate-global graph should load");
        let dependency = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name()
                    == Some("dependency.ash".as_ref())
            })
            .expect("the duplicate-global dependency should load");
        let checked = checked_import_dependencies(&graph);
        let dependency = checked
            .iter()
            .find(|checked| checked.module() == dependency.id())
            .unwrap();
        let entry = graph
            .module(graph.entry())
            .expect("the duplicate-global entry should load");
        let summary = dependency.exports();
        let exported = summary
            .term("lift")
            .expect("the dependency should export the higher-kinded global");
        assert_empty_function_row(exported.scheme.value_type());
        let token = summary
            .nominal("Token")
            .expect("the dependency should export the nominal used by the scheme")
            .id;
        let span = entry.surface().imports[0].span;

        let mut capture_work = TypeWorkBudget::unbounded();
        assert!(
            exported
                .capture
                .same_with_budget(&exported.capture, &mut capture_work)
                .unwrap()
        );
        let capture_work = capture_work.used();
        assert!(capture_work > 0);

        let snapshot = |resolver: &Resolver| {
            let globals = resolver
                .imported
                .globals()
                .map(|global| global.binder)
                .collect::<Vec<_>>();
            let nominals = resolver
                .imported
                .nominals()
                .map(|nominal| (nominal.id, nominal.access, nominal.constructors.to_vec()))
                .collect::<Vec<_>>();
            (globals, nominals, resolver.global_requirement_counts.len())
        };

        let mut resolver = Resolver::new(entry.id());
        resolver
            .retain_imported_global(exported, summary, span, &mut CaptureGraphVisits::default())
            .expect("the first route should retain the canonical global and its closure");
        let baseline = snapshot(&resolver);
        let mut expected_nominals = summary
            .hidden_nominals()
            .map(|nominal| (nominal.id, ImportedTypeAccess::Hidden, Vec::new()))
            .collect::<Vec<_>>();
        if !expected_nominals.iter().any(|nominal| nominal.0 == token) {
            expected_nominals.push((token, ImportedTypeAccess::Hidden, Vec::new()));
        }
        expected_nominals.sort_unstable_by_key(|nominal| nominal.0);
        let mut actual_nominals = baseline.1.clone();
        actual_nominals.sort_unstable_by_key(|nominal| nominal.0);
        assert_eq!(actual_nominals, expected_nominals);
        assert!(baseline.1.iter().any(|nominal| nominal.0 == token));

        resolver.type_work = TypeWorkBudget::with_limit(capture_work - 1);
        resolver.constraint_work = InterfaceConstraintBudget::with_limit(DUPLICATE_CONSTRAINT_WORK);
        let error = resolver
            .retain_imported_global(exported, summary, span, &mut CaptureGraphVisits::default())
            .expect_err("one missing data-summary comparison unit should reject the route");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(snapshot(&resolver), baseline);

        resolver.type_work = TypeWorkBudget::with_limit(capture_work);
        resolver.constraint_work =
            InterfaceConstraintBudget::with_limit(DUPLICATE_CONSTRAINT_WORK - 1);
        let error = resolver
            .retain_imported_global(exported, summary, span, &mut CaptureGraphVisits::default())
            .expect_err("one missing comparison unit should reject the alternate route");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            resolver.constraint_work.used(),
            DUPLICATE_CONSTRAINT_WORK - 1,
        );
        assert_eq!(resolver.type_work.used(), capture_work);
        assert_eq!(snapshot(&resolver), baseline);

        resolver.type_work = TypeWorkBudget::with_limit(capture_work);
        resolver.constraint_work = InterfaceConstraintBudget::with_limit(DUPLICATE_CONSTRAINT_WORK);
        resolver
            .retain_imported_global(exported, summary, span, &mut CaptureGraphVisits::default())
            .expect("the exact duplicate comparison should retain no second closure");
        assert_eq!(resolver.constraint_work.used(), DUPLICATE_CONSTRAINT_WORK,);
        assert_eq!(resolver.type_work.used(), capture_work);
        assert_eq!(snapshot(&resolver), baseline);
    }

    #[test]
    fn duplicate_implementation_routes_stage_precedence_without_recloning_the_fact() {
        const ENTRY: &str = "pub import dependency (impl Equal)\n";
        const DEPENDENCY: &str = concat!(
            "pub type Token = Token\n\n",
            "pub interface Equal<A> {\nequal : A -> A\n}\n\n",
            "pub impl Equal<Token> {\nequal value = value\n}\n",
        );
        // Route probe 1 + local authorization validation M=1 + fact equality:
        // metadata 2, head Type 2, unique nominal indexes 2, fact Origin 1,
        // the method's Related-Origin cells 7, and method value Type 6. The
        // canonical Token definition is header+Source-Origin 2. Two one-hop
        // prepends and the effective/public hop comparisons complete the route.
        const PUBLIC_DUPLICATE_CONSTRAINT_WORK: usize =
            1 + 1 + (2 + 2 + 2 + 1 + 7 + 6) + 2 + 1 + 1 + 1 + 1;
        // A private-to-public promotion replaces the public hop comparison with
        // one public-order/rank reservation cell, so its exact total is equal.
        const PUBLIC_PROMOTION_CONSTRAINT_WORK: usize =
            1 + 1 + (2 + 2 + 2 + 1 + 7 + 6) + 2 + 1 + 1 + 1 + 1;

        let fixture = ImportBudgetFixture::create(ENTRY, DEPENDENCY);
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the duplicate-implementation graph should load");
        let dependency = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name()
                    == Some("dependency.ash".as_ref())
            })
            .expect("the duplicate-implementation dependency should load");
        let checked = checked_import_dependencies(&graph);
        let dependency = checked
            .iter()
            .find(|checked| checked.module() == dependency.id())
            .unwrap();
        let entry = graph
            .module(graph.entry())
            .expect("the duplicate-implementation entry should load");
        let summary = dependency.exports();
        let exported = summary
            .implementations()
            .next()
            .expect("the dependency should export one implementation");
        assert_empty_function_row(exported.fact().methods[0].scheme.value_type());
        let implementation = exported.fact().id;
        let mut capture_work = TypeWorkBudget::unbounded();
        for method in &exported.fact().methods {
            assert!(
                method
                    .capture
                    .same_with_budget(&method.capture, &mut capture_work)
                    .unwrap()
            );
        }
        let capture_work = capture_work.used();
        // The alternate route compares its retained capture once.
        let comparison_type_work = capture_work;
        assert!(capture_work > 0);
        let token = summary
            .nominal("Token")
            .expect("the implementation head should retain its nominal")
            .id;
        let import = &entry.surface().imports[0];
        let SurfaceImportSelection::Targeted(items) = &import.selection else {
            panic!("the fixture should use a targeted implementation import");
        };
        let SurfaceImportItem::Implementation { span, .. } = &items[0] else {
            panic!("the fixture should select implementations");
        };
        let public_selection = ImplementationImportSelection {
            direct_dependency: dependency.module(),
            selector_span: *span,
            import_span: import.span,
            public: true,
            route_rank: ImplementationRouteRank::new(0, 0, 0),
        };
        let private_selection = ImplementationImportSelection {
            public: false,
            ..public_selection
        };
        let snapshot = |resolver: &Resolver| {
            let implementations = resolver
                .imported
                .implementations()
                .map(|implementation| {
                    (
                        implementation.fact.id,
                        implementation.authorization().hops().to_vec(),
                        implementation
                            .public_authorization()
                            .map(|authorization| authorization.hops().to_vec()),
                    )
                })
                .collect::<Vec<_>>();
            let nominals = resolver
                .imported
                .nominals()
                .map(|nominal| (nominal.id, nominal.access, nominal.constructors.to_vec()))
                .collect::<Vec<_>>();
            (
                implementations,
                nominals,
                resolver
                    .implementation_route_ranks
                    .get(&implementation)
                    .copied(),
                resolver
                    .public_implementation_route_ranks
                    .get(&implementation)
                    .copied(),
                resolver.imported.public_implementation_ids().to_vec(),
            )
        };

        let mut duplicate = Resolver::new(entry.id());
        duplicate
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect("the first public route should retain the fact and nominal closure");
        let public_baseline = snapshot(&duplicate);
        let mut expected_nominals = summary
            .hidden_nominals()
            .map(|nominal| (nominal.id, ImportedTypeAccess::Hidden, Vec::new()))
            .collect::<Vec<_>>();
        if !expected_nominals.iter().any(|nominal| nominal.0 == token) {
            expected_nominals.push((token, ImportedTypeAccess::Hidden, Vec::new()));
        }
        expected_nominals.sort_unstable_by_key(|nominal| nominal.0);
        let mut actual_nominals = public_baseline.1.clone();
        actual_nominals.sort_unstable_by_key(|nominal| nominal.0);
        assert_eq!(actual_nominals, expected_nominals);
        assert!(public_baseline.1.iter().any(|nominal| nominal.0 == token));
        duplicate.type_work = TypeWorkBudget::with_limit(comparison_type_work - 1);
        duplicate.constraint_work =
            InterfaceConstraintBudget::with_limit(PUBLIC_DUPLICATE_CONSTRAINT_WORK);
        let error = duplicate
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect_err("one missing method-summary comparison unit should reject the route");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(snapshot(&duplicate), public_baseline);

        duplicate.type_work = TypeWorkBudget::with_limit(comparison_type_work);
        duplicate.constraint_work =
            InterfaceConstraintBudget::with_limit(PUBLIC_DUPLICATE_CONSTRAINT_WORK - 1);
        let error = duplicate
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect_err("one missing public-hop comparison cell should reject the duplicate");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            duplicate.constraint_work.used(),
            PUBLIC_DUPLICATE_CONSTRAINT_WORK - 1,
        );
        assert_eq!(duplicate.type_work.used(), comparison_type_work);
        assert_eq!(snapshot(&duplicate), public_baseline);

        duplicate.type_work = TypeWorkBudget::with_limit(comparison_type_work);
        duplicate.constraint_work =
            InterfaceConstraintBudget::with_limit(PUBLIC_DUPLICATE_CONSTRAINT_WORK);
        duplicate
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect("the exact duplicate route should retain no second fact or closure");
        assert_eq!(
            duplicate.constraint_work.used(),
            PUBLIC_DUPLICATE_CONSTRAINT_WORK,
        );
        assert_eq!(duplicate.type_work.used(), comparison_type_work);
        assert_eq!(snapshot(&duplicate), public_baseline);

        let mut promotion = Resolver::new(entry.id());
        promotion
            .retain_imported_implementation_fact(
                exported,
                summary,
                private_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect("the first private route should retain the fact and closure");
        let private_baseline = snapshot(&promotion);
        assert!(private_baseline.0[0].2.is_none());
        assert!(private_baseline.4.is_empty());
        promotion.type_work = TypeWorkBudget::with_limit(comparison_type_work);
        promotion.constraint_work =
            InterfaceConstraintBudget::with_limit(PUBLIC_PROMOTION_CONSTRAINT_WORK - 1);
        let error = promotion
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect_err("one missing effective-hop cell should reject public promotion");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            promotion.constraint_work.used(),
            PUBLIC_PROMOTION_CONSTRAINT_WORK - 1,
        );
        assert_eq!(promotion.type_work.used(), comparison_type_work);
        assert_eq!(snapshot(&promotion), private_baseline);

        promotion.type_work = TypeWorkBudget::with_limit(comparison_type_work);
        promotion.constraint_work =
            InterfaceConstraintBudget::with_limit(PUBLIC_PROMOTION_CONSTRAINT_WORK);
        promotion
            .retain_imported_implementation_fact(
                exported,
                summary,
                public_selection,
                &mut CaptureGraphVisits::default(),
            )
            .expect("the exact promotion should append one public route without recloning");
        assert_eq!(
            promotion.constraint_work.used(),
            PUBLIC_PROMOTION_CONSTRAINT_WORK,
        );
        assert_eq!(promotion.type_work.used(), comparison_type_work);
        let promoted = snapshot(&promotion);
        assert_eq!(promoted.0.len(), 1);
        assert_eq!(promoted.1, private_baseline.1);
        assert_eq!(promoted.2, private_baseline.2);
        assert_eq!(promoted.3, Some(public_selection.route_rank));
        assert_eq!(promoted.4, vec![implementation]);
        assert!(promoted.0[0].2.is_some());
    }

    #[test]
    fn duplicate_interface_route_compares_nominal_closure_with_exact_constraint_work() {
        const ENTRY: &str = "import dependency as Facade\n";
        const FACADE: &str = "pub import base (Observe)\n";
        const BASE: &str = concat!(
            "type Secret<A> = Secret(A)\n\n",
            "pub interface Observe<A> {\nobserve : Secret<A> -> Secret<A>\n}\n",
        );
        // Route 1; fact metadata 2; parameter record, Source-Origin, and Type
        // Kind 3; interface Source-Origin 1; method Source-Origin 1; the
        // seven-node Type pair 14 plus its 2U nominal indexes; and Secret D=5
        // (header, one parameter
        // record/Origin/Kind, defining Origin).
        // Secret<A> retains one symbolic support atom. The deduplicated
        // closure comparison inspects that atom in both nominal headers.
        const SUPPORT_PAIR_WORK: usize = 2;
        const EXACT_CONSTRAINT_WORK: usize = 1 + 2 + 3 + 1 + 1 + (14 + 2) + 5 + SUPPORT_PAIR_WORK;

        let fixture = ImportBudgetFixture::create(ENTRY, FACADE);
        fs::write(fixture.0.join("base.ash"), BASE)
            .expect("the duplicate-interface base should be writable");
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the duplicate-interface graph should load");
        let base = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name() == Some("base.ash".as_ref())
            })
            .expect("the duplicate-interface base should load");
        let checked = checked_import_dependencies(&graph);
        let base = checked
            .iter()
            .find(|checked| checked.module() == base.id())
            .unwrap();
        let facade = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name()
                    == Some("dependency.ash".as_ref())
            })
            .expect("the duplicate-interface facade should load");
        let facade = checked
            .iter()
            .find(|checked| checked.module() == facade.id())
            .unwrap();
        let entry = graph
            .module(graph.entry())
            .expect("the duplicate-interface entry should load");
        let summary = facade.exports();
        let exported = summary
            .interface("Observe")
            .expect("the facade should re-export Observe");
        assert_empty_function_row(&exported.methods[0].value_type);
        let secret = summary
            .hidden_nominals()
            .find(|nominal| nominal.spelling == "Secret" && nominal.id.module() == base.module())
            .expect("the method should retain defining Secret as hidden closure")
            .id;
        let span = entry.surface().imports[0].span;
        let snapshot = |resolver: &Resolver| {
            let interface = resolver
                .imported
                .interface_imports()
                .next()
                .map(|interface| {
                    (
                        interface.fact.id,
                        interface.direct_dependency,
                        interface.available_at,
                        interface.publicly_available,
                    )
                });
            let nominals = resolver
                .imported
                .nominals()
                .map(|nominal| (nominal.id, nominal.access, nominal.constructors.to_vec()))
                .collect::<Vec<_>>();
            (interface, nominals)
        };

        let mut resolver = Resolver::new(entry.id());
        resolver
            .retain_imported_interface_fact(
                exported,
                summary,
                ImportedInterfaceAccess::HiddenSummaryClosure,
                facade.module(),
                span,
            )
            .expect("the first hidden route should retain the interface and closure");
        let hidden = snapshot(&resolver);
        let mut expected_nominals = summary
            .hidden_nominals()
            .map(|nominal| (nominal.id, ImportedTypeAccess::Hidden, Vec::new()))
            .collect::<Vec<_>>();
        if !expected_nominals.iter().any(|nominal| nominal.0 == secret) {
            expected_nominals.push((secret, ImportedTypeAccess::Hidden, Vec::new()));
        }
        expected_nominals.sort_unstable_by_key(|nominal| nominal.0);
        let mut actual_nominals = hidden.1.clone();
        actual_nominals.sort_unstable_by_key(|nominal| nominal.0);
        assert_eq!(actual_nominals, expected_nominals);
        assert!(hidden.1.iter().any(|nominal| nominal.0 == secret));
        assert!(!hidden.0.expect("the interface should be retained").3);

        resolver.type_work = TypeWorkBudget::with_limit(0);
        resolver.constraint_work = InterfaceConstraintBudget::with_limit(EXACT_CONSTRAINT_WORK - 1);
        let error = resolver
            .retain_imported_interface_fact(
                exported,
                summary,
                ImportedInterfaceAccess::PublicExport,
                facade.module(),
                span,
            )
            .expect_err("one missing definition cell should reject public promotion");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(resolver.constraint_work.used(), EXACT_CONSTRAINT_WORK - 1);
        assert_eq!(resolver.type_work.used(), 0);
        assert_eq!(snapshot(&resolver), hidden);

        resolver.type_work = TypeWorkBudget::with_limit(0);
        resolver.constraint_work = InterfaceConstraintBudget::with_limit(EXACT_CONSTRAINT_WORK);
        resolver
            .retain_imported_interface_fact(
                exported,
                summary,
                ImportedInterfaceAccess::PublicExport,
                facade.module(),
                span,
            )
            .expect("the exact route should promote access without recloning the closure");
        assert_eq!(resolver.constraint_work.used(), EXACT_CONSTRAINT_WORK);
        assert_eq!(resolver.type_work.used(), 0);
        let public = snapshot(&resolver);
        assert_eq!(public.1, hidden.1);
        assert!(public.0.expect("the interface should remain retained").3);
    }

    #[test]
    fn duplicate_impl_route_charges_lookup_without_retaining_a_second_fact() {
        let one_source = "import dependency (impl Equal)\n";
        let two_source = "import dependency (impl Equal)\nimport dependency (impl Equal)\n";
        let (one_probe, one_used) = resolve_import_fixture_with_limit(one_source, 1_000);
        one_probe.expect("the route probe budget should fit");
        let (one_short, one_short_used) =
            resolve_import_fixture_with_limit(one_source, one_used - 1);
        let error = one_short.expect_err(
            "one unit short of the selector's cumulative work should reject resolution",
        );
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert!(one_short_used < one_used);

        let (one, exact_one_used) = resolve_import_fixture_with_limit(one_source, one_used);
        one.expect("one explicit implementation route should resolve");
        assert_eq!(exact_one_used, one_used);
        let (two_probe, two_used) = resolve_import_fixture_with_limit(two_source, 1_000);
        two_probe.expect("the duplicate route probe budget should fit");
        let (two, exact_two_used) = resolve_import_fixture_with_limit(two_source, two_used);
        let two = two.expect("the duplicate implementation route should deduplicate");
        assert_eq!(exact_two_used, two_used);
        let implementation = two
            .imported_facts()
            .implementations()
            .next()
            .expect("one implementation fact should remain");
        assert!(
            two.imported_facts()
                .implementation(implementation.fact.id)
                .is_some()
        );
        assert_eq!(two.imported_facts().implementations().count(), 1);

        let (short, short_used) = resolve_import_fixture_with_limit(two_source, two_used - 1);
        let error = short.expect_err("one missing route unit should reject the duplicate edge");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert!(short_used < two_used);
    }

    #[test]
    fn duplicate_impl_route_comparisons_map_effective_and_public_budgets_independently() {
        const HOPS: usize = 3;
        const BOTH_EXACT: usize = HOPS * 2;
        let source = SourceFile::new("duplicate-route-comparison.ash", "abcdefghijkl")
            .expect("the duplicate route source should fit");
        let span = |start, end| {
            source
                .span(ByteRange::new(start, end).expect("the route range should be ordered"))
                .expect("the route range should fit")
        };
        let diagnostic_span = span(0, 11);
        let rank = ImplementationRouteRank::new(0, 0, 0);
        let route = |last_start, last_end| {
            ImplementationAuthorization::from_hops(vec![
                crate::resolved::ImplementationRouteHop {
                    from: ModuleId::new(1),
                    to: ModuleId::new(2),
                    import_span: span(0, 2),
                },
                crate::resolved::ImplementationRouteHop {
                    from: ModuleId::new(2),
                    to: ModuleId::new(3),
                    import_span: span(3, 5),
                },
                crate::resolved::ImplementationRouteHop {
                    from: ModuleId::new(3),
                    to: ModuleId::new(4),
                    import_span: span(last_start, last_end),
                },
            ])
        };
        let candidate = route(6, 8);
        let existing = route(9, 11);

        let mut effective_short = InterfaceConstraintBudget::with_limit(HOPS - 1);
        let error = effective_implementation_route_precedes(
            &candidate,
            rank,
            &existing,
            rank,
            diagnostic_span,
            &mut effective_short,
        )
        .expect_err("the effective comparison should reject one missing hop unit");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            error.primary.message(),
            "effective implementation route comparison exceeded its work budget",
        );
        assert_eq!(effective_short.used(), HOPS - 1);

        let mut public_short = InterfaceConstraintBudget::with_limit(HOPS - 1);
        let error = public_implementation_route_precedes(
            &candidate,
            rank,
            &existing,
            rank,
            diagnostic_span,
            &mut public_short,
        )
        .expect_err("the public comparison should reject one missing hop unit");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            error.primary.message(),
            "public implementation route comparison exceeded its work budget",
        );
        assert_eq!(public_short.used(), HOPS - 1);

        let mut both_short = InterfaceConstraintBudget::with_limit(BOTH_EXACT - 1);
        assert!(
            effective_implementation_route_precedes(
                &candidate,
                rank,
                &existing,
                rank,
                diagnostic_span,
                &mut both_short,
            )
            .expect("the exact effective comparison should fit"),
        );
        let error = public_implementation_route_precedes(
            &candidate,
            rank,
            &existing,
            rank,
            diagnostic_span,
            &mut both_short,
        )
        .expect_err("the independently charged public comparison should be one unit short");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(both_short.used(), BOTH_EXACT - 1);

        let mut both_exact = InterfaceConstraintBudget::with_limit(BOTH_EXACT);
        assert!(
            effective_implementation_route_precedes(
                &candidate,
                rank,
                &existing,
                rank,
                diagnostic_span,
                &mut both_exact,
            )
            .expect("the exact effective comparison should fit"),
        );
        assert!(
            public_implementation_route_precedes(
                &candidate,
                rank,
                &existing,
                rank,
                diagnostic_span,
                &mut both_exact,
            )
            .expect("the exact public comparison should fit"),
        );
        assert_eq!(both_exact.used(), BOTH_EXACT);
        assert_eq!(both_exact.charge(1), Err(()));
    }

    #[test]
    fn foreign_binding_resource_cutoffs_remain_resource_failures() {
        const ENTRY: &str = concat!(
            "import dependency as D\n",
            "pub foreign library Test {\n",
            "profile \"x86_64-unknown-linux-gnu\"\n",
            "symbol Stop : Unit -> Unit { name \"absent_stop\" }\n",
            "}\nmain : Unit -> Unit\nmain () = ()\n",
        );
        const DEPENDENCY: &str = "pub marker : Unit -> Unit\nmarker value = value\n";
        let (result, exact_work) =
            resolve_import_fixture_with_type_limit(ENTRY, DEPENDENCY, TYPE_WORK_LIMIT);
        result.expect("the passive void symbol must resolve without a native binding");
        let mut binding_cutoffs = 0;
        let mut origin_cutoffs = 0;
        for limit in 0..exact_work {
            let (result, used) = resolve_import_fixture_with_type_limit(ENTRY, DEPENDENCY, limit);
            let failure =
                result.expect_err("every short cumulative allowance must refuse publication");
            assert_eq!(
                failure.reason,
                ResolveReason::TypeResourceExhausted,
                "limit={limit}: {failure:?}"
            );
            assert!(used <= limit);
            binding_cutoffs += usize::from(
                failure.primary.message() == "foreign symbol binding exceeded its work budget",
            );
            origin_cutoffs += usize::from(
                failure.primary.message()
                    == "foreign operation origin exceeded its type-work budget",
            );
        }
        assert!(
            binding_cutoffs > 0,
            "the cutoffs must reach the actual symbol binder"
        );
        assert!(
            origin_cutoffs > 0,
            "the cutoffs must reach the actual foreign origin producer"
        );
        for prefix in [0, 17] {
            let (short, used) = resolve_import_fixture_with_type_prefix(
                ENTRY,
                DEPENDENCY,
                prefix + exact_work - 1,
                prefix,
            );
            assert_eq!(
                short.unwrap_err().reason,
                ResolveReason::TypeResourceExhausted
            );
            assert!(used < prefix + exact_work);
            for _ in 0..2 {
                let (result, used) = resolve_import_fixture_with_type_prefix(
                    ENTRY,
                    DEPENDENCY,
                    prefix + exact_work,
                    prefix,
                );
                result.expect("the exact foreign resolution allowance must retry");
                assert_eq!(used, prefix + exact_work);
            }
        }
    }

    #[test]
    fn introduced_foreign_operation_without_invocation_is_refused() {
        let mut surface = declaration_fixture(
            "foreign-missing-invocation.ash",
            "foreign library Fixture {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Make : Unit -> Unit { name \"fixture_make\" }\n}\n",
        );
        let mut resolver = Resolver::new(ModuleId::new(0));
        let identities = {
            let sources = resolver.effect_sources(&surface).unwrap();
            resolver.install_effect_identities(&sources).unwrap()
        };
        let symbol = surface.foreign_libraries[0]
            .members
            .iter_mut()
            .find_map(|member| {
                if let crate::surface::SurfaceForeignMember::Symbol(symbol) = member {
                    Some(symbol)
                } else {
                    None
                }
            })
            .unwrap();
        symbol.name.introduction = 1;
        symbol.name.introduced_at = None;
        let sources = resolver.effect_sources(&surface).unwrap();
        let failure = resolver
            .resolve_effect_declarations(&sources, identities, vec![Vec::new()], surface.span)
            .unwrap_err();
        assert_eq!(failure.reason, ResolveReason::InternalState);
        assert_eq!(
            failure.primary.message(),
            "introduced foreign symbol has no invocation origin"
        );
        assert!(resolver.type_scopes.is_empty());
        assert!(resolver.syntax_type_scopes.is_empty());
    }

    #[test]
    fn opaque_family_scan_charges_every_withheld_entry_for_each_public_alias() {
        const DEPENDENCY: &str = concat!(
            "hidden : Unit -> Unit\n",
            "hidden value = value\n\n",
            "pub opaque type Token =\n",
            "Seal(Int)\n",
            "| Stamp(Int)\n\n",
            "pub opaque type Other =\n",
            "Noise(Int)\n",
            "| Echo(Int)\n",
        );
        const PRIVATE: &str = "import dependency (Token as FirstToken, Token as SecondToken)\n";
        const PUBLIC: &str = "pub import dependency (Token as FirstToken, Token as SecondToken)\n";
        const WITHHELD_ENTRY_COUNT: usize = 5;
        const RETAINED_CANDIDATE_WORK: usize = 10;

        let (private, private_used) =
            resolve_import_fixture_with_type_limit(PRIVATE, DEPENDENCY, TYPE_WORK_LIMIT);
        let private =
            private.expect("the private repeated aliases should establish the scan baseline");
        let contract_query_work = import_only_contract_query_work(&private);

        let exact_limit = private_used + RETAINED_CANDIDATE_WORK + 2 * WITHHELD_ENTRY_COUNT;
        let (short, short_used) = resolve_import_fixture_with_type_limit(
            PUBLIC,
            DEPENDENCY,
            exact_limit - contract_query_work - EMPTY_EFFECT_COORDINATE_WORK - 1,
        );
        let error =
            short.expect_err("the second complete withheld-order scan should fail atomically");
        assert_eq!(
            error.reason,
            ResolveReason::TypeResourceExhausted,
            "{error:?}"
        );
        assert_eq!(
            error.primary.message(),
            "opaque constructor-family scan exceeded its type-work budget",
        );
        assert_eq!(
            usize::try_from(error.primary.span().range().start())
                .expect("the selector offset should fit"),
            PUBLIC
                .find("Token as SecondToken")
                .expect("the repeated selector should exist"),
        );
        assert_eq!(
            short_used,
            private_used - contract_query_work - EMPTY_EFFECT_COORDINATE_WORK
                + 2
                + WITHHELD_ENTRY_COUNT
                + 6
                + 2,
        );

        let (exact, exact_used) =
            resolve_import_fixture_with_type_limit(PUBLIC, DEPENDENCY, exact_limit);
        let exact = exact.expect("the exact repeated opaque-family scan budget should resolve");
        assert_eq!(exact_used, exact_limit);
        assert!(exact.export_candidate().nominal("FirstToken").is_some());
        assert!(exact.export_candidate().nominal("SecondToken").is_some());
        assert!(exact.export_candidate().is_opaque_constructor("Seal"));
        assert!(exact.export_candidate().is_opaque_constructor("Stamp"));
        assert!(!exact.export_candidate().is_opaque_constructor("Noise"));
        assert!(!exact.export_candidate().is_opaque_constructor("Echo"));
    }

    #[test]
    fn implementation_selector_index_probes_use_exact_constraint_budgets() {
        // The actual entry has one authored dependency route. Its checked
        // nominal summary retains no interface fact before the selector.
        const DEPENDENCY_ROUTE_WORK: usize = 1;
        const NOMINAL_SELECTOR_WORK: usize = 3;
        const CONSTRUCTOR_SELECTOR_WORK: usize = 4;
        const MISSING_SELECTOR_WORK: usize = 7;

        let (nominal_short, nominal_short_used) = resolve_import_fixture_with_dependency_and_limit(
            "import dependency (impl Nominal)\n",
            "pub type Nominal = Nominal\n",
            DEPENDENCY_ROUTE_WORK + NOMINAL_SELECTOR_WORK - 1,
        );
        let error =
            nominal_short.expect_err("one missing nominal-index probe should reject the selector");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            nominal_short_used,
            DEPENDENCY_ROUTE_WORK + NOMINAL_SELECTOR_WORK - 1,
        );

        let (nominal_exact, nominal_exact_used) = resolve_import_fixture_with_dependency_and_limit(
            "import dependency (impl Nominal)\n",
            "pub type Nominal = Nominal\n",
            DEPENDENCY_ROUTE_WORK + NOMINAL_SELECTOR_WORK,
        );
        let error = nominal_exact.expect_err("a public nominal is not an interface");
        assert_eq!(error.reason, ResolveReason::InterfaceKind);
        assert_eq!(
            nominal_exact_used,
            DEPENDENCY_ROUTE_WORK + NOMINAL_SELECTOR_WORK,
        );

        let (constructor_short, constructor_short_used) =
            resolve_import_fixture_with_dependency_and_limit(
                "import dependency (impl Constructor)\n",
                "pub type Nominal = Constructor\n",
                DEPENDENCY_ROUTE_WORK + CONSTRUCTOR_SELECTOR_WORK - 1,
            );
        let error = constructor_short
            .expect_err("one missing constructor-index probe should reject the selector");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            constructor_short_used,
            DEPENDENCY_ROUTE_WORK + CONSTRUCTOR_SELECTOR_WORK - 1,
        );

        let (constructor_exact, constructor_exact_used) =
            resolve_import_fixture_with_dependency_and_limit(
                "import dependency (impl Constructor)\n",
                "pub type Nominal = Constructor\n",
                DEPENDENCY_ROUTE_WORK + CONSTRUCTOR_SELECTOR_WORK,
            );
        let error = constructor_exact.expect_err("a public constructor is not an interface");
        assert_eq!(error.reason, ResolveReason::InterfaceKind);
        assert_eq!(
            constructor_exact_used,
            DEPENDENCY_ROUTE_WORK + CONSTRUCTOR_SELECTOR_WORK,
        );

        let (missing_short, missing_short_used) = resolve_import_fixture_with_dependency_and_limit(
            "import dependency (impl Missing)\n",
            "pub type Nominal = Nominal\n",
            DEPENDENCY_ROUTE_WORK + MISSING_SELECTOR_WORK - 1,
        );
        let error =
            missing_short.expect_err("one missing withheld-index probe should reject the selector");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(
            missing_short_used,
            DEPENDENCY_ROUTE_WORK + MISSING_SELECTOR_WORK - 1,
        );

        let (missing_exact, missing_exact_used) = resolve_import_fixture_with_dependency_and_limit(
            "import dependency (impl Missing)\n",
            "pub type Nominal = Nominal\n",
            DEPENDENCY_ROUTE_WORK + MISSING_SELECTOR_WORK,
        );
        let error = missing_exact.expect_err("an absent interface should remain unavailable");
        assert_eq!(error.reason, ResolveReason::UnavailableExport);
        assert_eq!(
            missing_exact_used,
            DEPENDENCY_ROUTE_WORK + MISSING_SELECTOR_WORK,
        );
    }

    #[test]
    fn wide_implementation_selector_expansion_has_an_exact_constraint_limit() {
        use std::fmt::Write as _;

        const WIDTH: usize = 16;
        const ENTRY: &str = "import dependency (impl Marker)\n";

        let mut dependency = String::from("pub interface Marker<A> {\nmark : A -> A\n}\n\n");
        for index in 0..WIDTH {
            writeln!(dependency, "pub type Head{index} = Head{index}")
                .expect("writing to a String cannot fail");
            writeln!(
                dependency,
                "pub impl Marker<Head{index}> {{\nmark value = value\n}}"
            )
            .expect("writing to a String cannot fail");
        }
        let fixture = ImportBudgetFixture::create(ENTRY, &dependency);
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
            .expect("the wide-selector graph should load");
        let dependency = graph
            .modules()
            .iter()
            .find(|module| {
                Path::new(module.source().display_path()).file_name()
                    == Some("dependency.ash".as_ref())
            })
            .expect("the wide-selector dependency should load");
        let checked = checked_import_dependencies(&graph);
        let dependency = checked
            .iter()
            .find(|checked| checked.module() == dependency.id())
            .unwrap();
        let entry = graph
            .module(graph.entry())
            .expect("the wide-selector entry should load");
        let import = entry
            .surface()
            .imports
            .first()
            .expect("the entry should retain its targeted import");
        let SurfaceImportSelection::Targeted(items) = &import.selection else {
            panic!("the fixture should contain a targeted import");
        };
        let SurfaceImportItem::Implementation { interface, span } = &items[0] else {
            panic!("the fixture should contain one implementation selector");
        };
        let selector_span = *span;
        let selection = ImplementationImportSelection {
            direct_dependency: dependency.module(),
            selector_span,
            import_span: import.span,
            public: false,
            route_rank: ImplementationRouteRank::new(0, 0, 0),
        };
        let select_with_limit = |limit| {
            let mut resolver = Resolver::with_budgets(
                entry.id(),
                TypeWorkBudget::default(),
                InterfaceConstraintBudget::with_limit(limit),
            );
            let result = resolver.select_imported_implementations(
                dependency.exports(),
                interface,
                selection,
                &mut CaptureGraphVisits::default(),
            );
            let heads = resolver
                .imported
                .implementations()
                .map(|implementation| match implementation.fact.arguments() {
                    [crate::types::KindedArgument::TypeArg(Type::Nominal(id))] => *id,
                    _ => panic!("each selected implementation should retain its nominal head"),
                })
                .collect::<Vec<_>>();
            (result, resolver.constraint_work.used(), heads)
        };

        let (measured, exact_limit, measured_heads) = select_with_limit(1_000_000);
        measured.expect("the generous selector budget should measure complete expansion");
        assert_eq!(measured_heads.len(), WIDTH);
        let mut distinct_heads = measured_heads.clone();
        distinct_heads.sort_unstable();
        distinct_heads.dedup();
        assert_eq!(distinct_heads.len(), WIDTH);

        let (short, short_used, short_heads) = select_with_limit(exact_limit - 1);
        let error = short.expect_err("one missing unit should reject selector expansion");
        assert_eq!(short_used, exact_limit - 1);
        assert_eq!(short_heads.len(), WIDTH - 1);
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(error.primary.span(), selector_span);
        assert_eq!(
            error.primary.message(),
            "imported nominal authentication exceeded its constraint-work budget",
        );

        let (exact, exact_used, exact_heads) = select_with_limit(exact_limit);
        exact.expect("the measured selector budget should retain every matching fact");
        assert_eq!(exact_used, exact_limit);
        assert_eq!(exact_heads, measured_heads);
    }

    #[test]
    fn hidden_interface_import_route_uses_its_exact_constraint_budget() {
        // Route/fact/index/binder admission precedes the pure method's
        // thirteen-cell signature walk. No service nominal is reachable.
        const EXACT_CONSTRAINT_WORK: usize = 1 + 2 + 1 + 1 + 13;
        // Pure closure traversal5, hidden original lookup1 and shared retain1.
        const EXACT_TYPE_WORK: usize = 5 + 1 + 1;

        let constraint_short =
            retain_hidden_interface_import_with_limits(EXACT_CONSTRAINT_WORK - 1, EXACT_TYPE_WORK);
        let error = constraint_short
            .result
            .expect_err("one missing unit should reject hidden interface retention");
        assert_eq!(error.reason, ResolveReason::ConstraintResourceExhausted);
        assert_eq!(constraint_short.constraint_used, EXACT_CONSTRAINT_WORK - 1,);
        assert_eq!(
            constraint_short.type_used, 0,
            "the signature cutoff precedes TypeWork retention",
        );
        assert!(constraint_short.retained.is_none());

        let type_short =
            retain_hidden_interface_import_with_limits(EXACT_CONSTRAINT_WORK, EXACT_TYPE_WORK - 1);
        let error = type_short
            .result
            .expect_err("one missing type unit should reject hidden interface retention");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(type_short.constraint_used, EXACT_CONSTRAINT_WORK);
        assert_eq!(type_short.type_used, EXACT_TYPE_WORK - 1,);
        assert!(type_short.retained.is_none());

        let exact =
            retain_hidden_interface_import_with_limits(EXACT_CONSTRAINT_WORK, EXACT_TYPE_WORK);
        exact
            .result
            .expect("the exact route-and-shape budget should retain hidden interface metadata");
        assert_eq!(exact.constraint_used, EXACT_CONSTRAINT_WORK);
        assert_eq!(exact.type_used, EXACT_TYPE_WORK);
        let (retained_interface, direct_dependency, available_at) = exact
            .retained
            .expect("one hidden interface fact should cross the constrained summary");
        assert_eq!(retained_interface, exact.interface);
        assert_eq!(direct_dependency, exact.middle);
        assert_ne!(retained_interface.module(), direct_dependency);
        assert_eq!(available_at, exact.import_span);
    }

    #[test]
    fn resolver_resources_preserve_the_resource_and_resolution_stage() {
        use crate::{
            message::{Catalogue, Locale},
            presentation::{compile_resolve_diagnostic, write_human, write_json},
        };
        let source = SourceFile::new("resolve-resource.ash", "name").unwrap();
        let span = source.span(ByteRange::new(0, 4).unwrap()).unwrap();
        for (reason, resource, explanation) in [
            (
                ResolveReason::TypeResourceExhausted,
                "type-work",
                "The compiler ran out of resources while resolving types.",
            ),
            (
                ResolveReason::ConstraintResourceExhausted,
                "constraint-work",
                "The compiler ran out of resources while resolving interfaces and constraints.",
            ),
        ] {
            let error = error(reason, span, "ignored");
            let view = compile_resolve_diagnostic(&error, &[&source]).unwrap();
            for locale in [Locale::English, Locale::Bulgarian] {
                let mut output = Vec::new();
                write_human(&mut output, &view, &Catalogue::new(locale).unwrap()).unwrap();
                if locale == Locale::English {
                    assert!(String::from_utf8(output).unwrap().contains(explanation));
                }
            }
            let mut output = Vec::new();
            write_json(&mut output, &view).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
            assert_eq!(json["reason"], reason.to_string());
            assert_eq!(json["responsibility"], "compiler");
            assert_eq!(json["facts"][0]["value"], resource);
            assert_eq!(json["facts"][1]["value"], "resolution");
            assert_eq!(json["labels"][0]["relationship"], "resolution_site");
        }
    }

    #[test]
    fn identity_exhaustion_preserves_each_space_in_localized_messages_and_json() {
        use crate::message::{Catalogue, Locale};

        let source = SourceFile::new("exhaustion.ash", "name").unwrap();
        let span = source.span(ByteRange::new(0, 4).unwrap()).unwrap();
        let english = Catalogue::new(Locale::English).unwrap();
        let bulgarian = Catalogue::new(Locale::Bulgarian).unwrap();
        for (space, fact, en, bg) in [
            (
                ResolveIdentitySpace::TermBinder,
                "term-binder",
                "value bindings",
                "обвързвания на стойности",
            ),
            (
                ResolveIdentitySpace::TypeBinder,
                "type-binder",
                "type parameters",
                "типови параметри",
            ),
            (
                ResolveIdentitySpace::LocalNominal,
                "local-nominal",
                "local nominal types",
                "локални номинални типове",
            ),
            (
                ResolveIdentitySpace::LexicalEvidence,
                "lexical-evidence",
                "lexical evidence",
                "лексикални свидетелства",
            ),
        ] {
            let error = identity_error(space, span, "legacy wording must not drive presentation");
            assert!(!error.is_source_rejection());
            let message = error.message().unwrap();
            assert_eq!(
                english.format(&message).unwrap(),
                format!("Ash exhausted its identifier space for {en}.")
            );
            assert_eq!(
                bulgarian.format(&message).unwrap(),
                format!("Ash изчерпа пространството от идентификатори за {bg}.")
            );
            let view = crate::presentation::compile_resolve_diagnostic(&error, &[&source]).unwrap();
            let mut output = Vec::new();
            crate::presentation::write_json(&mut output, &view).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
            assert_eq!(json["responsibility"], "compiler");
            assert_eq!(json["facts"][0]["name"], "identity_space");
            assert_eq!(json["facts"][0]["kind"], "resolver-identity-space");
            assert_eq!(json["facts"][0]["value"], fact);
            assert_eq!(json["labels"][0]["relationship"], "identity_allocation");
        }
    }

    #[test]
    fn declaration_capacity_messages_keep_the_existing_internal_reason() {
        use crate::message::{Catalogue, Locale};
        let source = SourceFile::new("capacity.ash", "name").unwrap();
        let span = source.span(ByteRange::new(0, 4).unwrap()).unwrap();
        for (space, name, en, bg) in [
            (
                ResolveIdentitySpace::LexicalEvidence,
                "lexical-evidence",
                "lexical evidence",
                "лексикални свидетелства",
            ),
            (
                ResolveIdentitySpace::Interface,
                "interface",
                "interfaces in a module",
                "интерфейси в модул",
            ),
            (
                ResolveIdentitySpace::Method,
                "method",
                "methods in an interface",
                "методи в интерфейс",
            ),
            (
                ResolveIdentitySpace::Effect,
                "effect",
                "effects in a module",
                "ефекти в модул",
            ),
            (
                ResolveIdentitySpace::Operation,
                "operation",
                "operations in an effect",
                "операции в ефект",
            ),
            (
                ResolveIdentitySpace::Implementation,
                "implementation",
                "implementations in a module",
                "реализации в модул",
            ),
            (
                ResolveIdentitySpace::Requirement,
                "requirement",
                "interface requirements in a declaration",
                "изисквания за интерфейси в декларация",
            ),
            (
                ResolveIdentitySpace::Nominal,
                "nominal",
                "nominal types in a module",
                "номинални типове в модул",
            ),
            (
                ResolveIdentitySpace::Constructor,
                "constructor",
                "constructors in a declaration",
                "конструктори в декларация",
            ),
        ] {
            let error = error(ResolveReason::InternalState, span, "legacy description")
                .with_context(ResolveContext::IdentityExhaustion(space));
            let view = crate::presentation::compile_resolve_diagnostic(&error, &[&source]).unwrap();
            for (locale, subject) in [(Locale::English, en), (Locale::Bulgarian, bg)] {
                let mut output = Vec::new();
                crate::presentation::write_human(
                    &mut output,
                    &view,
                    &Catalogue::new(locale).unwrap(),
                )
                .unwrap();
                let output = String::from_utf8(output).unwrap();
                assert!(output.contains(subject));
                assert!(!output.contains("legacy description"));
            }
            let mut output = Vec::new();
            crate::presentation::write_json(&mut output, &view).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
            assert_eq!(json["reason"], "resolve.internal-state");
            assert_eq!(json["responsibility"], "compiler");
            assert_eq!(json["facts"][0]["name"], "identity_space");
            assert_eq!(json["facts"][0]["value"], name);
            assert_eq!(json["labels"][0]["relationship"], "identity_allocation");
            assert_eq!(json["labels"][0]["byte_end"], 4);
        }
    }

    #[test]
    fn internal_messages_do_not_depend_on_legacy_prose() {
        use crate::message::{Catalogue, Locale};
        let source = SourceFile::new("import.ash", "import dep as Dep").unwrap();
        let span = source.span(ByteRange::new(0, 17).unwrap()).unwrap();
        for (context, cause, explanation) in [
            (
                ResolveContext::DependencySummaryMismatch,
                "dependency-summary-mismatch",
                "The compiler received incomplete or mismatched checked information for this module's imports.",
            ),
            (
                ResolveContext::MissingFileScope,
                "missing-file-scope",
                "The compiler lost the file's name-resolution scope.",
            ),
            (
                ResolveContext::MissingLexicalScope,
                "missing-lexical-scope",
                "The compiler lost the current lexical scope while resolving a binding.",
            ),
            (
                ResolveContext::MissingNominalScope,
                "missing-nominal-scope",
                "The compiler lost the scope for local nominal types.",
            ),
            (
                ResolveContext::MissingConstructorScope,
                "missing-constructor-scope",
                "The compiler lost the scope for local constructors.",
            ),
        ] {
            let error = error(
                ResolveReason::InternalState,
                span,
                "legacy wording is not presentation input",
            )
            .with_context(context);
            let view = crate::presentation::compile_resolve_diagnostic(&error, &[&source]).unwrap();
            for locale in [Locale::English, Locale::Bulgarian] {
                let mut output = Vec::new();
                crate::presentation::write_human(
                    &mut output,
                    &view,
                    &Catalogue::new(locale).unwrap(),
                )
                .unwrap();
                let output = String::from_utf8(output).unwrap();
                assert!(!output.contains("legacy wording"));
                if locale == Locale::English {
                    assert!(output.contains(explanation));
                }
            }
            let mut output = Vec::new();
            crate::presentation::write_json(&mut output, &view).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
            assert_eq!(json["reason"], "resolve.internal-state");
            assert_eq!(json["responsibility"], "compiler");
            assert_eq!(json["facts"][0]["value"], cause);
            assert_eq!(json["labels"][0]["byte_end"], 17);
            let failure =
                crate::driver::FileFailure::from(crate::driver::PipelineFailure::Resolution(error));
            let gap = crate::presentation::compile_file_diagnostics(&failure)
                .err()
                .unwrap();
            output.clear();
            crate::presentation::write_unadapted_file_diagnostic(&mut output, &failure, gap)
                .unwrap();
            let fallback: serde_json::Value = serde_json::from_slice(&output).unwrap();
            assert_eq!(fallback["facts"], json["facts"]);
            assert_eq!(
                fallback["developer_details"]["presentation_error"],
                "missing-source"
            );
        }
    }

    #[test]
    fn declaration_order_messages_preserve_kind_and_problem() {
        use crate::message::{Catalogue, Locale};
        let source = SourceFile::new("order.ash", "type T = T").unwrap();
        let span = source.span(ByteRange::new(0, 10).unwrap()).unwrap();
        for (kind, en, bg) in [
            ("nominal", "nominal types", "номиналните типове"),
            ("interface", "interfaces", "интерфейсите"),
            ("effect", "effects", "ефектите"),
            ("global", "global values", "глобалните стойности"),
            ("implementation", "implementations", "реализациите"),
        ] {
            for (problem, explanation) in [
                ("invalid-index", "a declaration index is out of range"),
                (
                    "repeated-or-reordered",
                    "a declaration is repeated or out of order",
                ),
                (
                    "skipped-or-reordered",
                    "a declaration is skipped or out of order",
                ),
                ("omitted", "a declaration is missing"),
                (
                    "repeated-skipped-or-reordered",
                    "a declaration is repeated, skipped, or out of order",
                ),
            ] {
                let error = error(ResolveReason::InternalState, span, "unused legacy prose")
                    .with_context(ResolveContext::DeclarationOrder { kind, problem });
                let view =
                    crate::presentation::compile_resolve_diagnostic(&error, &[&source]).unwrap();
                for (locale, subject) in [(Locale::English, en), (Locale::Bulgarian, bg)] {
                    let mut output = Vec::new();
                    crate::presentation::write_human(
                        &mut output,
                        &view,
                        &Catalogue::new(locale).unwrap(),
                    )
                    .unwrap();
                    let output = String::from_utf8(output).unwrap();
                    assert!(output.contains(subject));
                    assert!(!output.contains("legacy prose"));
                    if locale == Locale::English {
                        assert!(output.contains(explanation));
                    }
                }
                let mut output = Vec::new();
                crate::presentation::write_json(&mut output, &view).unwrap();
                let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
                assert_eq!(json["reason"], "resolve.internal-state");
                assert_eq!(json["responsibility"], "compiler");
                assert_eq!(json["facts"][0]["value"], "declaration-order");
                assert_eq!(json["facts"][1]["value"], kind);
                assert_eq!(json["facts"][2]["value"], problem);
                assert_eq!(json["labels"][0]["byte_end"], 10);
            }
        }
    }

    #[test]
    fn binder_identity_allocation_reports_exhaustion_without_wrapping() {
        let source =
            SourceFile::new("exhaustion.ash", "name").expect("the allocator fixture should fit");
        let span = source
            .span(ByteRange::new(0, 4).expect("the range is ordered"))
            .expect("the range belongs to the fixture");
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver.next_binder = u32::MAX;

        let error = resolver
            .allocate_binder("name", span)
            .expect_err("the reserved exhaustion sentinel must not be exposed");

        assert_eq!(error.reason, ResolveReason::BinderIdExhausted);
        assert_eq!(resolver.next_binder, u32::MAX);
        let view = crate::presentation::compile_resolve_diagnostic(&error, &[&source]).unwrap();
        let mut output = Vec::new();
        crate::presentation::write_json(&mut output, &view).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&output).unwrap();
        assert_eq!(json["responsibility"], "compiler");
        assert_eq!(json["facts"][0]["name"], "identity_space");
        assert_eq!(json["facts"][0]["value"], "term-binder");
    }

    #[test]
    fn hidden_impl_binder_exhaustion_precedes_global_body_resolution() {
        let text = "interface Convert<A> {\nconvert : A -> A\n}\n\nbefore : Int -> Int\nbefore value = missing\n\nimpl Convert<Int> {\nconvert value = value\n}\n";
        let source = SourceFile::new("hidden-exhaustion.ash", text)
            .expect("the exhaustion fixture should fit");
        let tree = parse(lex(&source).expect("the fixture should lex"));
        let module = project_module(&source, &tree).expect("the fixture should project");
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver.next_binder = u32::MAX - 1;
        resolver
            .validate_local_namespaces(&module)
            .expect("the fixture namespaces should be distinct");

        let error = match resolver.resolve_declarations(&module) {
            Err(error) => error,
            Ok(_) => panic!("the hidden binder should exhaust before body resolution"),
        };

        assert_eq!(error.reason, ResolveReason::BinderIdExhausted);
        assert_eq!(resolver.next_binder, u32::MAX);
    }

    #[test]
    fn failed_nested_and_recursive_resolution_restore_the_scope_stack() {
        for (name, text) in [
            (
                "scope-error.ash",
                "main : Unit -> Unit\nmain () = fn(value) {\n{\nmissing\n}\n}\n",
            ),
            (
                "recursive-scope-error.ash",
                "main : Unit -> Int\nmain () = {\nlet rec repeat : Unit -> Int = fn(ignored) {\nmissing\n}\nrepeat ()\n}\n",
            ),
        ] {
            let source = SourceFile::new(name, text).expect("the scope fixture should fit");
            let tree = parse(lex(&source).expect("the fixture should lex"));
            let module = project_module(&source, &tree).expect("the fixture should project");
            let SurfaceDefinitionKind::Equational(main) = &module.definitions[0].kind else {
                panic!("the fixture should expose an equational main");
            };
            let body = &main.equations[0].body;
            let mut resolver = Resolver::new(ModuleId::new(0));
            let initial_scope_count = resolver.scopes.len();

            let error = resolver
                .resolve_expr(body)
                .expect_err("the nested unknown name should fail");

            assert_eq!(error.reason, ResolveReason::UnknownName);
            assert_eq!(resolver.scopes.len(), initial_scope_count);
        }
    }

    #[test]
    fn late_expression_resolution_errors_discard_deep_completed_work_on_a_small_stack() {
        const WIDTH: usize = 32_768;

        std::thread::Builder::new()
            .name("late-resolver-expression-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("late-resolver.ash", "x")
                    .expect("the resolver fixture should fit");
                let span = source
                    .span(ByteRange::new(0, 1).expect("the range should be ordered"))
                    .expect("the range should belong to the fixture");
                let module = ModuleId::new(0);
                let owner = NominalTypeId::new(module, 0);
                let name = |text: &str| {
                    SurfaceReference::Unqualified(SurfaceName {
                        text: text.to_owned(),
                        span,
                        introduction: 0,
                        introduced_at: None,
                        written: true,
                        diagnostic: None,
                    })
                };
                let wide = || SurfaceType {
                    diagnostic: None,
                    kind: SurfaceTypeKind::Application {
                        constructor: name("Wide"),
                        arguments: vec![
                            SurfaceType {
                                diagnostic: None,
                                kind: SurfaceTypeKind::Int,
                                span,
                            };
                            WIDTH
                        ],
                    },
                    span,
                };
                let deep_block = || SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Block(SurfaceBlock {
                        declarations: vec![SurfaceLocalDeclaration::Binding(Box::new(
                            SurfaceBinding {
                                pattern: SurfacePattern {
                                    diagnostic: None,
                                    kind: SurfacePatternKind::Wildcard,
                                    span,
                                },
                                annotation: Some(wide()),
                                initializer: SurfaceExpr {
                                    diagnostic: None,
                                    kind: SurfaceExprKind::Unit,
                                    span,
                                },
                                span,
                            },
                        ))],
                        result: Box::new(SurfaceExpr {
                            diagnostic: None,
                            kind: SurfaceExprKind::Unit,
                            span,
                        }),
                        span,
                    }),
                    span,
                };
                let missing = || SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Name(name("missing")),
                    span,
                };
                let resolver = || {
                    let mut resolver = Resolver::new(module);
                    resolver.type_names.insert("Wide".to_owned(), owner);
                    resolver.nominal_parameter_counts.insert(owner, WIDTH);
                    resolver
                };

                let tuple = SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Tuple(vec![deep_block(), missing()]),
                    span,
                };
                assert_eq!(
                    resolver()
                        .resolve_expr(&tuple)
                        .expect_err("the late tuple sibling should be unknown")
                        .reason,
                    ResolveReason::UnknownName,
                );

                let matched = SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Match(crate::surface::SurfaceMatchExpr {
                        scrutinee: Box::new(deep_block()),
                        arms: vec![
                            crate::surface::SurfaceMatchArm {
                                pattern: SurfacePattern {
                                    diagnostic: None,
                                    kind: SurfacePatternKind::Wildcard,
                                    span,
                                },
                                body: deep_block(),
                                span,
                            },
                            crate::surface::SurfaceMatchArm {
                                pattern: SurfacePattern {
                                    diagnostic: None,
                                    kind: SurfacePatternKind::Wildcard,
                                    span,
                                },
                                body: missing(),
                                span,
                            },
                        ],
                    }),
                    span,
                };
                assert_eq!(
                    resolver()
                        .resolve_expr(&matched)
                        .expect_err("the late match body should be unknown")
                        .reason,
                    ResolveReason::UnknownName,
                );

                let late_annotation = SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Block(SurfaceBlock {
                        declarations: vec![SurfaceLocalDeclaration::Binding(Box::new(
                            SurfaceBinding {
                                pattern: SurfacePattern {
                                    diagnostic: None,
                                    kind: SurfacePatternKind::Wildcard,
                                    span,
                                },
                                annotation: Some(SurfaceType {
                                    diagnostic: None,
                                    kind: SurfaceTypeKind::Named(name("Missing")),
                                    span,
                                }),
                                initializer: deep_block(),
                                span,
                            },
                        ))],
                        result: Box::new(SurfaceExpr {
                            diagnostic: None,
                            kind: SurfaceExprKind::Unit,
                            span,
                        }),
                        span,
                    }),
                    span,
                };
                assert_eq!(
                    resolver()
                        .resolve_expr(&late_annotation)
                        .expect_err("the late binding annotation should be unknown")
                        .reason,
                    ResolveReason::UnknownType,
                );
            })
            .expect("the late-resolution thread should start")
            .join()
            .expect("late resolver errors must dismantle all completed work iteratively");
    }

    const DEEP_DECLARATION_TYPE_WIDTH: usize = 32_768;

    fn declaration_fixture(name: &str, text: &str) -> SurfaceModule {
        let source = SourceFile::new(name, text).expect("the declaration fixture should fit");
        let tree = parse(lex(&source).expect("the declaration fixture should lex"));
        project_module(&source, &tree).expect("the declaration fixture should project")
    }

    fn staged_module_constructor_fixture() -> (SurfaceModule, Vec<crate::syntax::SyntaxOwner>) {
        use crate::parser::{
            finish_module_from_checkpoint_with_syntax, parse_module_header,
            project_declaration_expansions, project_module_retaining_templates,
        };
        use crate::syntax::SelectedSyntax;
        use crate::syntax_resource::SyntaxBudget;

        let forms = SourceFile::new(
            "constructor-forms.ash",
            concat!(
                "pub syntax declaration: (spawn) => {\n",
                "type Generated = Generated\n",
                "newtype Wrapped = Wrapped(Int)\n",
                "type Several =\n",
                "First\n",
                "| Second\n",
                "| Third\n",
                "| Fourth\n",
                "type Generic<A> = Generic(A)\n",
                "probe : Unit -> Int\n",
                "probe () = match Generated {\n",
                "Generated => 42\n",
                "}\n",
                "wrapped : Unit -> Int\n",
                "wrapped () = match Wrapped(42) {\n",
                "Wrapped(value) => value\n",
                "}\n",
                "shadow : Unit -> Int\n",
                "shadow () = {\n",
                "newtype Generated = Generated(Int)\n",
                "let item : Generated = Generated(42)\n",
                "match item {\n",
                "Generated(value) => value\n",
                "}\n",
                "}\n",
                "bad : Unit -> Int\n",
                "bad () = {\n",
                "newtype Generated = Generated(Int)\n",
                "Missing\n",
                "}\n",
                "identity : Generated -> Generated\n",
                "identity value = value\n",
                "generic_identity : Generic<Int> -> Generic<Int>\n",
                "generic_identity value = value\n",
                "parametric<Generated> : Generated -> Generated\n",
                "parametric value = value\n",
                "higher<Generic : Type -> Type> : Generic<Int> -> Generic<Int>\n",
                "higher value = value\n",
                "}\n",
                "pub syntax declaration: (other) => {\n",
                "type Other = Other\n",
                "}\n",
                "pub syntax declaration: (nominal_only) $ctor:ident => {\n",
                "type Standalone = $ctor\n",
                "}\n",
                "pub syntax declaration: (constructor_only) $tname:ident => {\n",
                "type $tname = Distinct\n",
                "}\n",
            ),
        )
        .unwrap();
        let tree = parse(lex(&forms).unwrap());
        let selected: Vec<_> = project_module_retaining_templates(&forms, &tree)
            .expect("the definition templates should project")
            .syntax_declarations
            .into_iter()
            .map(|declaration| SelectedSyntax {
                name: declaration.name.text.clone(),
                import_span: declaration.span,
                declaration,
                owner: 0,
            })
            .collect();
        let caller = SourceFile::new(
            "constructor-caller.ash",
            "spawn\nother\nnominal_only Captured\nconstructor_only Authored\n",
        )
        .unwrap();
        let (tokens, diagnostics, budget, failure) = lex(&caller).unwrap().into_parts();
        assert!(failure.is_none());
        let (checkpoint, budget) = parse_module_header(tokens, diagnostics, budget);
        let (tree, _) =
            finish_module_from_checkpoint_with_syntax(checkpoint, budget, Some(&caller), &selected);
        assert!(tree.parse_diagnostics().is_empty());
        let mut owners = Vec::new();
        let module = project_declaration_expansions(
            &caller,
            &tree,
            &selected,
            &[],
            &mut owners,
            &mut SyntaxBudget::default(),
            None,
        )
        .expect("the actual declaration stager should emit the fixture");
        (module, owners)
    }

    #[test]
    fn generated_diagnostic_labels_preserve_sources_and_retry_paid_failures() {
        use crate::presentation::{PresentationError, compile_resolve_diagnostic, write_json};

        let fixtures = [
            (
                "pub syntax declaration: (box) $name:ident constructor $ctor:ident => {\n    pub newtype $name = $ctor(Int)\n}\n",
                "box Box constructor Wrap\n",
                ResolveReason::NewtypeConstructorName,
            ),
            (
                "pub syntax declaration: (foreign) $name:ident symbol $symbol:ident => {\n    pub foreign library $name {\n        symbol $symbol : Unit -> Unit { name \"stop\" }\n    }\n}\n",
                "foreign Fixture symbol Stop\n",
                ResolveReason::ForeignContract,
            ),
        ];
        for (index, (template, invocation, expected)) in fixtures.into_iter().enumerate() {
            let (surface, forms, caller) = staged_diagnostic_fixture(template, invocation);
            let original = match index {
                0 => &surface.type_declarations[0].constructors[0].name,
                _ => &surface.foreign_libraries[0].name,
            };
            let frame = Arc::clone(&original.diagnostic.as_ref().unwrap().frames[0]);
            let base_count = Arc::strong_count(&frame);
            let run = |limit: usize, prefix: usize| {
                let mut resolver = Resolver::with_type_work(
                    ModuleId::new(7_105),
                    TypeWorkBudget::with_limit(limit),
                );
                resolver.type_work.charge(prefix).unwrap();
                let failure = match index {
                    0 => validate_newtype_shape(
                        &surface.type_declarations[0],
                        &mut resolver.type_work,
                    )
                    .unwrap_err(),
                    _ => match resolver.prepare_source_foreign(&surface) {
                        Ok(_) => panic!("the missing profile must fail"),
                        Err(failure) => failure,
                    },
                };
                (failure, resolver.type_work.used())
            };
            let (failure, work) = run(usize::MAX, 0);
            assert_eq!(failure.reason, expected);
            let primary_span = if index == 1 {
                surface.foreign_libraries[0].span
            } else {
                original.span
            };
            assert_eq!(failure.primary.span(), primary_span);
            assert!(failure.primary.diagnostic_location().is_some());
            assert!(Arc::strong_count(&frame) > base_count);
            let view = compile_resolve_diagnostic(&failure, &[&forms, &caller]).unwrap();
            let mut encoded = Vec::new();
            write_json(&mut encoded, &view).unwrap();
            let json: serde_json::Value = serde_json::from_slice(&encoded).unwrap();
            let labels = json["labels"].as_array().unwrap();
            assert_eq!(
                labels
                    .iter()
                    .filter(|label| label["relationship"] == "syntax_invocation")
                    .count(),
                1
            );
            assert_eq!(
                labels
                    .iter()
                    .filter(|label| label["relationship"] == "syntax_definition")
                    .count(),
                1
            );
            assert!(matches!(
                compile_resolve_diagnostic(&failure, &[&caller]),
                Err(PresentationError::MissingSource)
            ));
            drop(view);
            let mut stripped = surface.clone();
            match index {
                0 => {
                    stripped.type_declarations[0].constructors[0]
                        .name
                        .diagnostic = None
                }
                _ => stripped.foreign_libraries[0].name.diagnostic = None,
            }
            let mut ordinary = Resolver::new(ModuleId::new(7_105));
            let unchanged = match index {
                0 => {
                    validate_newtype_shape(&stripped.type_declarations[0], &mut ordinary.type_work)
                        .unwrap_err()
                }
                _ => match ordinary.prepare_source_foreign(&stripped) {
                    Ok(_) => panic!("the missing profile must fail"),
                    Err(failure) => failure,
                },
            };
            assert_eq!(unchanged.reason, failure.reason);
            assert_eq!(unchanged.primary.span(), failure.primary.span());
            assert_eq!(unchanged.expected, failure.expected);
            assert_eq!(unchanged.found, failure.found);
            assert_eq!(
                unchanged.foreign_contract_cause(),
                failure.foreign_contract_cause()
            );
            assert_eq!(
                unchanged
                    .related
                    .iter()
                    .map(|label| label.span())
                    .collect::<Vec<_>>(),
                failure
                    .related
                    .iter()
                    .map(|label| label.span())
                    .collect::<Vec<_>>()
            );
            assert!(unchanged.primary.diagnostic_location().is_none());
            drop(unchanged);
            drop(stripped);
            drop(failure);
            assert_eq!(Arc::strong_count(&frame), base_count);
            for prefix in [0, 11] {
                let (short, _) = run(prefix + work - 1, prefix);
                assert_eq!(short.reason, ResolveReason::TypeResourceExhausted);
                drop(short);
                assert_eq!(Arc::strong_count(&frame), base_count);
                for _ in 0..2 {
                    let (retry, used) = run(prefix + work, prefix);
                    assert_eq!(retry.reason, expected);
                    assert_eq!(retry.primary.span(), primary_span);
                    assert_eq!(used, prefix + work);
                    drop(retry);
                    assert_eq!(Arc::strong_count(&frame), base_count);
                }
            }
        }
    }

    fn staged_diagnostic_fixture(
        template: &str,
        invocation: &str,
    ) -> (SurfaceModule, SourceFile, SourceFile) {
        use crate::parser::{
            finish_module_from_checkpoint_with_syntax, parse_module_header,
            project_declaration_expansions, project_module_retaining_templates,
        };
        use crate::syntax::SelectedSyntax;
        use crate::syntax_resource::SyntaxBudget;

        let forms = SourceFile::new("diagnostic-forms.ash", template).unwrap();
        let tree = parse(lex(&forms).unwrap());
        let selected: Vec<_> = project_module_retaining_templates(&forms, &tree)
            .unwrap()
            .syntax_declarations
            .into_iter()
            .map(|declaration| SelectedSyntax {
                name: declaration.name.text.clone(),
                import_span: declaration.span,
                declaration,
                owner: 0,
            })
            .collect();
        let caller = SourceFile::new("diagnostic-caller.ash", invocation).unwrap();
        let (tokens, diagnostics, budget, failure) = lex(&caller).unwrap().into_parts();
        assert!(failure.is_none());
        let (checkpoint, budget) = parse_module_header(tokens, diagnostics, budget);
        let (tree, _) =
            finish_module_from_checkpoint_with_syntax(checkpoint, budget, Some(&caller), &selected);
        assert!(tree.parse_diagnostics().is_empty());
        let module = project_declaration_expansions(
            &caller,
            &tree,
            &selected,
            &[],
            &mut Vec::new(),
            &mut SyntaxBudget::default(),
            None,
        )
        .unwrap();
        (module, forms, caller)
    }

    #[test]
    fn diagnostic_location_copy_is_paid_flat_and_drops_retained_frames() {
        use crate::syntax::{DiagnosticLocation, ExpansionFrame, MacroOrigin};
        let source = SourceFile::new("location-work.ash", "source").unwrap();
        let span = source.span(ByteRange::new(0, 6).unwrap()).unwrap();
        let frame = Arc::new(ExpansionFrame {
            invocation: span,
            definition: span,
        });
        let mut location = DiagnosticLocation::new(MacroOrigin::Combined {
            inputs: Arc::from([MacroOrigin::Source(span)]),
            frame: Arc::clone(&frame),
            span_count: 1,
            depth: 1,
        });
        location.related.push(MacroOrigin::Source(span));
        location.add_frame(&frame);
        location.add_frame(&frame);
        assert_eq!(location.frames.len(), 1);
        let original_count = Arc::strong_count(&frame);
        let mut absent = TypeWorkBudget::with_limit(0);
        prepay_diagnostic_location(&mut absent, None, span).unwrap();
        assert_eq!(absent.used(), 0);

        const COPY_WORK: usize = 9;
        for prefix in [0, 7] {
            let mut short = TypeWorkBudget::with_limit(prefix + COPY_WORK - 1);
            short.charge(prefix).unwrap();
            assert_eq!(
                prepay_diagnostic_location(&mut short, Some(&location), span)
                    .unwrap_err()
                    .reason,
                ResolveReason::TypeResourceExhausted
            );
            assert_eq!(Arc::strong_count(&frame), original_count);
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + COPY_WORK);
                exact.charge(prefix).unwrap();
                prepay_diagnostic_location(&mut exact, Some(&location), span).unwrap();
                assert_eq!(exact.used(), prefix + COPY_WORK);
                let label = SourceLabel::new(span, "original input")
                    .with_location_preserving_span(Some(&location));
                assert_eq!(label.span(), span);
                assert_eq!(Arc::strong_count(&frame), original_count + 2);
                drop(label);
                assert_eq!(Arc::strong_count(&frame), original_count);
            }
        }
        if let MacroOrigin::Combined { depth, .. } = &mut location.primary {
            *depth = crate::parser::STRUCTURAL_DEPTH_LIMIT;
        }
        let mut work = TypeWorkBudget::unbounded();
        assert_eq!(
            prepay_diagnostic_location(&mut work, Some(&location), span)
                .unwrap_err()
                .reason,
            ResolveReason::TypeResourceExhausted
        );
        assert_eq!(Arc::strong_count(&frame), original_count);
    }

    #[test]
    fn contextual_unknown_lookup_forms_keep_name_scope_and_paid_retries() {
        let (surface, _) = staged_module_constructor_fixture();
        let member = surface.type_declarations[0].name.clone();
        let qualifier = surface.type_declarations[4].name.clone();
        assert_ne!(member.introduction, 0);
        assert_ne!(qualifier.introduction, 0);
        let references = [
            SurfaceReference::Unqualified(member.clone()),
            SurfaceReference::Qualified(crate::surface::SurfaceQualifiedName {
                span: member.span,
                qualifier,
                member: member.clone(),
            }),
        ];
        for reference in &references {
            for constructor in [false, true] {
                let run = |limit: usize, prefix: usize| {
                    let mut resolver = Resolver::with_type_work(
                        ModuleId::new(7_104),
                        TypeWorkBudget::with_limit(limit),
                    );
                    resolver.type_work.charge(prefix).unwrap();
                    let failure = if constructor {
                        resolver.constructor_reference(reference).unwrap_err()
                    } else {
                        resolver.nominal_reference(reference).unwrap_err()
                    };
                    (failure, resolver.type_work.used())
                };
                let (failure, work) = run(usize::MAX, 0);
                let expected = if constructor {
                    ResolveReason::UnknownConstructor
                } else {
                    ResolveReason::UnknownType
                };
                assert_eq!(failure.reason, expected);
                assert_eq!(failure.found.as_deref(), Some(member.text.as_str()));
                assert_eq!(
                    failure.lookup_scope_name(),
                    Some(if constructor { "constructor" } else { "type" })
                );
                let mut stripped = reference.clone();
                match &mut stripped {
                    SurfaceReference::Unqualified(name) => name.diagnostic = None,
                    SurfaceReference::Qualified(name) => name.member.diagnostic = None,
                }
                let mut ordinary = Resolver::new(ModuleId::new(7_104));
                let unchanged = if constructor {
                    ordinary.constructor_reference(&stripped).unwrap_err()
                } else {
                    ordinary.nominal_reference(&stripped).unwrap_err()
                };
                assert_eq!(unchanged.reason, failure.reason);
                assert_eq!(unchanged.found, failure.found);
                assert_eq!(unchanged.lookup_scope_name(), failure.lookup_scope_name());
                assert_eq!(unchanged.primary.span(), failure.primary.span());
                assert!(work >= member.text.len());
                for prefix in [0, 7] {
                    let (short, _) = run(prefix + work - 1, prefix);
                    assert_eq!(short.reason, ResolveReason::TypeResourceExhausted);
                    for _ in 0..2 {
                        let (retry, used) = run(prefix + work, prefix);
                        assert_eq!(retry.reason, expected);
                        assert_eq!(retry.found.as_deref(), Some(member.text.as_str()));
                        assert_eq!(used, prefix + work);
                    }
                }
            }
        }
    }

    #[test]
    fn foreign_untagged_and_resource_failures_keep_existing_classification() {
        let surface = declaration_fixture(
            "foreign-untagged.ash",
            "foreign library Fixture {\n    profile \"x86_64-unknown-linux-gnu\"\n    symbol Stop : Unit -> Unit { name \"\" }\n}\n",
        );
        let run = |limit| {
            let mut resolver =
                Resolver::with_type_work(ModuleId::new(7_106), TypeWorkBudget::with_limit(limit));
            match resolver.prepare_source_foreign(&surface) {
                Ok(_) => panic!("the invalid native name must fail"),
                Err(failure) => failure,
            }
        };
        let failure = run(usize::MAX);
        assert_eq!(failure.reason, ResolveReason::ForeignContract);
        assert_eq!(failure.foreign_contract_cause(), None);
        assert!(failure.primary.diagnostic_location().is_none());
        let short = run(0);
        assert_eq!(short.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(short.foreign_contract_cause(), None);
    }

    #[test]
    fn introduced_module_constructors_resolve_actual_staged_ids_and_restore_scopes() {
        let (surface, owners) = staged_module_constructor_fixture();
        let mut resolver = Resolver::new(ModuleId::new(7_101));
        let identities = resolver
            .install_nominal_identities(&surface.type_declarations)
            .expect("staged declarations install their original IDs");
        assert_eq!(identities.len(), 7);
        assert_eq!(resolver.lexical_constructor_scopes.len(), 1);
        assert_eq!(resolver.lexical_nominal_scopes.len(), 1);

        for (declaration, identity) in surface.type_declarations.iter().zip(&identities) {
            let name = &declaration.name;
            assert_eq!(resolver.type_names.get(&name.text), Some(&identity.id));
            if name.introduction != 0 {
                assert_eq!(owners[name.introduction - 1].owner, Some(0));
                assert_eq!(
                    resolver.lexical_nominal_scopes[0].get(&(name.text.clone(), name.introduction)),
                    Some(&identity.id),
                );
            } else {
                assert!(!resolver.lexical_nominal_scopes[0].contains_key(&(name.text.clone(), 0)));
            }
            for (constructor, id) in declaration.constructors.iter().zip(&identity.constructors) {
                let name = &constructor.name;
                assert_eq!(resolver.constructor_names.get(&name.text), Some(id));
                if name.introduction != 0 {
                    assert_eq!(owners[name.introduction - 1].owner, Some(0));
                    assert!(name.introduced_at.is_some());
                    assert_eq!(
                        resolver.lexical_constructor_scopes[0]
                            .get(&(name.text.clone(), name.introduction)),
                        Some(id),
                    );
                } else {
                    assert!(
                        !resolver.lexical_constructor_scopes[0]
                            .contains_key(&(name.text.clone(), 0))
                    );
                }
                assert_eq!(id.owner(), identity.id);
            }
        }
        assert_ne!(
            surface.type_declarations[0].constructors[0]
                .name
                .introduction,
            surface.type_declarations[4].constructors[0]
                .name
                .introduction,
        );

        for (definition_index, declaration_index) in [(0, 0), (1, 1)] {
            let SurfaceDefinitionKind::Equational(function) =
                &surface.definitions[definition_index].kind
            else {
                panic!("expected an equational generated function")
            };
            let SurfaceExprKind::Match(source_match) = &function.equations[0].body.kind else {
                panic!("expected a generated match")
            };
            let SurfacePatternKind::Constructor { name: pattern, .. } =
                &source_match.arms[0].pattern.kind
            else {
                panic!("expected a constructor pattern")
            };
            let source_name = &surface.type_declarations[declaration_index].constructors[0].name;
            assert_eq!(pattern.member().introduction, source_name.introduction);
            let source_scrutinee = if declaration_index == 1 {
                let SurfaceExprKind::Apply(application) = &source_match.scrutinee.kind else {
                    panic!("the newtype constructor has a payload")
                };
                &application.function
            } else {
                &source_match.scrutinee
            };
            let SurfaceExprKind::Name(reference) = &source_scrutinee.kind else {
                panic!("expected the original constructor reference")
            };
            assert_eq!(reference.member().introduction, source_name.introduction);
            let resolved = resolver
                .resolve_expr(&function.equations[0].body)
                .expect("the actual staged expression and pattern should resolve");
            let ResolvedExprKind::Match(resolved_match) = resolved.kind else {
                panic!("expected a resolved match")
            };
            let ResolvedPatternKind::Constructor { constructor, .. } =
                resolved_match.arms[0].pattern.kind
            else {
                panic!("expected a resolved constructor pattern")
            };
            assert_eq!(constructor, identities[declaration_index].constructors[0]);
            let scrutinee = if declaration_index == 1 {
                let ResolvedExprKind::Apply(application) = &resolved_match.scrutinee.kind else {
                    panic!("the newtype constructor is applied to its payload")
                };
                &application.function
            } else {
                &resolved_match.scrutinee
            };
            let ResolvedExprKind::Constructor(occurrence) = &scrutinee.kind else {
                panic!("expected the constructor expression")
            };
            assert_eq!(occurrence.constructor, constructor);
            assert_eq!(occurrence.spelling, source_name.text);
            assert_eq!(occurrence.origin, Origin::Source(reference.span()));
            assert_eq!(resolver.lexical_constructor_scopes.len(), 1);
        }

        // A term in the existing lexical scope keeps its normal precedence.
        let SurfaceDefinitionKind::Equational(probe) = &surface.definitions[0].kind else {
            panic!("expected the generated probe")
        };
        let SurfaceExprKind::Match(probe_match) = &probe.equations[0].body.kind else {
            panic!("expected the generated match")
        };
        let SurfaceExprKind::Name(reference) = &probe_match.scrutinee.kind else {
            panic!("expected the generated constructor reference")
        };
        let name = reference.member();
        let binder = resolver.allocate_contextual_binder(name).unwrap();
        let key = (name.text.clone(), name.introduction);
        resolver.scopes[0].insert(
            key.clone(),
            ResolvedTermBinding::local(ResolvedTermName::Global(binder.id)),
        );
        let term = resolver.resolve_expr(&probe_match.scrutinee).unwrap();
        let ResolvedExprKind::Occurrence(occurrence) = term.kind else {
            panic!("the lexical term must keep precedence over the constructor")
        };
        assert_eq!(occurrence.term, ResolvedTermName::Global(binder.id));
        resolver.scopes[0].remove(&key);

        let SurfaceDefinitionKind::Equational(shadow) = &surface.definitions[2].kind else {
            panic!("expected the local newtype control")
        };
        let resolved = resolver.resolve_expr(&shadow.equations[0].body).unwrap();
        let ResolvedExprKind::Block(block) = resolved.kind else {
            panic!("expected the resolved local block")
        };
        let ResolvedLocalDeclaration::Newtype(local_owner) = block.declarations[0] else {
            panic!("expected the local newtype")
        };
        let ResolvedExprKind::Match(local_match) = &block.result.kind else {
            panic!("expected the local match")
        };
        let ResolvedPatternKind::Constructor { constructor, .. } = local_match.arms[0].pattern.kind
        else {
            panic!("expected the local constructor pattern")
        };
        assert_eq!(constructor.owner(), local_owner);
        assert_ne!(constructor, identities[0].constructors[0]);
        let ResolvedLocalDeclaration::Binding(binding) = &block.declarations[1] else {
            panic!("expected the annotated local binding")
        };
        assert_eq!(
            binding.annotation.as_ref().unwrap().ty,
            Type::Nominal(local_owner),
        );
        let ResolvedExprKind::Apply(application) = &binding.initializer.kind else {
            panic!("the local constructor is applied to its payload")
        };
        let ResolvedExprKind::Constructor(occurrence) = &application.function.kind else {
            panic!("expected the local constructor expression")
        };
        assert_eq!(occurrence.constructor, constructor);
        assert_eq!(resolver.lexical_constructor_scopes.len(), 1);
        assert_eq!(resolver.lexical_nominal_scopes.len(), 1);

        let SurfaceDefinitionKind::Equational(bad) = &surface.definitions[3].kind else {
            panic!("expected the local failure control")
        };
        assert_eq!(
            resolver
                .resolve_expr(&bad.equations[0].body)
                .unwrap_err()
                .reason,
            ResolveReason::UnknownConstructor,
        );
        assert_eq!(resolver.lexical_constructor_scopes.len(), 1);
        assert_eq!(resolver.lexical_nominal_scopes.len(), 1);
        let generated = &surface.type_declarations[0].constructors[0].name;
        assert_eq!(
            resolver.lexical_constructor_scopes[0]
                .get(&(generated.text.clone(), generated.introduction)),
            Some(&identities[0].constructors[0]),
        );
    }

    #[test]
    fn introduced_module_nominals_resolve_actual_signatures_and_preserve_parameters() {
        let (surface, owners) = staged_module_constructor_fixture();
        let mut resolver = Resolver::new(ModuleId::new(7_103));
        let identities = resolver
            .install_nominal_identities(&surface.type_declarations)
            .unwrap();
        for (definition_index, declaration_index) in [(4, 0), (5, 3)] {
            let SurfaceDefinitionKind::Equational(function) =
                &surface.definitions[definition_index].kind
            else {
                panic!("expected the generated signature")
            };
            let SurfaceTypeKind::Function(arrow) = &function.interface.annotation.kind else {
                panic!("expected the generated function type")
            };
            let reference = match &arrow.domain.kind {
                SurfaceTypeKind::Named(reference) => reference,
                SurfaceTypeKind::Application { constructor, .. } => constructor,
                _ => panic!("expected the generated nominal occurrence"),
            };
            let name = &surface.type_declarations[declaration_index].name;
            assert_ne!(name.introduction, 0);
            assert_eq!(reference.member().introduction, name.introduction);
            assert_eq!(reference.member().introduced_at, name.introduced_at);
            assert_eq!(owners[name.introduction - 1].owner, Some(0));
            assert_eq!(
                resolver.nominal_reference(reference).unwrap().id,
                identities[declaration_index].id
            );
            let nominal = Type::Nominal(identities[declaration_index].id);
            let expected = if declaration_index == 3 {
                Type::Application(Box::new(nominal), Box::new(Type::Int))
            } else {
                nominal
            };
            assert_eq!(
                resolver
                    .resolve_type(&function.interface.annotation)
                    .unwrap()
                    .ty,
                Type::Function(Box::new(expected.clone()), Box::new(expected)),
            );
        }

        // The ordinary explicit parameter still precedes an equally spelled
        // module nominal in both Named and Application type positions.
        for (definition_index, higher) in [(6, false), (7, true)] {
            let SurfaceDefinitionKind::Equational(function) =
                &surface.definitions[definition_index].kind
            else {
                panic!("expected the generated parameter control")
            };
            let parameters = function.interface.type_parameters.as_ref().unwrap();
            let parameter = &parameters[0];
            let binder = resolver
                .allocate_type_variable(&parameter.name, parameter.kind.as_ref(), Kind::Type)
                .unwrap();
            if higher {
                assert_eq!(
                    binder.kind,
                    Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type))
                );
            } else {
                assert_eq!(binder.kind, Kind::Type);
            }
            let checkpoint = (
                resolver.type_scopes.len(),
                resolver.syntax_type_scopes.len(),
            );
            resolver
                .push_prepared_type_scope(
                    &[(std::slice::from_ref(&binder), Some(parameters.as_slice()))],
                    function.interface.span,
                    None,
                )
                .unwrap();
            let variable = Type::Variable(binder.id);
            let expected = if higher {
                Type::Application(Box::new(variable), Box::new(Type::Int))
            } else {
                variable
            };
            assert_eq!(
                resolver
                    .resolve_type(&function.interface.annotation)
                    .unwrap()
                    .ty,
                Type::Function(Box::new(expected.clone()), Box::new(expected)),
            );
            resolver.type_scopes.truncate(checkpoint.0);
            resolver.syntax_type_scopes.truncate(checkpoint.1);
        }
    }

    #[test]
    fn introduced_module_constructor_reservation_is_atomic_and_retryable() {
        let (surface, _) = staged_module_constructor_fixture();
        let module = ModuleId::new(7_102);
        let mut measured = Resolver::with_type_work(module, TypeWorkBudget::unbounded());
        measured
            .install_nominal_identities(&surface.type_declarations)
            .unwrap();
        let work = measured.type_work.used();
        assert!(work > 0);
        assert!(measured.lexical_constructor_scopes[0].len() > 4);
        for prefix in [0, 11] {
            let mut short =
                Resolver::with_type_work(module, TypeWorkBudget::with_limit(prefix + work - 1));
            short.type_work.charge(prefix).unwrap();
            let error = match short.install_nominal_identities(&surface.type_declarations) {
                Ok(_) => panic!("a short budget must refuse before publishing the frame"),
                Err(error) => error,
            };
            assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
            assert_eq!(short.type_work.used(), prefix);
            assert!(short.lexical_constructor_scopes.is_empty());
            assert!(short.lexical_nominal_scopes.is_empty());
            for _ in 0..2 {
                let mut exact =
                    Resolver::with_type_work(module, TypeWorkBudget::with_limit(prefix + work));
                exact.type_work.charge(prefix).unwrap();
                let identities = exact
                    .install_nominal_identities(&surface.type_declarations)
                    .expect("a fresh exact retry must retain the complete frame");
                assert_eq!(exact.type_work.used(), prefix + work);
                assert_eq!(exact.lexical_constructor_scopes.len(), 1);
                assert_eq!(exact.lexical_nominal_scopes.len(), 1);
                assert_eq!(
                    exact.lexical_constructor_scopes[0].len(),
                    measured.lexical_constructor_scopes[0].len()
                );
                assert_eq!(identities.len(), surface.type_declarations.len());
            }
        }
        let ordinary = declaration_fixture("ordinary-constructors.ash", "type Plain = Plain\n");
        let mut plain = Resolver::with_type_work(module, TypeWorkBudget::with_limit(0));
        plain
            .install_nominal_identities(&ordinary.type_declarations)
            .unwrap();
        assert!(plain.lexical_constructor_scopes.is_empty());
        assert!(plain.lexical_nominal_scopes.is_empty());
        assert_eq!(plain.type_work.used(), 0);

        let mut mixed_declarations = surface.type_declarations.clone();
        mixed_declarations.extend(ordinary.type_declarations.iter().cloned());
        let mut mixed = Resolver::new(module);
        let ids = mixed
            .install_nominal_identities(&mixed_declarations)
            .unwrap();
        let source_name = &ordinary.type_declarations[0].constructors[0].name;
        assert_eq!(source_name.introduction, 0);
        assert_eq!(
            mixed
                .constructor_reference(&SurfaceReference::Unqualified(source_name.clone()))
                .unwrap(),
            ids.last().unwrap().constructors[0],
        );
        assert!(!mixed.lexical_constructor_scopes[0].contains_key(&(source_name.text.clone(), 0)));
        let source_type = &ordinary.type_declarations[0].name;
        assert_eq!(
            mixed
                .nominal_reference(&SurfaceReference::Unqualified(source_type.clone()))
                .unwrap()
                .id,
            ids.last().unwrap().id,
        );
        assert!(!mixed.lexical_nominal_scopes[0].contains_key(&(source_type.text.clone(), 0)));

        // A zero-budget installation is free, but an introduced-name
        // diagnostic must pay to retain the missing spelling.
        let introduced = &surface.type_declarations[0].constructors[0].name;
        assert!(!introduced.text.is_empty());
        assert_eq!(
            plain
                .constructor_reference(&SurfaceReference::Unqualified(introduced.clone()))
                .unwrap_err()
                .reason,
            ResolveReason::TypeResourceExhausted,
        );
        assert_eq!(plain.type_work.used(), 0);
        let introduced_type = &surface.type_declarations[0].name;
        assert!(!introduced_type.text.is_empty());
        assert_eq!(
            plain
                .nominal_reference(&SurfaceReference::Unqualified(introduced_type.clone()))
                .unwrap_err()
                .reason,
            ResolveReason::TypeResourceExhausted,
        );
        assert_eq!(plain.type_work.used(), 0);

        // A fresh module still cannot see an introduced constructor or type
        // from another one when each diagnostic has its exact spelling work.
        let mut constructor_lookup =
            Resolver::with_type_work(module, TypeWorkBudget::with_limit(introduced.text.len()));
        constructor_lookup
            .install_nominal_identities(&ordinary.type_declarations)
            .unwrap();
        assert_eq!(constructor_lookup.type_work.used(), 0);
        assert_eq!(
            constructor_lookup
                .constructor_reference(&SurfaceReference::Unqualified(introduced.clone()))
                .unwrap_err()
                .reason,
            ResolveReason::UnknownConstructor,
        );
        assert_eq!(constructor_lookup.type_work.used(), introduced.text.len());

        let mut nominal_lookup = Resolver::with_type_work(
            module,
            TypeWorkBudget::with_limit(introduced_type.text.len()),
        );
        nominal_lookup
            .install_nominal_identities(&ordinary.type_declarations)
            .unwrap();
        assert_eq!(nominal_lookup.type_work.used(), 0);
        assert_eq!(
            nominal_lookup
                .nominal_reference(&SurfaceReference::Unqualified(introduced_type.clone()))
                .unwrap_err()
                .reason,
            ResolveReason::UnknownType,
        );
        assert_eq!(nominal_lookup.type_work.used(), introduced_type.text.len());

        // Each base can be reached on its own through real captured names.
        for (index, has_nominal, has_constructor) in [(5, true, false), (6, false, true)] {
            let declarations = &surface.type_declarations[index..=index];
            let mut measured = Resolver::with_type_work(module, TypeWorkBudget::unbounded());
            measured.install_nominal_identities(declarations).unwrap();
            let work = measured.type_work.used();
            assert!(work > 0);
            assert_eq!(!measured.lexical_nominal_scopes.is_empty(), has_nominal);
            assert_eq!(
                !measured.lexical_constructor_scopes.is_empty(),
                has_constructor
            );
            for prefix in [0, 11] {
                let mut short =
                    Resolver::with_type_work(module, TypeWorkBudget::with_limit(prefix + work - 1));
                short.type_work.charge(prefix).unwrap();
                assert!(short.install_nominal_identities(declarations).is_err());
                assert_eq!(short.type_work.used(), prefix);
                assert!(short.lexical_nominal_scopes.is_empty());
                assert!(short.lexical_constructor_scopes.is_empty());
                for _ in 0..2 {
                    let mut exact =
                        Resolver::with_type_work(module, TypeWorkBudget::with_limit(prefix + work));
                    exact.type_work.charge(prefix).unwrap();
                    exact.install_nominal_identities(declarations).unwrap();
                    assert_eq!(exact.type_work.used(), prefix + work);
                    assert_eq!(!exact.lexical_nominal_scopes.is_empty(), has_nominal);
                    assert_eq!(
                        !exact.lexical_constructor_scopes.is_empty(),
                        has_constructor
                    );
                }
            }
        }
    }

    #[test]
    fn lexical_method_lookup_and_parameter_registry_have_exact_work_boundaries() {
        for (interface_count, method_count, parameter_count) in
            [(1, 1, 0), (64, 1, 0), (1, 64, 0), (1, 1, 2)]
        {
            let mut text = String::from("interface R<A> {\n");
            text.push_str(if parameter_count == 0 {
                "read : A -> Unit\n"
            } else {
                "read<X, Y> : (A, X, Y) -> Unit\n"
            });
            for index in 1..method_count {
                text.push_str(&format!("spare{index} : A -> Unit\n"));
            }
            text.push_str("}\n");
            for index in 1..interface_count {
                text.push_str(&format!(
                    "interface Spare{index}<A> {{\nspareInterface{index} : A -> Unit\n}}\n"
                ));
            }
            text.push_str(
                "main : Unit -> Unit\nmain () = {\nwith R<Unit> {\nread ignored = ()\n}\n()\n}\n",
            );
            let surface = declaration_fixture("lexical-method-lookup-work.ash", &text);
            let SurfaceDefinitionKind::Equational(main) = &surface.definitions[0].kind else {
                panic!("equational main");
            };
            let SurfaceExprKind::Block(block) = &main.equations[0].body.kind else {
                panic!("evidence block");
            };
            let SurfaceLocalDeclaration::Evidence(source) = &block.declarations[0] else {
                panic!("lexical source");
            };
            let fresh = || {
                let mut resolver = Resolver::new(ModuleId::new(7_015));
                let mut declarations = resolver
                    .resolve_declarations(&surface)
                    .expect("resolved fixture");
                resolver.resolved_interfaces =
                    ResolvedInterfaceBuffer(std::mem::take(&mut declarations.interfaces));
                resolver.type_work = TypeWorkBudget::unbounded();
                resolver
            };
            let resolver = fresh();
            let parameters = &resolver.resolved_interfaces.0[0].methods[0].type_parameters;
            assert_eq!(parameters.len(), parameter_count);
            let mut parameter_clones = TypeWorkBudget::unbounded();
            for parameter in parameters {
                clone_resolved_type_variable_with_budget(parameter, &mut parameter_clones)
                    .expect("canonical parameter clone");
            }
            // Full local interface and method tables; two retained parameter
            // buffers and two copies of each parameter's unchanged metadata.
            let exact_work =
                interface_count + method_count + 2 * parameter_count + 2 * parameter_clones.used();
            let mut short = fresh();
            short.type_work = TypeWorkBudget::with_limit(exact_work - 1);
            let failure = short
                .resolve_lexical_method_group(source, 0, None)
                .expect_err("one-short lookup/registry work must reject");
            assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
            for _ in 0..2 {
                let mut exact = fresh();
                exact.type_work = TypeWorkBudget::with_limit(exact_work);
                let (group, end) = exact
                    .resolve_lexical_method_group(source, 0, None)
                    .expect("fresh exact retry");
                assert_eq!(end, 1);
                assert_eq!(group.contextual_parameters.len(), parameter_count);
                assert_eq!(exact.lexical_method_parameters.0.len(), parameter_count);
                assert_eq!(exact.type_work.used(), exact_work);
            }
            let imported_fresh = || {
                let row = &resolver.resolved_interfaces.0[0];
                let fact = CheckedInterfaceFact::new(
                    row.id,
                    row.spelling.clone(),
                    row.parameters.clone(),
                    None,
                    row.methods
                        .iter()
                        .map(|method| {
                            CheckedInterfaceMethodFact::with_mirrored_binder_authority_for_test(
                                method.id,
                                method.spelling.clone(),
                                method.type_parameters.clone(),
                                method.annotation.ty.clone(),
                                method.origin.clone(),
                                method.annotation.span,
                                method.span,
                            )
                        })
                        .collect(),
                    row.origin.clone(),
                    row.span,
                );
                let mut imported = Resolver::new(ModuleId::new(7_016));
                imported.method_names.insert(
                    "read".into(),
                    ResolvedTermBinding::imported(
                        ResolvedTermName::Method(row.methods[0].id),
                        source.span,
                    ),
                );
                imported
                    .imported
                    .insert_interface(fact, row.id.module(), source.span, true);
                imported
            };
            let imported_work = exact_work - interface_count;
            for one_short in [true, false, false] {
                let mut imported = imported_fresh();
                imported.type_work =
                    TypeWorkBudget::with_limit(imported_work - usize::from(one_short));
                let result = imported.resolve_lexical_method_group(source, 0, None);
                if one_short {
                    assert_eq!(
                        result.expect_err("one-short imported method lookup").reason,
                        ResolveReason::TypeResourceExhausted
                    );
                } else {
                    let (group, _) = result.expect("fresh exact imported retry");
                    assert_eq!(group.contextual_parameters.len(), parameter_count);
                    assert_eq!(imported.type_work.used(), imported_work);
                }
            }
            let mut no_method = fresh();
            no_method.method_names.clear();
            no_method.type_work = TypeWorkBudget::with_limit(0);
            let (group, _) = no_method
                .resolve_lexical_method_group(source, 0, None)
                .expect("unknown method defers to existing membership checking");
            assert!(group.method.is_none());
            assert_eq!(no_method.type_work.used(), 0);
        }
    }

    #[test]
    fn local_newtype_fact_retention_is_exact_atomic_and_retryable() {
        const EXACT_WORK: usize = 7;
        let surface = declaration_fixture(
            "local-newtype-fact-budget.ash",
            concat!(
                "main : Unit -> Unit\n",
                "main () = {\n",
                "    newtype Token = Token(Int)\n",
                "    ()\n",
                "}\n",
            ),
        );
        let SurfaceDefinitionKind::Equational(main) = &surface.definitions[0].kind else {
            panic!("expected equational main")
        };
        let SurfaceExprKind::Block(block) = &main.equations[0].body.kind else {
            panic!("expected local-newtype block")
        };
        let SurfaceLocalDeclaration::Newtype(declaration) = &block.declarations[0] else {
            panic!("expected local newtype")
        };

        let module = ModuleId::new(7_014);
        let mut resolver =
            Resolver::with_type_work(module, TypeWorkBudget::with_limit(EXACT_WORK - 1));
        resolver.lexical_nominal_scopes.push(HashMap::new());
        resolver.lexical_constructor_scopes.push(HashMap::new());
        let error = resolver
            .resolve_local_newtype(declaration)
            .expect_err("one missing fact unit must reject before publication");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(resolver.type_work.used(), 1);
        assert!(resolver.lexical_nominals.0.is_empty());
        assert!(resolver.lexical_constructors.0.is_empty());
        assert!(resolver.lexical_nominal_parameters.0.is_empty());
        assert!(resolver.lexical_nominal_scopes[0].is_empty());
        assert!(resolver.lexical_constructor_scopes[0].is_empty());
        assert_eq!(resolver.next_lexical_nominal, 0);

        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        let owner = resolver
            .resolve_local_newtype(declaration)
            .expect("the exact retry should publish one complete fact family");
        assert_eq!(owner, NominalTypeId::lexical(module, 0));
        assert_eq!(resolver.type_work.used(), EXACT_WORK);
        assert_eq!(resolver.lexical_nominals.0.len(), 1);
        assert_eq!(resolver.lexical_constructors.0.len(), 1);
        assert_eq!(resolver.lexical_nominal_parameters.0.len(), 1);
        assert_eq!(
            resolver.lexical_nominal_scopes[0].get(&("Token".to_owned(), 0)),
            Some(&owner)
        );
        assert_eq!(
            resolver.lexical_constructor_scopes[0]
                .get(&("Token".to_owned(), 0))
                .map(|constructor| constructor.owner()),
            Some(owner),
        );
    }

    #[test]
    fn deep_lexical_nominal_and_constructor_probes_are_exact_atomic_and_retryable() {
        const DEPTH: usize = 32_768;
        let source = SourceFile::new("deep-lexical-lookup-budget.ash", "Deep")
            .expect("the lexical lookup fixture should fit");
        let span = source
            .span(ByteRange::new(0, 4).expect("the range should be ordered"))
            .expect("the range should belong to the fixture");
        let reference = SurfaceReference::Unqualified(SurfaceName {
            text: "Deep".to_owned(),
            span,
            introduction: 0,
            introduced_at: None,
            written: true,
            diagnostic: None,
        });
        let owner = NominalTypeId::lexical(ModuleId::new(7_014), 0);
        let constructor = ConstructorId::new(owner, 0);
        let mut resolver =
            Resolver::with_type_work(ModuleId::new(7_014), TypeWorkBudget::with_limit(DEPTH - 1));
        let mut outer_nominals = HashMap::new();
        outer_nominals.insert(("Deep".to_owned(), 0), owner);
        resolver.lexical_nominal_scopes.push(outer_nominals);
        resolver
            .lexical_nominal_scopes
            .extend((1..DEPTH).map(|_| HashMap::new()));
        let mut outer_constructors = HashMap::new();
        outer_constructors.insert(("Deep".to_owned(), 0), constructor);
        resolver.lexical_constructor_scopes.push(outer_constructors);
        resolver
            .lexical_constructor_scopes
            .extend((1..DEPTH).map(|_| HashMap::new()));

        let error = resolver
            .nominal_reference(&reference)
            .expect_err("one missing probe unit must reject the outer nominal lookup");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(resolver.type_work.used(), DEPTH - 1);
        assert_eq!(resolver.lexical_nominal_scopes.len(), DEPTH);
        assert_eq!(
            resolver.lexical_nominal_scopes[0].get(&("Deep".to_owned(), 0)),
            Some(&owner)
        );

        resolver.type_work = TypeWorkBudget::with_limit(DEPTH);
        assert_eq!(
            resolver
                .nominal_reference(&reference)
                .expect("the exact retry should reach the outer nominal")
                .id,
            owner,
        );
        assert_eq!(resolver.type_work.used(), DEPTH);

        resolver.type_work = TypeWorkBudget::with_limit(DEPTH - 1);
        let error = resolver
            .constructor_reference(&reference)
            .expect_err("one missing probe unit must reject the outer constructor lookup");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(resolver.type_work.used(), DEPTH - 1);
        assert_eq!(resolver.lexical_constructor_scopes.len(), DEPTH);
        assert_eq!(
            resolver.lexical_constructor_scopes[0].get(&("Deep".to_owned(), 0)),
            Some(&constructor),
        );

        resolver.type_work = TypeWorkBudget::with_limit(DEPTH);
        assert_eq!(
            resolver
                .constructor_reference(&reference)
                .expect("the exact retry should reach the outer constructor"),
            constructor,
        );
        assert_eq!(resolver.type_work.used(), DEPTH);

        let expression = SurfaceExpr {
            diagnostic: None,
            kind: SurfaceExprKind::Name(reference),
            span,
        };
        resolver.type_work = TypeWorkBudget::with_limit(DEPTH - 1);
        let error = resolver
            .resolve_expr(&expression)
            .expect_err("one missing probe unit must reject inline constructor lookup");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(resolver.type_work.used(), DEPTH - 1);
        assert_eq!(resolver.lexical_constructor_scopes.len(), DEPTH);

        resolver.type_work = TypeWorkBudget::with_limit(DEPTH);
        let resolved = resolver
            .resolve_expr(&expression)
            .expect("the exact inline retry should reach the outer constructor");
        let ResolvedExprKind::Constructor(occurrence) = resolved.kind else {
            panic!("the inline lookup should resolve the constructor")
        };
        assert_eq!(occurrence.constructor, constructor);
        assert_eq!(resolver.type_work.used(), DEPTH);
    }

    #[test]
    fn fixed_kind_binder_allocation_is_exact_and_atomic() {
        // One Arrow, two Type leaves, and one retained binder record cost four units.
        const EXACT_WORK: usize = 4;
        let surface = declaration_fixture(
            "kind-binder-budget.ash",
            "type Holder<F : Type -> Type> = Holder\n",
        );
        let parameter = &surface.type_declarations[0].parameters[0];

        let mut short =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK - 1));
        let error = short
            .allocate_type_variable(&parameter.name, parameter.kind.as_ref(), Kind::Type)
            .expect_err("one missing record unit must reject the whole binder");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(short.type_work.used(), EXACT_WORK - 1);
        assert_eq!(short.next_type_variable, 0);

        let mut exact =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK));
        let retained = exact
            .allocate_type_variable(&parameter.name, parameter.kind.as_ref(), Kind::Type)
            .expect("the exact kind-and-record budget should retain one binder");
        assert_eq!(exact.type_work.used(), EXACT_WORK);
        assert_eq!(exact.next_type_variable, 1);
        assert_eq!(
            retained.kind,
            Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type)),
        );
    }

    #[test]
    fn method_parameter_validation_is_exact_atomic_and_retryable() {
        // Interface duplicate validation and the method free-name set each
        // visit owner A once. Method duplicate validation visits the declared
        // and first-occurrence sets for A, B, and C.
        const OWNER_AND_BINDER_SET_VISITS: usize = 1 + 1 + 2 * 3;
        // Interface A costs two units, the method type has six surface nodes,
        // and omitted-kind B and C cost two units each.
        const COMPLETE_WORK: usize = 2 + OWNER_AND_BINDER_SET_VISITS + 6 + 2 * 2;
        let surface = declaration_fixture(
            "method-parameter-validation-budget.ash",
            "interface Fixture<A> {\nmethod<B, C> : (A, B, C) -> A\n}\n",
        );
        let declaration = &surface.interfaces[0];

        let mut short = Resolver::with_type_work(
            ModuleId::new(0),
            TypeWorkBudget::with_limit(COMPLETE_WORK - 1),
        );
        let failure = match short.prepare_interface_type_parameters(declaration) {
            Err(failure) => failure,
            Ok(_) => {
                panic!("one missing validation or retention unit must reject the method binders")
            }
        };
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(short.type_work.used(), COMPLETE_WORK - 1);

        let mut exact =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(COMPLETE_WORK));
        let prepared = exact
            .prepare_interface_type_parameters(declaration)
            .expect("the exact validation and retention budget should fit");
        assert_eq!(exact.type_work.used(), COMPLETE_WORK);
        assert_eq!(exact.next_type_variable, 3);
        assert_eq!(
            prepared.methods[0]
                .iter()
                .map(|parameter| parameter.spelling.as_str())
                .collect::<Vec<_>>(),
            ["B", "C"],
        );

        for (source, validation_work, spelling, primary_occurrence, related_occurrence) in [
            (
                "interface Duplicate<A> {\nmethod<A> : A -> A\n}\n",
                4,
                "A",
                1,
                0,
            ),
            (
                "interface Duplicate<A> {\nmethod<B, B> : (A, B) -> B\n}\n",
                6,
                "B",
                1,
                0,
            ),
        ] {
            let surface = declaration_fixture("duplicate-method-parameter.ash", source);
            let declaration = &surface.interfaces[0];
            // Interface validation and allocation cost three units; method
            // free-name owner installation costs one more before the atomic
            // two-set duplicate-validation charge.
            let exact_work = 4 + validation_work;

            let mut short = Resolver::with_type_work(
                ModuleId::new(0),
                TypeWorkBudget::with_limit(exact_work - 1),
            );
            let failure = match short.prepare_interface_type_parameters(declaration) {
                Err(failure) => failure,
                Ok(_) => panic!("one-short validation must fail before duplicate publication"),
            };
            assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
            assert_eq!(
                short.type_work.used(),
                4,
                "the all-at-once validation charge must not partially publish",
            );
            short
                .type_work
                .charge(exact_work - 5)
                .expect("the rejected validation charge must leave its capacity reusable");
            assert_eq!(short.type_work.used(), exact_work - 1);
            assert_eq!(short.next_type_variable, 1);

            let mut exact =
                Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(exact_work));
            let failure = match exact.prepare_interface_type_parameters(declaration) {
                Err(failure) => failure,
                Ok(_) => panic!("the exact validation budget should reach the duplicate"),
            };
            assert_eq!(failure.reason, ResolveReason::DuplicateTypeParameter);
            assert_eq!(exact.type_work.used(), exact_work);
            assert_eq!(exact.next_type_variable, 1);
            assert_eq!(failure.related.len(), 1);
            let expected_primary = source
                .match_indices(spelling)
                .nth(primary_occurrence)
                .map(|(offset, _)| offset as u32)
                .expect("the duplicate primary marker should exist");
            let expected_related = source
                .match_indices(spelling)
                .nth(related_occurrence)
                .map(|(offset, _)| offset as u32)
                .expect("the duplicate related marker should exist");
            assert_eq!(failure.primary.span().range().start(), expected_primary,);
            assert_eq!(failure.primary.span().range().end(), expected_primary + 1);
            assert_eq!(failure.related[0].span().range().start(), expected_related);
            assert_eq!(
                failure.related[0].span().range().end(),
                expected_related + 1
            );
        }
    }

    #[test]
    fn wide_interface_parameter_and_method_scope_work_is_exact_atomic_and_retryable() {
        const PARAMETER_COUNT: usize = 32;
        const METHOD_COUNT: usize = 32;
        // Preparation visits each interface binder once for duplicate
        // validation and retains its Type Kind plus binder record. Every
        // method then installs the P owners in both free-name sets and visits
        // the three nodes of `P0 -> P0`:
        //   3P + M(2P + 3).
        const PREPARATION_WORK: usize =
            3 * PARAMETER_COUNT + METHOD_COUNT * (2 * PARAMETER_COUNT + 3);
        // Each method prepays two groups, one visit per parameter, two frame
        // slots, and one key plus copy/hash/comparison bytes per parameter.
        // P0..P9 have two bytes and P10..P31 have three bytes.
        const SPELLING_BYTES: usize = 10 * 2 + 22 * 3;
        const SCOPE_WORK: usize = 2 + PARAMETER_COUNT + 2 + PARAMETER_COUNT + 3 * SPELLING_BYTES;
        // Each signature then visits three annotation nodes. The immutable
        // original parameter array costs one more unit to publish.
        const RESOLUTION_WORK: usize = METHOD_COUNT * (SCOPE_WORK + 3) + 1;
        const EXACT_WORK: usize = PREPARATION_WORK + RESOLUTION_WORK;

        let parameter_names = (0..PARAMETER_COUNT)
            .map(|index| format!("P{index}"))
            .collect::<Vec<_>>();
        let mut text = format!("interface Wide<{}> {{\n", parameter_names.join(", "));
        for index in 0..METHOD_COUNT {
            text.push_str(&format!("method{index} : P0 -> P0\n"));
        }
        text.push_str("}\n");
        let surface = declaration_fixture("wide-interface-scope-budget.ash", &text);

        let mut one_short =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK - 1));
        let identities = one_short
            .install_interface_identities(&surface.interfaces)
            .expect("the wide interface identities should fit");
        let pending = one_short
            .prepare_interface_type_parameters(&surface.interfaces[0])
            .expect("the one-short boundary should reach resolved scope retention");
        let failure = one_short
            .resolve_interface_declarations(
                &surface.interfaces,
                identities,
                vec![pending],
                surface.span,
            )
            .expect_err("one missing scope or annotation visit must reject atomically");
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(one_short.type_work.used(), EXACT_WORK - 1);
        assert!(one_short.type_scopes.is_empty());
        assert!(one_short.syntax_type_scopes.is_empty());
        assert_eq!(one_short.next_type_variable as usize, PARAMETER_COUNT);

        let mut exact =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK));
        let identities = exact
            .install_interface_identities(&surface.interfaces)
            .expect("the retry identities should fit");
        let pending = exact
            .prepare_interface_type_parameters(&surface.interfaces[0])
            .expect("the retry preparation formula should fit exactly");
        let (interfaces, retained) = exact
            .resolve_interface_declarations(
                &surface.interfaces,
                identities,
                vec![pending],
                surface.span,
            )
            .expect("the exact wide interface formula should resolve");
        assert_eq!(exact.type_work.used(), EXACT_WORK);
        assert!(exact.type_scopes.is_empty());
        assert!(exact.syntax_type_scopes.is_empty());
        assert_eq!(interfaces[0].parameters.len(), PARAMETER_COUNT);
        assert_eq!(interfaces[0].methods.len(), METHOD_COUNT);
        assert!(
            retained.is_empty(),
            "canonical registry bindings retain immutable originals at publication"
        );
    }

    #[test]
    fn prepared_type_scopes_are_atomic_budgeted_and_contextual() {
        let mut surface = declaration_fixture(
            "prepared-type-scope.ash",
            "interface Example<A, B> {\nmethod : A -> B\n}\n",
        );
        let source = &mut surface.interfaces[0].parameters;
        source[1].name.introduction = 7;
        source[1].name.introduced_at = Some(surface.span);
        let module = ModuleId::new(0);
        let parameters = source
            .iter()
            .enumerate()
            .map(|(index, parameter)| ResolvedTypeVariable {
                id: TypeVariableId::resolved(module, index as u32),
                spelling: parameter.name.text.clone(),
                kind: Kind::Type,
                origin: Origin::Source(parameter.name.span),
            })
            .collect::<Vec<_>>();
        // One group, two classification visits, two frame slots, and one
        // retained key plus three spelling-byte operations for each binder.
        const EXACT_WORK: usize = 1 + 2 + 2 + 2 * (1 + 3);
        for limit in 0..EXACT_WORK {
            let mut resolver = Resolver::with_type_work(module, TypeWorkBudget::with_limit(limit));
            resolver.type_scopes.push(HashMap::new());
            resolver.syntax_type_scopes.push(HashMap::new());
            let failure = resolver
                .push_prepared_type_scope(&[(&parameters, Some(source))], surface.span, None)
                .expect_err("an incomplete budget must not activate either frame");
            assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
            assert_eq!(resolver.type_scopes.len(), 1);
            assert_eq!(resolver.syntax_type_scopes.len(), 1);
        }

        let mut resolver =
            Resolver::with_type_work(module, TypeWorkBudget::with_limit(EXACT_WORK - 1));
        resolver
            .push_prepared_type_scope(&[(&parameters, Some(source))], surface.span, None)
            .expect_err("a one-short attempt leaves the resolver retryable");
        assert!(resolver.type_scopes.is_empty());
        assert!(resolver.syntax_type_scopes.is_empty());
        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        resolver
            .push_prepared_type_scope(&[(&parameters, Some(source))], surface.span, None)
            .expect("the complete budget activates both frames");
        assert_eq!(resolver.type_work.used(), EXACT_WORK);
        assert_eq!(
            resolver.contextual_type_variable(&source[0].name),
            Some(parameters[0].id)
        );
        assert_eq!(
            resolver.contextual_type_variable(&source[1].name),
            Some(parameters[1].id)
        );
        let mut unrelated = source[1].name.clone();
        unrelated.introduction = 0;
        assert_eq!(resolver.contextual_type_variable(&unrelated), None);
        resolver.type_scopes.clear();
        resolver.syntax_type_scopes.clear();
        assert_eq!(resolver.contextual_type_variable(&source[1].name), None);

        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        resolver
            .push_prepared_type_scope(&[(&parameters, None)], surface.span, None)
            .expect("an omitted list retains spelling-only registration");
        assert_eq!(
            resolver.contextual_type_variable(&unrelated),
            Some(parameters[1].id)
        );
        assert_eq!(resolver.contextual_type_variable(&source[1].name), None);
        resolver.type_scopes.clear();
        resolver.syntax_type_scopes.clear();

        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        let failure = resolver
            .push_prepared_type_scope(&[(&parameters, Some(&[]))], surface.span, None)
            .expect_err("an explicit empty list cannot pair with prepared binders");
        assert_eq!(failure.reason, ResolveReason::InternalState);
        assert!(resolver.type_scopes.is_empty());
        assert!(resolver.syntax_type_scopes.is_empty());

        let duplicate_source = [source[0].clone(), source[0].clone()];
        let mut duplicate_parameters = [parameters[0].clone(), parameters[0].clone()];
        duplicate_parameters[1].id = parameters[1].id;
        resolver.type_work = TypeWorkBudget::with_limit(EXACT_WORK);
        let failure = resolver
            .push_prepared_type_scope(
                &[(&duplicate_parameters, Some(&duplicate_source))],
                surface.span,
                Some(("duplicate prepared binder", Some("prepared-method-binder"))),
            )
            .expect_err("guarded owners reject a repeated prepared key");
        assert_eq!(failure.reason, ResolveReason::InternalState);
        assert!(resolver.type_scopes.is_empty());
        assert!(resolver.syntax_type_scopes.is_empty());
    }

    #[test]
    fn interface_type_scopes_restore_both_frames_on_success_and_error() {
        for matching_context in [false, true] {
            let mut surface = declaration_fixture(
                "interface-context-cleanup.ash",
                "interface Example<A> {\nmethod : A\n}\n",
            );
            let declaration = &mut surface.interfaces[0];
            declaration.parameters[0].name.introduction = 1;
            declaration.parameters[0].name.introduced_at = Some(surface.span);
            if matching_context {
                let SurfaceTypeKind::Named(SurfaceReference::Unqualified(name)) =
                    &mut declaration.methods[0].annotation.kind
                else {
                    panic!("the fixture has one named method type")
                };
                name.introduction = 1;
                name.introduced_at = Some(surface.span);
            }
            let mut resolver = Resolver::new(ModuleId::new(0));
            resolver.type_scopes.push(HashMap::new());
            resolver.syntax_type_scopes.push(HashMap::new());
            let identities = resolver
                .install_interface_identities(&surface.interfaces)
                .expect("interface identity");
            let pending = resolver
                .prepare_interface_type_parameters(&surface.interfaces[0])
                .expect("interface parameters");
            let result = resolver.resolve_interface_declarations(
                &surface.interfaces,
                identities,
                vec![pending],
                surface.span,
            );
            if matching_context {
                assert!(result.is_ok());
            } else {
                assert_eq!(result.unwrap_err().reason, ResolveReason::UnknownType);
            }
            assert_eq!(resolver.type_scopes.len(), 1);
            assert_eq!(resolver.syntax_type_scopes.len(), 1);
        }
    }

    #[test]
    fn interface_parameter_duplicate_validation_is_exact_and_atomic() {
        const DUPLICATE_VISITS: usize = 3;
        let surface = declaration_fixture(
            "interface-duplicate-budget.ash",
            "interface Duplicate<A, B, B> {\nmethod : A -> A\n}\n",
        );
        let declaration = &surface.interfaces[0];

        let mut one_short = Resolver::with_type_work(
            ModuleId::new(0),
            TypeWorkBudget::with_limit(DUPLICATE_VISITS - 1),
        );
        let failure = match one_short.prepare_interface_type_parameters(declaration) {
            Err(failure) => failure,
            Ok(_) => panic!("one-short duplicate validation must fail before binder allocation"),
        };
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(one_short.type_work.used(), 0);
        assert_eq!(one_short.next_type_variable, 0);

        let mut exact = Resolver::with_type_work(
            ModuleId::new(0),
            TypeWorkBudget::with_limit(DUPLICATE_VISITS),
        );
        let failure = match exact.prepare_interface_type_parameters(declaration) {
            Err(failure) => failure,
            Ok(_) => panic!("the exact validation budget must reach the duplicate binder"),
        };
        assert_eq!(failure.reason, ResolveReason::DuplicateTypeParameter);
        assert_eq!(exact.type_work.used(), DUPLICATE_VISITS);
        assert_eq!(exact.next_type_variable, 0);
        assert_eq!(failure.related.len(), 1);
    }

    #[test]
    fn interface_determination_resolution_is_exact_atomic_and_retryable() {
        const PARAMETER_COUNT: usize = 16;
        const OCCURRENCE_COUNT: usize = PARAMETER_COUNT * 2;
        // One map insertion per binder, then one lookup and one retained
        // record per written determination occurrence.
        const EXACT_WORK: usize = PARAMETER_COUNT + 2 * OCCURRENCE_COUNT;

        let parameter_names = (0..PARAMETER_COUNT)
            .map(|index| format!("P{index}"))
            .collect::<Vec<_>>();
        let reverse_names = parameter_names.iter().rev().cloned().collect::<Vec<_>>();
        let text = format!(
            "interface Relation<{}> where ({}) -> ({}) {{\nrelate : P0 -> P0\n}}\n",
            parameter_names.join(", "),
            parameter_names.join(", "),
            reverse_names.join(", "),
        );
        let surface = declaration_fixture("determination-budget.ash", &text);
        let declaration = &surface.interfaces[0];
        let determination = declaration
            .determination
            .as_ref()
            .expect("the fixture has one determination");
        let parameters = declaration
            .parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| ResolvedTypeVariable {
                id: TypeVariableId::resolved(ModuleId::new(0), index as u32),
                spelling: parameter.name.text.clone(),
                kind: Kind::Type,
                origin: Origin::Source(parameter.name.span),
            })
            .collect::<Vec<_>>();

        let mut one_short =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK - 1));
        let failure = one_short
            .resolve_interface_determination(determination, &parameters)
            .expect_err("one missing retained occurrence must reject the determination");
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(one_short.type_work.used(), EXACT_WORK - 1);

        let mut exact =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK));
        let resolved = exact
            .resolve_interface_determination(determination, &parameters)
            .expect("a fresh exact retry should retain every occurrence");
        assert_eq!(exact.type_work.used(), EXACT_WORK);
        assert_eq!(resolved.determinant.parameters.len(), PARAMETER_COUNT);
        assert_eq!(resolved.dependent.parameters.len(), PARAMETER_COUNT);
        assert_eq!(resolved.determinant.parameters[0].spelling, "P0");
        assert_eq!(resolved.dependent.parameters[0].spelling, "P15");
    }

    #[test]
    fn late_unknown_determination_name_has_an_exact_retryable_boundary() {
        // Four map insertions, three successful lookup/retention pairs, then
        // the late unknown lookup itself.
        const EXACT_UNKNOWN_WORK: usize = 4 + 2 * 3 + 1;
        let text = concat!(
            "interface Relation<A, B, C, D> where (A, B) -> (C, Missing) {\n",
            "relate : A -> A\n",
            "}\n",
        );
        let surface = declaration_fixture("late-unknown-determination-budget.ash", text);
        let declaration = &surface.interfaces[0];
        let determination = declaration
            .determination
            .as_ref()
            .expect("the fixture has one determination");
        let parameters = declaration
            .parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| ResolvedTypeVariable {
                id: TypeVariableId::resolved(ModuleId::new(0), index as u32),
                spelling: parameter.name.text.clone(),
                kind: Kind::Type,
                origin: Origin::Source(parameter.name.span),
            })
            .collect::<Vec<_>>();

        let mut one_short = Resolver::with_type_work(
            ModuleId::new(0),
            TypeWorkBudget::with_limit(EXACT_UNKNOWN_WORK - 1),
        );
        let failure = one_short
            .resolve_interface_determination(determination, &parameters)
            .expect_err("one missing lookup visit must stop before the late unknown name");
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(one_short.type_work.used(), EXACT_UNKNOWN_WORK - 1);

        let mut exact = Resolver::with_type_work(
            ModuleId::new(0),
            TypeWorkBudget::with_limit(EXACT_UNKNOWN_WORK),
        );
        let failure = exact
            .resolve_interface_determination(determination, &parameters)
            .expect_err("a fresh exact retry must reach the causal unknown spelling");
        assert_eq!(failure.reason, ResolveReason::UnknownType);
        assert_eq!(exact.type_work.used(), EXACT_UNKNOWN_WORK);
        let missing = text.find("Missing").expect("the unknown spelling exists") as u32;
        assert_eq!(failure.primary.span().range().start(), missing);
        assert_eq!(failure.primary.span().range().end(), missing + 7);
    }

    #[test]
    fn global_registry_binder_retention_is_exact_and_atomic() {
        // Binder record (including its inline source span), spelling, then
        // one Arrow and two Type leaves.
        const EXACT_WORK: usize = 2 + 3;
        let surface = declaration_fixture(
            "global-registry-kind-budget.ash",
            "uses<F : Type -> Type> : F -> F\nuses value = value\n",
        );
        let span = surface.definitions[0].span;
        let parameter = ResolvedTypeVariable {
            id: TypeVariableId::resolved(ModuleId::new(0), 41),
            spelling: "F".to_owned(),
            kind: Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type)),
            origin: Origin::Source(span),
        };
        let parameters = vec![vec![parameter]];

        let mut short =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK - 1));
        short.next_type_variable = 43;
        let registry = ResolvedRegistry::new(Vec::new(), Vec::new());
        let error = short
            .clone_global_type_parameters_for_registry(&parameters, span)
            .expect_err("one missing Kind node must reject the staged registry copy");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(short.type_work.used(), EXACT_WORK - 1);
        assert_eq!(short.next_type_variable, 43);
        assert!(registry.type_variable(parameters[0][0].id).is_none());

        let mut exact =
            Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(EXACT_WORK));
        exact.next_type_variable = 43;
        let retained = exact
            .clone_global_type_parameters_for_registry(&parameters, span)
            .expect("the exact binder-kind budget should stage the complete registry copy");
        let registry = registry.with_additional_type_variables(retained);
        assert_eq!(exact.type_work.used(), EXACT_WORK);
        assert_eq!(exact.next_type_variable, 43);
        let retained = registry
            .type_variable(parameters[0][0].id)
            .expect("the successful staged copy should publish one registry record");
        assert_eq!(retained.kind, parameters[0][0].kind);
    }

    #[test]
    fn imported_parameter_clone_late_failure_dismantles_deep_completed_binders() {
        const DEPTH: usize = 32_768;
        const FIRST_PARAMETER_WORK: usize = 2 + 2 * (DEPTH + 1) + 1;
        const SECOND_PARAMETER_PREFIX_WORK: usize = 2;
        const EXACT_WORK: usize = FIRST_PARAMETER_WORK + SECOND_PARAMETER_PREFIX_WORK + 1;

        std::thread::Builder::new()
            .name("imported-parameter-late-clone-rejection".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("imported-parameters.ash", "Pair")
                    .expect("the imported-parameter source should fit");
                let span = source
                    .span(ByteRange::new(0, 4).expect("the parameter range should be ordered"))
                    .expect("the parameter range should belong to the fixture");
                let module = ModuleId::new(9_001);
                let mut deep_origin = Origin::Source(span);
                for _ in 0..DEPTH {
                    deep_origin = Origin::Generated {
                        cause: Box::new(deep_origin),
                        reason: crate::source::GeneratedReason::TypeChecking,
                    };
                }
                let parameters = ImportedTypeVariableBuffer(vec![
                    ResolvedTypeVariable {
                        id: TypeVariableId::resolved(module, 0),
                        spelling: "A".to_owned(),
                        kind: Kind::Type,
                        origin: deep_origin,
                    },
                    ResolvedTypeVariable {
                        id: TypeVariableId::resolved(module, 1),
                        spelling: "B".to_owned(),
                        kind: Kind::Type,
                        origin: Origin::Source(span),
                    },
                ]);

                let mut short = Resolver::with_type_work(
                    ModuleId::new(9_002),
                    TypeWorkBudget::with_limit(FIRST_PARAMETER_WORK + SECOND_PARAMETER_PREFIX_WORK),
                );
                let failure = short
                    .clone_type_variables_for_retention(
                        &parameters.0,
                        span,
                        "imported parameter clone exceeded its type-work budget",
                    )
                    .map(|retained| ImportedTypeVariableBuffer(retained.into_vec()));
                let failure = match failure {
                    Err(failure) => failure,
                    Ok(retained) => {
                        drop(retained);
                        panic!("the second parameter Kind clone must fail after its record cell");
                    }
                };
                assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
                assert_eq!(
                    short.type_work.used(),
                    FIRST_PARAMETER_WORK + SECOND_PARAMETER_PREFIX_WORK,
                );

                let mut exact = Resolver::with_type_work(
                    ModuleId::new(9_002),
                    TypeWorkBudget::with_limit(EXACT_WORK),
                );
                let retained = exact
                    .clone_type_variables_for_retention(
                        &parameters.0,
                        span,
                        "imported parameter clone exceeded its type-work budget",
                    )
                    .expect("the immutable imported parameters must remain reusable");
                let retained = ImportedTypeVariableBuffer(retained.into_vec());
                assert_eq!(exact.type_work.used(), EXACT_WORK);
                assert_eq!(retained.0.len(), parameters.0.len());
                drop(retained);
                drop(parameters);
            })
            .expect("the imported parameter clone worker should spawn")
            .join()
            .expect("accepted and rejected imported binders must tear down iteratively");
    }

    #[test]
    fn imported_implementation_kinded_head_retention_is_exact_and_atomic() {
        const DEPTH: usize = 32_768;
        // M is one method record, A is the argument, C is the complete
        // application-vector carrier, H is one head binder, K is its
        // three-node Kind, and V is the three-cell method value type:
        // M + (C + A) + (H + K) + V + (H + K + V) + A
        // = 1 + 2 + 4 + 3 + 7 + 1 = 18.
        const METHOD_RECORDS: usize = 1;
        // Complete arguments own a guarded staging slot and a retained slot.
        const APPLICATION_CARRIER_CELLS: usize = 2;
        const ARGUMENT_CELLS: usize = 1;
        const HEAD_RECORDS: usize = 1;
        const KIND_NODES: usize = 3;
        const VALUE_CELLS: usize = 3;
        const EXACT_WORK: usize = METHOD_RECORDS
            + APPLICATION_CARRIER_CELLS
            + ARGUMENT_CELLS
            + (HEAD_RECORDS + KIND_NODES)
            + VALUE_CELLS
            + (HEAD_RECORDS + KIND_NODES + VALUE_CELLS)
            + ARGUMENT_CELLS
            + 1 // retained head spelling
            + 2 * (DEPTH + 1) // full retained head provenance
            + 1; // retained original Arc reference
        const ENTRY: &str = "import dependency (impl Marker)\n";
        const DEPENDENCY: &str = "pub interface Marker<A> {\nmark : A -> A\n}\n";

        std::thread::Builder::new()
            .name("imported-implementation-deep-head-rejection".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let fixture = ImportBudgetFixture::create(ENTRY, DEPENDENCY);
                let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty())
                    .expect("the implementation-retention graph should load");
                let dependency = graph
                    .modules()
                    .iter()
                    .find(|module| {
                        Path::new(module.source().display_path()).file_name()
                            == Some("dependency.ash".as_ref())
                    })
                    .expect("the implementation-retention dependency should load");
                let checked = checked_import_dependencies(&graph);
                let checked_dependency = checked
                    .iter()
                    .find(|checked| checked.module() == dependency.id())
                    .unwrap();
                let entry = graph
                    .module(graph.entry())
                    .expect("the implementation-retention entry should load");
                let import = entry
                    .surface()
                    .imports
                    .first()
                    .expect("the entry should retain its implementation selector");
                let SurfaceImportSelection::Targeted(items) = &import.selection else {
                    panic!("the fixture should contain a targeted import");
                };
                let SurfaceImportItem::Implementation { span, .. } = &items[0] else {
                    panic!("the fixture should select implementations");
                };

                let module = checked_dependency.module();
                let interface = InterfaceId::new(module, 0);
                let method = MethodId::new(interface, 0);
                let implementation = ImplId::new(module, 0);
                let implementation_method = ImplMethodId::new(implementation, method);
                let parameter = TypeVariableId::resolved(module, 0);
                let kind = || Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type));
                let source_span = dependency.surface().span;
                let mut parameter_origin = Origin::Source(source_span);
                for _ in 0..DEPTH {
                    parameter_origin = Origin::Generated {
                        cause: Box::new(parameter_origin),
                        reason: crate::source::GeneratedReason::TypeChecking,
                    };
                }
                let fact = CheckedImplementationFact {
                    id: implementation,
                    application: crate::interface::InterfaceApplication::new(
                        interface,
                        Box::new([Type::Variable(parameter)]),
                    ),
                    head_parameters: Box::new([ResolvedTypeVariable {
                        id: parameter,
                        spelling: "F".to_owned(),
                        kind: kind(),
                        origin: parameter_origin,
                    }]),
                    prerequisites: Box::new([]),
                    methods: Box::new([crate::resolved::CheckedImplementationMethodFact {
                        capture: crate::core::capture::CaptureValueSummary::default(),
                        id: implementation_method,
                        method,
                        binder: BinderId::resolved(module, 0),
                        scheme: ConstrainedScheme {
                            type_parameters: Box::new([(parameter, kind())]),
                            requirements: Box::new([]),
                            value_type: Type::Function(
                                Box::new(Type::Variable(parameter)),
                                Box::new(Type::Variable(parameter)),
                            ),
                        },
                        head_type_parameter_count: 1,
                        origin: Origin::Source(source_span),
                        span: source_span,
                    }]),
                    origin: Origin::Source(source_span),
                    span: source_span,
                };
                let exported = AuthorizedImplementationFact::local_for_test(fact);
                let selection = ImplementationImportSelection {
                    direct_dependency: module,
                    selector_span: *span,
                    import_span: import.span,
                    public: false,
                    route_rank: ImplementationRouteRank::new(0, 0, 0),
                };

                let retain_with_limit = |limit| {
                    let mut resolver = Resolver::with_budgets(
                        entry.id(),
                        TypeWorkBudget::with_limit(limit),
                        InterfaceConstraintBudget::default(),
                    );
                    let result = resolver.retain_imported_implementation_fact(
                        &exported,
                        checked_dependency.exports(),
                        selection,
                        &mut CaptureGraphVisits::default(),
                    );
                    let retained_kind = resolver
                        .imported
                        .implementation(implementation)
                        .map(|fact| fact.head_parameters[0].kind.clone());
                    let retained_identity = resolver
                        .implementation_route_ranks
                        .contains_key(&implementation)
                        || resolver
                            .public_implementation_route_ranks
                            .contains_key(&implementation);
                    (
                        result,
                        resolver.type_work.used(),
                        retained_kind,
                        retained_identity,
                    )
                };

                let (short, short_used, short_kind, short_identity) =
                    retain_with_limit(EXACT_WORK - 1);
                let error =
                    short.expect_err("one missing type-work unit must reject the whole fact");
                assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
                assert_eq!(short_used, EXACT_WORK - 1);
                assert_eq!(short_kind, None);
                assert!(!short_identity);

                let (exact, exact_used, exact_kind, exact_identity) = retain_with_limit(EXACT_WORK);
                exact.expect("the exact implementation-retention budget should fit");
                assert_eq!(exact_used, EXACT_WORK);
                assert_eq!(exact_kind, Some(kind()));
                assert!(exact_identity);
            })
            .expect("the imported implementation retention worker should spawn")
            .join()
            .expect("accepted and rejected implementation facts must tear down iteratively");
    }

    #[test]
    fn imported_method_binder_kind_authentication_is_exact() {
        // One compared binder record plus one Arrow and two Type pairs.
        const EXACT_WORK: usize = 4;
        let surface = declaration_fixture(
            "imported-method-kind-authentication.ash",
            "uses<F : Type -> Type> : F -> F\nuses value = value\n",
        );
        let span = surface.definitions[0].span;
        let id = TypeVariableId::resolved(ModuleId::new(0), 0);
        let kind = || Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::Type));
        let scheme = [(id, kind())];
        let binders = [ResolvedTypeVariable {
            id,
            spelling: "F".to_owned(),
            kind: kind(),
            origin: Origin::Source(span),
        }];

        let mut short = InterfaceConstraintBudget::with_limit(EXACT_WORK - 1);
        assert_eq!(
            same_kinded_parameters_with_constraint_budget(&scheme, &binders, &mut short),
            Err(()),
        );
        assert_eq!(short.used(), EXACT_WORK - 1);

        let mut exact = InterfaceConstraintBudget::with_limit(EXACT_WORK);
        assert_eq!(
            same_kinded_parameters_with_constraint_budget(&scheme, &binders, &mut exact),
            Ok(true),
        );
        assert_eq!(exact.used(), EXACT_WORK);

        let mismatched = [(id, Kind::Type)];
        let mut mismatch = InterfaceConstraintBudget::with_limit(2);
        assert_eq!(
            same_kinded_parameters_with_constraint_budget(&mismatched, &binders, &mut mismatch),
            Ok(false),
        );
        assert_eq!(mismatch.used(), 2);
    }

    #[test]
    fn deep_surface_kind_conversion_is_linear_exact_and_stack_safe() {
        const DEPTH: usize = 32_768;
        const NODES: usize = 2 * DEPTH + 1;

        struct SurfaceKindOwner(Option<SurfaceKind>);

        impl Drop for SurfaceKindOwner {
            fn drop(&mut self) {
                let Some(surface) = self.0.take() else {
                    return;
                };
                let mut work = vec![surface];
                while let Some(SurfaceKind { kind, .. }) = work.pop() {
                    if let SurfaceKindKind::Function { domain, codomain } = kind {
                        work.push(*codomain);
                        work.push(*domain);
                    }
                }
            }
        }

        std::thread::Builder::new()
            .name("deep-surface-kind-conversion".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("deep-kind.ash", "Type")
                    .expect("the deep kind fixture should fit");
                let span = source
                    .span(ByteRange::new(0, 4).expect("the kind range should be ordered"))
                    .expect("the kind range should belong to the fixture");
                let mut surface = SurfaceKind {
                    kind: SurfaceKindKind::Type,
                    span,
                };
                for _ in 0..DEPTH {
                    surface = SurfaceKind {
                        kind: SurfaceKindKind::Function {
                            domain: Box::new(SurfaceKind {
                                kind: SurfaceKindKind::Type,
                                span,
                            }),
                            codomain: Box::new(surface),
                        },
                        span,
                    };
                }

                let surface_owner = SurfaceKindOwner(Some(surface));
                let surface = surface_owner
                    .0
                    .as_ref()
                    .expect("the fixture should remain owned");
                reset_surface_kind_conversion_counts();
                reset_kind_node_charge_visits();
                let mut exact = TypeWorkBudget::with_limit(NODES);
                let converted = surface_kind_to_kind(surface, &mut exact)
                    .expect("the exact source-kind node budget should convert the deep kind");
                assert_eq!(exact.used(), NODES);
                assert_eq!(
                    surface_kind_conversion_counts(),
                    (NODES, DEPTH, NODES),
                    "each source node must transition Visit -> Arrow when needed -> rebuilt exactly once",
                );
                assert_eq!(
                    kind_node_charge_visits(),
                    0,
                    "surface conversion must not retraverse rebuilt semantic kinds",
                );

                let mut short = TypeWorkBudget::with_limit(NODES - 1);
                assert_eq!(surface_kind_to_kind(surface, &mut short), Err(()));
                assert_eq!(short.used(), NODES - 1);
                drop(converted);
            })
            .expect("the deep surface-kind thread should start")
            .join()
            .expect("surface-kind conversion should fit within 256 KiB");
    }

    fn declaration_name(text: &str, span: crate::source::Span) -> SurfaceReference {
        SurfaceReference::Unqualified(SurfaceName {
            text: text.to_owned(),
            span,
            introduction: 0,
            introduced_at: None,
            written: true,
            diagnostic: None,
        })
    }

    fn declaration_named_type(text: &str, span: crate::source::Span) -> SurfaceType {
        SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Named(declaration_name(text, span)),
            span,
        }
    }

    fn deep_declaration_type(span: crate::source::Span) -> SurfaceType {
        SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Application {
                constructor: declaration_name("Wide", span),
                arguments: vec![
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Int,
                        span,
                    };
                    DEEP_DECLARATION_TYPE_WIDTH
                ],
            },
            span,
        }
    }

    fn deep_declaration_block(span: crate::source::Span) -> SurfaceExpr {
        SurfaceExpr {
            diagnostic: None,
            kind: SurfaceExprKind::Block(SurfaceBlock {
                declarations: vec![SurfaceLocalDeclaration::Binding(Box::new(SurfaceBinding {
                    pattern: SurfacePattern {
                        diagnostic: None,
                        kind: SurfacePatternKind::Wildcard,
                        span,
                    },
                    annotation: Some(deep_declaration_type(span)),
                    initializer: SurfaceExpr {
                        diagnostic: None,
                        kind: SurfaceExprKind::Unit,
                        span,
                    },
                    span,
                }))],
                result: Box::new(SurfaceExpr {
                    diagnostic: None,
                    kind: SurfaceExprKind::Unit,
                    span,
                }),
                span,
            }),
            span,
        }
    }

    fn declaration_resolver(surface: &SurfaceModule) -> Resolver<'static, 'static> {
        let module = ModuleId::new(0);
        let mut resolver = Resolver::new(module);
        resolver
            .validate_local_namespaces(surface)
            .expect("the ownership fixture namespaces should be valid");
        let owner = NominalTypeId::new(ModuleId::new(1), 0);
        resolver.type_names.insert("Wide".to_owned(), owner);
        resolver
            .nominal_parameter_counts
            .insert(owner, DEEP_DECLARATION_TYPE_WIDTH);
        resolver
    }

    fn expected_declaration_error(
        result: Result<ResolvedDeclarations, ResolveError>,
        message: &str,
    ) -> ResolveError {
        match result {
            Err(error) => error,
            Ok(_) => panic!("{message}"),
        }
    }

    #[test]
    fn late_interface_and_requirement_errors_discard_deep_declarations_on_a_small_stack() {
        std::thread::Builder::new()
            .name("late-interface-requirement-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut interfaces = declaration_fixture(
                    "late-interface.ash",
                    concat!(
                        "interface Marker<A> {\nmark : A\n}\n\n",
                        "interface Target<A> {\nfirst : A\nsecond : A\n}\n",
                    ),
                );
                let span = interfaces.span;
                interfaces.interfaces[1].methods[0].annotation = deep_declaration_type(span);
                interfaces.interfaces[1].methods[1].annotation =
                    declaration_named_type("Marker", span);
                let error = expected_declaration_error(
                    declaration_resolver(&interfaces).resolve_declarations(&interfaces),
                    "the late method annotation should use an interface as a type",
                );
                assert_eq!(error.reason, ResolveReason::TypeKind);

                let mut requirements = declaration_fixture(
                    "late-requirement.ash",
                    concat!(
                        "interface Marker<A> {\nmark : A\n}\n\n",
                        "value : Unit -> Unit where Marker<Int>, Marker<Int>\n",
                        "value () = ()\n",
                    ),
                );
                let span = requirements.span;
                let SurfaceDefinitionKind::Equational(definition) =
                    &mut requirements.definitions[0].kind
                else {
                    panic!("the requirement fixture should remain equational")
                };
                definition.interface.requirements[0].arguments[0] = deep_declaration_type(span);
                definition.interface.requirements[1].interface = declaration_name("Missing", span);
                let error = expected_declaration_error(
                    declaration_resolver(&requirements).resolve_declarations(&requirements),
                    "the later requirement should name no interface",
                );
                assert_eq!(error.reason, ResolveReason::UnknownInterface);
            })
            .expect("the declaration-disposal thread should start")
            .join()
            .expect("late interface and requirement errors must dispose deep work iteratively");
    }

    #[test]
    fn late_definition_and_inline_errors_discard_deep_declarations_on_a_small_stack() {
        std::thread::Builder::new()
            .name("late-definition-inline-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut equations = declaration_fixture(
                    "late-equation.ash",
                    concat!(
                        "value : Unit -> Unit\n",
                        "value () = ()\n",
                        "value other = missing\n",
                    ),
                );
                let span = equations.span;
                let SurfaceDefinitionKind::Equational(definition) =
                    &mut equations.definitions[0].kind
                else {
                    panic!("the equation fixture should remain equational")
                };
                definition.equations[0].body = deep_declaration_block(span);
                let error = expected_declaration_error(
                    declaration_resolver(&equations).resolve_declarations(&equations),
                    "the later equation body should name no term",
                );
                assert_eq!(error.reason, ResolveReason::UnknownName);

                let mut definitions = declaration_fixture(
                    "late-definition.ash",
                    concat!(
                        "first : Unit -> Unit\nfirst () = ()\n\n",
                        "second : Unit -> Unit\nsecond () = missing\n",
                    ),
                );
                let span = definitions.span;
                let SurfaceDefinitionKind::Equational(first) = &mut definitions.definitions[0].kind
                else {
                    panic!("the first definition should remain equational")
                };
                first.equations[0].body = deep_declaration_block(span);
                let error = expected_declaration_error(
                    declaration_resolver(&definitions).resolve_declarations(&definitions),
                    "the later definition body should name no term",
                );
                assert_eq!(error.reason, ResolveReason::UnknownName);

                let mut operational = declaration_fixture(
                    "late-operational.ash",
                    concat!(
                        "interface Marker<A> {\nmark : A\n}\n\n",
                        "fn operational(first : Int, second : Int) -> Int {\n0\n}\n",
                    ),
                );
                let span = operational.span;
                let SurfaceDefinitionKind::InlineOperational(definition) =
                    &mut operational.definitions[0].kind
                else {
                    panic!("the operational fixture should remain inline")
                };
                definition.header.parameters[0].annotation = deep_declaration_type(span);
                definition.header.parameters[1].annotation = declaration_named_type("Marker", span);
                let error = expected_declaration_error(
                    declaration_resolver(&operational).resolve_declarations(&operational),
                    "the later operational parameter annotation should be unknown",
                );
                assert_eq!(error.reason, ResolveReason::TypeKind);
            })
            .expect("the declaration-disposal thread should start")
            .join()
            .expect("late definition and inline errors must dispose deep work iteratively");
    }

    #[test]
    fn late_implementation_errors_discard_deep_groups_on_a_small_stack() {
        std::thread::Builder::new()
            .name("late-implementation-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut surface = declaration_fixture(
                    "late-implementation.ash",
                    concat!(
                        "interface Marker<A> {\nmark : A -> A\n}\n\n",
                        "impl Marker<Int> {\nmark value = value\n}\n\n",
                        "impl Marker<Bool> {\n",
                        "mark value = value\n",
                        "mark other = missing\n",
                        "}\n",
                    ),
                );
                let span = surface.span;
                surface.implementations[0].equations[0].body = deep_declaration_block(span);
                surface.implementations[1].equations[0].body = deep_declaration_block(span);
                let error = expected_declaration_error(
                    declaration_resolver(&surface).resolve_declarations(&surface),
                    "the later implementation equation should name no term",
                );
                assert_eq!(error.reason, ResolveReason::UnknownName);
            })
            .expect("the implementation-disposal thread should start")
            .join()
            .expect("late implementation errors must dispose deep groups iteratively");
    }

    #[test]
    fn late_registry_and_export_errors_discard_deep_declarations_on_a_small_stack() {
        std::thread::Builder::new()
            .name("late-registry-export-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut registry = declaration_fixture(
                    "late-registry.ash",
                    concat!(
                        "type First =\nFirst(Int)\n\n",
                        "type Later =\nLater(Int, Int)\n",
                    ),
                );
                let span = registry.span;
                registry.type_declarations[0].constructors[0].fields[0] =
                    deep_declaration_type(span);
                registry.type_declarations[1].constructors[0].fields[0] =
                    deep_declaration_type(span);
                registry.type_declarations[1].constructors[0].fields[1] =
                    declaration_named_type("Missing", span);
                let error = declaration_resolver(&registry)
                    .resolve_registry(&registry.type_declarations)
                    .expect_err("the later constructor field should name no type");
                assert_eq!(error.reason, ResolveReason::UnknownType);

                let mut exported = declaration_fixture(
                    "late-export.ash",
                    "private_value : Unit -> Unit\nprivate_value () = ()\n",
                );
                let span = exported.span;
                let SurfaceDefinitionKind::Equational(definition) =
                    &mut exported.definitions[0].kind
                else {
                    panic!("the export fixture should remain equational")
                };
                definition.equations[0].body = deep_declaration_block(span);
                let mut resolver = declaration_resolver(&exported);
                let declarations = resolver
                    .resolve_declarations(&exported)
                    .expect("the complete deep declaration should resolve before export staging");
                resolver.type_work = TypeWorkBudget::with_limit(0);
                let error = build_export_candidate(
                    resolver.module,
                    &exported,
                    &declarations.registry,
                    &declarations.interfaces,
                    &declarations.effects,
                    &declarations.definitions,
                    std::mem::take(&mut resolver.public_import_candidate),
                    &mut resolver.type_work,
                )
                .expect_err("export staging should fail after complete declaration resolution");
                assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
            })
            .expect("the registry-disposal thread should start")
            .join()
            .expect("late registry and export errors must dispose deep declarations iteratively");
    }

    #[test]
    fn late_registry_error_discards_an_installed_deep_newtype_representation_on_a_small_stack() {
        std::thread::Builder::new()
            .name("deep-newtype-representation-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut fixture = declaration_fixture(
                    "late-newtype.ash",
                    concat!(
                        "newtype First = First(Int)\n\n",
                        "type Later = Later(Int, Int)\n",
                    ),
                );
                let span = fixture.span;
                fixture.type_declarations[0].constructors[0].fields[0] =
                    deep_declaration_type(span);
                fixture.type_declarations[1].constructors[0].fields[1] =
                    declaration_named_type("Missing", span);
                let error = declaration_resolver(&fixture)
                    .resolve_registry(&fixture.type_declarations)
                    .expect_err(
                        "the later declaration should fail after retaining First's representation",
                    );
                assert_eq!(error.reason, ResolveReason::UnknownType);
            })
            .expect("deep newtype disposal thread should start")
            .join()
            .expect("installed deep newtype representations must drop iteratively");
    }

    #[test]
    fn free_type_discovery_charges_before_retaining_each_name() {
        let source = SourceFile::new("free-type-budget.ash", "A B C")
            .expect("the budget fixture should fit");
        let name = |text: &str, start, end| {
            let span = source
                .span(ByteRange::new(start, end).expect("the range is ordered"))
                .expect("the range belongs to the fixture");
            SurfaceType {
                diagnostic: None,
                kind: SurfaceTypeKind::Named(SurfaceReference::Unqualified(SurfaceName {
                    text: text.to_owned(),
                    span,
                    introduction: 0,
                    introduced_at: None,
                    written: true,
                    diagnostic: None,
                })),
                span,
            }
        };
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Tuple(vec![name("A", 0, 1), name("B", 2, 3), name("C", 4, 5)]),
            span: source
                .span(ByteRange::new(0, 5).expect("the range is ordered"))
                .expect("the range belongs to the fixture"),
        };
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver
            .type_work
            .charge(TYPE_WORK_LIMIT - 2)
            .expect("the fixture leaves two units");
        let mut seen = HashMap::new();
        let mut output = Vec::new();

        let error = resolver
            .collect_free_type_names(&annotation, &HashSet::new(), &mut seen, &mut output, true)
            .expect_err("the second name exceeds the remaining budget");

        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(error.primary.span().range().start(), 2);
        assert_eq!(error.primary.span().range().end(), 3);
        assert_eq!(
            output
                .iter()
                .map(|free| free.name.text.as_str())
                .collect::<Vec<_>>(),
            ["A"]
        );
        assert_eq!(seen.get("A"), Some(&Some(FreeTypeNameRole::Type)));
    }

    #[test]
    fn contextual_free_type_cache_and_fallback_are_prepaid() {
        let source = SourceFile::new("contextual-free.ash", "Layer").unwrap();
        let span = source.span(ByteRange::new(0, 5).unwrap()).unwrap();
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Named(SurfaceReference::Unqualified(SurfaceName {
                text: "Layer".to_owned(),
                span,
                introduction: 1,
                introduced_at: Some(span),
                written: false,
                diagnostic: None,
            })),
            span,
        };
        let candidate = NominalTypeId::new(ModuleId::new(1), 0);
        let attempt = |limit, cached, declared: bool| {
            let mut resolver =
                Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(limit));
            if cached {
                resolver
                    .syntax_nominals
                    .insert(("Layer".to_owned(), 1), candidate);
            }
            let declared = if declared {
                HashSet::from(["Layer"])
            } else {
                HashSet::new()
            };
            let mut seen = HashMap::new();
            let mut output = Vec::new();
            let result = resolver.collect_free_type_names(
                &annotation,
                &declared,
                &mut seen,
                &mut output,
                true,
            );
            (result, resolver.type_work.used(), output.len())
        };

        // One node plus copy, hash and equal-key comparison for five bytes.
        let cache_work = 1 + 3 * "Layer".len() + 1;
        let (short, _, retained) = attempt(cache_work - 1, true, false);
        assert_eq!(
            short.unwrap_err().reason,
            ResolveReason::TypeResourceExhausted
        );
        assert_eq!(retained, 0);
        let (exact, used, retained) = attempt(cache_work, true, false);
        assert!(exact.is_ok());
        assert_eq!((used, retained), (cache_work, 0));
        let (retry, _, retained) = attempt(cache_work, true, false);
        assert!(retry.is_ok());
        assert_eq!(retained, 0);

        // An explicitly declared spelling wins before the contextual lookup.
        let (explicit, used, retained) = attempt(1, true, true);
        assert!(explicit.is_ok());
        assert_eq!((used, retained), (1, 1));

        // Missing syntax inputs leave an introduced name genuinely free.
        let fallback_work = cache_work + 1;
        let (short, _, retained) = attempt(fallback_work - 1, false, false);
        assert_eq!(
            short.unwrap_err().reason,
            ResolveReason::TypeResourceExhausted
        );
        assert_eq!(retained, 0);
        let (fallback, used, retained) = attempt(fallback_work, false, false);
        assert!(fallback.is_ok());
        assert_eq!((used, retained), (fallback_work, 1));
    }

    #[test]
    fn implementation_head_requires_the_complete_owner_source_and_paid_lookup() {
        #[allow(clippy::too_many_arguments)] // Matches the existing transformer callback signature.
        fn unused_transformer(
            _: &crate::syntax::SelectedSyntax,
            _: &[crate::surface::SurfaceSyntaxCapture],
            _: crate::source::Span,
            _: &SurfaceName,
            _: usize,
            _: &[Option<usize>],
            _: &Arc<crate::syntax::ExpansionFrame>,
            _: &mut InterfaceConstraintBudget,
            _: Option<crate::syntax::QuoteExpansionLoan<'_>>,
        ) -> Result<(crate::syntax::ExpandedExpression, usize), crate::source::Span> {
            unreachable!("method lookup does not invoke a transformer")
        }

        let fixture = ImportBudgetFixture::create(
            "import dependency (bound, Marker, mark)\nimport other (other_value)\nmain : Unit -> Int\nmain () = 42\n",
            "pub bound : Unit -> Int\nbound () = 1\npub interface Marker<A> {\n    mark : A -> Bool\n}\n",
        );
        fs::write(
            fixture.0.join("other.ash"),
            "pub other_value : Unit -> Int\nother_value () = 1\n",
        )
        .unwrap();
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty()).unwrap();
        let entry = graph.module(graph.entry()).unwrap();
        let checked = checked_import_dependencies(&graph)
            .into_iter()
            .map(Arc::new)
            .collect::<Vec<_>>();
        let owner_index = checked
            .iter()
            .position(|owner| {
                owner
                    .schemes()
                    .iter()
                    .any(|scheme| scheme.spelling == "bound")
            })
            .unwrap();
        let owner = &checked[owner_index];
        let loaded_owner = graph.module(owner.module()).unwrap();
        assert_ne!(entry.source().id(), loaded_owner.source().id());

        // mode 0 is the real complete census; 1 is empty; 2 pairs the same
        // ModuleId with a different source; 3 has no issuing owner; 4 has an
        // out-of-range owner; 5 asks for an unissued introduction.
        let attempt = |limit: usize, prefix: usize, spelling: &str, mode: usize, repeat: bool| {
            let mut views = checked
                .iter()
                .map(|checked_owner| {
                    if checked_owner.module() == owner.module() && mode != 1 {
                        crate::syntax::SyntaxOwnerBindings::new(
                            checked_owner,
                            loaded_owner,
                            &checked,
                            &mut TypeWorkBudget::default(),
                        )
                        .unwrap()
                    } else {
                        crate::syntax::SyntaxOwnerBindings::empty(checked_owner.module())
                    }
                })
                .collect::<Vec<_>>();
            if mode == 2 {
                views[owner_index].replace_complete_source_for_test(entry.source().id());
            }
            let mut transformer = unused_transformer;
            let mut expansion = crate::syntax::SyntaxExpansion::new(
                entry.source(),
                &[],
                &[],
                vec![crate::syntax::SyntaxOwner {
                    caller_quote_owner: None,
                    owner: if mode == 3 {
                        None
                    } else if mode == 4 {
                        Some(checked.len())
                    } else {
                        Some(owner_index)
                    },
                    declaration: owner.span(),
                    import_span: entry.surface().span,
                }],
                None,
                None,
                &mut transformer,
            );
            let mut resolver =
                Resolver::with_type_work(entry.id(), TypeWorkBudget::with_limit(limit));
            resolver.type_work.charge(prefix).unwrap();
            resolver.syntax_inputs = Some(SyntaxInputs {
                uses: &[],
                owners: &checked,
                terms: &views,
                advance_sites: &[],
            });
            resolver.syntax_expansion = Some(&mut expansion);
            let name = SurfaceName {
                text: spelling.to_owned(),
                span: owner.span(),
                introduction: if mode == 5 { 2 } else { 1 },
                introduced_at: Some(entry.surface().span),
                written: false,
                diagnostic: None,
            };
            let first = resolver.contextual_implementation_head(&name);
            if repeat && first.is_ok() {
                resolver.syntax_terms.clear();
                let again = resolver.contextual_implementation_head(&name).unwrap();
                assert_eq!(again, SyntaxTermOutcome::BoundNonMethod);
            }
            (
                first,
                resolver.type_work.used(),
                resolver.syntax_terms.len(),
            )
        };
        assert_eq!(
            attempt(usize::MAX, 0, "absent", 0, false).0.unwrap(),
            SyntaxTermOutcome::GenuineUnbound
        );
        for mode in 1..=5 {
            assert_eq!(
                attempt(usize::MAX, 0, "absent", mode, false).0.unwrap(),
                SyntaxTermOutcome::Unavailable
            );
        }
        let (result, total, _) = attempt(usize::MAX, 0, "bound", 0, false);
        assert_eq!(result.unwrap(), SyntaxTermOutcome::BoundNonMethod);
        assert_eq!(
            attempt(usize::MAX, 0, "bound", 0, true).0.unwrap(),
            SyntaxTermOutcome::BoundNonMethod,
        );
        for prefix in [0, 17] {
            let (short, _, installed) = attempt(prefix + total - 1, prefix, "bound", 0, false);
            assert_eq!(
                short.unwrap_err().reason,
                ResolveReason::TypeResourceExhausted
            );
            assert_eq!(installed, 0);
            for _ in 0..2 {
                let (exact, used, installed) = attempt(prefix + total, prefix, "bound", 0, false);
                assert_eq!(exact.unwrap(), SyntaxTermOutcome::BoundNonMethod);
                assert_eq!(used, prefix + total);
                assert_eq!(installed, 1);
            }
        }
        // A real checked interface supplies the bound method and the member
        // selected after an independently complete, genuinely unbound owner.
        let other_index = checked
            .iter()
            .position(|candidate| {
                candidate
                    .schemes()
                    .iter()
                    .any(|scheme| scheme.spelling == "other_value")
            })
            .unwrap();
        let expected_method = owner.exports().method("mark").unwrap();
        let interface = owner
            .interface_facts()
            .iter()
            .find(|fact| fact.id == expected_method.interface())
            .unwrap();
        let attempt_member = |bound: bool, limit: usize, prefix: usize| {
            let selected_index = if bound { owner_index } else { other_index };
            let selected = &checked[selected_index];
            let selected_loaded = graph.module(selected.module()).unwrap();
            let views = checked
                .iter()
                .enumerate()
                .map(|(index, checked_owner)| {
                    if index == selected_index {
                        crate::syntax::SyntaxOwnerBindings::new(
                            checked_owner,
                            selected_loaded,
                            &checked,
                            &mut TypeWorkBudget::default(),
                        )
                        .unwrap()
                    } else {
                        crate::syntax::SyntaxOwnerBindings::empty(checked_owner.module())
                    }
                })
                .collect::<Vec<_>>();
            let mut transformer = unused_transformer;
            let mut expansion = crate::syntax::SyntaxExpansion::new(
                entry.source(),
                &[],
                &[],
                vec![crate::syntax::SyntaxOwner {
                    caller_quote_owner: None,
                    owner: Some(selected_index),
                    declaration: selected.span(),
                    import_span: entry.surface().span,
                }],
                None,
                None,
                &mut transformer,
            );
            let mut resolver = Resolver::with_budgets(
                entry.id(),
                TypeWorkBudget::with_limit(limit),
                InterfaceConstraintBudget::default(),
            );
            resolver.type_work.charge(prefix).unwrap();
            resolver.syntax_inputs = Some(SyntaxInputs {
                uses: &[],
                owners: &checked,
                terms: &views,
                advance_sites: &[],
            });
            resolver.syntax_expansion = Some(&mut expansion);
            let name = SurfaceName {
                text: "mark".to_owned(),
                span: selected.span(),
                introduction: 1,
                introduced_at: Some(entry.surface().span),
                written: false,
                diagnostic: None,
            };
            assert_eq!(resolver.syntax_terms.capacity(), 0);
            let mut reached_scan = false;
            let result = (|| -> Result<_, ResolveError> {
                if !bound {
                    resolver.retain_imported_interface_fact(
                        interface.as_ref(),
                        owner.exports(),
                        ImportedInterfaceAccess::PublicExport,
                        owner.module(),
                        entry.surface().span,
                    )?;
                }
                let selected = resolver.contextual_implementation_head(&name)?;
                let member = if selected == SyntaxTermOutcome::GenuineUnbound {
                    reached_scan = true;
                    resolver.unbound_implementation_member(expected_method.interface(), &name)?
                } else {
                    None
                };
                Ok((selected, member))
            })();
            (
                result,
                resolver.type_work.used(),
                resolver.syntax_terms.len(),
                resolver.syntax_terms.capacity(),
                resolver
                    .imported
                    .interface(expected_method.interface())
                    .is_some(),
                reached_scan,
            )
        };
        // An empty syntax-term map must pay the reached growth and rehash
        // charge before it reserves storage for the retained method.
        for prefix in [0, 17] {
            let mut short_map = HashMap::<(String, usize), ResolvedTermBinding>::new();
            let mut short = TypeWorkBudget::with_limit(prefix + 4);
            short.charge(prefix).unwrap();
            assert_eq!(
                Resolver::prepare_method_head_insertion(&mut short_map, &mut short, owner.span())
                    .unwrap_err()
                    .reason,
                ResolveReason::TypeResourceExhausted,
            );
            assert_eq!(short_map.capacity(), 0);
            for _ in 0..2 {
                let mut map = HashMap::<(String, usize), ResolvedTermBinding>::new();
                let mut exact = TypeWorkBudget::with_limit(prefix + 5);
                exact.charge(prefix).unwrap();
                Resolver::prepare_method_head_insertion(&mut map, &mut exact, owner.span())
                    .unwrap();
                assert_eq!(exact.used(), prefix + 5);
                assert!(map.capacity() > 0);
            }
        }
        for bound in [true, false] {
            let (result, total, entries, capacity, retained, scanned) =
                attempt_member(bound, usize::MAX, 0);
            if bound {
                assert_eq!(
                    result.unwrap(),
                    (SyntaxTermOutcome::BoundMethod(expected_method), None)
                );
                assert_eq!(entries, 1);
                assert!(capacity > 0 && retained);
                assert!(!scanned);
            } else {
                assert_eq!(
                    result.unwrap(),
                    (SyntaxTermOutcome::GenuineUnbound, Some(expected_method))
                );
                assert_eq!((entries, capacity), (0, 0));
                assert!(retained && scanned);
            }
            assert_eq!(expected_method.interface(), interface.id);
            for prefix in [0, 17] {
                let (short, _, entries, capacity, retained, scanned) =
                    attempt_member(bound, prefix + total - 1, prefix);
                assert_eq!(
                    short.unwrap_err().reason,
                    ResolveReason::TypeResourceExhausted
                );
                assert_eq!(entries, 0);
                if bound {
                    assert!(capacity > 0 && !scanned);
                } else {
                    assert!(retained && scanned);
                }
                for _ in 0..2 {
                    let (exact, used, entries, capacity, retained, scanned) =
                        attempt_member(bound, prefix + total, prefix);
                    assert_eq!(used, prefix + total);
                    if bound {
                        assert_eq!(
                            exact.unwrap(),
                            (SyntaxTermOutcome::BoundMethod(expected_method), None)
                        );
                        assert_eq!(entries, 1);
                        assert!(capacity > 0 && retained && !scanned);
                    } else {
                        assert_eq!(
                            exact.unwrap(),
                            (SyntaxTermOutcome::GenuineUnbound, Some(expected_method))
                        );
                        assert_eq!((entries, capacity), (0, 0));
                        assert!(retained && scanned);
                    }
                }
            }
        }
    }

    #[test]
    fn contextual_free_type_retention_preserves_authority_and_work_limits() {
        #[allow(clippy::too_many_arguments)] // Matches the existing transformer callback signature.
        fn unused_transformer(
            _: &crate::syntax::SelectedSyntax,
            _: &[crate::surface::SurfaceSyntaxCapture],
            _: crate::source::Span,
            _: &SurfaceName,
            _: usize,
            _: &[Option<usize>],
            _: &Arc<crate::syntax::ExpansionFrame>,
            _: &mut InterfaceConstraintBudget,
            _: Option<crate::syntax::QuoteExpansionLoan<'_>>,
        ) -> Result<(crate::syntax::ExpandedExpression, usize), crate::source::Span> {
            unreachable!("free type discovery does not invoke a transformer")
        }

        let fixture = ImportBudgetFixture::create(
            "import dependency (Layer)\nmain : Unit -> Int\nmain () = 42\n",
            "pub type Layer<A> = Layer(A)\n",
        );
        let graph = load_module_graph(&fixture.0.join("entry.ash"), &ModuleRoots::empty()).unwrap();
        let entry = graph.module(graph.entry()).unwrap();
        let checked = checked_import_dependencies(&graph)
            .into_iter()
            .map(Arc::new)
            .collect::<Vec<_>>();
        let owner_index = checked
            .iter()
            .position(|owner| {
                owner
                    .registry()
                    .nominals()
                    .iter()
                    .any(|n| n.spelling == "Layer")
            })
            .unwrap();
        let owner = &checked[owner_index];
        let nominal = owner
            .registry()
            .nominals()
            .iter()
            .find(|n| n.spelling == "Layer")
            .unwrap()
            .id;
        assert_eq!(
            owner.registry().nominal_parameters(nominal).unwrap()[0].kind,
            Kind::Type
        );
        let terms = checked
            .iter()
            .map(|owner| crate::syntax::SyntaxOwnerBindings::empty(owner.module()))
            .collect::<Vec<_>>();
        let frame = Arc::new(crate::syntax::ExpansionFrame {
            invocation: entry.surface().span,
            definition: owner.span(),
        });
        let combined = crate::syntax::MacroOrigin::combined(
            vec![crate::syntax::MacroOrigin::Source(owner.span())],
            Arc::clone(&frame),
        )
        .unwrap();
        let annotation = |name: &str| SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Named(SurfaceReference::Unqualified(SurfaceName {
                text: name.to_owned(),
                span: owner.span(),
                introduction: 1,
                introduced_at: Some(entry.surface().span),
                written: false,
                diagnostic: Some(Box::new(crate::syntax::DiagnosticLocation {
                    primary: combined.clone(),
                    related: vec![combined.clone(); 4],
                    frames: vec![Arc::clone(&frame); 3],
                    token_cause: false,
                    captured_expression: false,
                })),
            })),
            span: owner.span(),
        };
        let attempt = |limit, name: &str, malformed: bool, prefill: bool| {
            let mut transformer = unused_transformer;
            let mut expansion = crate::syntax::SyntaxExpansion::new(
                entry.source(),
                &[],
                &[],
                vec![crate::syntax::SyntaxOwner {
                    caller_quote_owner: None,
                    owner: Some(if malformed {
                        checked.len()
                    } else {
                        owner_index
                    }),
                    declaration: owner.span(),
                    import_span: entry.surface().span,
                }],
                None,
                None,
                &mut transformer,
            );
            let mut resolver =
                Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(limit));
            if prefill {
                let mut index = 0;
                loop {
                    resolver
                        .syntax_nominals
                        .insert((format!("ExistingNominal{index:04}"), 2), nominal);
                    index += 1;
                    if resolver.syntax_nominals.len() == resolver.syntax_nominals.capacity() {
                        break;
                    }
                }
            }
            resolver.syntax_inputs = Some(SyntaxInputs {
                uses: &[],
                owners: &checked,
                terms: &terms,
                advance_sites: &[],
            });
            resolver.syntax_expansion = Some(&mut expansion);
            let ty = annotation(name);
            let mut seen = HashMap::new();
            let mut output = Vec::new();
            let result = resolver.collect_free_type_names(
                &ty,
                &HashSet::new(),
                &mut seen,
                &mut output,
                true,
            );
            let installed = resolver.syntax_nominals.get(&(name.to_owned(), 1)).copied();
            let access = resolver.imported.nominal(nominal).map(|fact| fact.access);
            (
                result,
                resolver.type_work.used(),
                output.len(),
                installed,
                access,
            )
        };

        for prefill in [false, true] {
            let (measured, work, retained, installed, access) =
                attempt(TYPE_WORK_LIMIT, "Layer", false, prefill);
            assert!(measured.is_ok());
            assert_eq!(
                (retained, installed, access),
                (0, Some(nominal), Some(ImportedTypeAccess::Hidden))
            );
            let (short, _, retained, installed, access) =
                attempt(work - 1, "Layer", false, prefill);
            assert_eq!(
                short.unwrap_err().reason,
                ResolveReason::TypeResourceExhausted
            );
            assert_eq!((retained, installed, access), (0, None, None));
            let (exact, used, retained, installed, access) = attempt(work, "Layer", false, prefill);
            assert!(exact.is_ok());
            assert_eq!(
                (used, retained, installed, access),
                (work, 0, Some(nominal), Some(ImportedTypeAccess::Hidden))
            );
            let (retry, _, _, installed, _) = attempt(work, "Layer", false, prefill);
            assert!(retry.is_ok());
            assert_eq!(installed, Some(nominal));
        }

        let (free, _, retained, installed, _) = attempt(TYPE_WORK_LIMIT, "Free", false, false);
        assert!(free.is_ok());
        assert_eq!((retained, installed), (1, None));
        let (invalid, _, retained, installed, _) = attempt(TYPE_WORK_LIMIT, "Layer", true, false);
        assert_eq!(invalid.unwrap_err().reason, ResolveReason::InternalState);
        assert_eq!((retained, installed), (0, None));
    }

    #[test]
    fn constructor_tuple_payloads_charge_the_synthesized_wrapper_exactly() {
        // One nominal record, one constructor record, one prepared group
        // and two scope cells, two field slots, one Tuple node, and two Int
        // nodes: 1 + 1 + 1 + 2 + 2 + 1 + 2 = 10.
        const PREPARED_SCOPE_WORK: usize = 1 + 2;
        const EXACT_WORK: usize = 1 + 1 + PREPARED_SCOPE_WORK + 2 + 1 + 2;
        let source = SourceFile::new(
            "constructor-tuple-budget.ash",
            "type Pair =\nPair(Int, Int)\n",
        )
        .expect("the budget fixture should fit");
        let tree = parse(lex(&source).expect("the fixture should lex"));
        let module = project_module(&source, &tree).expect("the fixture should project");
        let second_field_span = module.type_declarations[0].constructors[0].fields[1].span;

        let mut exact = Resolver::new(ModuleId::new(0));
        exact
            .type_work
            .charge(TYPE_WORK_LIMIT - EXACT_WORK)
            .expect("the fixture leaves every named provenance and payload term");
        let (registry, _) = exact
            .resolve_registry(&module.type_declarations)
            .expect("the exact constructor payload allowance should fit");
        assert_eq!(
            registry.constructors()[0].payload,
            Some(Type::Tuple(vec![Type::Int, Type::Int].into_boxed_slice()))
        );
        assert_eq!(exact.type_work.charge(1), Err(()));

        let mut short = Resolver::new(ModuleId::new(0));
        short
            .type_work
            .charge(TYPE_WORK_LIMIT - (EXACT_WORK - 1))
            .expect("the fixture leaves one cell fewer than the complete transaction");
        let error = short
            .resolve_registry(&module.type_declarations)
            .expect_err("the second field must consume the remaining budget");
        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(error.primary.span().range(), second_field_span.range());
    }

    #[test]
    fn wide_constructor_provenance_is_exact_atomic_and_stack_safe() {
        const WIDTH: usize = 32_768;
        // One nominal record, one constructor record, one prepared group and
        // two scope cells, WIDTH field slots, one Tuple wrapper, and WIDTH
        // field Type nodes.
        const PREPARED_SCOPE_WORK: usize = 1 + 2;
        const EXACT_WORK: usize = 2 * WIDTH + 3 + PREPARED_SCOPE_WORK;
        std::thread::Builder::new()
            .name("wide-constructor-provenance".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let fields = std::iter::repeat_n("Int", WIDTH)
                    .collect::<Vec<_>>()
                    .join(", ");
                let text = format!("type Wide =\nWide({fields})\n");
                let source = SourceFile::new("wide-constructor-provenance.ash", &text)
                    .expect("the wide provenance fixture should fit");
                let tree = parse(lex(&source).expect("the wide fixture should lex"));
                let module = project_module(&source, &tree)
                    .expect("the wide fixture should project iteratively");

                for limit in [0, 1, EXACT_WORK - 1] {
                    let mut resolver = Resolver::with_type_work(
                        ModuleId::new(0),
                        TypeWorkBudget::with_limit(limit),
                    );
                    let failure = resolver
                        .resolve_registry(&module.type_declarations)
                        .expect_err("every named one-short transaction must reject atomically");
                    assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
                }

                let mut resolver = Resolver::with_type_work(
                    ModuleId::new(0),
                    TypeWorkBudget::with_limit(EXACT_WORK),
                );
                let (registry, provenance) = resolver
                    .resolve_registry(&module.type_declarations)
                    .expect("the published wide provenance formula should fit exactly");
                assert_eq!(resolver.type_work.used(), EXACT_WORK);
                assert_eq!(provenance.len(), 1);
                assert_eq!(provenance[0].len(), 1);
                assert_eq!(provenance[0][0].fields.len(), WIDTH);
                let Some(Type::Tuple(elements)) = &registry.constructors()[0].payload else {
                    panic!("the wide constructor should retain its synthetic Tuple root");
                };
                assert_eq!(elements.len(), WIDTH);
                drop(provenance);
                drop(registry);
            })
            .expect("the wide provenance thread should start")
            .join()
            .expect("wide success, rejection, and teardown should fit 256 KiB");
    }

    #[test]
    fn declaration_order_retention_is_exact_atomic_and_stack_safe() {
        const DECLARATIONS: usize = 32_768;
        std::thread::Builder::new()
            .name("wide-declaration-order-retention".into())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("wide-declaration-order.ash", "x")
                    .expect("the declaration-order fixture should fit");
                let span = source
                    .span(ByteRange::new(0, 1).expect("the range is ordered"))
                    .expect("the range belongs to the fixture");
                let order = (0..DECLARATIONS)
                    .map(SurfaceDeclarationIndex::Global)
                    .collect::<Vec<_>>();

                let mut short = TypeWorkBudget::with_limit(DECLARATIONS - 1);
                let failure = retain_declaration_order(&order, span, &mut short)
                    .expect_err("one missing record unit must publish no order");
                assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
                assert_eq!(short.used(), 0);

                let mut exact = TypeWorkBudget::with_limit(DECLARATIONS);
                let retained = retain_declaration_order(&order, span, &mut exact)
                    .expect("one unit per declaration-order record should fit exactly");
                assert_eq!(exact.used(), DECLARATIONS);
                assert_eq!(retained.len(), DECLARATIONS);
                assert_eq!(
                    retained.last(),
                    Some(&crate::resolved::ResolvedDeclarationIndex::Global(
                        DECLARATIONS - 1,
                    ))
                );
            })
            .expect("the declaration-order thread should start")
            .join()
            .expect("order success, failure, and teardown should fit 256 KiB");
    }

    #[test]
    fn wide_tuple_resolution_keeps_pending_type_work_constant_width() {
        const WIDTH: usize = 4_096;

        let source =
            SourceFile::new("wide-tuple-budget.ash", "Int").expect("the budget fixture should fit");
        let span = source
            .span(ByteRange::new(0, 3).expect("the range is ordered"))
            .expect("the range belongs to the fixture");
        let int = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Int,
            span,
        };
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Tuple(vec![int; WIDTH]),
            span,
        };
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver
            .type_work
            .charge(TYPE_WORK_LIMIT - 1)
            .expect("the fixture leaves one unit for the tuple root");

        let error = resolver
            .resolve_type(&annotation)
            .expect_err("the first tuple field exceeds the remaining budget");

        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert!(
            resolver.max_type_pending_tasks <= 3,
            "wide tuples retained {} pending resolver tasks",
            resolver.max_type_pending_tasks
        );
    }

    #[test]
    fn wide_nominal_application_resolution_keeps_pending_type_work_constant_width() {
        const WIDTH: usize = 4_096;

        let source = SourceFile::new("wide-application-budget.ash", "Wide<Int>")
            .expect("the budget fixture should fit");
        let full_span = source
            .span(ByteRange::new(0, 9).expect("the range is ordered"))
            .expect("the range belongs to the fixture");
        let constructor_span = source
            .span(ByteRange::new(0, 4).expect("the range is ordered"))
            .expect("the range belongs to the fixture");
        let argument_span = source
            .span(ByteRange::new(5, 8).expect("the range is ordered"))
            .expect("the range belongs to the fixture");
        let owner = NominalTypeId::new(source.id(), 0);
        let argument = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Int,
            span: argument_span,
        };
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Application {
                constructor: SurfaceReference::Unqualified(SurfaceName {
                    text: "Wide".to_owned(),
                    span: constructor_span,
                    introduction: 0,
                    introduced_at: None,
                    written: true,
                    diagnostic: None,
                }),
                arguments: vec![argument; WIDTH],
            },
            span: full_span,
        };
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver.type_names.insert("Wide".to_owned(), owner);
        resolver.nominal_parameter_counts.insert(owner, WIDTH);
        resolver
            .type_work
            .charge(TYPE_WORK_LIMIT - 2)
            .expect("the fixture funds the application root and owner-head lookup");

        let error = resolver
            .resolve_type(&annotation)
            .expect_err("the first nominal argument exceeds the remaining budget");

        assert_eq!(error.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(error.primary.span(), argument_span);
        assert!(
            resolver.max_type_pending_tasks <= 3,
            "wide applications retained {} pending resolver tasks",
            resolver.max_type_pending_tasks
        );
    }

    #[test]
    fn nominal_application_provenance_records_each_unary_fold_exactly() {
        let source = SourceFile::new("application-provenance.ash", "Pair<Int, Bool>")
            .expect("the provenance fixture should fit");
        let span = |start, end| {
            source
                .span(ByteRange::new(start, end).expect("the range is ordered"))
                .expect("the range belongs to the fixture")
        };
        let full_span = span(0, 15);
        let constructor_span = span(0, 4);
        let first_span = span(5, 8);
        let second_span = span(10, 14);
        let owner = NominalTypeId::new(source.id(), 0);
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Application {
                constructor: SurfaceReference::Unqualified(SurfaceName {
                    text: "Pair".to_owned(),
                    span: constructor_span,
                    introduction: 0,
                    introduced_at: None,
                    written: true,
                    diagnostic: None,
                }),
                arguments: vec![
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Int,
                        span: first_span,
                    },
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Bool,
                        span: second_span,
                    },
                ],
            },
            span: full_span,
        };
        let mut resolver = Resolver::new(ModuleId::new(0));
        resolver.type_names.insert("Pair".to_owned(), owner);
        resolver.nominal_parameter_counts.insert(owner, 2);

        let resolved = resolver
            .resolve_type(&annotation)
            .expect("the saturated application should resolve");

        let Type::Application(second_function, second_argument) = &resolved.ty else {
            panic!("the second source argument should be the outer unary application")
        };
        assert_eq!(second_argument.as_ref(), &Type::Bool);
        let Type::Application(first_function, first_argument) = second_function.as_ref() else {
            panic!("the first source argument should be the inner unary application")
        };
        assert_eq!(first_function.as_ref(), &Type::Nominal(owner));
        assert_eq!(first_argument.as_ref(), &Type::Int);

        let nodes = resolved.provenance.nodes();
        assert_eq!(nodes.len(), 5);
        assert_eq!(resolved.provenance.root(), 4);
        assert_eq!(nodes[0], ResolvedTypeProvenanceNode::Fact(first_span));
        assert_eq!(nodes[1], ResolvedTypeProvenanceNode::Fact(second_span));
        assert_eq!(nodes[2], ResolvedTypeProvenanceNode::Fact(constructor_span));
        assert_eq!(
            nodes[3],
            ResolvedTypeProvenanceNode::Application {
                span: full_span,
                function: 2,
                argument: 0,
                argument_span: first_span,
            }
        );
        assert_eq!(
            nodes[4],
            ResolvedTypeProvenanceNode::Application {
                span: full_span,
                function: 3,
                argument: 1,
                argument_span: second_span,
            }
        );
        crate::types::discard_type_iteratively(resolved.ty);
    }

    #[test]
    fn nominal_application_retention_is_exact_and_transactional_per_source_argument() {
        const ARGUMENTS: usize = 3;
        // Root and owner-head lookup, then argument visits and retained folds.
        const EXACT_WORK: usize = 2 + 2 * ARGUMENTS;

        let source = SourceFile::new("application-retention.ash", "Triple<Int, Bool, Unit>")
            .expect("the retention fixture should fit");
        let span = |start, end| {
            source
                .span(ByteRange::new(start, end).expect("the range is ordered"))
                .expect("the range belongs to the fixture")
        };
        let full_span = span(0, 23);
        let constructor_span = span(0, 6);
        let owner = NominalTypeId::new(source.id(), 0);
        let annotation = SurfaceType {
            diagnostic: None,
            kind: SurfaceTypeKind::Application {
                constructor: SurfaceReference::Unqualified(SurfaceName {
                    text: "Triple".to_owned(),
                    span: constructor_span,
                    introduction: 0,
                    introduced_at: None,
                    written: true,
                    diagnostic: None,
                }),
                arguments: vec![
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Int,
                        span: span(7, 10),
                    },
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Bool,
                        span: span(12, 16),
                    },
                    SurfaceType {
                        diagnostic: None,
                        kind: SurfaceTypeKind::Unit,
                        span: span(18, 22),
                    },
                ],
            },
            span: full_span,
        };
        let resolver = |limit| {
            let mut resolver =
                Resolver::with_type_work(ModuleId::new(0), TypeWorkBudget::with_limit(limit));
            resolver.type_names.insert("Triple".to_owned(), owner);
            resolver.nominal_parameter_counts.insert(owner, ARGUMENTS);
            resolver
        };

        let mut short = resolver(EXACT_WORK - 1);
        let failure = short
            .resolve_type(&annotation)
            .expect_err("one missing fold-retention unit must reject the whole application");
        assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);
        assert_eq!(failure.primary.span(), full_span);
        assert_eq!(
            failure.primary.message(),
            "source type resolution exceeded its work budget"
        );
        assert_eq!(short.type_work.used(), 2 + ARGUMENTS);

        let mut exact = resolver(EXACT_WORK);
        let resolved = exact
            .resolve_type(&annotation)
            .expect("one retained unary node per source argument should fit exactly");
        assert_eq!(exact.type_work.used(), EXACT_WORK);
        assert_eq!(exact.type_work.charge(1), Err(()));
        assert_eq!(
            resolved
                .provenance
                .nodes()
                .iter()
                .filter(|node| matches!(node, ResolvedTypeProvenanceNode::Application { .. }))
                .count(),
            ARGUMENTS
        );
        crate::types::discard_type_iteratively(resolved.ty);
    }

    #[test]
    fn late_sibling_failure_discards_a_wide_application_on_a_small_stack() {
        const WIDTH: usize = 32_768;

        std::thread::Builder::new()
            .name("resolver-late-sibling-disposal".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("late-sibling.ash", "Wide<Int>, Missing")
                    .expect("the disposal fixture should fit");
                let span = |start, end| {
                    source
                        .span(ByteRange::new(start, end).expect("the range is ordered"))
                        .expect("the range belongs to the fixture")
                };
                let wide_span = span(0, 9);
                let constructor_span = span(0, 4);
                let argument_span = span(5, 8);
                let missing_span = span(11, 18);
                let owner = NominalTypeId::new(source.id(), 0);
                let annotation = SurfaceType {
                    diagnostic: None,
                    kind: SurfaceTypeKind::Tuple(vec![
                        SurfaceType {
                            diagnostic: None,
                            kind: SurfaceTypeKind::Application {
                                constructor: SurfaceReference::Unqualified(SurfaceName {
                                    text: "Wide".to_owned(),
                                    span: constructor_span,
                                    introduction: 0,
                                    introduced_at: None,
                                    written: true,
                                    diagnostic: None,
                                }),
                                arguments: vec![
                                    SurfaceType {
                                        diagnostic: None,
                                        kind: SurfaceTypeKind::Int,
                                        span: argument_span,
                                    };
                                    WIDTH
                                ],
                            },
                            span: wide_span,
                        },
                        SurfaceType {
                            diagnostic: None,
                            kind: SurfaceTypeKind::Named(SurfaceReference::Unqualified(
                                SurfaceName {
                                    text: "Missing".to_owned(),
                                    span: missing_span,
                                    introduction: 0,
                                    introduced_at: None,
                                    written: true,
                                    diagnostic: None,
                                },
                            )),
                            span: missing_span,
                        },
                    ]),
                    span: span(0, 18),
                };
                let mut resolver = Resolver::new(ModuleId::new(0));
                resolver.type_names.insert("Wide".to_owned(), owner);
                resolver.nominal_parameter_counts.insert(owner, WIDTH);

                let error = resolver
                    .resolve_type(&annotation)
                    .expect_err("the later unknown sibling should reject resolution");
                assert_eq!(error.reason, ResolveReason::UnknownType);
                assert_eq!(error.primary.span(), missing_span);
            })
            .expect("the disposal thread should start")
            .join()
            .expect("late resolver failure should dispose completed types iteratively");
    }

    #[test]
    fn source_effect_row_rebuild_is_exact_retryable_and_stack_safe() {
        const DEPTH: usize = 16_384;
        std::thread::Builder::new()
            .name("source-effect-row-rebuild".to_owned())
            .stack_size(256 * 1024)
            .spawn(|| {
                let source = SourceFile::new("source-effect-row.ash", "{State<Int>}")
                    .expect("the row fixture should fit");
                let span = source
                    .span(ByteRange::new(0, 12).expect("the row range is ordered"))
                    .expect("the row span should fit");
                let effect = EffectId::new(ModuleId::new(41), 0);
                let fixture = |reverse| {
                    let nested = |leaf| {
                        let mut argument = leaf;
                        for _ in 0..DEPTH {
                            argument = Type::function(Type::Unit, argument);
                        }
                        argument
                    };
                    let integer = (
                        EffectInstance::new(effect, vec![nested(Type::Int)].into_boxed_slice()),
                        span,
                        vec![17].into_boxed_slice(),
                    );
                    let boolean = (
                        EffectInstance::new(effect, vec![nested(Type::Bool)].into_boxed_slice()),
                        span,
                        vec![29].into_boxed_slice(),
                    );
                    if reverse {
                        vec![boolean, integer]
                    } else {
                        vec![integer, boolean]
                    }
                };

                let mut measured = TypeWorkBudget::unbounded();
                let (row, roots) = build_source_effect_row_with_provenance(
                    fixture(false),
                    None,
                    span,
                    &mut measured,
                )
                .expect("the unbounded measurement should rebuild the row and provenance");
                let exact_work = measured.used();
                let expected_roots = roots.into_vec();
                drop(row);

                let mut one_short = TypeWorkBudget::with_limit(exact_work - 1);
                let failure = build_source_effect_row_with_provenance(
                    fixture(false),
                    None,
                    span,
                    &mut one_short,
                )
                .expect_err("one missing unit must publish no partial row or provenance");
                assert_eq!(failure.reason, ResolveReason::TypeResourceExhausted);

                let mut exact = TypeWorkBudget::with_limit(exact_work);
                let (row, roots) =
                    build_source_effect_row_with_provenance(fixture(true), None, span, &mut exact)
                        .expect(
                            "a fresh exact retry should publish the complete row and provenance",
                        );
                assert_eq!(exact.used(), exact_work);
                assert_eq!(row.known().len(), 2);
                assert_eq!(roots.as_ref(), expected_roots);
                drop(row);
            })
            .expect("the row owner test should start")
            .join()
            .expect("success, rejection, retry, and teardown should fit a small stack");
    }
}

#[cfg(test)]
mod duplicate_origin_tests;
