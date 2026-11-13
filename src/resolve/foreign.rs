//! Native symbols use the ordinary source effect operation path.
use super::{
    DependencyExports, ResolveContext, ResolveError, ResolveReason, ResolvedDeclarations, Resolver,
    error, prepay_diagnostic_location,
};
use crate::{
    diagnostic::{Diagnostic, SourceLabel},
    foreign::{
        checked_source::{ForeignBindingContext, NativeLibraryId, bind_foreign_symbol},
        source_contract::{PreparedForeignLibrary, prepare_foreign_library_with_budget},
    },
    source::Span,
    surface::{
        SurfaceEffectDeclaration, SurfaceForeignMember, SurfaceForeignSymbol, SurfaceModule,
        SurfaceName, SurfaceType, SurfaceTypeParameter,
    },
};
use std::{collections::HashMap, ops::Range, sync::Arc};
pub(super) struct PreparedLibrarySource {
    pub(super) prepared: Arc<PreparedForeignLibrary>,
    effects: Range<usize>,
}
#[derive(Clone, Copy)]
pub(crate) enum EffectSource<'a> {
    Ordinary(&'a SurfaceEffectDeclaration),
    Foreign {
        public: bool,
        symbol: &'a SurfaceForeignSymbol,
    },
}

#[derive(Clone, Copy)]
pub(super) struct OperationSource<'a> {
    pub(super) spelling: &'a str,
    pub(super) name: &'a SurfaceName,
    pub(super) annotation: &'a SurfaceType,
    pub(super) span: Span,
}

impl EffectSource<'_> {
    pub(super) fn name(&self) -> &SurfaceName {
        match self {
            Self::Ordinary(source) => &source.name,
            Self::Foreign { symbol, .. } => &symbol.name,
        }
    }

    pub(super) fn parameters(&self) -> &[SurfaceTypeParameter] {
        match self {
            Self::Ordinary(source) => &source.parameters,
            Self::Foreign { symbol, .. } => symbol.type_parameters.as_deref().unwrap_or(&[]),
        }
    }

    pub(super) fn public(&self) -> bool {
        match self {
            Self::Ordinary(source) => source.public,
            Self::Foreign { public, .. } => *public,
        }
    }

    pub(super) fn span(&self) -> Span {
        match self {
            Self::Ordinary(source) => source.span,
            Self::Foreign { symbol, .. } => symbol.span,
        }
    }

    pub(super) fn origin_span(&self) -> Span {
        match self {
            Self::Ordinary(source) => source.name.span,
            Self::Foreign { symbol, .. } => symbol.span,
        }
    }

    pub(super) fn operation_count(&self) -> usize {
        match self {
            Self::Ordinary(source) => source.operations.len(),
            Self::Foreign { .. } => 1,
        }
    }

    pub(super) fn operation(&self, index: usize) -> Option<OperationSource<'_>> {
        match self {
            Self::Ordinary(source) => {
                source
                    .operations
                    .get(index)
                    .map(|operation| OperationSource {
                        spelling: &operation.name.text,
                        name: &operation.name,
                        annotation: &operation.annotation,
                        span: operation.span,
                    })
            }
            Self::Foreign { symbol, .. } if index == 0 => Some(OperationSource {
                spelling: "call",
                name: &symbol.name,
                annotation: &symbol.ty,
                span: symbol.span,
            }),
            Self::Foreign { .. } => None,
        }
    }
}

impl Resolver<'_, '_> {
    pub(super) fn validate_source_foreign_members(
        &mut self,
        surface: &SurfaceModule,
    ) -> Result<(), ResolveError> {
        let mut names = HashMap::new();
        for library in &surface.foreign_libraries {
            for member in &library.members {
                if let SurfaceForeignMember::Symbol(symbol) = member {
                    super::validate_explicit_type_parameters(symbol.type_parameters.as_deref())?;
                    for parameter in symbol.type_parameters.as_deref().unwrap_or(&[]) {
                        self.type_work.charge(1).map_err(|()| {
                            error(
                                ResolveReason::TypeResourceExhausted,
                                parameter.span,
                                "foreign Scope parameter work exhausted",
                            )
                        })?;
                        if !parameter.kind.as_ref().is_some_and(|kind| {
                            matches!(kind.kind, crate::surface::SurfaceKindKind::Scope)
                        }) {
                            return Err(error(
                                ResolveReason::ForeignContract,
                                parameter.span,
                                "a native symbol parameter must have explicit Scope kind",
                            ));
                        }
                    }
                    self.type_work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign member work exhausted",
                        )
                    })?;
                    if names
                        .insert(symbol.name.text.as_str(), symbol.span)
                        .is_some()
                        || surface
                            .effects
                            .iter()
                            .any(|effect| effect.name.text == symbol.name.text)
                    {
                        return Err(error(
                            ResolveReason::DuplicateEffect,
                            symbol.span,
                            "duplicate foreign operation name",
                        ));
                    }
                }
            }
        }
        Ok(())
    }
    pub(super) fn prepare_source_foreign(
        &mut self,
        surface: &SurfaceModule,
    ) -> Result<Vec<PreparedLibrarySource>, ResolveError> {
        let mut result = Vec::new();
        result
            .try_reserve_exact(surface.foreign_libraries.len())
            .map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "foreign declaration storage exhausted",
                )
            })?;
        for library in &surface.foreign_libraries {
            let prepared = match prepare_foreign_library_with_budget(
                self.module,
                library,
                &mut self.type_work,
            ) {
                Ok(prepared) => prepared,
                Err(failure) => {
                    if let Some(cause) = failure.diagnostic_cause() {
                        prepay_diagnostic_location(
                            &mut self.type_work,
                            library.name.diagnostic.as_deref(),
                            failure.span(),
                        )?;
                        let label = SourceLabel::new(failure.span(), failure.to_string())
                            .with_location_preserving_span(library.name.diagnostic.as_deref());
                        return Err(ResolveError::new(
                            Diagnostic::new(ResolveReason::ForeignContract, label),
                            Some(ResolveContext::ForeignContract(cause)),
                        ));
                    }
                    return Err(error(
                        if failure.is_resource_exhaustion() {
                            ResolveReason::TypeResourceExhausted
                        } else {
                            ResolveReason::ForeignContract
                        },
                        failure.span(),
                        &failure.to_string(),
                    ));
                }
            };
            let start = surface
                .effects
                .iter()
                .filter(|effect| effect.span.range().start() < library.span.range().start())
                .count()
                + result
                    .iter()
                    .map(|p: &PreparedLibrarySource| p.prepared.symbols().len())
                    .sum::<usize>();
            let end = start.checked_add(prepared.symbols().len()).ok_or_else(|| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    library.span,
                    "foreign operation count overflow",
                )
            })?;
            result.push(PreparedLibrarySource {
                prepared: Arc::new(prepared),
                effects: start..end,
            });
        }
        Ok(result)
    }
    pub(super) fn bind_source_foreign(
        &mut self,
        surface: &SurfaceModule,
        prepared: &[PreparedLibrarySource],
        declarations: &mut ResolvedDeclarations,
        _dependencies: &[DependencyExports<'_>],
    ) -> Result<(), ResolveError> {
        self.type_work.charge(prepared.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "foreign symbol inventory classification exceeded its work budget",
            )
        })?;
        if prepared.iter().all(|library| library.effects.is_empty()) {
            return Ok(());
        }
        let checking_registry = declarations
            .registry
            .checker_view(&self.imported, &mut self.type_work)
            .map_err(|failure| {
                let reason = match failure {
                    crate::resolved::ResolvedBuildFailure::TypeResource => {
                        ResolveReason::TypeResourceExhausted
                    }
                    crate::resolved::ResolvedBuildFailure::ConstraintResource => {
                        ResolveReason::ConstraintResourceExhausted
                    }
                    _ => ResolveReason::InternalState,
                };
                error(
                    reason,
                    surface.span,
                    "foreign checking registry could not be prepared",
                )
            })?;
        let mut symbols = Vec::new();
        for (ordinal, library) in prepared.iter().enumerate() {
            let ordinal = u32::try_from(ordinal).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "foreign library count overflow",
                )
            })?;
            for (index, effect_index) in library.effects.clone().enumerate() {
                let effect = declarations.effects.get(effect_index).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        surface.span,
                        "missing foreign effect",
                    )
                })?;
                let symbol = bind_foreign_symbol(
                    NativeLibraryId::new(self.module, ordinal),
                    Arc::clone(&library.prepared),
                    index,
                    effect,
                    &ForeignBindingContext::new(&checking_registry),
                    &mut self.type_work,
                )
                .map_err(|failure| {
                    if matches!(failure.reason(),
                        crate::foreign::checked_source::ForeignAdmissionReason::WorkExhausted
                        | crate::foreign::checked_source::ForeignAdmissionReason::StorageRefused)
                    {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            failure.span(),
                            "foreign symbol binding exceeded its work budget",
                        )
                    } else {
                        error(
                            ResolveReason::ForeignContract,
                            failure.span(),
                            &failure.to_string(),
                        )
                    }
                })?;
                symbols.try_reserve(1).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "foreign symbol storage exhausted",
                    )
                })?;
                symbols.push((effect_index, Arc::new(symbol)));
            }
        }
        let registry = Arc::get_mut(&mut declarations.registry).ok_or_else(|| {
            error(
                ResolveReason::InternalState,
                surface.span,
                "foreign registry is shared before publication",
            )
        })?;
        for (index, symbol) in symbols {
            declarations.effects[index].native_contract = Some(Arc::clone(&symbol));
            registry
                .retain_native_symbol(symbol, &mut self.type_work)
                .map_err(|failure| {
                    let reason = match failure {
                        crate::resolved::ResolvedBuildFailure::TypeResource => {
                            ResolveReason::TypeResourceExhausted
                        }
                        crate::resolved::ResolvedBuildFailure::ConstraintResource => {
                            ResolveReason::ConstraintResourceExhausted
                        }
                        _ => ResolveReason::InternalState,
                    };
                    error(reason, surface.span, "could not retain foreign operation")
                })?;
        }
        Ok(())
    }
    pub(super) fn effect_sources<'a>(
        &mut self,
        surface: &'a SurfaceModule,
    ) -> Result<Vec<EffectSource<'a>>, ResolveError> {
        let mut sources = Vec::new();
        self.type_work.charge(surface.effects.len()).map_err(|()| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "effect source view preparation exceeded its work budget",
            )
        })?;
        sources.try_reserve(surface.effects.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "effect source view storage could not be reserved",
            )
        })?;
        if surface.foreign_libraries.is_empty() {
            sources.extend(surface.effects.iter().map(EffectSource::Ordinary));
            return Ok(sources);
        }
        let mut next_ordinary = 0;
        for library in &surface.foreign_libraries {
            while surface
                .effects
                .get(next_ordinary)
                .is_some_and(|effect| effect.span.range().start() < library.span.range().start())
            {
                sources.try_reserve(1).map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "effect source view storage could not be reserved",
                    )
                })?;
                sources.push(EffectSource::Ordinary(&surface.effects[next_ordinary]));
                next_ordinary += 1;
            }
            for member in &library.members {
                self.type_work.charge(1).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        library.span,
                        "foreign effect source views exceeded their work budget",
                    )
                })?;
                if let SurfaceForeignMember::Symbol(symbol) = member {
                    sources.try_reserve(1).map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign effect source view storage could not be reserved",
                        )
                    })?;
                    sources.push(EffectSource::Foreign {
                        public: library.public,
                        symbol,
                    });
                }
            }
        }
        let remaining = &surface.effects[next_ordinary..];
        sources.try_reserve(remaining.len()).map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "effect source view storage could not be reserved",
            )
        })?;
        sources.extend(remaining.iter().map(EffectSource::Ordinary));
        Ok(sources)
    }
}

/// Expands passive libraries into their ordinary effect declarations while
/// retaining all ordinary declaration indices and source ordering.
pub(super) fn retain_module_declaration_order(
    surface: &SurfaceModule,
    prepared: &[PreparedLibrarySource],
    work: &mut crate::types::TypeWorkBudget,
) -> Result<Vec<crate::resolved::ResolvedDeclarationIndex>, ResolveError> {
    use crate::resolved::ResolvedDeclarationIndex;
    use crate::surface::SurfaceDeclarationIndex;
    if prepared.is_empty() {
        return super::retain_declaration_order(&surface.declaration_order, surface.span, work);
    }
    let mut result = Vec::new();
    let mut next_library = 0;
    let mut next_ordinary = 0;
    let mut next_effect = 0;
    let mut next_global = 0;
    for declaration in &surface.declaration_order {
        if let SurfaceDeclarationIndex::ForeignLibrary(index) = *declaration {
            work.charge(1).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "foreign declaration-order work exhausted",
                )
            })?;
            if index != next_library {
                return Err(error(
                    ResolveReason::InternalState,
                    surface.span,
                    "foreign declaration order repeats, skips or reorders a library",
                ));
            }
            let library = prepared.get(index).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    surface.span,
                    "foreign declaration index is invalid",
                )
            })?;
            if library.effects.start != next_effect {
                return Err(error(
                    ResolveReason::InternalState,
                    surface.span,
                    "foreign effect range disagrees with declaration order",
                ));
            }
            work.charge(library.effects.len().saturating_mul(2))
                .map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "foreign declaration-order work exhausted",
                    )
                })?;
            result
                .try_reserve(library.effects.len().saturating_mul(2))
                .map_err(|_| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "foreign declaration-order storage exhausted",
                    )
                })?;
            let source = surface.foreign_libraries.get(index).ok_or_else(|| {
                error(
                    ResolveReason::InternalState,
                    surface.span,
                    "missing foreign library order source",
                )
            })?;
            let mut effects = library.effects.clone();
            work.charge(source.members.len()).map_err(|()| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    source.span,
                    "foreign callable order work exhausted",
                )
            })?;
            for member in &source.members {
                let SurfaceForeignMember::Symbol(symbol) = member else {
                    continue;
                };
                let effect = effects.next().ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        symbol.span,
                        "foreign symbol order exceeds its effect range",
                    )
                })?;
                result.push(ResolvedDeclarationIndex::Effect(effect));
                if symbol.callable.is_some() {
                    work.charge(1).map_err(|()| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign callable order work exhausted",
                        )
                    })?;
                    result.try_reserve(1).map_err(|_| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign callable order storage exhausted",
                        )
                    })?;
                    result.push(ResolvedDeclarationIndex::Global(next_global));
                    next_global = next_global.checked_add(1).ok_or_else(|| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign callable count overflow",
                        )
                    })?;
                }
            }
            if effects.next().is_some() {
                return Err(error(
                    ResolveReason::InternalState,
                    source.span,
                    "foreign effect range exceeds authored symbols",
                ));
            }
            next_effect = library.effects.end;
            next_library += 1;
        } else {
            let mut ordinary = super::retain_declaration_order(
                std::slice::from_ref(declaration),
                surface.span,
                work,
            )?;
            if let SurfaceDeclarationIndex::Global(_) = *declaration {
                ordinary[0] = ResolvedDeclarationIndex::Global(next_global);
                next_global = next_global.checked_add(1).ok_or_else(|| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        surface.span,
                        "source global count overflow",
                    )
                })?;
            }
            if let SurfaceDeclarationIndex::Effect(index) = *declaration {
                if index != next_ordinary || index >= surface.effects.len() {
                    return Err(error(
                        ResolveReason::InternalState,
                        surface.span,
                        "ordinary effect order repeats, skips or reorders a declaration",
                    ));
                }
                ordinary[0] = ResolvedDeclarationIndex::Effect(next_effect);
                next_ordinary += 1;
                next_effect += 1;
            }
            result.try_reserve(1).map_err(|_| {
                error(
                    ResolveReason::TypeResourceExhausted,
                    surface.span,
                    "declaration-order storage exhausted",
                )
            })?;
            result.extend(ordinary);
        }
    }
    if next_ordinary != surface.effects.len() || next_library != prepared.len() {
        return Err(error(
            ResolveReason::InternalState,
            surface.span,
            "declaration order omits an effect or library",
        ));
    }
    Ok(result)
}

/// Globals remain in the same authored order as the declaration-index stream.
/// Source indices name the ordinary input slots; native callables occupy the
/// symbol slots without changing any already allocated binder identity.
pub(super) fn order_definitions(
    surface: &SurfaceModule,
    definitions: &mut super::ResolvedDefinitionBuffer,
    work: &mut crate::types::TypeWorkBudget,
) -> Result<(), ResolveError> {
    struct Pending(Vec<Option<crate::resolved::ResolvedDefinition>>);
    impl Drop for Pending {
        fn drop(&mut self) {
            for definition in self.0.iter_mut().filter_map(Option::take) {
                crate::resolved::discard_resolved_definition_iteratively(definition);
            }
        }
    }
    if surface.foreign_libraries.is_empty() {
        return Ok(());
    }
    work.charge(
        definitions
            .0
            .len()
            .saturating_add(surface.declaration_order.len()),
    )
    .map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            surface.span,
            "global ordering work exhausted",
        )
    })?;
    let mut pending = Pending(Vec::new());
    pending
        .0
        .try_reserve_exact(definitions.0.len())
        .map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "global ordering storage exhausted",
            )
        })?;
    let mut ordered = super::ResolvedDefinitionBuffer(Vec::new());
    ordered
        .0
        .try_reserve_exact(definitions.0.len())
        .map_err(|_| {
            error(
                ResolveReason::TypeResourceExhausted,
                surface.span,
                "global ordering output storage exhausted",
            )
        })?;
    pending.0.extend(definitions.0.drain(..).map(Some));
    let mut next_callable = surface.definitions.len();
    for declaration in &surface.declaration_order {
        match *declaration {
            crate::surface::SurfaceDeclarationIndex::Global(index) => {
                let definition =
                    pending
                        .0
                        .get_mut(index)
                        .and_then(Option::take)
                        .ok_or_else(|| {
                            error(
                                ResolveReason::InternalState,
                                surface.span,
                                "source global order repeats or omits a slot",
                            )
                        })?;
                ordered.0.push(definition);
            }
            crate::surface::SurfaceDeclarationIndex::ForeignLibrary(index) => {
                let library = surface.foreign_libraries.get(index).ok_or_else(|| {
                    error(
                        ResolveReason::InternalState,
                        surface.span,
                        "foreign library order source is missing",
                    )
                })?;
                work.charge(library.members.len()).map_err(|()| {
                    error(
                        ResolveReason::TypeResourceExhausted,
                        library.span,
                        "foreign callable ordering work exhausted",
                    )
                })?;
                for member in &library.members {
                    let SurfaceForeignMember::Symbol(symbol) = member else {
                        continue;
                    };
                    if symbol.callable.is_none() {
                        continue;
                    }
                    let definition = pending
                        .0
                        .get_mut(next_callable)
                        .and_then(Option::take)
                        .ok_or_else(|| {
                            error(
                                ResolveReason::InternalState,
                                symbol.span,
                                "foreign callable order repeats or omits a slot",
                            )
                        })?;
                    ordered.0.push(definition);
                    next_callable = next_callable.checked_add(1).ok_or_else(|| {
                        error(
                            ResolveReason::TypeResourceExhausted,
                            symbol.span,
                            "foreign callable count overflow",
                        )
                    })?;
                }
            }
            _ => {}
        }
    }
    work.charge(pending.0.len()).map_err(|()| {
        error(
            ResolveReason::TypeResourceExhausted,
            surface.span,
            "global order completion work exhausted",
        )
    })?;
    if pending.0.iter().any(Option::is_some) {
        return Err(error(
            ResolveReason::InternalState,
            surface.span,
            "global order omits a definition",
        ));
    }
    std::mem::swap(&mut definitions.0, &mut ordered.0);
    Ok(())
}
