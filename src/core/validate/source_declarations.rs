//! Original declaration coordinates reconstructed from resident source text.
//!
//! Exact source correspondence grants no executable or native behavior authority.
//! A retained nominal/effect ID cannot choose its defining slot or erasure.

mod coordinate_loan;

pub(crate) use coordinate_loan::DeclarationCoordinateLoan;

use std::{
    collections::{HashMap, HashSet},
    sync::{Arc, Weak},
};

use super::{ValidationError, ValidationReason};
use crate::{
    lexer::{Token, TokenKind, lex_with_budget},
    module::ModuleId,
    parser::{
        ConcreteElement, ConcreteNode, ConcreteTree, NodeKind, STRUCTURAL_DEPTH_LIMIT,
        parse_with_budget, source_structural_weight,
    },
    resolved::{ResolvedNominalDeclarationKind, ResolvedRegistry},
    source::{Origin, SourceFile, SourceId, Span},
    syntax_resource::SyntaxBudget,
    types::{ConstructorId, EffectId, Kind, NominalTypeId, TypeVariableId, TypeWorkBudget},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LibraryCoordinate {
    span: Span,
    name: Span,
    ordinal: u32,
    public: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NominalRole {
    Data {
        newtype: bool,
        constructors: usize,
        usage: crate::types::ValueUsage,
    },
    ForeignAbstract {
        usage: crate::types::ValueUsage,
        contract: usize,
    },
    Resource {
        source: bool,
        ordinal: u32,
    },
}

#[derive(Clone, Copy, Debug)]
struct NominalCoordinate {
    origin: Span,
    role: NominalRole,
}

#[derive(Clone, Copy, Debug)]
struct ConstructorCoordinate {
    owner: u32,
    ordinal: u32,
    origin: Span,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SymbolCoordinate {
    library: LibraryCoordinate,
    member: usize,
    symbol: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct EffectCoordinate {
    origin: Span,
    span: Span,
    name: Span,
    foreign: Option<SymbolCoordinate>,
    callable: Option<usize>,
}

struct ParameterCoordinate {
    name: Span,
    scope: bool,
}

struct SupportCoordinate {
    name: Span,
    span: Span,
    projection: bool,
}

struct QualificationCoordinate {
    span: Span,
    usage: Option<crate::types::ValueUsage>,
    support: Option<Vec<SupportCoordinate>>,
}

struct ForeignAbstractCoordinate {
    parameters: Vec<ParameterCoordinate>,
    qualifications: Vec<QualificationCoordinate>,
    atom: Span,
    atom_name: Span,
    atom_module: Option<Span>,
}

struct ForeignCallableCoordinate {
    name: Span,
    parameters: Vec<ParameterCoordinate>,
    binder: u32,
}

struct LexicalCoordinate {
    origin: Span,
    scope: Option<Span>,
}

#[derive(Default)]
/// Readonly declaration provenance reconstructed from resident source syntax.
/// These coordinates contain no inferred callable requirements or executable code.
pub(crate) struct DeclarationCoordinates {
    nominals: Vec<NominalCoordinate>,
    nominal_origins: HashMap<Span, usize>,
    constructors: Vec<ConstructorCoordinate>,
    constructor_origins: HashMap<Span, usize>,
    effects: Vec<EffectCoordinate>,
    effect_origins: HashMap<Span, usize>,
    resource_binders: ResourceBinderCoordinates,
    foreign_abstracts: Vec<ForeignAbstractCoordinate>,
    foreign_callables: Vec<ForeignCallableCoordinate>,
    lexical: Vec<LexicalCoordinate>,
    foreign_aliases: Vec<Span>,
    foreign_names: Vec<Span>,
}

/// Syntax coordinates from the exact effect-source sequence used by resolution.
/// Only ordinary effects are supplied here; native effects retain their original
/// source parser and native authentication path. Empty slots preserve their IDs.
#[derive(Debug)]
pub(crate) struct AdmittedEffectCoordinates {
    module: ModuleId,
    source: Weak<SourceFile>,
    effects: Vec<Option<EffectCoordinate>>,
    origins: HashMap<Span, usize>,
}

impl PartialEq for AdmittedEffectCoordinates {
    fn eq(&self, other: &Self) -> bool {
        self.module == other.module
            && Weak::ptr_eq(&self.source, &other.source)
            && self.effects == other.effects
            && self.origins == other.origins
    }
}

impl Eq for AdmittedEffectCoordinates {}

impl AdmittedEffectCoordinates {
    /// The caller supplies the view obtained from this module immediately
    /// before its effect identities are allocated.
    pub(crate) fn from_admitted(
        loaded: &crate::module::LoadedModule,
        sources: &[crate::resolve::EffectSource<'_>],
        work: &mut TypeWorkBudget,
    ) -> Result<Arc<Self>, ValidationError> {
        charge(work, sources.len())?;
        let mut effects = Vec::new();
        effects
            .try_reserve_exact(sources.len())
            .map_err(|_| resource())?;
        let mut origins = HashMap::new();
        for source in sources {
            match source {
                crate::resolve::EffectSource::Ordinary(declaration) => {
                    let coordinate = EffectCoordinate {
                        origin: declaration.name.span,
                        span: declaration.span,
                        name: declaration.name.span,
                        foreign: None,
                        callable: None,
                    };
                    charge(work, 1)?;
                    origins.try_reserve(1).map_err(|_| resource())?;
                    let slot = effects.len();
                    match origins.entry(coordinate.origin) {
                        std::collections::hash_map::Entry::Occupied(mut entry) => {
                            // A repeated origin cannot authenticate either slot.
                            entry.insert(usize::MAX);
                        }
                        std::collections::hash_map::Entry::Vacant(entry) => {
                            entry.insert(slot);
                        }
                    }
                    effects.push(Some(coordinate));
                }
                crate::resolve::EffectSource::Foreign { .. } => effects.push(None),
            }
        }
        // Pay the weak source anchor and the shared record before retaining them.
        charge(work, 2)?;
        Ok(Arc::new(Self {
            module: loaded.id(),
            source: Arc::downgrade(loaded.retained_source()),
            effects,
            origins,
        }))
    }

    pub(crate) fn matches_source(&self, module: ModuleId, source: &Arc<SourceFile>) -> bool {
        module == self.module && Weak::ptr_eq(&self.source, &Arc::downgrade(source))
    }

    pub(crate) fn authenticate_effect(
        &self,
        module: ModuleId,
        source: &Arc<SourceFile>,
        effect: &crate::resolved::ResolvedEffectDeclaration,
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        charge(work, 2)?;
        if !self.matches_source(module, source) {
            return Err(registry_error());
        }
        let origin = original_span(&effect.origin, work)?;
        let expected = *self.origins.get(&origin).ok_or_else(registry_error)?;
        let coordinate = self
            .effects
            .get(expected)
            .and_then(Option::as_ref)
            .ok_or_else(registry_error)?;
        authenticate_effect_coordinate(module, source, effect, expected, coordinate, work)
    }
}

fn registry() -> ValidationError {
    ValidationError::new(ValidationReason::Registry, None)
}

fn resource() -> ValidationError {
    ValidationError::new(ValidationReason::Resource, None)
}

fn charge(work: &mut TypeWorkBudget, amount: usize) -> Result<(), ValidationError> {
    work.charge(amount).map_err(|()| resource())
}

fn push<T>(rows: &mut Vec<T>, value: T, work: &mut TypeWorkBudget) -> Result<(), ValidationError> {
    charge(work, 1)?;
    rows.try_reserve(1).map_err(|_| resource())?;
    rows.push(value);
    Ok(())
}

fn ordinal(value: usize) -> Result<u32, ValidationError> {
    u32::try_from(value).map_err(|_| registry())
}

fn syntax(source: &SourceFile, work: &mut TypeWorkBudget) -> Result<ConcreteTree, ValidationError> {
    // The byte scan and the retained syntax share the caller's cumulative
    // allowance. Return spent syntax before examining any result or tree.
    charge(work, source.text().len())?;
    let mut loan = SyntaxBudget::loan(work.remaining());
    let parsed =
        lex_with_budget(source, &mut loan).map(|lexed| parse_with_budget(lexed, &mut loan));
    charge(work, loan.consumed())?;
    let tree = parsed.map_err(|_| registry())?;
    if tree.resource_failure().is_some() {
        return Err(resource());
    }
    if tree.malformed.is_some()
        || !tree.lexical_diagnostics().is_empty()
        || !tree.parse_diagnostics().is_empty()
    {
        return Err(registry());
    }
    validate_tree(source, &tree, work)?;
    Ok(tree)
}

fn validate_tree(
    source: &SourceFile,
    tree: &ConcreteTree,
    work: &mut TypeWorkBudget,
) -> Result<(), ValidationError> {
    let root = tree.root().ok_or_else(registry)?;
    if root.kind != NodeKind::Module {
        return Err(registry());
    }
    let mut pending = Vec::new();
    push(&mut pending, (root, 0usize), work)?;
    let mut next_token = 0;
    while let Some((node, depth)) = pending.pop() {
        // structural_weight inspects only direct children. Charge those visits
        // as well as the following complete traversal before either begins.
        charge(
            work,
            node.children.len().checked_mul(2).ok_or_else(resource)?,
        )?;
        let depth = depth
            .checked_add(source_structural_weight(node))
            .ok_or_else(resource)?;
        if depth > STRUCTURAL_DEPTH_LIMIT {
            return Err(resource());
        }
        // Parser construction authenticates token coverage/order. This paid
        // walk independently preserves the projection's weighted depth check.
        for child in node.children.iter().rev() {
            match child {
                ConcreteElement::Node(child) => push(&mut pending, (child, depth), work)?,
                ConcreteElement::Missing { .. } | ConcreteElement::Error(_) => {
                    return Err(registry());
                }
                ConcreteElement::Token(_) => {}
            }
        }
    }
    // Parser construction checks token coverage/order. This fresh canonical
    // tree cannot be supplied by a caller; still validate every source range.
    for token in tree.tokens() {
        charge(work, 1)?;
        if token.span.source() != source.id()
            || source.span(token.span.range()).is_err()
            || token.span.range().start() < next_token
        {
            return Err(registry());
        }
        next_token = token.span.range().end();
    }
    if !matches!(tree.tokens().last(), Some(Token { kind: TokenKind::EndOfFile, span })
        if span.range().start() as usize == source.text().len()
            && span.range().end() as usize == source.text().len())
    {
        return Err(registry());
    }
    Ok(())
}

fn edge(
    mut node: &ConcreteNode,
    tokens: &[Token],
    back: bool,
    work: &mut TypeWorkBudget,
) -> Result<Span, ValidationError> {
    loop {
        charge(work, 1)?;
        let child = if back {
            node.children.last()
        } else {
            node.children.first()
        }
        .ok_or_else(registry)?;
        match child {
            ConcreteElement::Node(child) => node = child,
            ConcreteElement::Token(index) => {
                return tokens
                    .get(*index)
                    .map(|token| token.span)
                    .ok_or_else(registry);
            }
            ConcreteElement::Missing { .. } | ConcreteElement::Error(_) => return Err(registry()),
        }
    }
}

fn span(
    node: &ConcreteNode,
    tokens: &[Token],
    work: &mut TypeWorkBudget,
) -> Result<Span, ValidationError> {
    edge(node, tokens, false, work)?
        .cover(edge(node, tokens, true, work)?)
        .ok_or_else(registry)
}

fn name(
    node: &ConcreteNode,
    tokens: &[Token],
    work: &mut TypeWorkBudget,
) -> Result<Span, ValidationError> {
    for child in &node.children {
        charge(work, 1)?;
        if let ConcreteElement::Token(index) = child {
            let token = tokens.get(*index).ok_or_else(registry)?;
            if matches!(token.kind, TokenKind::UpperIdentifier(_)) {
                return Ok(token.span);
            }
        }
    }
    Err(registry())
}

fn text(source: &SourceFile, span: Span) -> Result<&str, ValidationError> {
    if span.source() != source.id() {
        return Err(registry());
    }
    source
        .text()
        .get(span.range().start() as usize..span.range().end() as usize)
        .ok_or_else(registry)
}

fn same_name(
    source: &SourceFile,
    coordinate: Span,
    spelling: &str,
    work: &mut TypeWorkBudget,
) -> Result<bool, ValidationError> {
    charge(work, spelling.len())?;
    Ok(text(source, coordinate)? == spelling)
}

fn child<'a>(
    node: &'a ConcreteNode,
    kind: NodeKind,
    work: &mut TypeWorkBudget,
) -> Result<Option<&'a ConcreteNode>, ValidationError> {
    let mut found = None;
    for element in &node.children {
        charge(work, 1)?;
        if let ConcreteElement::Node(node) = element
            && node.kind == kind
            && found.replace(node).is_some()
        {
            return Err(registry());
        }
    }
    Ok(found)
}

fn parameters(
    node: &ConcreteNode,
    tokens: &[Token],
    work: &mut TypeWorkBudget,
) -> Result<Vec<ParameterCoordinate>, ValidationError> {
    let mut result = Vec::new();
    let Some(list) = child(node, NodeKind::TypeParameters, work)? else {
        return Ok(result);
    };
    for element in &list.children {
        charge(work, 1)?;
        let ConcreteElement::Node(parameter) = element else {
            continue;
        };
        if parameter.kind != NodeKind::TypeParameter {
            return Err(registry());
        }
        let mut scope = false;
        if let Some(kind) = child(parameter, NodeKind::Kind, work)? {
            let mut pending = Vec::new();
            push(&mut pending, kind, work)?;
            let mut atom = None;
            while let Some(kind) = pending.pop() {
                for element in &kind.children {
                    charge(work, 1)?;
                    match element {
                        ConcreteElement::Node(node) => push(&mut pending, node, work)?,
                        ConcreteElement::Token(index) => match &tokens[*index].kind {
                            TokenKind::LeftParen | TokenKind::RightParen => {}
                            TokenKind::UpperIdentifier(value)
                                if value == "Type" || value == "Scope" =>
                            {
                                if atom.replace(value == "Scope").is_some() {
                                    return Err(registry());
                                }
                            }
                            _ => return Err(registry()),
                        },
                        _ => return Err(registry()),
                    }
                }
            }
            scope = atom.ok_or_else(registry)?;
        }
        push(
            &mut result,
            ParameterCoordinate {
                name: name(parameter, tokens, work)?,
                scope,
            },
            work,
        )?;
    }
    Ok(result)
}

fn usage(
    node: &ConcreteNode,
    tokens: &[Token],
    work: &mut TypeWorkBudget,
) -> Result<Option<crate::types::ValueUsage>, ValidationError> {
    let mut usage = None;
    for element in &node.children {
        charge(work, 1)?;
        if let ConcreteElement::Token(index) = element {
            let selected = match &tokens[*index].kind {
                TokenKind::Identifier(value) if value == "linear" => {
                    Some(crate::types::ValueUsage::Linear)
                }
                TokenKind::Identifier(value) if value == "affine" => {
                    Some(crate::types::ValueUsage::Affine)
                }
                _ => None,
            };
            if let Some(selected) = selected
                && usage.replace(selected).is_some()
            {
                return Err(registry());
            }
        }
    }
    Ok(usage)
}

fn foreign_abstract_coordinate(
    node: &ConcreteNode,
    tokens: &[Token],
    work: &mut TypeWorkBudget,
) -> Result<ForeignAbstractCoordinate, ValidationError> {
    let parameters = parameters(node, tokens, work)?;
    let mut current = child(node, NodeKind::Type, work)?.ok_or_else(registry)?;
    let mut qualifications = Vec::new();
    let mut grouping = None;
    loop {
        charge(work, current.children.len())?;
        match current.kind {
            NodeKind::Type => {
                if current.children.len() != 1 {
                    return Err(registry());
                }
                let ConcreteElement::Node(next) = &current.children[0] else {
                    return Err(registry());
                };
                current = next;
            }
            NodeKind::QualifiedType => {
                let mut support = None;
                if let Some(bound) = child(current, NodeKind::ScopeSupport, work)? {
                    let mut names = Vec::new();
                    for element in &bound.children {
                        charge(work, 1)?;
                        match element {
                            ConcreteElement::Token(index)
                                if matches!(tokens[*index].kind, TokenKind::UpperIdentifier(_)) =>
                            {
                                push(
                                    &mut names,
                                    SupportCoordinate {
                                        name: tokens[*index].span,
                                        span: tokens[*index].span,
                                        projection: false,
                                    },
                                    work,
                                )?
                            }
                            ConcreteElement::Node(projection)
                                if projection.kind == NodeKind::SupportProjection =>
                            {
                                push(
                                    &mut names,
                                    SupportCoordinate {
                                        name: name(projection, tokens, work)?,
                                        span: span(projection, tokens, work)?,
                                        projection: true,
                                    },
                                    work,
                                )?;
                            }
                            ConcreteElement::Node(_) => return Err(registry()),
                            _ => {}
                        }
                    }
                    support = Some(names);
                }
                push(
                    &mut qualifications,
                    QualificationCoordinate {
                        span: grouping.take().unwrap_or(span(current, tokens, work)?),
                        usage: usage(current, tokens, work)?,
                        support,
                    },
                    work,
                )?;
                current = child(current, NodeKind::AtomicType, work)?.ok_or_else(registry)?;
            }
            NodeKind::AtomicType => {
                if let Some(group) = child(current, NodeKind::ParenthesizedType, work)? {
                    if grouping.is_none() {
                        grouping = Some(span(group, tokens, work)?);
                    }
                    current = child(group, NodeKind::Type, work)?.ok_or_else(registry)?;
                    continue;
                }
                // The admitted source erasure is one direct primitive or the
                // original builtin Address, with no application or alias chain.
                let qualified = child(current, NodeKind::QualifiedName, work)?;
                let (atom_name, atom_module) = if let Some(qualified) = qualified {
                    let mut names = Vec::new();
                    for element in &qualified.children {
                        charge(work, 1)?;
                        if let ConcreteElement::Token(index) = element
                            && matches!(tokens[*index].kind, TokenKind::UpperIdentifier(_))
                        {
                            push(&mut names, tokens[*index].span, work)?;
                        }
                    }
                    let [module, name] = names.as_slice() else {
                        return Err(registry());
                    };
                    (*name, Some(*module))
                } else {
                    let [ConcreteElement::Token(index)] = current.children.as_slice() else {
                        return Err(registry());
                    };
                    (tokens[*index].span, None)
                };
                if current.children.len() != 1 {
                    return Err(registry());
                }
                return Ok(ForeignAbstractCoordinate {
                    parameters,
                    qualifications,
                    atom: grouping.unwrap_or(span(current, tokens, work)?),
                    atom_name,
                    atom_module,
                });
            }
            _ => return Err(registry()),
        }
    }
}

fn original_span(mut origin: &Origin, work: &mut TypeWorkBudget) -> Result<Span, ValidationError> {
    loop {
        charge(work, 1)?;
        match origin {
            Origin::Source(span) => return Ok(*span),
            Origin::Expansion { invocation, .. } => return Ok(*invocation),
            Origin::Generated { cause, .. } => origin = cause,
            Origin::Related { primary, .. } => origin = primary,
        }
    }
}

fn authenticate_parameters(
    written: &[ParameterCoordinate],
    actual: &[crate::resolved::ResolvedTypeVariable],
    registry: &ResolvedRegistry,
    module: ModuleId,
    source: &SourceFile,
    work: &mut TypeWorkBudget,
) -> Result<(), ValidationError> {
    charge(work, written.len().saturating_add(actual.len()))?;
    if written.len() != actual.len() {
        return Err(registry_error());
    }
    let mut seen = HashSet::new();
    seen.try_reserve(actual.len()).map_err(|_| resource())?;
    for (written, actual) in written.iter().zip(actual) {
        charge(work, 2)?;
        if actual.id.module() != Some(module)
            || actual.kind
                != if written.scope {
                    Kind::Scope
                } else {
                    Kind::Type
                }
            || !matches!(actual.origin, Origin::Source(origin) if origin == written.name)
            || !same_name(source, written.name, &actual.spelling, work)?
            || !seen.insert(actual.id)
            || registry
                .type_variable(actual.id)
                .is_none_or(|canonical| canonical != actual)
        {
            return Err(registry_error());
        }
    }
    Ok(())
}

fn written_support(
    occurrence: &SupportCoordinate,
    parameters: &[crate::resolved::ResolvedTypeVariable],
    source: &SourceFile,
    work: &mut TypeWorkBudget,
) -> Result<crate::types::SupportAtom, ValidationError> {
    let expected = if occurrence.projection {
        Kind::Type
    } else {
        Kind::Scope
    };
    let mut selected = None;
    for parameter in parameters {
        charge(work, 1)?;
        if same_name(source, occurrence.name, &parameter.spelling, work)?
            && (parameter.kind != expected || selected.replace(parameter.id).is_some())
        {
            return Err(registry_error());
        }
    }
    let id = selected.ok_or_else(registry_error)?;
    Ok(if occurrence.projection {
        crate::types::SupportAtom::TypeParameter(id)
    } else {
        crate::types::SupportAtom::Scope(crate::types::ScopeAtom::Variable(id))
    })
}

impl ForeignAbstractCoordinate {
    #[allow(clippy::too_many_arguments)]
    fn authenticate(
        &self,
        nominal: &crate::resolved::ResolvedNominalType,
        coordinates: &DeclarationCoordinates,
        registry: &ResolvedRegistry,
        source: &SourceFile,
        sources: &HashMap<SourceId, &SourceFile>,
        modules: &HashMap<ModuleId, SourceId>,
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        use crate::{
            resolved::ResolvedTypeProvenanceNode as P,
            types::{IterativeTypeOwner, ScopeSupport, Type, ValueUsage},
        };
        let parameters = registry
            .nominal_parameters(nominal.id)
            .ok_or_else(registry_error)?;
        authenticate_parameters(
            &self.parameters,
            parameters,
            registry,
            nominal.id.module(),
            source,
            work,
        )?;
        let representation = nominal.representation.as_ref().ok_or_else(registry_error)?;
        let provenance = nominal
            .representation_provenance
            .as_ref()
            .ok_or_else(registry_error)?;
        if !nominal.constructors.is_empty()
            || provenance.nodes().len()
                != self
                    .qualifications
                    .len()
                    .checked_add(1)
                    .ok_or_else(resource)?
        {
            return Err(registry_error());
        }
        let mut actual = representation;
        let mut index = provenance.root();
        for qualification in &self.qualifications {
            charge(work, 1)?;
            let Some(P::Qualified {
                span,
                ty,
                usage,
                support,
            }) = provenance.nodes().get(index)
            else {
                return Err(registry_error());
            };
            if *span != qualification.span
                || *usage != qualification.usage
                || support.is_some() != qualification.support.is_some()
            {
                return Err(registry_error());
            }
            if let (Some(actual), Some(written)) = (support, &qualification.support) {
                charge(work, actual.len().saturating_add(written.len()))?;
                if actual.len() != written.len() {
                    return Err(registry_error());
                }
                for (actual, written) in actual.iter().zip(written) {
                    if actual.span != written.span
                        || actual.atom != written_support(written, parameters, source, work)?
                    {
                        return Err(registry_error());
                    }
                }
            }
            let Type::Qualified(shape, _, _) = actual else {
                return Err(registry_error());
            };
            actual = shape;
            index = *ty;
        }
        charge(work, 1)?;
        if !matches!(provenance.nodes().get(index), Some(P::Fact(span)) if *span == self.atom) {
            return Err(registry_error());
        }
        let atom = text(source, self.atom_name)?;
        charge(work, atom.len())?;
        let primitive = match (self.atom_module, atom) {
            (None, "Int") => Type::Int,
            (None, "Bool") => Type::Bool,
            (None, "Unit") => Type::Unit,
            (None, "Bytes") => Type::Bytes,
            (None, "String") => Type::String,
            _ => {
                let Type::Nominal(address) = actual else {
                    return Err(registry_error());
                };
                if address.is_lexical()
                    || !address.module().is_builtin_foreign()
                    || address.declaration() != 0
                {
                    return Err(registry_error());
                }
                let defining_source = modules
                    .get(&address.module())
                    .and_then(|id| sources.get(id))
                    .ok_or_else(registry_error)?;
                charge(work, defining_source.text().len())?;
                if defining_source.text() != crate::module::foreign_builtin_source_text() {
                    return Err(registry_error());
                }
                let mut route = false;
                if let Some(module) = self.atom_module {
                    if atom != "Address" {
                        return Err(registry_error());
                    }
                    for alias in &coordinates.foreign_aliases {
                        let alias_name = text(source, *alias)?;
                        if same_name(source, module, alias_name, work)? {
                            route = true;
                        }
                    }
                } else {
                    for parameter in parameters {
                        if same_name(source, self.atom_name, &parameter.spelling, work)? {
                            return Err(registry_error());
                        }
                    }
                    for name in &coordinates.foreign_names {
                        if same_name(source, self.atom_name, text(source, *name)?, work)? {
                            route = true;
                        }
                    }
                }
                if !route {
                    return Err(registry_error());
                }
                Type::Nominal(*address)
            }
        };
        let mut expected = IterativeTypeOwner::new(primitive);
        let empty = ScopeSupport::empty();
        for qualification in self.qualifications.iter().rev() {
            let (inner_usage, inner_support) = match &*expected {
                Type::Qualified(_, usage, support) => (*usage, support),
                _ => (ValueUsage::Unrestricted, &empty),
            };
            let usage = qualification.usage.unwrap_or(inner_usage);
            if (usage.allows_copy() && !inner_usage.allows_copy())
                || (usage.allows_drop() && !inner_usage.allows_drop())
            {
                return Err(registry_error());
            }
            let support = if let Some(written) = &qualification.support {
                let mut atoms = Vec::new();
                for occurrence in written {
                    push(
                        &mut atoms,
                        written_support(occurrence, parameters, source, work)?,
                        work,
                    )?;
                }
                ScopeSupport::new_with_budget(atoms, work).map_err(|_| resource())?
            } else {
                ScopeSupport::new_with_budget(inner_support.atoms().iter().copied(), work)
                    .map_err(|_| resource())?
            };
            charge(
                work,
                inner_support
                    .atoms()
                    .len()
                    .checked_mul(support.atoms().len().saturating_add(1))
                    .ok_or_else(resource)?,
            )?;
            if inner_support
                .atoms()
                .iter()
                .any(|atom| !support.atoms().contains(atom))
            {
                return Err(registry_error());
            }
            charge(work, 1)?;
            expected = IterativeTypeOwner::new(Type::Qualified(
                Box::new(expected.into_inner()),
                usage,
                support,
            ));
        }
        let support = match &*expected {
            Type::Qualified(_, _, support) => support,
            _ => &empty,
        };
        charge(
            work,
            support.atoms().len().saturating_add(
                nominal
                    .support
                    .as_ref()
                    .map_or(0, |support| support.atoms().len()),
            ),
        )?;
        if nominal.support.as_ref() != Some(support)
            || !crate::types::same_type_with_budget(representation, &expected, work)
                .map_err(|_| resource())?
        {
            return Err(registry_error());
        }
        Ok(())
    }
}

// These coordinates classify only the written generative binding site. They
// grant no executable scope, native, capture or ownership authority. Canonical
// source-origin binder records remain exact; this is no generated-Core renaming
// permission and prescribes no new global allocator replay.
#[derive(Clone, Copy)]
struct ResourceBinderCoordinate {
    scope: Span,
    argument: Span,
    position: usize,
    arguments: usize,
}

#[derive(Default)]
struct ResourceBinderCoordinates {
    bindings: Vec<ResourceBinderCoordinate>,
}

impl ResourceBinderCoordinates {
    fn from_tree(
        root: &ConcreteNode,
        tokens: &[Token],
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ValidationError> {
        let mut result = Self::default();
        let mut pending = Vec::new();
        push(&mut pending, root, work)?;
        while let Some(node) = pending.pop() {
            charge(work, node.children.len())?;
            for child in &node.children {
                if let ConcreteElement::Node(child) = child {
                    push(&mut pending, child, work)?;
                }
            }
            if node.kind == NodeKind::ResourceExpression {
                charge(work, node.children.len())?;
                let mut identity = None;
                for child in &node.children {
                    if let ConcreteElement::Token(index) = child {
                        let token = tokens.get(*index).ok_or_else(registry)?;
                        if matches!(token.kind, TokenKind::UpperIdentifier(_))
                            && identity.replace(token.span).is_some()
                        {
                            return Err(registry());
                        }
                    }
                }
                push(
                    &mut result.bindings,
                    ResourceBinderCoordinate {
                        scope: span(node, tokens, work)?,
                        argument: identity.ok_or_else(registry)?,
                        position: 0,
                        arguments: 1,
                    },
                    work,
                )?;
            }
        }
        Ok(result)
    }

    fn authenticate(
        &self,
        registry: &ResolvedRegistry,
        module: ModuleId,
        source: &SourceFile,
        work: &mut TypeWorkBudget,
        admitted: &mut HashSet<TypeVariableId>,
    ) -> Result<(), ValidationError> {
        let mut binding_spans = HashMap::new();
        for binder in &self.bindings {
            charge(work, 1)?;
            let selected = Some((0, 1));
            let Some((owned, count)) = selected else {
                continue;
            };
            if owned != binder.position {
                continue;
            }
            if count != binder.arguments
                || binder.argument.source() != source.id()
                || binder.scope.source() != source.id()
                || binder.argument.range().start() < binder.scope.range().start()
                || binder.argument.range().end() > binder.scope.range().end()
                || !super::valid_upper_spelling(text(source, binder.argument)?)
            {
                return Err(registry_error());
            }
            charge(work, 1)?;
            binding_spans.try_reserve(1).map_err(|_| resource())?;
            if binding_spans
                .insert(binder.argument, binder.scope)
                .is_some()
            {
                return Err(registry_error());
            }
        }
        if binding_spans.is_empty() {
            return Ok(());
        }
        let mut found = HashSet::new();
        charge(work, registry.type_variable_count())?;
        for parameter in registry.type_variables() {
            if parameter.id.module() != Some(module) {
                continue;
            }
            let origin = parameter.origin.primary_span();
            charge(work, 1)?;
            if binding_spans.contains_key(&origin) {
                if !matches!(&parameter.origin, Origin::Source(span) if *span == origin)
                    || parameter.kind != Kind::Type
                    || !same_name(source, origin, &parameter.spelling, work)?
                    || registry
                        .type_variable(parameter.id)
                        .is_none_or(|canonical| !std::ptr::eq(canonical, parameter))
                {
                    return Err(registry_error());
                }
                charge(work, 2)?;
                admitted.try_reserve(1).map_err(|_| resource())?;
                found.try_reserve(1).map_err(|_| resource())?;
                if !admitted.insert(parameter.id) || !found.insert(origin) {
                    return Err(registry_error());
                }
            }
        }
        // An importing original can retain a resource declaration without the
        // dependency's unrelated bodies or their fresh binders. Authenticate
        // every retained matching record; the source file is not a census of
        // the projected registry. Ordinary scope/type checks still require the
        // canonical record for every identity actually used by the forest.
        Ok(())
    }

    fn unused_candidates(
        &self,
        registry: &ResolvedRegistry,
        module: ModuleId,
        source: &SourceFile,
        work: &mut TypeWorkBudget,
        candidates: &mut HashSet<TypeVariableId>,
    ) -> Result<(), ValidationError> {
        let mut coordinates = HashSet::new();
        for binder in &self.bindings {
            charge(work, 1)?;
            if !super::valid_upper_spelling(text(source, binder.argument)?) {
                continue;
            }
            if binder.scope.source() != source.id()
                || !super::span_contains(binder.scope, binder.argument)
            {
                return Err(registry_error());
            }
            coordinates.try_reserve(1).map_err(|_| resource())?;
            if !coordinates.insert(binder.argument) {
                return Err(registry_error());
            }
        }
        let mut found = HashSet::new();
        charge(work, registry.type_variable_count())?;
        for parameter in registry.type_variables() {
            if parameter.id.module() != Some(module) {
                continue;
            }
            let origin = parameter.origin.primary_span();
            charge(work, 1)?;
            if !coordinates.contains(&origin) {
                continue;
            }
            if parameter.kind != Kind::Type
                || !matches!(&parameter.origin, Origin::Source(span) if *span == origin)
                || !same_name(source, origin, &parameter.spelling, work)?
                || registry
                    .type_variable(parameter.id)
                    .is_none_or(|canonical| !std::ptr::eq(canonical, parameter))
            {
                return Err(registry_error());
            }
            charge(work, 2)?;
            found.try_reserve(1).map_err(|_| resource())?;
            candidates.try_reserve(1).map_err(|_| resource())?;
            if !found.insert(origin) || !candidates.insert(parameter.id) {
                return Err(registry_error());
            }
        }
        // This is only a coordinate candidate. Complete current-forest non-use
        // and formal disjointness must hold before written-order classification.
        Ok(())
    }
}

impl DeclarationCoordinates {
    fn foreign_import(
        &mut self,
        node: &ConcreteNode,
        tokens: &[Token],
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        let path = child(node, NodeKind::ModulePath, work)?.ok_or_else(registry)?;
        charge(work, path.children.len())?;
        let expected = [
            TokenKind::At,
            TokenKind::Identifier("builtin".to_owned()),
            TokenKind::Dot,
            TokenKind::Identifier("foreign".to_owned()),
        ];
        if path.children.len() != expected.len() || !path.children.iter().zip(expected.iter()).all(|(element, expected)| matches!(element, ConcreteElement::Token(index) if tokens[*index].kind == *expected)) { return Ok(()); }
        for element in &node.children {
            charge(work, 1)?;
            match element {
                ConcreteElement::Token(index)
                    if matches!(tokens[*index].kind, TokenKind::UpperIdentifier(_)) =>
                {
                    push(&mut self.foreign_aliases, tokens[*index].span, work)?
                }
                ConcreteElement::Node(item) if item.kind == NodeKind::ImportItem => {
                    let mut first = None;
                    let mut last = None;
                    let mut ordinary = true;
                    for element in &item.children {
                        charge(work, 1)?;
                        if let ConcreteElement::Token(index) = element {
                            match &tokens[*index].kind {
                                TokenKind::UpperIdentifier(value) => {
                                    if first.is_none() {
                                        first = Some(value.as_str());
                                    }
                                    last = Some(tokens[*index].span);
                                }
                                TokenKind::Impl | TokenKind::Identifier(_) => ordinary = false,
                                _ => {}
                            }
                        }
                    }
                    if ordinary && first == Some("Address") {
                        push(&mut self.foreign_names, last.ok_or_else(registry)?, work)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn lexical_sites(
        &mut self,
        root: &ConcreteNode,
        tokens: &[Token],
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        let mut pending = Vec::new();
        push(&mut pending, root, work)?;
        while let Some(node) = pending.pop() {
            if matches!(
                node.kind,
                NodeKind::TemplateBody | NodeKind::SyntaxInvocation
            ) {
                continue;
            }
            if node.kind == NodeKind::NewtypeDeclaration {
                push(
                    &mut self.lexical,
                    LexicalCoordinate {
                        origin: span(node, tokens, work)?,
                        scope: None,
                    },
                    work,
                )?;
            } else if node.kind == NodeKind::ScopeExpression {
                push(
                    &mut self.lexical,
                    LexicalCoordinate {
                        origin: name(node, tokens, work)?,
                        scope: Some(span(node, tokens, work)?),
                    },
                    work,
                )?;
            }
            charge(work, node.children.len())?;
            for element in node.children.iter().rev() {
                if let ConcreteElement::Node(node) = element {
                    push(&mut pending, node, work)?;
                }
            }
        }
        Ok(())
    }

    /// Reconstructs syntax coordinates for an exact defining module/source pair.
    /// The compiler-owned Foreign text has compile-time syntax coordinates;
    /// every consuming registry still proves its semantic correspondence.
    fn from_module_source(
        module: ModuleId,
        source: &SourceFile,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ValidationError> {
        if module.is_builtin_foreign() {
            charge(work, source.text().len())?;
            if source.text() != crate::module::foreign_builtin_source_text() {
                return Err(registry());
            }
        }
        Self::from_source(source, work)
    }

    pub(crate) fn from_source(
        source: &SourceFile,
        work: &mut TypeWorkBudget,
    ) -> Result<Self, ValidationError> {
        let tree = syntax(source, work)?;
        let root = tree.root().ok_or_else(registry)?;
        let tokens = tree.tokens();
        let mut result = Self {
            resource_binders: ResourceBinderCoordinates::from_tree(root, tokens, work)?,
            ..Self::default()
        };
        let mut ordinary_resources = Vec::new();
        let mut next_library = 0usize;
        let mut next_binder = 0usize;
        for element in &root.children {
            charge(work, 1)?;
            let ConcreteElement::Node(node) = element else {
                continue;
            };
            match node.kind {
                NodeKind::ImportDeclaration => result.foreign_import(node, tokens, work)?,
                NodeKind::ForeignAbstractDeclaration => {
                    let contract = result.foreign_abstracts.len();
                    let coordinate = foreign_abstract_coordinate(node, tokens, work)?;
                    push(&mut result.foreign_abstracts, coordinate, work)?;
                    push(
                        &mut result.nominals,
                        NominalCoordinate {
                            origin: span(node, tokens, work)?,
                            role: NominalRole::ForeignAbstract {
                                usage: usage(node, tokens, work)?.unwrap_or_default(),
                                contract,
                            },
                        },
                        work,
                    )?;
                }
                NodeKind::TypeDeclaration | NodeKind::NewtypeDeclaration => {
                    let owner = ordinal(result.nominals.len())?;
                    let mut constructors = 0usize;
                    let mut usage = crate::types::ValueUsage::Unrestricted;
                    for child in &node.children {
                        charge(work, 1)?;
                        if let ConcreteElement::Token(index) = child {
                            match &tokens[*index].kind {
                                TokenKind::Identifier(name) if name == "linear" => {
                                    usage = crate::types::ValueUsage::Linear
                                }
                                TokenKind::Identifier(name) if name == "affine" => {
                                    usage = crate::types::ValueUsage::Affine
                                }
                                _ => {}
                            }
                        }
                        if let ConcreteElement::Node(child) = child
                            && child.kind == NodeKind::ConstructorDeclaration
                        {
                            let coordinate = ConstructorCoordinate {
                                owner,
                                ordinal: ordinal(constructors)?,
                                origin: span(child, tokens, work)?,
                            };
                            push(&mut result.constructors, coordinate, work)?;
                            constructors = constructors.checked_add(1).ok_or_else(resource)?;
                        }
                    }
                    let origin = span(node, tokens, work)?;
                    // Validate the written name without retaining unused policy metadata.
                    name(node, tokens, work)?;
                    let coordinate = NominalCoordinate {
                        origin,
                        role: NominalRole::Data {
                            newtype: node.kind == NodeKind::NewtypeDeclaration,
                            constructors,
                            usage,
                        },
                    };
                    push(&mut result.nominals, coordinate, work)?;
                }
                NodeKind::ResourceDefinition => {
                    let name = name(node, tokens, work)?;
                    push(
                        &mut ordinary_resources,
                        NominalCoordinate {
                            origin: name,
                            role: NominalRole::Resource {
                                source: false,
                                ordinal: 0,
                            },
                        },
                        work,
                    )?;
                }
                NodeKind::EffectDeclaration => {
                    let name = name(node, tokens, work)?;
                    let coordinate = EffectCoordinate {
                        origin: name,
                        span: span(node, tokens, work)?,
                        name,
                        foreign: None,
                        callable: None,
                    };
                    push(&mut result.effects, coordinate, work)?;
                }
                NodeKind::ForeignLibrary => {
                    result.library(node, tokens, ordinal(next_library)?, &mut next_binder, work)?;
                    next_library = next_library.checked_add(1).ok_or_else(resource)?;
                }
                NodeKind::EquationalGlobal | NodeKind::InlineOperationalGlobal => {
                    next_binder = next_binder.checked_add(1).ok_or_else(resource)?;
                }
                NodeKind::ImplementationDeclaration => {
                    let mut previous = None;
                    for element in &node.children {
                        charge(work, 1)?;
                        if let ConcreteElement::Node(equation) = element
                            && equation.kind == NodeKind::Equation
                        {
                            let first = edge(equation, tokens, false, work)?;
                            let current = text(source, first)?;
                            charge(work, current.len())?;
                            if previous != Some(current) {
                                next_binder = next_binder.checked_add(1).ok_or_else(resource)?;
                            }
                            previous = Some(current);
                        }
                    }
                }
                _ => {}
            }
        }
        // The resolver visits resource bodies, then globals, then impl bodies.
        // Within a body the lexical declaration sites are visited in preorder.
        for family in [0, 1, 2] {
            for element in &root.children {
                charge(work, 1)?;
                let ConcreteElement::Node(node) = element else {
                    continue;
                };
                let selected = match family {
                    0 => node.kind == NodeKind::ResourceDefinition,
                    1 => matches!(
                        node.kind,
                        NodeKind::EquationalGlobal | NodeKind::InlineOperationalGlobal
                    ),
                    _ => node.kind == NodeKind::ImplementationDeclaration,
                };
                if selected {
                    result.lexical_sites(node, tokens, work)?;
                }
            }
        }
        for (index, mut coordinate) in ordinary_resources.into_iter().enumerate() {
            charge(work, 1)?;
            let NominalRole::Resource { source, .. } = coordinate.role else {
                return Err(registry());
            };
            coordinate.role = NominalRole::Resource {
                source,
                ordinal: ordinal(index)?,
            };
            push(&mut result.nominals, coordinate, work)?;
        }

        for (index, coordinate) in result.nominals.iter().enumerate() {
            charge(work, 1)?;
            result
                .nominal_origins
                .try_reserve(1)
                .map_err(|_| resource())?;
            if result
                .nominal_origins
                .insert(coordinate.origin, index)
                .is_some()
            {
                return Err(registry());
            }
        }
        for (index, coordinate) in result.effects.iter().enumerate() {
            charge(work, 1)?;
            result
                .effect_origins
                .try_reserve(1)
                .map_err(|_| resource())?;
            if result
                .effect_origins
                .insert(coordinate.origin, index)
                .is_some()
            {
                return Err(registry());
            }
        }
        for (index, coordinate) in result.constructors.iter().enumerate() {
            charge(work, 1)?;
            result
                .constructor_origins
                .try_reserve(1)
                .map_err(|_| resource())?;
            if result
                .constructor_origins
                .insert(coordinate.origin, index)
                .is_some()
            {
                return Err(registry());
            }
        }
        Ok(result)
    }

    fn library(
        &mut self,
        node: &ConcreteNode,
        tokens: &[Token],
        library_ordinal: u32,
        next_binder: &mut usize,
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        charge(work, node.children.len())?;
        let library = LibraryCoordinate {
            span: span(node, tokens, work)?,
            name: name(node, tokens, work)?,
            ordinal: library_ordinal,
            public: node.children.iter().any(|element| matches!(element, ConcreteElement::Token(index) if tokens[*index].kind == TokenKind::Pub)),
        };
        let (mut member, mut symbol) = (0usize, 0usize);
        for element in &node.children {
            charge(work, 1)?;
            let ConcreteElement::Node(child) = element else {
                continue;
            };
            if child.kind != NodeKind::ForeignMember {
                return Err(registry());
            }
            charge(work, 1)?;
            let Some(ConcreteElement::Token(first)) = child.children.first() else {
                return Err(registry());
            };
            let Some(Token {
                kind: TokenKind::Identifier(word),
                ..
            }) = tokens.get(*first)
            else {
                return Err(registry());
            };
            if word == "symbol" {
                let origin = span(child, tokens, work)?;
                let mut callable = None;
                let mut expects_name = false;
                for element in &child.children {
                    charge(work, 1)?;
                    if let ConcreteElement::Token(index) = element {
                        let token = tokens.get(*index).ok_or_else(registry)?;
                        if expects_name {
                            if !matches!(token.kind, TokenKind::Identifier(_)) {
                                return Err(registry());
                            }
                            let index = self.foreign_callables.len();
                            push(
                                &mut self.foreign_callables,
                                ForeignCallableCoordinate {
                                    name: token.span,
                                    parameters: parameters(child, tokens, work)?,
                                    binder: ordinal(*next_binder)?,
                                },
                                work,
                            )?;
                            callable = Some(index);
                            *next_binder = next_binder.checked_add(1).ok_or_else(resource)?;
                            expects_name = false;
                        } else if matches!(&token.kind, TokenKind::Identifier(value) if value == "callable")
                        {
                            expects_name = true;
                        }
                    }
                }
                if expects_name {
                    return Err(registry());
                }
                let coordinate = EffectCoordinate {
                    origin,
                    span: origin,
                    name: name(child, tokens, work)?,
                    foreign: Some(SymbolCoordinate {
                        library,
                        member,
                        symbol,
                    }),
                    callable,
                };
                push(&mut self.effects, coordinate, work)?;
                symbol = symbol.checked_add(1).ok_or_else(resource)?;
            }
            member = member.checked_add(1).ok_or_else(resource)?;
        }
        Ok(())
    }

    pub(crate) fn authenticate_effect(
        &self,
        module: ModuleId,
        source: &SourceFile,
        effect: &crate::resolved::ResolvedEffectDeclaration,
        work: &mut TypeWorkBudget,
    ) -> Result<(), ValidationError> {
        charge(work, 1)?;
        let origin = original_span(&effect.origin, work)?;
        let expected = *self
            .effect_origins
            .get(&origin)
            .ok_or_else(registry_error)?;
        let coordinate = &self.effects[expected];
        authenticate_effect_coordinate(module, source, effect, expected, coordinate, work)
    }

    fn nominal(
        &self,
        origin: Span,
        work: &mut TypeWorkBudget,
    ) -> Result<(u32, &NominalCoordinate), ValidationError> {
        charge(work, 1)?;
        let index = *self.nominal_origins.get(&origin).ok_or_else(registry)?;
        Ok((ordinal(index)?, &self.nominals[index]))
    }
}

fn authenticate_effect_coordinate(
    module: ModuleId,
    source: &SourceFile,
    effect: &crate::resolved::ResolvedEffectDeclaration,
    expected: usize,
    coordinate: &EffectCoordinate,
    work: &mut TypeWorkBudget,
) -> Result<(), ValidationError> {
    if effect.id != EffectId::new(module, ordinal(expected)?)
        || effect.span != coordinate.span
        || effect.native_contract.is_some() != coordinate.foreign.is_some()
        || !same_name(source, coordinate.name, &effect.spelling, work)?
    {
        return Err(registry_error());
    }
    if let Some(written) = coordinate.foreign {
        let symbol = effect.native_contract.as_ref().ok_or_else(registry_error)?;
        let prepared = symbol.prepared();
        charge(work, 1)?;
        let declaration = prepared
            .symbols()
            .get(written.symbol)
            .ok_or_else(registry_error)?;
        if prepared.module() != module
            || prepared.public() != written.library.public
            || effect.public != written.library.public
            || symbol.symbol_index() != written.symbol
            || symbol.library()
                != crate::foreign::checked_source::NativeLibraryId::new(
                    module,
                    written.library.ordinal,
                )
            || original_span(prepared.origin(), work)? != written.library.span
            || declaration.member_index() != written.member
            || original_span(declaration.origin(), work)? != coordinate.origin
            || !same_name(source, written.library.name, prepared.name(), work)?
            || !same_name(source, coordinate.name, declaration.name(), work)?
        {
            return Err(registry_error());
        }
    }
    Ok(())
}

/// Successful defining-source correspondence for this one immutable registry.
/// These positions account for declaration slots omitted by an import view;
/// they do not supply a declaration, type, scope, or executable permission.
#[derive(Debug, Default)]
pub(super) struct OriginalDeclarationProvenance {
    pub(super) generatives: HashSet<TypeVariableId>,
    // Coordinates alone grant nothing: the validator separately proves
    // complete semantic non-use and formal disjointness for the current forest.
    pub(super) ordering_candidates: HashSet<TypeVariableId>,
    pub(super) nominal_positions: HashMap<NominalTypeId, (u32, Span)>,
    /// Exact written binder and enclosing `scope<S> { ... }` expression.
    pub(super) lexical_scope_positions: HashMap<NominalTypeId, (Span, Span)>,
}

pub(super) fn authenticate(
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    work: &mut TypeWorkBudget,
) -> Result<OriginalDeclarationProvenance, ValidationError> {
    authenticate_with_coordinates(registry, sources, modules, work, None)
}

/// Checks the admitted direct erasure syntax before publishing checked Source.
/// This uses the same check as Core, without requiring unrelated registry rows.
pub(crate) fn authenticate_foreign_abstract_source(
    registry: &ResolvedRegistry,
    module: ModuleId,
    source: &SourceFile,
    foreign: Option<(ModuleId, &SourceFile)>,
    work: &mut TypeWorkBudget,
) -> Result<(), ValidationError> {
    charge(work, registry.nominals().len())?;
    if !registry.nominals().iter().any(|nominal| {
        nominal.id.module() == module
            && nominal.declaration_kind == ResolvedNominalDeclarationKind::ForeignAbstract
    }) {
        return Ok(());
    }
    let mut sources = HashMap::new();
    let mut modules = HashMap::new();
    charge(work, 4)?;
    sources.try_reserve(2).map_err(|_| resource())?;
    modules.try_reserve(2).map_err(|_| resource())?;
    sources.insert(source.id(), source);
    modules.insert(module, source.id());
    if let Some((foreign_module, foreign_source)) = foreign {
        if foreign_module == module
            || !foreign_module.is_builtin_foreign()
            || foreign_source.id() == source.id()
        {
            return Err(registry_error());
        }
        sources.insert(foreign_source.id(), foreign_source);
        modules.insert(foreign_module, foreign_source.id());
    }
    let coordinates = DeclarationCoordinates::from_module_source(module, source, work)?;
    for nominal in registry.nominals() {
        charge(work, 1)?;
        if nominal.id.module() != module
            || nominal.declaration_kind != ResolvedNominalDeclarationKind::ForeignAbstract
        {
            continue;
        }
        let Origin::Source(origin) = nominal.origin else {
            return Err(registry_error());
        };
        let (position, coordinate) = coordinates.nominal(origin, work)?;
        let NominalRole::ForeignAbstract { usage, contract } = coordinate.role else {
            return Err(registry_error());
        };
        if nominal.id != NominalTypeId::new(module, position) || nominal.usage != usage {
            return Err(registry_error());
        }
        coordinates
            .foreign_abstracts
            .get(contract)
            .ok_or_else(registry_error)?
            .authenticate(
                nominal,
                &coordinates,
                registry,
                source,
                &sources,
                &modules,
                work,
            )?;
    }
    Ok(())
}

/// Reconstructs only the source-position ordering exception for native-callable
/// formals. This does not grant a lexical, generative, kind or authority fact.
pub(super) fn authenticate_foreign_callable_ordering(
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    work: &mut TypeWorkBudget,
) -> Result<HashSet<TypeVariableId>, ValidationError> {
    charge(work, registry.global_parameter_rows().len())?;
    let mut row_modules = HashSet::new();
    row_modules
        .try_reserve(registry.global_parameter_rows().len())
        .map_err(|_| resource())?;
    for row in registry.global_parameter_rows() {
        row_modules.insert(row.owner().module().ok_or_else(registry_error)?);
    }
    charge(work, registry.effects().len())?;
    let mut eligible = HashSet::new();
    eligible
        .try_reserve(registry.effects().len())
        .map_err(|_| resource())?;
    for effect in registry.effects() {
        if effect.native_contract.is_none()
            || effect.parameters.is_empty()
            || !row_modules.contains(&effect.id.module())
        {
            continue;
        }
        charge(work, effect.parameters.len())?;
        if effect
            .parameters
            .iter()
            .any(|parameter| parameter.kind != Kind::Scope)
        {
            return Err(registry_error());
        }
        let Some(operation) = effect.operations.first() else {
            return Err(registry_error());
        };
        if registry.native_symbol(operation.id).is_some() {
            eligible.insert(effect.id.module());
        }
    }
    let mut ordering = HashSet::new();
    for module in eligible {
        charge(work, 2)?;
        let source = modules
            .get(&module)
            .and_then(|id| sources.get(id))
            .ok_or_else(registry_error)?;
        let coordinates = DeclarationCoordinates::from_module_source(module, source, work)?;
        coordinates.append_foreign_callable_ordering(
            registry,
            module,
            source,
            work,
            &mut ordering,
        )?;
    }
    Ok(ordering)
}

impl DeclarationCoordinates {
    fn append_foreign_callable_ordering(
        &self,
        registry: &ResolvedRegistry,
        module: ModuleId,
        source: &SourceFile,
        work: &mut TypeWorkBudget,
        ordering: &mut HashSet<TypeVariableId>,
    ) -> Result<(), ValidationError> {
        charge(work, registry.effects().len())?;
        for effect in registry.effects() {
            if effect.id.module() != module
                || effect.native_contract.is_none()
                || effect.parameters.is_empty()
            {
                continue;
            }
            self.authenticate_effect(module, source, effect, work)?;
            charge(work, 1)?;
            let written = self
                .effects
                .get(effect.id.declaration() as usize)
                .and_then(|coordinate| coordinate.callable)
                .and_then(|index| self.foreign_callables.get(index));
            let Some(written) = written else {
                continue;
            };
            let owner = crate::resolved::BinderId::resolved(module, written.binder);
            // A projected registry need not retain every authored global.
            // Only an actual retained row can request this ordering exception.
            let Some(row) = registry.global_parameter_row(owner) else {
                continue;
            };
            authenticate_parameters(
                &written.parameters,
                &effect.parameters,
                registry,
                module,
                source,
                work,
            )?;
            let original = effect.native_contract.as_ref().ok_or_else(registry_error)?;
            let operation = effect.operations.first().ok_or_else(registry_error)?;
            let registered = registry
                .native_symbol(operation.id)
                .ok_or_else(registry_error)?;
            charge(work, 4)?;
            if !std::sync::Arc::ptr_eq(original, registered)
                || original.effect() != effect.id
                || original.operation() != operation.id
                || !original
                    .same_source_provenance(effect, work)
                    .map_err(|_| resource())?
                || row.parameters().len() != written.parameters.len()
            {
                return Err(registry_error());
            }
            charge(
                work,
                effect
                    .parameters
                    .len()
                    .saturating_add(row.parameters().len()),
            )?;
            let mut native_ids = HashSet::new();
            native_ids
                .try_reserve(effect.parameters.len())
                .map_err(|_| resource())?;
            for parameter in &effect.parameters {
                native_ids.insert(parameter.id);
            }
            ordering
                .try_reserve(row.parameters().len())
                .map_err(|_| resource())?;
            for (written, identity) in written.parameters.iter().zip(row.parameters()) {
                charge(work, 4)?;
                let canonical = registry
                    .type_variable(*identity)
                    .ok_or_else(registry_error)?;
                // Inspect borrowed canonical records before any retention; a
                // deep or generated Origin cannot be cloned into this proof.
                if !written.scope
                    || identity.module() != Some(module)
                    || canonical.id != *identity
                    || canonical.kind != Kind::Scope
                    || !matches!(canonical.origin, Origin::Source(span) if span == written.name)
                    || !same_name(source, written.name, &canonical.spelling, work)?
                    || native_ids.contains(identity)
                    || !ordering.insert(*identity)
                {
                    return Err(registry_error());
                }
            }
        }
        Ok(())
    }
}

pub(super) fn authenticate_foreign_callable(
    callable: &crate::resolved::ResolvedForeignCallable,
    checked: &crate::resolved::CheckedGlobalScheme,
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    work: &mut TypeWorkBudget,
) -> Result<(), ValidationError> {
    use crate::resolved::ResolvedQualificationFailure;
    let module = callable.name.id.module().ok_or_else(registry_error)?;
    let source = modules
        .get(&module)
        .and_then(|id| sources.get(id))
        .ok_or_else(registry_error)?;
    let coordinates = DeclarationCoordinates::from_module_source(module, source, work)?;
    let effect = registry
        .effect(callable.operation.owner())
        .ok_or_else(registry_error)?;
    coordinates.authenticate_effect(module, source, effect, work)?;
    charge(work, 1)?;
    let coordinate = coordinates
        .effects
        .get(callable.operation.owner().declaration() as usize)
        .ok_or_else(registry_error)?;
    let written = coordinate
        .callable
        .and_then(|index| coordinates.foreign_callables.get(index))
        .ok_or_else(registry_error)?;
    if callable.operation.owner().module() != module
        || callable.operation != crate::types::OperationId::new(effect.id, 0)
        || callable.name.id != crate::resolved::BinderId::resolved(module, written.binder)
        || callable.span != written.name
        || !matches!(callable.name.origin, Origin::Source(span) if span == written.name)
        || !same_name(source, written.name, &callable.name.spelling, work)?
        || checked.binder != callable.name.id
        || checked.origin != callable.name.origin
        || !same_name(source, written.name, &checked.spelling, work)?
        || !checked.scheme.requirements.is_empty()
    {
        return Err(registry_error());
    }
    authenticate_parameters(
        &written.parameters,
        &callable.type_parameters,
        registry,
        module,
        source,
        work,
    )?;
    authenticate_parameters(
        &written.parameters,
        &effect.parameters,
        registry,
        module,
        source,
        work,
    )?;
    charge(
        work,
        checked
            .scheme
            .type_parameters
            .len()
            .saturating_add(callable.type_parameters.len()),
    )?;
    if checked.scheme.type_parameters.len() != callable.type_parameters.len() {
        return Err(registry_error());
    }
    for (checked, parameter) in checked
        .scheme
        .type_parameters
        .iter()
        .zip(callable.type_parameters.iter())
    {
        if *checked != (parameter.id, Kind::Scope) {
            return Err(registry_error());
        }
    }
    let expected = crate::types::IterativeTypeOwner::new(
        registry
            .foreign_callable_value_type_with_budget(callable, work)
            .map_err(|why| {
                if why == ResolvedQualificationFailure::Resource {
                    resource()
                } else {
                    registry_error()
                }
            })?,
    );
    if !crate::types::same_type_with_budget(&expected, &checked.scheme.value_type, work)
        .map_err(|_| resource())?
    {
        return Err(registry_error());
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn authenticate_with_coordinate_loan(
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    work: &mut TypeWorkBudget,
    loan: &DeclarationCoordinateLoan<'_>,
) -> Result<OriginalDeclarationProvenance, ValidationError> {
    authenticate_with_coordinates(registry, sources, modules, work, Some(loan))
}

// Keep borrowed authority/context inputs and the mutable meter explicit here.

fn authenticate_with_coordinates(
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    work: &mut TypeWorkBudget,
    loan: Option<&DeclarationCoordinateLoan<'_>>,
) -> Result<OriginalDeclarationProvenance, ValidationError> {
    let mut original = OriginalDeclarationProvenance::default();
    for (module, source) in modules {
        charge(work, 1)?;
        let source = *sources.get(source).ok_or_else(registry_error)?;
        let shared = loan
            .map(|loan| loan.get(*module, source, work))
            .transpose()?;
        let fresh = if shared.is_none() {
            Some(DeclarationCoordinates::from_module_source(
                *module, source, work,
            )?)
        } else {
            None
        };
        let coordinates = shared
            .as_deref()
            .or(fresh.as_ref())
            .expect("one coordinate owner");
        // Only syntax is shared. Each immutable registry/context still proves
        // all declarations, retained resource binders and unused candidates.
        authenticate_module(
            registry,
            *module,
            source,
            sources,
            modules,
            coordinates,
            work,
            &mut original,
        )?;
        coordinates.resource_binders.authenticate(
            registry,
            *module,
            source,
            work,
            &mut original.generatives,
        )?;
        coordinates.resource_binders.unused_candidates(
            registry,
            *module,
            source,
            work,
            &mut original.ordering_candidates,
        )?;
    }
    charge(work, original.ordering_candidates.len())?;
    original
        .ordering_candidates
        .retain(|id| !original.generatives.contains(id));
    Ok(original)
}

fn registry_error() -> ValidationError {
    registry()
}

#[allow(clippy::too_many_arguments)]
fn authenticate_module(
    registry: &ResolvedRegistry,
    module: ModuleId,
    source: &SourceFile,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: &HashMap<ModuleId, SourceId>,
    coordinates: &DeclarationCoordinates,
    work: &mut TypeWorkBudget,
    original: &mut OriginalDeclarationProvenance,
) -> Result<(), ValidationError> {
    for nominal in registry.nominals() {
        charge(work, 1)?;
        if nominal.id.module() != module {
            continue;
        }
        let origin = original_span(&nominal.origin, work)?;
        let (expected, coordinate) = coordinates.nominal(origin, work)?;
        if nominal.id != NominalTypeId::new(module, expected) {
            return Err(registry_error());
        }
        match coordinate.role {
            NominalRole::Data {
                newtype,
                constructors,
                usage,
            } => {
                if nominal.declaration_kind
                    != if newtype {
                        ResolvedNominalDeclarationKind::Newtype
                    } else {
                        ResolvedNominalDeclarationKind::Data
                    }
                    || constructors != nominal.constructors.len()
                    || usage != nominal.usage
                {
                    return Err(registry_error());
                }
                // Imported aliases are display routes, not defining names.
            }
            NominalRole::ForeignAbstract { usage, contract } => {
                if nominal.declaration_kind != ResolvedNominalDeclarationKind::ForeignAbstract
                    || nominal.usage != usage
                    || !matches!(nominal.origin, Origin::Source(span) if span == coordinate.origin)
                {
                    return Err(registry_error());
                }
                coordinates
                    .foreign_abstracts
                    .get(contract)
                    .ok_or_else(registry_error)?
                    .authenticate(
                        nominal,
                        coordinates,
                        registry,
                        source,
                        sources,
                        modules,
                        work,
                    )?;
            }
            _ => return Err(registry_error()),
        }
        charge(work, 1)?;
        original
            .nominal_positions
            .try_reserve(1)
            .map_err(|_| resource())?;
        if original
            .nominal_positions
            .insert(nominal.id, (expected, origin))
            .is_some()
        {
            return Err(registry_error());
        }
    }

    charge(
        work,
        coordinates
            .lexical
            .len()
            .saturating_add(registry.lexical_nominals().len()),
    )?;
    let has_scopes = coordinates
        .lexical
        .iter()
        .any(|coordinate| coordinate.scope.is_some())
        || registry.lexical_nominals().iter().any(|nominal| {
            nominal.id.module() == module
                && nominal.declaration_kind == ResolvedNominalDeclarationKind::Scope
        });
    if has_scopes {
        let mut positions = HashMap::new();
        charge(work, coordinates.lexical.len())?;
        positions
            .try_reserve(coordinates.lexical.len())
            .map_err(|_| resource())?;
        for (position, coordinate) in coordinates.lexical.iter().enumerate() {
            if positions
                .insert(coordinate.origin, (position, coordinate))
                .is_some()
            {
                return Err(registry_error());
            }
        }
        for nominal in registry.lexical_nominals() {
            charge(work, 1)?;
            if nominal.id.module() != module {
                continue;
            }
            let Origin::Source(origin) = nominal.origin else {
                return Err(registry_error());
            };
            let (position, coordinate) = positions.get(&origin).ok_or_else(registry_error)?;
            if nominal.id != NominalTypeId::lexical(module, ordinal(*position)?) {
                return Err(registry_error());
            }
            if let Some(scope) = coordinate.scope {
                if nominal.declaration_kind != ResolvedNominalDeclarationKind::Scope
                    || nominal.usage != crate::types::ValueUsage::Unrestricted
                    || nominal
                        .support
                        .as_ref()
                        .is_none_or(|support| !support.is_empty())
                    || !nominal.constructors.is_empty()
                    || nominal.representation.is_some()
                    || nominal.representation_provenance.is_some()
                    || registry
                        .nominal_parameters(nominal.id)
                        .is_none_or(|parameters| !parameters.is_empty())
                    || !same_name(source, origin, &nominal.spelling, work)?
                {
                    return Err(registry_error());
                }
                charge(work, 1)?;
                original
                    .lexical_scope_positions
                    .try_reserve(1)
                    .map_err(|_| resource())?;
                if original
                    .lexical_scope_positions
                    .insert(nominal.id, (origin, scope))
                    .is_some()
                {
                    return Err(registry_error());
                }
            } else if nominal.declaration_kind != ResolvedNominalDeclarationKind::Newtype {
                return Err(registry_error());
            }
        }
    }

    for (id, _, origin) in registry.abstract_nominal_kind_entries() {
        charge(work, 1)?;
        if id.module() != module {
            continue;
        }
        let (expected, _) = coordinates.nominal(origin, work)?;
        if id != NominalTypeId::new(module, expected) {
            return Err(registry_error());
        }
    }
    for constructor in registry.constructors() {
        charge(work, 1)?;
        if constructor.owner.module() != module {
            continue;
        }
        // Derive the owner from its independently authenticated original span.
        let owner = registry
            .nominal(constructor.owner)
            .ok_or_else(registry_error)?;
        let owner_origin = original_span(&owner.origin, work)?;
        let (expected, coordinate) = coordinates.nominal(owner_origin, work)?;
        let constructor_origin = original_span(&constructor.origin, work)?;
        if !matches!(coordinate.role, NominalRole::Data { .. }) {
            return Err(registry_error());
        }
        charge(work, 1)?;
        let original = &coordinates.constructors[*coordinates
            .constructor_origins
            .get(&constructor_origin)
            .ok_or_else(registry_error)?];
        if original.owner != expected
            || constructor.owner != NominalTypeId::new(module, expected)
            || constructor.id != ConstructorId::new(constructor.owner, original.ordinal)
        {
            return Err(registry_error());
        }
    }
    for effect in registry.effects() {
        charge(work, 1)?;
        if effect.id.module() != module {
            continue;
        }

        coordinates.authenticate_effect(module, source, effect, work)?;
    }

    Ok(())
}

/// Preserve the old synthetic-Core coordinate fixtures when no usage syntax is
/// present, but never decide qualifier authentication from candidate flags alone.
/// A qualifier in any resident defining source activates exact correspondence,
/// so erasing every retained Linear/Affine flag cannot disable this check.
pub(super) fn authenticate_usage(
    registry: &ResolvedRegistry,
    sources: &HashMap<SourceId, &SourceFile>,
    modules: Option<&HashMap<ModuleId, SourceId>>,
    work: &mut TypeWorkBudget,
) -> Result<Option<OriginalDeclarationProvenance>, ValidationError> {
    let nominal_count = registry
        .nominals()
        .len()
        .checked_add(registry.lexical_nominals().len())
        .ok_or_else(resource)?;
    charge(work, nominal_count)?;
    let mut required = registry
        .nominals()
        .iter()
        .chain(registry.lexical_nominals())
        .any(|nominal| {
            nominal.usage != crate::types::ValueUsage::Unrestricted
                || matches!(
                    nominal.declaration_kind,
                    ResolvedNominalDeclarationKind::ForeignAbstract
                        | ResolvedNominalDeclarationKind::Scope
                )
        });
    for source in sources.values() {
        charge(work, source.text().len())?;
        let mut syntax = SyntaxBudget::loan(work.remaining());
        let lexed = lex_with_budget(source, &mut syntax);
        charge(work, syntax.consumed())?;
        let lexed = lexed.map_err(|_| resource())?;
        if lexed.resource_failure().is_some() {
            return Err(resource());
        }
        charge(work, lexed.tokens.len())?;
        required |= lexed.tokens.windows(2).any(|pair| {
            (matches!(&pair[0].kind, TokenKind::Identifier(name) if name == "linear" || name == "affine" || name == "foreign")
                && matches!(pair[1].kind, TokenKind::Type | TokenKind::Newtype))
                || (matches!(&pair[0].kind, TokenKind::Identifier(name) if name == "scope") && pair[1].kind == TokenKind::Less)
        });
    }
    if !required {
        return Ok(None);
    }
    let original = if let Some(modules) = modules {
        authenticate(registry, sources, modules, work)?
    } else {
        let mut relation = HashMap::new();
        charge(work, nominal_count)?;
        relation
            .try_reserve(nominal_count)
            .map_err(|_| resource())?;
        for nominal in registry
            .nominals()
            .iter()
            .chain(registry.lexical_nominals())
        {
            relation.insert(
                nominal.id.module(),
                original_span(&nominal.origin, work)?.source(),
            );
        }
        authenticate(registry, sources, &relation, work)?
    };
    Ok(Some(original))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core::EffectCoreBuilder,
        resolved::{
            ResolvedEffectDeclaration, ResolvedEffectOperation, ResolvedType,
            ResolvedTypeProvenance, ResolvedTypeProvenanceNode,
        },
        surface::{SurfaceModule, SurfaceTypeKind},
        types::{OperationId, Type},
    };
    use std::sync::Arc;

    fn source_span(source: &SourceFile, needle: &str) -> Span {
        let start = source.text().find(needle).unwrap();
        source
            .span(
                crate::source::ByteRange::new(start as u32, (start + needle.len()) as u32).unwrap(),
            )
            .unwrap()
    }

    fn authenticate_fixture(
        source: &SourceFile,
        registry: &ResolvedRegistry,
    ) -> Result<OriginalDeclarationProvenance, ValidationError> {
        authenticate(
            registry,
            &HashMap::from([(source.id(), source)]),
            &HashMap::from([(ModuleId::from(source.id()), source.id())]),
            &mut TypeWorkBudget::default(),
        )
    }

    fn foreign_abstract_registry(source: &SourceFile, corrupt: u8) -> ResolvedRegistry {
        use crate::{resolved::*, types::*};
        let module = ModuleId::from(source.id());
        let owner = NominalTypeId::new(module, 0);
        let parameter = ResolvedTypeVariable {
            id: TypeVariableId::resolved(module, 0),
            spelling: "S".to_owned(),
            kind: if corrupt == 1 {
                Kind::Type
            } else {
                Kind::Scope
            },
            origin: Origin::Source(source_span(source, "S")),
        };
        let support = ScopeSupport::new_with_budget(
            [SupportAtom::Scope(ScopeAtom::Variable(parameter.id))],
            &mut TypeWorkBudget::default(),
        )
        .unwrap();
        let representation_span = source_span(source, "Int @ {S}");
        let representation = Type::Qualified(
            Box::new(if corrupt == 5 { Type::Bool } else { Type::Int }),
            ValueUsage::Unrestricted,
            support.clone(),
        );
        let provenance = ResolvedTypeProvenance::new(
            vec![
                ResolvedTypeProvenanceNode::Fact(source_span(source, "Int")),
                ResolvedTypeProvenanceNode::Qualified {
                    span: representation_span,
                    ty: 0,
                    usage: None,
                    support: Some(Box::new([ResolvedSupportOccurrence {
                        atom: crate::types::SupportAtom::Scope(ScopeAtom::Variable(parameter.id)),
                        span: source
                            .span(
                                crate::source::ByteRange::new(
                                    representation_span.range().end() - 2,
                                    representation_span.range().end() - 1,
                                )
                                .unwrap(),
                            )
                            .unwrap(),
                    }])),
                },
            ],
            1,
        );
        ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: owner,
                declaration_kind: if corrupt == 2 {
                    ResolvedNominalDeclarationKind::Data
                } else {
                    ResolvedNominalDeclarationKind::ForeignAbstract
                },
                usage: ValueUsage::Linear,
                support: Some(if corrupt == 3 {
                    ScopeSupport::empty()
                } else {
                    support
                }),
                spelling: "Authority".to_owned(),
                constructors: Box::new([]),
                representation: if corrupt == 4 {
                    None
                } else {
                    Some(representation)
                },
                representation_provenance: Some(provenance),
                origin: Origin::Source(surface(source).type_declarations[0].span),
            }],
            vec![],
        )
        .with_type_parameters(vec![(owner, vec![parameter])])
    }

    #[test]
    fn qualified_declaration_authenticates_foreign_abstract_shape_scope_and_support() {
        let source = SourceFile::new(
            "abstract.ash",
            "pub foreign linear type Authority<S: Scope> : Int @ {S}\n",
        )
        .unwrap();
        authenticate_fixture(&source, &foreign_abstract_registry(&source, 0)).unwrap();
        authenticate_foreign_abstract_source(
            &foreign_abstract_registry(&source, 0),
            ModuleId::from(source.id()),
            &source,
            None,
            &mut TypeWorkBudget::default(),
        )
        .unwrap();
        for corrupt in 1..=5 {
            assert_eq!(
                authenticate_fixture(&source, &foreign_abstract_registry(&source, corrupt))
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry
            );
        }
    }

    fn lexical_scope_registry(source: &SourceFile, corrupt: u8) -> ResolvedRegistry {
        use crate::{resolved::ResolvedNominalType, types::*};
        let module = ModuleId::from(source.id());
        let mut nominals = Vec::new();
        for (ordinal, needle) in ["S", "T"].into_iter().enumerate() {
            nominals.push(ResolvedNominalType {
                id: NominalTypeId::lexical(
                    module,
                    if corrupt == 1 {
                        1 - ordinal as u32
                    } else {
                        ordinal as u32
                    },
                ),
                declaration_kind: if corrupt == 2 {
                    ResolvedNominalDeclarationKind::Newtype
                } else {
                    ResolvedNominalDeclarationKind::Scope
                },
                usage: ValueUsage::Unrestricted,
                support: Some(if corrupt == 3 {
                    ScopeSupport::new_with_budget(
                        [SupportAtom::Scope(ScopeAtom::Nominal(
                            NominalTypeId::lexical(module, 0),
                        ))],
                        &mut TypeWorkBudget::default(),
                    )
                    .unwrap()
                } else {
                    ScopeSupport::empty()
                }),
                spelling: needle.to_owned(),
                constructors: Box::new([]),
                representation: None,
                representation_provenance: None,
                origin: Origin::Source(source_span(source, needle)),
            });
        }
        ResolvedRegistry::default()
            .with_lexical_nominals_with_budget(
                nominals,
                vec![],
                vec![],
                &mut TypeWorkBudget::default(),
            )
            .unwrap()
    }

    #[test]
    fn qualified_declaration_authenticates_exact_lexical_scope_ids_and_roles() {
        let source = SourceFile::new(
            "scope.ash",
            "main : Unit -> Unit\nmain () = scope<S> {\nscope<T> {\n()\n}\n}\n",
        )
        .unwrap();
        let registry = lexical_scope_registry(&source, 0);
        let mut empty = TypeWorkBudget::with_limit(0);
        assert_eq!(
            authenticate_usage(
                &registry,
                &HashMap::new(),
                Some(&HashMap::new()),
                &mut empty
            )
            .unwrap_err()
            .reason(),
            ValidationReason::Resource,
            "examining retained Scope roles must consume the caller's ledger",
        );
        let original = authenticate_fixture(&source, &lexical_scope_registry(&source, 0)).unwrap();
        assert_eq!(
            original.lexical_scope_positions
                [&NominalTypeId::lexical(ModuleId::from(source.id()), 0)],
            (
                source_span(&source, "S"),
                source_span(&source, "scope<S> {\nscope<T> {\n()\n}\n}")
            )
        );
        for corrupt in 1..=3 {
            assert_eq!(
                authenticate_fixture(&source, &lexical_scope_registry(&source, corrupt))
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry
            );
        }
    }

    #[test]
    fn qualified_declaration_authenticates_original_address_routes_without_spelling_authority() {
        use crate::{resolved::*, types::*};
        let foreign = SourceFile::new(
            "builtin-foreign.ash",
            crate::module::foreign_builtin_source_text(),
        )
        .unwrap();
        let foreign_module = ModuleId::builtin_foreign_for_test(801);
        let address = NominalTypeId::new(foreign_module, 0);
        for (import, representation, corrupt) in [
            ("import @builtin.foreign as F", "F.Address", false),
            (
                "import @builtin.foreign (Address as Pointer)",
                "Pointer",
                false,
            ),
            ("import @builtin.foreign as F", "(F.Address)", false),
            ("import another as F", "F.Address", true),
            ("import @builtin.foreign as F", "Int", true),
        ] {
            let source = SourceFile::new(
                "address.ash",
                format!("{import}\nforeign type Opaque : {representation}\n"),
            )
            .unwrap();
            let module = ModuleId::from(source.id());
            let owner = NominalTypeId::new(module, 0);
            let representation_start = source.text().rfind(representation).unwrap() as u32;
            let representation_span = source
                .span(
                    crate::source::ByteRange::new(
                        representation_start,
                        representation_start + representation.len() as u32,
                    )
                    .unwrap(),
                )
                .unwrap();
            let registry = ResolvedRegistry::new(
                vec![ResolvedNominalType {
                    id: owner,
                    declaration_kind: ResolvedNominalDeclarationKind::ForeignAbstract,
                    usage: ValueUsage::Unrestricted,
                    support: Some(ScopeSupport::empty()),
                    spelling: "Opaque".to_owned(),
                    constructors: Box::new([]),
                    representation: Some(Type::Nominal(address)),
                    representation_provenance: Some(ResolvedTypeProvenance::new(
                        vec![ResolvedTypeProvenanceNode::Fact(representation_span)],
                        0,
                    )),
                    origin: Origin::Source(surface(&source).type_declarations[0].span),
                }],
                vec![],
            );
            // This is declaration correspondence only. The ordinary Core kind
            // checker separately requires the original Address registry fact.
            let sources = HashMap::from([(source.id(), &source), (foreign.id(), &foreign)]);
            let modules = HashMap::from([(module, source.id()), (foreign_module, foreign.id())]);
            let result = authenticate(
                &registry,
                &sources,
                &modules,
                &mut TypeWorkBudget::default(),
            );
            assert_eq!(
                result.err().map(|error| error.reason()),
                corrupt.then_some(ValidationReason::Registry),
                "import={import}, representation={representation}"
            );
        }
    }

    #[test]
    fn qualified_declaration_authentication_has_exact_cumulative_work() {
        let source = SourceFile::new(
            "abstract-work.ash",
            "pub foreign linear type Authority<S: Scope> : Int @ {S}\n",
        )
        .unwrap();
        let registry = foreign_abstract_registry(&source, 0);
        let sources = HashMap::from([(source.id(), &source)]);
        let modules = HashMap::from([(ModuleId::from(source.id()), source.id())]);
        let callable_source = SourceFile::new("callable-work.ash", "pub foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Release<S: Scope,T: Scope> : Unit -> Unit state {S: Live -> Live,T: Live -> Live} {\nname \"release\"\ncallable release\n}\n}\n").unwrap();
        let (callable_registry, callable, checked) = foreign_callable_fixture(&callable_source);
        let callable_sources = HashMap::from([(callable_source.id(), &callable_source)]);
        let callable_modules =
            HashMap::from([(ModuleId::from(callable_source.id()), callable_source.id())]);
        for native in [false, true] {
            let operation = |work: &mut TypeWorkBudget| {
                if native {
                    authenticate_foreign_callable(
                        &callable,
                        &checked,
                        &callable_registry,
                        &callable_sources,
                        &callable_modules,
                        work,
                    )
                } else {
                    authenticate(&registry, &sources, &modules, work).map(|_| ())
                }
            };
            let mut measured = TypeWorkBudget::default();
            operation(&mut measured).unwrap();
            let total = measured.used();
            for prefix in [0, 37] {
                let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
                short.charge(prefix).unwrap();
                assert_eq!(
                    operation(&mut short).unwrap_err().reason(),
                    ValidationReason::Resource
                );
                for _ in 0..2 {
                    let mut exact = TypeWorkBudget::with_limit(prefix + total);
                    exact.charge(prefix).unwrap();
                    operation(&mut exact).unwrap();
                    assert_eq!(exact.used(), prefix + total);
                    assert_eq!(
                        operation(&mut exact).unwrap_err().reason(),
                        ValidationReason::Resource
                    );
                }
            }
        }
    }

    fn foreign_callable_fixture(
        source: &SourceFile,
    ) -> (
        ResolvedRegistry,
        crate::resolved::ResolvedForeignCallable,
        crate::resolved::CheckedGlobalScheme,
    ) {
        use crate::{
            foreign::{
                checked_source::{ForeignBindingContext, NativeLibraryId, bind_foreign_symbol},
                source_contract::prepare_foreign_library,
            },
            interface::ConstrainedScheme,
            resolved::*,
            types::*,
        };
        let module = ModuleId::from(source.id());
        let surface = surface(source);
        let library = &surface.foreign_libraries[0];
        let symbol = library
            .members
            .iter()
            .find_map(|member| match member {
                crate::surface::SurfaceForeignMember::Symbol(symbol) => Some(symbol),
                _ => None,
            })
            .unwrap();
        let parameters = |offset| {
            symbol
                .type_parameters
                .as_ref()
                .unwrap()
                .iter()
                .enumerate()
                .map(|(index, parameter)| ResolvedTypeVariable {
                    id: TypeVariableId::resolved(module, offset + index as u32),
                    spelling: parameter.name.text.clone(),
                    kind: Kind::Scope,
                    origin: Origin::Source(parameter.name.span),
                })
                .collect::<Vec<_>>()
        };
        let native_parameters = parameters(0);
        let callable_parameters = parameters(2);
        let effect_id = EffectId::new(module, 0);
        let signature = Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(
                Type::Unit,
                EffectRow::empty(),
                AuthorityContract::new_with_budget(
                    native_parameters.iter().map(|parameter| {
                        AuthorityStep::new(
                            ScopeAtom::Variable(parameter.id),
                            ScopePhase::Live,
                            ScopePhase::Live,
                        )
                    }),
                    &mut TypeWorkBudget::default(),
                )
                .unwrap(),
            ),
        );
        let mut effect = ResolvedEffectDeclaration {
            id: effect_id,
            public: library.public,
            spelling: symbol.name.text.clone(),
            parameters: native_parameters.clone().into_boxed_slice(),
            native_contract: None,
            operations: Box::new([ResolvedEffectOperation {
                id: OperationId::new(effect_id, 0),
                spelling: "call".to_owned(),
                annotation: ResolvedType {
                    ty: signature,
                    provenance: ResolvedTypeProvenance::new(
                        vec![ResolvedTypeProvenanceNode::Fact(symbol.ty.span)],
                        0,
                    ),
                    origin: Origin::Source(symbol.ty.span),
                    span: symbol.ty.span,
                },
                origin: Origin::Source(symbol.span),
                span: symbol.span,
            }]),
            origin: Origin::Source(symbol.span),
            span: symbol.span,
        };
        let mut registry = ResolvedRegistry::default()
            .with_additional_type_variables(
                native_parameters
                    .iter()
                    .chain(callable_parameters.iter())
                    .cloned(),
            )
            .with_effects(vec![
                clone_resolved_effect_with_budget(&effect, &mut TypeWorkBudget::default()).unwrap(),
            ]);
        let native = Arc::new(
            bind_foreign_symbol(
                NativeLibraryId::new(module, 0),
                Arc::new(prepare_foreign_library(module, library).unwrap()),
                0,
                &effect,
                &ForeignBindingContext::new(&registry),
                &mut TypeWorkBudget::default(),
            )
            .unwrap(),
        );
        effect.native_contract = Some(Arc::clone(&native));
        registry = registry.with_effects(vec![effect]);
        registry
            .retain_native_symbol(native, &mut TypeWorkBudget::default())
            .unwrap();
        let name = symbol.callable.as_ref().unwrap();
        let callable = ResolvedForeignCallable {
            name: Binder {
                id: BinderId::resolved(module, 0),
                spelling: name.text.clone(),
                origin: Origin::Source(name.span),
            },
            type_parameters: callable_parameters.into_boxed_slice(),
            operation: OperationId::new(effect_id, 0),
            operation_parameters: native_parameters
                .iter()
                .map(|parameter| parameter.id)
                .collect(),
            span: name.span,
        };
        let checked = CheckedGlobalScheme {
            capture: Default::default(),
            binder: callable.name.id,
            spelling: callable.name.spelling.clone(),
            scheme: ConstrainedScheme {
                type_parameters: callable
                    .type_parameters
                    .iter()
                    .map(|parameter| (parameter.id, Kind::Scope))
                    .collect(),
                requirements: Box::new([]),
                value_type: registry
                    .foreign_callable_value_type_with_budget(
                        &callable,
                        &mut TypeWorkBudget::default(),
                    )
                    .unwrap(),
            },
            origin: callable.name.origin.clone(),
        };
        (registry, callable, checked)
    }

    #[test]
    fn qualified_declaration_authenticates_native_callable_name_map_and_scheme() {
        let source = SourceFile::new("callable.ash", "pub foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Release<S: Scope,T: Scope> : Unit -> Unit state {S: Live -> Live,T: Live -> Live} {\nname \"release\"\ncallable release\n}\n}\n").unwrap();
        for corrupt in 0..=7 {
            let (registry, mut callable, mut checked) = foreign_callable_fixture(&source);
            match corrupt {
                1 => callable.span = source_span(&source, "Release"),
                2 => {
                    callable.operation =
                        OperationId::new(EffectId::new(ModuleId::from(source.id()), 1), 0)
                }
                3 => callable.operation_parameters.swap(0, 1),
                4 => callable.type_parameters.swap(0, 1),
                5 => checked.scheme.type_parameters.swap(0, 1),
                6 => checked.scheme.value_type = Type::Unit,
                7 => checked.origin = Origin::Source(source_span(&source, "Release")),
                _ => {}
            }
            let result = authenticate_foreign_callable(
                &callable,
                &checked,
                &registry,
                &HashMap::from([(source.id(), &source)]),
                &HashMap::from([(ModuleId::from(source.id()), source.id())]),
                &mut TypeWorkBudget::default(),
            );
            if corrupt == 0 {
                result.unwrap();
            } else {
                assert_eq!(result.unwrap_err().reason(), ValidationReason::Registry);
            }
        }
    }

    #[test]
    fn qualified_declaration_rejects_native_library_visibility_erasure() {
        let source = SourceFile::new("callable-visibility.ash", "pub foreign library Native {\nprofile \"x86_64-unknown-linux-gnu\"\nsymbol Release<S: Scope,T: Scope> : Unit -> Unit state {S: Live -> Live,T: Live -> Live} {\nname \"release\"\ncallable release\n}\n}\n").unwrap();
        let (registry, callable, checked) = foreign_callable_fixture(&source);
        let mut effect = crate::resolved::clone_resolved_effect_with_budget(
            &registry.effects()[0],
            &mut TypeWorkBudget::default(),
        )
        .unwrap();
        effect.public = false;
        let registry = registry.with_effects(vec![effect]);
        assert_eq!(
            authenticate_foreign_callable(
                &callable,
                &checked,
                &registry,
                &HashMap::from([(source.id(), &source)]),
                &HashMap::from([(ModuleId::from(source.id()), source.id())]),
                &mut TypeWorkBudget::default()
            )
            .unwrap_err()
            .reason(),
            ValidationReason::Registry
        );
    }

    fn surface(source: &SourceFile) -> SurfaceModule {
        let tree = crate::parser::parse(crate::lexer::lex(source).unwrap());
        crate::parser::project_module(source, &tree).unwrap()
    }

    fn original_registry_phase(
        source: &SourceFile,
        registry: ResolvedRegistry,
    ) -> Result<(), ValidationError> {
        original_registry_phase_modules(
            &[source],
            &[(ModuleId::from(source.id()), source.id())],
            registry,
        )
    }

    fn original_registry_phase_modules(
        sources: &[&SourceFile],
        modules: &[(ModuleId, SourceId)],
        registry: ResolvedRegistry,
    ) -> Result<(), ValidationError> {
        let source = sources[0];
        let mut builder = EffectCoreBuilder::with_effect_registry(Arc::new(registry));
        let root = builder
            .unit(
                Type::Unit,
                Origin::Source(
                    source
                        .span(crate::source::ByteRange::new(0, 1).unwrap())
                        .unwrap(),
                ),
            )
            .unwrap();
        let program = builder.finish(root).unwrap();
        let validator = super::super::Validator::new_modules(&program, sources, modules).unwrap();
        // Exercise the production original registry-admission phase, including
        // the independent source proof before any registry ordering. This does
        // not stand in for a complete resource forest or native execution.
        let provenance = authenticate(
            &program.registry,
            &sources
                .iter()
                .map(|source| (source.id(), *source))
                .collect(),
            &modules.iter().copied().collect(),
            &mut TypeWorkBudget::default(),
        )?;
        validator
            .validate_registry_with_original_provenance(Some(&provenance))
            .map(|_| ())
    }

    #[test]
    fn original_coordinate_authentication_preserves_work_and_rejects_missing_or_donor_sources() {
        let source = SourceFile::new(
            "ordinary.ash",
            "effect First {\none : Unit -> Unit\n}\neffect Second {\ntwo : Unit -> Unit\n}\n",
        )
        .unwrap();
        let registry = effect_registry(&source, [0, 1]);
        let module = ModuleId::from(source.id());
        let sources = HashMap::from([(source.id(), &source)]);
        let modules = HashMap::from([(module, source.id())]);
        let mut measured = TypeWorkBudget::default();
        authenticate(&registry, &sources, &modules, &mut measured).unwrap();
        let total = measured.used();
        for prefix in [0usize, 41] {
            let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
            short.charge(prefix).unwrap();
            assert_eq!(
                authenticate(&registry, &sources, &modules, &mut short)
                    .unwrap_err()
                    .reason(),
                ValidationReason::Resource
            );
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + total);
                exact.charge(prefix).unwrap();
                authenticate(&registry, &sources, &modules, &mut exact).unwrap();
                assert_eq!(exact.used(), prefix + total);
            }
        }
        assert_eq!(
            authenticate(
                &registry,
                &HashMap::new(),
                &modules,
                &mut TypeWorkBudget::default()
            )
            .unwrap_err()
            .reason(),
            ValidationReason::Registry
        );
        let donor = SourceFile::new("same-shape-donor.ash", source.text()).unwrap();
        assert_eq!(
            authenticate(
                &registry,
                &HashMap::from([(donor.id(), &donor)]),
                &HashMap::from([(module, donor.id())]),
                &mut TypeWorkBudget::default()
            )
            .unwrap_err()
            .reason(),
            ValidationReason::Registry
        );
    }

    #[test]
    fn coordinate_loan_never_reuses_registry_or_original_binder_authority() {
        let source_arena = [SourceFile::new(
            "ordinary.ash",
            "effect First {\none : Unit -> Unit\n}\neffect Second {\ntwo : Unit -> Unit\n}\n",
        )
        .unwrap()];
        let source = &source_arena[0];
        let module = ModuleId::from(source.id());
        let module_arena = [module];
        let registry = effect_registry(source, [0, 1]);
        let permuted = effect_registry(source, [1, 0]);
        let sources = HashMap::from([(source.id(), source)]);
        let modules = HashMap::from([(module, source.id())]);
        let mut work = TypeWorkBudget::default();
        let loan = DeclarationCoordinateLoan::new(&source_arena, &module_arena, &mut work).unwrap();
        let cold = authenticate(&registry, &sources, &modules, &mut work).unwrap();
        let original =
            authenticate_with_coordinate_loan(&registry, &sources, &modules, &mut work, &loan)
                .unwrap();
        assert_eq!(original.nominal_positions, cold.nominal_positions);
        // The same source syntax can authenticate another valid projection,
        // but that view must receive its own empty provenance, not the earlier
        // complete view's retained positions or ordering/binder facts.
        let projected = authenticate_with_coordinate_loan(
            &ResolvedRegistry::default(),
            &sources,
            &modules,
            &mut work,
            &loan,
        )
        .unwrap();
        assert!(original.nominal_positions.is_empty());
        assert!(projected.nominal_positions.is_empty());
        assert!(projected.generatives.is_empty());
        assert!(projected.ordering_candidates.is_empty());
        let retained = loan.get(module, source, &mut work).unwrap();
        assert_eq!(
            authenticate_with_coordinate_loan(&permuted, &sources, &modules, &mut work, &loan,)
                .unwrap_err()
                .reason(),
            ValidationReason::Registry
        );
        assert!(Arc::ptr_eq(
            &retained,
            &loan.get(module, source, &mut work).unwrap()
        ));
        let again =
            authenticate_with_coordinate_loan(&registry, &sources, &modules, &mut work, &loan)
                .unwrap();
        assert_eq!(again.nominal_positions, original.nominal_positions);

        // A clone has identical bytes and SourceId, and passes the cold proof.
        // It is still another source object and cannot use this operation loan.
        let clone = source.clone();
        let cloned_sources = HashMap::from([(clone.id(), &clone)]);
        authenticate(&registry, &cloned_sources, &modules, &mut work).unwrap();
        assert_eq!(
            authenticate_with_coordinate_loan(
                &registry,
                &cloned_sources,
                &modules,
                &mut work,
                &loan,
            )
            .unwrap_err()
            .reason(),
            ValidationReason::Registry
        );
    }

    #[test]
    fn coordinate_loan_whole_original_admission_keeps_cumulative_work() {
        let source_arena = [SourceFile::new(
            "ordinary.ash",
            "effect First {\none : Unit -> Unit\n}\neffect Second {\ntwo : Unit -> Unit\n}\n",
        )
        .unwrap()];
        let source = &source_arena[0];
        let module = ModuleId::from(source.id());
        let module_arena = [module];
        let registry = effect_registry(source, [0, 1]);
        let sources = HashMap::from([(source.id(), source)]);
        let modules = HashMap::from([(module, source.id())]);
        let operation = |work: &mut TypeWorkBudget| -> Result<(), ValidationError> {
            let loan = DeclarationCoordinateLoan::new(&source_arena, &module_arena, work)?;
            let first =
                authenticate_with_coordinate_loan(&registry, &sources, &modules, work, &loan)?;
            let second =
                authenticate_with_coordinate_loan(&registry, &sources, &modules, work, &loan)?;
            assert_eq!(first.nominal_positions, second.nominal_positions);
            Ok(())
        };
        let mut measured = TypeWorkBudget::default();
        operation(&mut measured).unwrap();
        let cost = measured.used();
        for prefix in [0, 17] {
            let mut short = TypeWorkBudget::with_limit(prefix + cost - 1);
            short.charge(prefix).unwrap();
            assert_eq!(
                operation(&mut short).unwrap_err().reason(),
                ValidationReason::Resource
            );
            assert!(short.used() <= short.limit());
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + cost);
                exact.charge(prefix).unwrap();
                operation(&mut exact).unwrap();
                assert_eq!(exact.used(), prefix + cost);
                assert_eq!(
                    operation(&mut exact).unwrap_err().reason(),
                    ValidationReason::Resource
                );
            }
        }
    }

    fn effect_registry(source: &SourceFile, permutation: [u32; 2]) -> ResolvedRegistry {
        let module = ModuleId::from(source.id());
        let declarations = surface(source);
        let effects = declarations
            .effects
            .iter()
            .zip(permutation)
            .map(|(effect, ordinal)| {
                let id = EffectId::new(module, ordinal);
                let operation = &effect.operations[0];
                let SurfaceTypeKind::Function(function) = &operation.annotation.kind else {
                    panic!("function fixture")
                };
                let annotation = operation.annotation.span;
                let provenance = ResolvedTypeProvenance::new(
                    vec![
                        ResolvedTypeProvenanceNode::Fact(function.domain.span),
                        ResolvedTypeProvenanceNode::Fact(function.codomain.span),
                        ResolvedTypeProvenanceNode::Function {
                            authority: Box::new([]),
                            span: annotation,
                            domain: 0,
                            codomain: 1,
                            effect_arguments: Box::new([]),
                        },
                    ],
                    2,
                );
                ResolvedEffectDeclaration {
                    native_contract: None,
                    id,
                    public: effect.public,
                    spelling: effect.name.text.clone(),
                    parameters: Box::new([]),
                    operations: Box::new([ResolvedEffectOperation {
                        id: OperationId::new(id, 0),
                        spelling: operation.name.text.clone(),
                        annotation: ResolvedType {
                            ty: Type::Function(Box::new(Type::Unit), Box::new(Type::Unit)),
                            provenance,
                            origin: Origin::Source(annotation),
                            span: annotation,
                        },
                        origin: Origin::Source(operation.span),
                        span: operation.span,
                    }]),
                    origin: Origin::Source(effect.name.span),
                    span: effect.span,
                }
            })
            .collect();
        // Rebuild positions, owner definitions/signatures and operation IDs
        // together, so incoming table consistency cannot authenticate a slot.
        ResolvedRegistry::default().with_effects(effects)
    }

    #[test]
    fn original_admission_rejects_coherent_effect_id_and_operation_permutation() {
        let source = SourceFile::new(
            "effects.ash",
            "effect Earlier {\nfirst : Unit -> Unit\n}\neffect Later {\nsecond : Unit -> Unit\n}\n",
        )
        .unwrap();
        for (permutation, expected) in [([0, 1], None), ([1, 0], Some(ValidationReason::Registry))]
        {
            let registry = effect_registry(&source, permutation);
            registry
                .authenticate_owner_definitions(&mut TypeWorkBudget::default())
                .unwrap();
            for effect in registry.effects() {
                assert_eq!(registry.effect(effect.id), Some(effect));
                assert_eq!(effect.operations[0].id.owner(), effect.id);
            }
            assert_eq!(
                original_registry_phase(&source, registry)
                    .err()
                    .map(|error| error.reason()),
                expected
            );
        }
    }

    // This checks the body-free provenance mechanism against genuine resolver
    // records. The surrounding test separately requires whole checked Source
    // admission, pending publication and independent Core; this helper grants
    // no native or executable authority.

    #[test]
    fn value_usage_source_activation_work_is_exact_cumulative_and_retryable() {
        let source = SourceFile::new("usage.ash", "type Ticket = Ticket(Int)\n").unwrap();
        // Neither this ordinary source nor the empty candidate view activates
        // full declaration authentication, but the lexical scan must complete.
        let registry = ResolvedRegistry::default();
        let sources = HashMap::from([(source.id(), &source)]);
        let modules = HashMap::from([(ModuleId::from(source.id()), source.id())]);
        let mut truncated = TypeWorkBudget::with_limit(source.text().len());
        assert_eq!(
            authenticate_usage(&registry, &sources, Some(&modules), &mut truncated)
                .expect_err("a refused lexical scan cannot authorize the candidate view")
                .reason(),
            ValidationReason::Resource,
        );
        assert_eq!(truncated.used(), source.text().len());

        let mut measured = TypeWorkBudget::default();
        authenticate_usage(&registry, &sources, Some(&modules), &mut measured).unwrap();
        let lexed = crate::lexer::lex(&source).unwrap();
        assert!(lexed.diagnostics.is_empty());
        let total = source.text().len() + 2 * lexed.tokens.len();
        assert_eq!(measured.used(), total);
        for prefix in [0usize, 37] {
            let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
            short.charge(prefix).unwrap();
            assert_eq!(
                authenticate_usage(&registry, &sources, Some(&modules), &mut short)
                    .unwrap_err()
                    .reason(),
                ValidationReason::Resource,
            );
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + total);
                exact.charge(prefix).unwrap();
                authenticate_usage(&registry, &sources, Some(&modules), &mut exact).unwrap();
                assert_eq!(exact.used(), prefix + total);
            }
        }
    }

    #[test]
    fn declaration_coordinate_work_is_exact_cumulative_and_retryable() {
        let source = SourceFile::new("coordinates.ash", "type First = One\n| Two(Int)\neffect Before {\ncall : Unit -> Unit\n}\nnewtype Last = Last(Int)\n").unwrap();
        let mut measured = TypeWorkBudget::default();
        let coordinates = DeclarationCoordinates::from_source(&source, &mut measured).unwrap();
        assert_eq!(coordinates.nominals.len(), 2);
        assert_eq!(coordinates.constructors.len(), 3);
        assert_eq!(coordinates.constructors[2].owner, 1);
        let total = measured.used();
        for prefix in [0usize, 37] {
            let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
            short.charge(prefix).unwrap();
            assert_eq!(
                DeclarationCoordinates::from_source(&source, &mut short)
                    .err()
                    .unwrap()
                    .reason(),
                ValidationReason::Resource
            );
            for _ in 0..2 {
                let mut exact = TypeWorkBudget::with_limit(prefix + total);
                exact.charge(prefix).unwrap();
                let retry = DeclarationCoordinates::from_source(&source, &mut exact).unwrap();
                assert_eq!(retry.nominals.len(), 2);
                assert_eq!(exact.used(), prefix + total);
            }
        }
    }

    #[test]
    fn syntax_loan_returns_lexer_parser_and_recovery_consumption_on_refusal() {
        let source = SourceFile::new("short.ash", "type Value = Make\n").unwrap();
        for extra in [1usize, 10] {
            let mut work = TypeWorkBudget::with_limit(source.text().len() + extra);
            assert_eq!(
                DeclarationCoordinates::from_source(&source, &mut work)
                    .err()
                    .unwrap()
                    .reason(),
                ValidationReason::Resource
            );
            assert_eq!(work.used(), source.text().len() + extra);
        }
        let malformed = SourceFile::new("malformed.ash", "type Value =\n").unwrap();
        let mut work = TypeWorkBudget::default();
        assert_eq!(
            DeclarationCoordinates::from_source(&malformed, &mut work)
                .err()
                .unwrap()
                .reason(),
            ValidationReason::Registry
        );
        assert!(work.used() > malformed.text().len());
    }
    fn callable_ordering_registry(
        source: &SourceFile,
        mutate: impl FnOnce(
            &mut crate::resolved::BinderId,
            &mut Vec<crate::resolved::ResolvedTypeVariable>,
        ),
        retain_row: bool,
    ) -> (ResolvedRegistry, Vec<TypeVariableId>, Vec<TypeVariableId>) {
        let (original, callable, _) = foreign_callable_fixture(source);
        let effect = original.effect(callable.operation.owner()).unwrap().clone();
        let native_ids = effect
            .parameters
            .iter()
            .map(|parameter| parameter.id)
            .collect();
        let symbol = original.native_symbol(callable.operation).unwrap().clone();
        let mut owner = callable.name.id;
        let mut parameters = callable.type_parameters.to_vec();
        let callable_ids = parameters.iter().map(|parameter| parameter.id).collect();
        mutate(&mut owner, &mut parameters);
        let mut registry = ResolvedRegistry::default();
        if retain_row {
            registry = registry
                .with_image_global_parameters(
                    vec![(owner, parameters)],
                    &mut TypeWorkBudget::default(),
                )
                .unwrap();
        }
        registry = registry
            .with_additional_type_variables(effect.parameters.iter().cloned())
            .with_effects(vec![effect]);
        registry
            .retain_native_symbol(symbol, &mut TypeWorkBudget::default())
            .unwrap();
        (registry, callable_ids, native_ids)
    }

    fn callable_ordering_source() -> SourceFile {
        SourceFile::new("callable-ordering.ash", "pub foreign library Native {\n    profile \"x86_64-unknown-linux-gnu\"\n    symbol Touch<S: Scope,T: Scope> : Unit -> Unit state {S: Live -> Live,T: Live -> Live} {\n        name \"touch\"\n        callable touch\n    }\n}\n").unwrap()
    }

    fn callable_ordering(
        registry: &ResolvedRegistry,
        source: &SourceFile,
        work: &mut TypeWorkBudget,
    ) -> Result<HashSet<TypeVariableId>, ValidationError> {
        authenticate_foreign_callable_ordering(
            registry,
            &HashMap::from([(source.id(), source)]),
            &HashMap::from([(ModuleId::from(source.id()), source.id())]),
            work,
        )
    }

    #[test]
    fn native_callable_ordering_admits_only_the_independent_source_global_parameter_row() {
        let source = callable_ordering_source();
        let (registry, callable, native) = callable_ordering_registry(&source, |_, _| {}, true);
        let actual = callable_ordering(&registry, &source, &mut TypeWorkBudget::default()).unwrap();
        assert_eq!(actual, callable.into_iter().collect());
        assert!(native.iter().all(|id| !actual.contains(id)));
    }

    #[test]
    fn native_callable_ordering_refuses_wrong_formal_order_kind_and_source_coordinate() {
        let source = callable_ordering_source();
        let (_, authored, _) = foreign_callable_fixture(&source);
        let native_id = authored.operation_parameters[0];
        for corrupt in 0..4 {
            let (registry, _, _) = callable_ordering_registry(
                &source,
                |_, parameters| match corrupt {
                    0 => parameters.swap(0, 1),
                    1 => parameters[0].kind = Kind::Type,
                    2 => parameters[0].origin = Origin::Source(source_span(&source, "callable")),
                    3 => parameters[0].id = native_id,
                    _ => unreachable!(),
                },
                true,
            );
            assert_eq!(
                callable_ordering(&registry, &source, &mut TypeWorkBudget::default())
                    .unwrap_err()
                    .reason(),
                ValidationReason::Registry,
                "mutation {corrupt}"
            );
        }
    }

    #[test]
    fn projected_native_effect_without_its_callable_row_gets_no_ordering_exemption() {
        let source = callable_ordering_source();
        let (registry, _, _) = callable_ordering_registry(&source, |_, _| {}, false);
        assert!(
            callable_ordering(&registry, &source, &mut TypeWorkBudget::default())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn an_unrelated_global_row_cannot_claim_native_callable_parameter_ordering() {
        let source = callable_ordering_source();
        let (registry, _, _) = callable_ordering_registry(
            &source,
            |owner, _| {
                *owner = crate::resolved::BinderId::resolved(ModuleId::from(source.id()), 99);
            },
            true,
        );
        assert!(
            callable_ordering(&registry, &source, &mut TypeWorkBudget::default())
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn native_callable_ordering_requires_the_original_registered_symbol_arc() {
        let source = callable_ordering_source();
        let (registry, _, _) = callable_ordering_registry(&source, |_, _| {}, true);
        let mut effect = registry.effects()[0].clone();
        let original = registry.native_symbol(effect.operations[0].id).unwrap();
        let alternate = std::sync::Arc::new(
            crate::foreign::checked_source::bind_foreign_symbol(
                original.library(),
                std::sync::Arc::clone(original.prepared()),
                original.symbol_index(),
                &effect,
                &crate::foreign::checked_source::ForeignBindingContext::new(&registry),
                &mut TypeWorkBudget::default(),
            )
            .unwrap(),
        );
        assert_eq!(original.as_ref(), alternate.as_ref());
        assert!(!std::sync::Arc::ptr_eq(original, &alternate));
        effect.native_contract = Some(alternate);
        let registry = registry.with_effects(vec![effect]);
        assert_eq!(
            callable_ordering(&registry, &source, &mut TypeWorkBudget::default())
                .unwrap_err()
                .reason(),
            ValidationReason::Registry
        );
    }

    #[test]
    fn native_callable_ordering_charges_every_cumulative_work_prefix() {
        let source = callable_ordering_source();
        let (registry, _, _) = callable_ordering_registry(&source, |_, _| {}, true);
        let mut measured = TypeWorkBudget::default();
        let expected = callable_ordering(&registry, &source, &mut measured).unwrap();
        let total = measured.used();
        assert!(total > 0);
        for prefix in [0, 19] {
            for suffix in 0..total {
                let mut short = TypeWorkBudget::with_limit(prefix + suffix);
                short.charge(prefix).unwrap();
                assert_eq!(
                    callable_ordering(&registry, &source, &mut short)
                        .unwrap_err()
                        .reason(),
                    ValidationReason::Resource
                );
            }
            let mut exact = TypeWorkBudget::with_limit(prefix + total);
            exact.charge(prefix).unwrap();
            assert_eq!(
                callable_ordering(&registry, &source, &mut exact).unwrap(),
                expected
            );
            assert_eq!(exact.used(), prefix + total);
        }
    }
}
