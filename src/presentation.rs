//! Borrowed compile-time presentation. Runtime reporting is a separate path.

use std::{
    io::{self, Write},
    path::Path,
};

use crate::{
    diagnostic::{Diagnostic, SourceLabel, compare_source_spans},
    lexer::LexReason,
    message::{Catalogue, CatalogueError, Message},
    module::{GraphDiagnostic, LoadGraphError, ModuleSyntaxFailure, io_kind_name},
    parser::{
        FoundToken, ParseContext, ParseDiagnostic, ParseReason, ResourceFailure,
        SynchronizationBoundary,
    },
    source::{
        ByteRange, DeclarationProvenance, SourceError, SourceFile, SourceLocation, Span,
        line_column_in_text,
    },
};

/// A missing fact, missing source or unsupported compile-time diagnostic.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PresentationError {
    /// This diagnostic family has not yet been migrated.
    Unsupported,
    /// The phase did not retain a required causal fact.
    MissingFact,
    /// A causal span has no admitted source context.
    MissingSource,
}

#[derive(Clone, Copy)]
enum LabelLocation<'a> {
    Source {
        source: &'a SourceFile,
        span: Span,
        show_excerpt: bool,
    },
    Provenance(&'a DeclarationProvenance),
}

/// A causal label resolved against an admitted source or compact declaration
/// provenance coordinates.
pub struct Label<'a> {
    location: LabelLocation<'a>,
    message: Message<'a>,
    relationship: &'static str,
    facts: Vec<Fact<'a>>,
}

impl<'a> Label<'a> {
    fn from_source(
        source: &'a SourceFile,
        span: Span,
        message: Message<'a>,
        relationship: &'static str,
        facts: Vec<Fact<'a>>,
    ) -> Self {
        Self {
            location: LabelLocation::Source {
                source,
                span,
                show_excerpt: true,
            },
            message,
            relationship,
            facts,
        }
    }

    fn from_provenance(
        provenance: &'a DeclarationProvenance,
        message: Message<'a>,
        relationship: &'static str,
        facts: Vec<Fact<'a>>,
    ) -> Self {
        Self {
            location: LabelLocation::Provenance(provenance),
            message,
            relationship,
            facts,
        }
    }

    fn display_path(&self) -> &str {
        match self.location {
            LabelLocation::Source { source, .. } => source.display_path(),
            LabelLocation::Provenance(provenance) => provenance.display_path(),
        }
    }

    fn byte_range(&self) -> ByteRange {
        match self.location {
            LabelLocation::Source { span, .. } => span.range(),
            LabelLocation::Provenance(provenance) => provenance.byte_range(),
        }
    }

    fn location(&self) -> SourceLocation {
        match self.location {
            LabelLocation::Source { source, span, .. } => {
                source.location(span).expect("validated diagnostic span")
            }
            LabelLocation::Provenance(provenance) => provenance.location(),
        }
    }
}

fn resolve_source_label<'a>(
    span: Span,
    sources: &[&'a SourceFile],
    message: Message<'a>,
    relationship: &'static str,
    facts: Vec<Fact<'a>>,
) -> Result<Label<'a>, PresentationError> {
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    Ok(Label::from_source(
        source,
        span,
        message,
        relationship,
        facts,
    ))
}

type ProvenanceFallbacks = [(
    crate::source::SourceId,
    crate::core::module_container::DecodedProvenanceSection,
)];

fn resolve_related_label<'a>(
    original: &'a SourceLabel,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
    message: Message<'a>,
    relationship: &'static str,
    facts: Vec<Fact<'a>>,
) -> Result<Label<'a>, PresentationError> {
    resolve_label_with_provenance(
        original.span(),
        original.provenance(),
        sources,
        provenance_fallbacks,
        message,
        relationship,
        facts,
    )
}

fn resolve_label_with_provenance<'a>(
    span: Span,
    original: Option<&'a DeclarationProvenance>,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
    message: Message<'a>,
    relationship: &'static str,
    facts: Vec<Fact<'a>>,
) -> Result<Label<'a>, PresentationError> {
    if let Some(source) = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
    {
        source
            .location(span)
            .map_err(|_| PresentationError::MissingSource)?;
        return Ok(Label::from_source(
            source,
            span,
            message,
            relationship,
            facts,
        ));
    }
    if let Some(provenance) = original {
        return Ok(Label::from_provenance(
            provenance,
            message,
            relationship,
            facts,
        ));
    }
    if let Some(provenance) = provenance_fallbacks
        .iter()
        .find(|(source_id, _)| *source_id == span.source())
        .and_then(|(_, section)| section.find_by_byte_range(span.range()))
    {
        return Ok(Label::from_provenance(
            provenance,
            message,
            relationship,
            facts,
        ));
    }
    Err(PresentationError::MissingSource)
}

#[derive(Clone, Copy)]
struct Fact<'a> {
    name: &'static str,
    kind: &'static str,
    value: FactValue<'a>,
}

#[derive(Clone, Copy)]
enum FactValue<'a> {
    Text(&'a str),
    Path(&'a Path),
    Integer(usize),
}

impl serde::Serialize for FactValue<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Text(value) => value.serialize(serializer),
            Self::Integer(value) => value.serialize(serializer),
            Self::Path(path) => {
                if let Some(text) = path.to_str() {
                    return text.serialize(serializer);
                }
                // A lossy display is not the native path. Preserve exact units as well.
                #[cfg(unix)]
                {
                    use std::os::unix::ffi::OsStrExt;
                    serde_json::json!({"display": path.to_string_lossy(), "encoding": "unix-bytes", "units": path.as_os_str().as_bytes()}).serialize(serializer)
                }
                #[cfg(windows)]
                {
                    use std::os::windows::ffi::OsStrExt;
                    serde_json::json!({"display": path.to_string_lossy(), "encoding": "windows-wide", "units": path.as_os_str().encode_wide().collect::<Vec<_>>()}).serialize(serializer)
                }
                #[cfg(not(any(unix, windows)))]
                {
                    serde_json::json!({"display": path.to_string_lossy(), "encoding": "os-encoded-bytes", "platform": std::env::consts::OS, "units": path.as_os_str().as_encoded_bytes()}).serialize(serializer)
                }
            }
        }
    }
}

/// A compile-time view borrowing its phase diagnostic and source context.
pub struct CompileDiagnostic<'a> {
    reason: String,
    responsibility: &'static str,
    message: Message<'a>,
    primary: Option<Label<'a>>,
    related: Vec<Label<'a>>,
    facts: Vec<Fact<'a>>,
}

impl<'a> CompileDiagnostic<'a> {
    /// Appends a source-optional `related` label backed by compact declaration
    /// provenance coordinates.
    pub fn push_related_provenance(
        &mut self,
        provenance: &'a DeclarationProvenance,
        message: Message<'a>,
        relationship: &'static str,
    ) {
        self.related.push(Label::from_provenance(
            provenance,
            message,
            relationship,
            Vec::new(),
        ));
    }
}

/// Exposes the general checking rule's retained source type spellings.
///
/// # Errors
/// Returns missing source context. No declaration location is invented when
/// the general checking rule retains only the mismatching expression.
pub fn compile_type_mismatch_diagnostic<'a>(
    mismatch: &'a crate::elaborate::TypeMismatch,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let mut result = compile_type_mismatch_diagnostic_inner(mismatch, sources)?;
    append_diagnostic_locations(
        &mut result,
        mismatch
            .diagnostic_location()
            .map(|location| (location, mismatch.span())),
        sources,
    )?;
    Ok(result)
}

fn compile_type_mismatch_diagnostic_inner<'a>(
    mismatch: &'a crate::elaborate::TypeMismatch,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let span = mismatch.span();
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    let (expected, found) = mismatch.display_types();
    let found_fact = Fact {
        name: "found",
        kind: "code",
        value: FactValue::Text(found),
    };
    Ok(CompileDiagnostic {
        reason: "type.mismatch".into(),
        responsibility: "source",
        message: mismatch.message(),
        primary: Some(Label::from_source(
            source,
            span,
            Message::type_found(found),
            "expression",
            vec![found_fact],
        )),
        related: Vec::new(),
        facts: vec![
            Fact {
                name: "expected",
                kind: "code",
                value: FactValue::Text(expected),
            },
            found_fact,
        ],
    })
}

/// Exposes retained type-error facts without inspecting diagnostic prose.
///
/// # Errors
/// Returns an unsupported family or a missing causal fact/source.
pub fn compile_type_diagnostic<'a>(
    diagnostic: &'a crate::elaborate::TypeDiagnostic,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    compile_type_diagnostic_with_provenance(diagnostic, sources, &[])
}

fn compile_type_diagnostic_with_provenance<'a>(
    diagnostic: &'a crate::elaborate::TypeDiagnostic,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let mut result = compile_type_diagnostic_inner(diagnostic, sources, provenance_fallbacks)?;
    append_diagnostic_locations(
        &mut result,
        std::iter::once(&diagnostic.primary)
            .chain(&diagnostic.related)
            .filter_map(|label| {
                label
                    .diagnostic_location()
                    .map(|location| (location, label.span()))
            }),
        sources,
    )?;
    Ok(result)
}

fn compile_type_diagnostic_inner<'a>(
    diagnostic: &'a crate::elaborate::TypeDiagnostic,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    if let Some(crate::elaborate::TypeSourceMessage {
        message,
        relationship,
        fact,
        fact_kind,
        minimum_related,
    }) = diagnostic.source_message()
    {
        // These failures need no expected/found type comparison.
        // Preserve the optional phase fact with its own semantic name.
        if diagnostic.related.len() < minimum_related {
            return Err(PresentationError::MissingFact);
        }
        let span = diagnostic.primary.span();
        let source = sources
            .iter()
            .copied()
            .find(|source| source.id() == span.source())
            .ok_or(PresentationError::MissingSource)?;
        source
            .location(span)
            .map_err(|_| PresentationError::MissingSource)?;
        let mut facts: Vec<_> = fact
            .into_iter()
            .map(|(name, value)| Fact {
                name,
                kind: fact_kind,
                value: FactValue::Text(value),
            })
            .collect();
        if let Some((name, value)) = diagnostic.source_additional_fact() {
            facts.push(Fact {
                name,
                kind: "code",
                value: FactValue::Text(value),
            });
        }
        let primary_message = diagnostic.source_primary_message();
        let mut related = Vec::with_capacity(diagnostic.related.len());
        for (index, original) in diagnostic.related.iter().enumerate() {
            let (message, relationship) = diagnostic
                .source_related_message(index)
                .ok_or(PresentationError::Unsupported)?;
            related.push(resolve_related_label(
                original,
                sources,
                provenance_fallbacks,
                message,
                relationship,
                if primary_message.is_some() && index == 0 {
                    facts.clone()
                } else {
                    Vec::new()
                },
            )?);
        }
        return Ok(CompileDiagnostic {
            reason: diagnostic.reason.to_string(),
            responsibility: "source",
            primary: Some(Label::from_source(
                source,
                span,
                primary_message.clone().unwrap_or_else(|| message.clone()),
                relationship,
                if primary_message.is_some() {
                    Vec::new()
                } else {
                    facts.clone()
                },
            )),
            message,
            related,
            facts,
        });
    }
    let expected = diagnostic
        .expected
        .as_deref()
        .ok_or(PresentationError::MissingFact)?;
    let found = diagnostic
        .found
        .as_deref()
        .ok_or(PresentationError::MissingFact)?;
    let message = diagnostic
        .reason
        .message(expected, found)
        .ok_or(PresentationError::Unsupported)?;
    if diagnostic.related.len() < diagnostic.comparison_minimum_related() {
        return Err(PresentationError::MissingFact);
    }
    let (primary_message, primary_relationship) = diagnostic
        .reason
        .primary_message(found)
        .ok_or(PresentationError::Unsupported)?;
    // Machine fact names belong to the semantic adapter, not the catalogue.
    // Both representations borrow the phase's original values.
    let expected_fact = Fact {
        name: "expected",
        kind: "code",
        value: FactValue::Text(expected),
    };
    let found_fact = Fact {
        name: "found",
        kind: "code",
        value: FactValue::Text(found),
    };
    let mut related = Vec::with_capacity(diagnostic.related.len());
    for (index, original) in diagnostic.related.iter().enumerate() {
        let (message, relationship, expected) = diagnostic
            .comparison_related_message(index, expected)
            .ok_or(PresentationError::Unsupported)?;
        related.push(resolve_related_label(
            original,
            sources,
            provenance_fallbacks,
            message,
            relationship,
            expected.map(|_| expected_fact).into_iter().collect(),
        )?);
    }
    Ok(CompileDiagnostic {
        reason: diagnostic.reason.to_string(),
        responsibility: "source",
        message,
        primary: Some(resolve_source_label(
            diagnostic.primary.span(),
            sources,
            primary_message,
            primary_relationship,
            vec![found_fact],
        )?),
        related,
        facts: vec![expected_fact, found_fact],
    })
}

fn append_diagnostic_locations<'a>(
    diagnostic: &mut CompileDiagnostic<'a>,
    locations: impl IntoIterator<Item = (&'a crate::syntax::DiagnosticLocation, crate::source::Span)>,
    sources: &[&'a SourceFile],
) -> Result<(), PresentationError> {
    let mut frames: Vec<std::sync::Arc<crate::syntax::ExpansionFrame>> = Vec::new();
    for (location, label_span) in locations {
        for frame in &location.frames {
            if !frames
                .iter()
                .any(|existing| std::sync::Arc::ptr_eq(existing, frame))
            {
                frames.push(std::sync::Arc::clone(frame));
            }
        }
        let origins = std::iter::once((&location.primary, true))
            .chain(location.related.iter().map(|origin| (origin, false)));
        for (origin, skip_primary) in origins {
            let mut first = true;
            for part in origin.parts() {
                match part {
                    crate::syntax::MacroOriginPart::Source(span) => {
                        if skip_primary && first && span == label_span {
                            first = false;
                            continue;
                        }
                        first = false;
                        diagnostic.related.push(resolve_source_label(
                            span,
                            sources,
                            Message::syntax_rejection_cause(),
                            "syntax_cause",
                            Vec::new(),
                        )?);
                    }
                    crate::syntax::MacroOriginPart::Frame(frame) => {
                        if !frames
                            .iter()
                            .any(|existing| std::sync::Arc::ptr_eq(existing, &frame))
                        {
                            frames.push(frame);
                        }
                    }
                }
            }
        }
    }
    for frame in frames {
        for (span, relationship, message) in [
            (
                frame.invocation,
                "syntax_invocation",
                Message::syntax_invocation_frame(),
            ),
            (
                frame.definition,
                "syntax_definition",
                Message::syntax_definition_frame(),
            ),
        ] {
            diagnostic.related.push(resolve_source_label(
                span,
                sources,
                message,
                relationship,
                Vec::new(),
            )?);
        }
    }
    Ok(())
}

/// Exposes phase-owned interface diagnostics without interpreting prose.
///
/// # Errors
/// Returns unsupported reasons, missing facts or missing source context.
pub fn compile_interface_diagnostic<'a>(
    error: &'a crate::interface::InterfaceDiagnostic,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    compile_interface_diagnostic_with_provenance(error, sources, &[])
}

fn compile_interface_diagnostic_with_provenance<'a>(
    error: &'a crate::interface::InterfaceDiagnostic,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let mut result = compile_interface_diagnostic_inner(error, sources, provenance_fallbacks)?;
    append_diagnostic_locations(
        &mut result,
        std::iter::once(&error.primary)
            .chain(&error.related)
            .filter_map(|label| {
                label
                    .diagnostic_location()
                    .map(|location| (location, label.span()))
            }),
        sources,
    )?;
    Ok(result)
}

fn compile_interface_diagnostic_inner<'a>(
    error: &'a crate::interface::InterfaceDiagnostic,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let (message, relationship) = error.message().ok_or(PresentationError::Unsupported)?;
    let comparison = error.determination_comparison();
    if comparison.is_none() && (error.expected.is_some() || error.found.is_some()) {
        return Err(PresentationError::Unsupported);
    }
    if error.related.len() < error.minimum_related() {
        return Err(PresentationError::MissingFact);
    }
    let mut facts = error
        .argument_counts()
        .map_or_else(Vec::new, |(expected, found)| {
            vec![
                Fact {
                    name: "expected_count",
                    kind: "count",
                    value: FactValue::Integer(expected),
                },
                Fact {
                    name: "supplied_count",
                    kind: "count",
                    value: FactValue::Integer(found),
                },
            ]
        });
    if let Some((key, expected, found)) = comparison {
        for (name, value) in [
            ("determinant_key", key),
            ("expected", expected),
            ("found", found),
        ] {
            facts.push(Fact {
                name,
                kind: "code",
                value: FactValue::Text(value),
            });
        }
    }
    if let Some(cause) = error.determination_failure() {
        facts.push(Fact {
            name: "determination_failure",
            kind: "determination-failure",
            value: FactValue::Text(cause),
        });
    }
    if let Some(cause) = error.parameter_failure() {
        facts.push(Fact {
            name: "parameter_failure",
            kind: "method-parameter-failure",
            value: FactValue::Text(cause),
        });
    }
    let mut related = Vec::with_capacity(error.related.len());
    for (index, original) in error.related.iter().enumerate() {
        let (message, relationship) = error
            .related_message(index)
            .ok_or(PresentationError::Unsupported)?;
        related.push(resolve_related_label(
            original,
            sources,
            provenance_fallbacks,
            message,
            relationship,
            Vec::new(),
        )?);
    }
    Ok(CompileDiagnostic {
        reason: error.reason.to_string(),
        responsibility: "source",
        primary: Some(resolve_source_label(
            error.primary.span(),
            sources,
            message.clone(),
            relationship,
            Vec::new(),
        )?),
        message,
        related,
        facts,
    })
}

/// Exposes a compiler-owned elaboration failure, retaining any known source span.
///
/// # Errors
/// Returns unsupported for causes not yet presented, or missing source context.
pub fn compile_elaboration_failure<'a>(
    error: &crate::elaborate::ElaborationFailure,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let (message, name, kind, value) = error
        .diagnostic_message()
        .ok_or(PresentationError::Unsupported)?;
    let mut primary = None;
    let mut related = Vec::new();
    if let crate::elaborate::ElaborationFailure::Kind { context, span } = error {
        let origin = context.span();
        let primary_span = span.unwrap_or(origin);
        for (location, is_primary) in [(primary_span, true), (origin, false)] {
            if !is_primary && location == primary_span {
                continue;
            }
            let label = resolve_source_label(
                location,
                sources,
                if is_primary && primary_span != origin {
                    Message::elaboration_kind_use()
                } else {
                    context.message()
                },
                if is_primary {
                    "elaboration_site"
                } else {
                    "kind_failure_origin"
                },
                Vec::new(),
            )?;
            if is_primary {
                primary = Some(label);
            } else {
                related.push(label);
            }
        }
    }
    Ok(CompileDiagnostic {
        reason: error.reason_code().to_owned(),
        responsibility: "compiler",
        message,
        primary,
        related,
        facts: vec![Fact {
            name,
            kind,
            value: FactValue::Text(value),
        }],
    })
}

/// Exposes a compiler-owned failure while validating linked interface evidence.
///
/// # Errors
/// Returns unsupported for causes not yet retained precisely, or missing source context.
pub fn compile_evidence_failure<'a>(
    error: &crate::evidence_validation::EvidenceValidationFailure,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let (message, relationship) = error
        .diagnostic_message()
        .ok_or(PresentationError::Unsupported)?;
    let span = error.primary();
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    let mut facts = vec![Fact {
        name: "stage",
        kind: "compiler-stage",
        value: FactValue::Text("evidence-validation"),
    }];
    if let Some(resource) = error.diagnostic_resource() {
        facts.push(Fact {
            name: "resource",
            kind: "resource",
            value: FactValue::Text(resource),
        });
    }
    let mut primary_message = message.clone();
    let mut related = Vec::new();
    if let Some(cause) = error.kind_context() {
        let origin = cause.span();
        facts.push(Fact {
            name: "kind_cause",
            kind: "kind-internal-cause",
            value: FactValue::Text(cause.name()),
        });
        if origin != span {
            primary_message = Message::evidence_kind_use();
            related.push(resolve_source_label(
                origin,
                sources,
                cause.message(),
                "kind_failure_origin",
                Vec::new(),
            )?);
        }
    }
    Ok(CompileDiagnostic {
        reason: error.reason().to_string(),
        responsibility: "compiler",
        primary: Some(Label::from_source(
            source,
            span,
            primary_message,
            relationship,
            Vec::new(),
        )),
        message,
        related,
        facts,
    })
}

/// Exposes a compiler-owned Core validation failure, its optional arena-local
/// node.
///
/// # Errors
/// Returns unsupported for causes not yet presented or a node handle that cannot be represented.
/// Returns missing source when a retained causal span cannot be resolved.
pub fn compile_core_validation_failure<'a>(
    error: &crate::core::validate::ValidationError,
    _sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let message = error
        .diagnostic_message()
        .ok_or(PresentationError::Unsupported)?;
    let mut facts = Vec::new();
    if let Some(node) = error.node() {
        facts.push(Fact {
            name: "core_node",
            kind: "core-node",
            value: FactValue::Integer(
                usize::try_from(node.value()).map_err(|_| PresentationError::Unsupported)?,
            ),
        });
    }
    if let Some(cause) = error.cause_name() {
        facts.push(Fact {
            name: "cause",
            kind: "core-validation-cause",
            value: FactValue::Text(cause),
        });
    }
    let primary = None;
    let related = Vec::new();

    if let Some(arm) = error.arm_number() {
        facts.push(Fact {
            name: "arm",
            kind: "match-arm-number",
            value: FactValue::Integer(arm),
        });
    }
    if let Some(error) = error.origin_span_failure() {
        facts.push(Fact {
            name: "source_failure",
            kind: "source-model-failure",
            value: FactValue::Text(error.diagnostic_name()),
        });
        match error {
            crate::source::SourceError::RangeOutsideSource { range, source_len } => {
                for (name, kind, value) in [
                    ("start", "byte-offset", range.start()),
                    ("end", "byte-offset", range.end()),
                    ("source_length", "byte-count", source_len),
                ] {
                    facts.push(Fact {
                        name,
                        kind,
                        value: FactValue::Integer(value as usize),
                    });
                }
            }
            crate::source::SourceError::OffsetSplitsCodePoint { offset } => {
                facts.push(Fact {
                    name: "offset",
                    kind: "byte-offset",
                    value: FactValue::Integer(offset as usize),
                });
            }
            _ => {}
        }
    }
    Ok(CompileDiagnostic {
        reason: error.reason().to_string(),
        responsibility: "compiler",
        message,
        primary,
        related,
        facts,
    })
}

/// Exposes the entry module's local-main contract failure.
///
/// # Errors
/// Returns missing source context.
pub fn compile_entry_diagnostic<'a>(
    error: &'a crate::driver::EntryFailure,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let span = error.diagnostic.primary.span();
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    let (message, relationship) = error.primary_message();
    Ok(CompileDiagnostic {
        reason: error.reason().to_string(),
        responsibility: "source",
        message: error.message(),
        primary: Some(Label::from_source(
            source,
            span,
            message,
            relationship,
            Vec::new(),
        )),
        related: Vec::new(),
        facts: Vec::new(),
    })
}

/// Presents source kind errors or compiler resource failures through distinct classifications.
///
/// # Errors
/// Returns missing source context or a missing internal-state cause.
pub fn compile_kind_failure<'a>(
    error: &'a crate::kind::KindFailure,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    compile_kind_failure_with_provenance(error, sources, &[])
}

fn compile_kind_failure_with_provenance<'a>(
    error: &'a crate::kind::KindFailure,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    if let crate::kind::KindFailure::Source(error) = error {
        return compile_kind_diagnostic_with_provenance(error, sources, provenance_fallbacks);
    }
    let (span, message, fact) = if let Some((span, message)) = error.resource_presentation() {
        (
            span,
            message,
            Fact {
                name: "resource",
                kind: "resource",
                value: FactValue::Text("type-work"),
            },
        )
    } else if let Some((span, message, cause)) = error.internal_presentation() {
        (
            span,
            message,
            Fact {
                name: "cause",
                kind: "kind-internal-cause",
                value: FactValue::Text(cause),
            },
        )
    } else {
        return Err(PresentationError::Unsupported);
    };
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    Ok(CompileDiagnostic {
        reason: error.reason_code(),
        responsibility: "compiler",
        primary: Some(Label::from_source(
            source,
            span,
            message.clone(),
            "kind_checking_site",
            Vec::new(),
        )),
        message,
        related: Vec::new(),
        facts: vec![
            Fact {
                name: "stage",
                kind: "compiler-stage",
                value: FactValue::Text("kind-checking"),
            },
            fact,
        ],
    })
}

/// Exposes phase-owned kind facts without interpreting diagnostic prose.
///
/// # Errors
/// Returns missing kind facts or source context.
pub fn compile_kind_diagnostic<'a>(
    error: &'a crate::kind::KindError,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    compile_kind_diagnostic_with_provenance(error, sources, &[])
}

fn compile_kind_diagnostic_with_provenance<'a>(
    error: &'a crate::kind::KindError,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    if let Some((expected, supplied)) = error.argument_counts() {
        let [declaration] = error.related.as_slice() else {
            return Err(PresentationError::MissingFact);
        };
        return Ok(CompileDiagnostic {
            reason: error.reason.to_string(),
            responsibility: "source",
            message: Message::effect_argument_count(expected, supplied),
            primary: Some(resolve_source_label(
                error.primary.span(),
                sources,
                Message::effect_application(),
                "effect_application",
                Vec::new(),
            )?),
            related: vec![resolve_related_label(
                declaration,
                sources,
                provenance_fallbacks,
                Message::effect_parameters(),
                "effect_parameters",
                Vec::new(),
            )?],
            facts: vec![
                Fact {
                    name: "expected_count",
                    kind: "count",
                    value: FactValue::Integer(expected),
                },
                Fact {
                    name: "supplied_count",
                    kind: "count",
                    value: FactValue::Integer(supplied),
                },
            ],
        });
    }
    if matches!(
        error.expectation(),
        crate::kind::KindExpectation::IndexFree | crate::kind::KindExpectation::IndexOccurrence
    ) {
        let message = error.message().ok_or(PresentationError::MissingFact)?;
        return Ok(CompileDiagnostic {
            reason: error.reason.to_string(),
            responsibility: "source",
            message: message.clone(),
            primary: Some(resolve_source_label(
                error.primary.span(),
                sources,
                message,
                "algebraic_index",
                Vec::new(),
            )?),
            related: Vec::new(),
            facts: Vec::new(),
        });
    }
    let expected = error
        .diagnostic()
        .expected
        .as_deref()
        .ok_or(PresentationError::MissingFact)?;
    let found = error
        .diagnostic()
        .found
        .as_deref()
        .ok_or(PresentationError::MissingFact)?;
    let (shape, expected_format) = match error.expectation() {
        crate::kind::KindExpectation::Exact(_) => ("exact", "kind"),
        crate::kind::KindExpectation::Function { .. } => ("function", "kind-pattern"),
        crate::kind::KindExpectation::EffectArguments { .. }
        | crate::kind::KindExpectation::IndexFree
        | crate::kind::KindExpectation::IndexOccurrence => {
            return Err(PresentationError::MissingFact);
        }
    };
    let expected_fact = Fact {
        name: "expected_kind",
        kind: expected_format,
        value: FactValue::Text(expected),
    };
    let found_fact = Fact {
        name: "found_kind",
        kind: "kind",
        value: FactValue::Text(found),
    };
    let mut related = Vec::with_capacity(error.related.len());
    for original in &error.related {
        let (message, relationship, kind) = error
            .related_message()
            .ok_or(PresentationError::MissingFact)?;
        related.push(resolve_related_label(
            original,
            sources,
            provenance_fallbacks,
            message,
            relationship,
            vec![Fact {
                name: "kind",
                kind: "kind",
                value: FactValue::Text(kind),
            }],
        )?);
    }
    Ok(CompileDiagnostic {
        reason: error.reason.to_string(),
        responsibility: "source",
        message: error.message().ok_or(PresentationError::MissingFact)?,
        primary: Some(resolve_source_label(
            error.primary.span(),
            sources,
            Message::kind_found(found),
            "kind_mismatch",
            vec![found_fact],
        )?),
        related,
        facts: vec![
            expected_fact,
            found_fact,
            Fact {
                name: "expectation_shape",
                kind: "kind-expectation",
                value: FactValue::Text(shape),
            },
        ],
    })
}

fn resolve_facts(error: &crate::resolve::ResolveError) -> Vec<Fact<'_>> {
    let subject = error.subject_fact().map(|(name, kind, value)| Fact {
        name,
        kind,
        value: FactValue::Text(value),
    });
    let mut facts: Vec<_> = subject.into_iter().collect();
    if let Some(cause) = error.foreign_contract_cause() {
        facts.push(Fact {
            name: "contract_cause",
            kind: "foreign-contract-cause",
            value: FactValue::Text(cause),
        });
    }
    if let Some((part, problem)) = error.work_state_context() {
        facts.push(Fact {
            name: "state_part",
            kind: "resolver-state-part",
            value: FactValue::Text(part),
        });
        facts.push(Fact {
            name: "state_problem",
            kind: "resolver-state-problem",
            value: FactValue::Text(problem),
        });
    }
    if let Some((kind, problem)) = error.declaration_order_context() {
        facts.push(Fact {
            name: "declaration_kind",
            kind: "declaration-kind",
            value: FactValue::Text(kind),
        });
        facts.push(Fact {
            name: "ordering_problem",
            kind: "declaration-order-problem",
            value: FactValue::Text(problem),
        });
    }
    if error.resource_name().is_some() || error.kind_context().is_some() {
        facts.push(Fact {
            name: "stage",
            kind: "compiler-stage",
            value: FactValue::Text("resolution"),
        });
    }
    if let Some(usage) = error.name_use() {
        facts.push(Fact {
            name: "name_use",
            kind: "name-use",
            value: FactValue::Text(usage),
        });
    }
    if let Some(expected) = error.expected_name() {
        facts.push(Fact {
            name: "expected_name",
            kind: "identifier",
            value: FactValue::Text(expected),
        });
    }
    if let Some(access) = error.access_name() {
        facts.push(Fact {
            name: "access",
            kind: "name-access",
            value: FactValue::Text(access),
        });
    }
    if let Some(scope) = error.lookup_scope_name() {
        facts.push(Fact {
            name: "lookup_scope",
            kind: "lookup-scope",
            value: FactValue::Text(scope),
        });
    }
    facts
}

/// Exposes phase-owned resolution facts without interpreting diagnostic prose.
///
/// # Errors
/// Returns an unsupported family, missing facts or source context.
pub fn compile_resolve_diagnostic<'a>(
    error: &'a crate::resolve::ResolveError,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    compile_resolve_diagnostic_with_provenance(error, sources, &[])
}

fn compile_resolve_diagnostic_with_provenance<'a>(
    error: &'a crate::resolve::ResolveError,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let mut result = compile_resolve_diagnostic_inner(error, sources, provenance_fallbacks)?;
    append_diagnostic_locations(
        &mut result,
        std::iter::once(&error.primary)
            .chain(&error.related)
            .filter_map(|label| {
                label
                    .diagnostic_location()
                    .map(|location| (location, label.span()))
            }),
        sources,
    )?;
    Ok(result)
}

fn compile_resolve_diagnostic_inner<'a>(
    error: &'a crate::resolve::ResolveError,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let message = error.message().ok_or(PresentationError::Unsupported)?;
    let subject = error.subject_fact().map(|(name, kind, value)| Fact {
        name,
        kind,
        value: FactValue::Text(value),
    });
    let (primary_message, primary_relationship) = error
        .primary_message()
        .ok_or(PresentationError::Unsupported)?;
    let span = error.primary.span();
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    let facts = resolve_facts(error);
    let mut related = Vec::with_capacity(error.related.len());
    if let Some(context) = error.kind_context() {
        let origin = context.span();
        if origin != span {
            related.push(resolve_source_label(
                origin,
                sources,
                context.message(),
                "kind_failure_origin",
                Vec::new(),
            )?);
        }
    }
    for (index, label) in error.related.iter().enumerate() {
        let (message, relationship) = error
            .related_message(index)
            .ok_or(PresentationError::Unsupported)?;
        related.push(resolve_related_label(
            label,
            sources,
            provenance_fallbacks,
            message,
            relationship,
            error
                .related_name()
                .map(|value| Fact {
                    value: FactValue::Text(value),
                    name: "name",
                    kind: "identifier",
                })
                .into_iter()
                .collect(),
        )?);
    }
    Ok(CompileDiagnostic {
        reason: error.reason.to_string(),
        responsibility: if error.is_source_rejection() {
            "source"
        } else {
            "compiler"
        },
        message,
        primary: Some(Label::from_source(
            source,
            span,
            primary_message,
            primary_relationship,
            subject.into_iter().collect(),
        )),
        related,
        facts,
    })
}

/// Exposes lexical facts without translating legacy expected/found descriptions.
///
/// # Errors
/// Returns a missing offending-text fact or admitted source context.
pub fn compile_lex_diagnostic<'a>(
    diagnostic: &'a Diagnostic<LexReason>,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let found = diagnostic
        .found
        .as_deref()
        .ok_or(PresentationError::MissingFact)?;
    let span = diagnostic.primary.span();
    let source = sources
        .iter()
        .copied()
        .find(|source| source.id() == span.source())
        .ok_or(PresentationError::MissingSource)?;
    source
        .location(span)
        .map_err(|_| PresentationError::MissingSource)?;
    let fact = Fact {
        name: "found",
        kind: "code",
        value: FactValue::Text(found),
    };
    Ok(CompileDiagnostic {
        reason: diagnostic.reason.to_string(),
        responsibility: "source",
        message: diagnostic.reason.message(),
        primary: Some(Label::from_source(
            source,
            span,
            diagnostic.reason.message(),
            "invalid_token",
            vec![fact],
        )),
        related: Vec::new(),
        facts: vec![fact],
    })
}

/// Exposes retained grammar and recovery facts without interpreting legacy prose.
///
/// # Errors
/// Returns a missing grammar fact or admitted source context.
pub fn compile_parse_diagnostic<'a>(
    diagnostic: &'a ParseDiagnostic,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let message = diagnostic.message().ok_or(PresentationError::MissingFact)?;
    let mut facts = Vec::new();
    if diagnostic.reason == ParseReason::UnknownTemplateCapture {
        facts.push(Fact {
            name: "capture",
            kind: "code",
            value: FactValue::Text(
                diagnostic
                    .found
                    .as_deref()
                    .ok_or(PresentationError::MissingFact)?,
            ),
        });
    }
    if let Some(expected) = diagnostic.expected_form() {
        facts.push(Fact {
            name: "expected",
            kind: "syntax",
            value: FactValue::Text(expected.diagnostic_name()),
        });
    }
    if let Some(found) = diagnostic.found_token() {
        facts.push(Fact {
            name: "found",
            kind: if matches!(found, FoundToken::Spelling(_)) {
                "code"
            } else {
                "syntax"
            },
            value: FactValue::Text(found.diagnostic_name()),
        });
    }
    let label = |span: Span, message, relationship, facts| {
        resolve_source_label(span, sources, message, relationship, facts)
    };
    let primary = label(
        diagnostic.primary.span(),
        message.clone(),
        diagnostic.primary_relationship(),
        Vec::new(),
    )?;
    let mut related = Vec::new();
    if let Some(span) = diagnostic.recovery_position() {
        related.push(label(
            span,
            diagnostic
                .found_token()
                .map_or_else(Message::parse_recovery, Message::parse_found),
            "recovery_position",
            Vec::new(),
        )?);
    }
    for &ParseContext::Synchronization { boundary, span } in &diagnostic.context {
        let message = if boundary == SynchronizationBoundary::EndOfFile {
            Message::parse_found(FoundToken::EndOfFile)
        } else {
            Message::parse_synchronization()
        };
        related.push(label(
            span,
            message,
            "synchronization",
            vec![Fact {
                name: "boundary",
                kind: "syntax",
                value: FactValue::Text(boundary.diagnostic_name()),
            }],
        )?);
    }
    let mut result = CompileDiagnostic {
        reason: diagnostic.reason.to_string(),
        responsibility: "source",
        message,
        primary: Some(primary),
        related,
        facts,
    };
    append_diagnostic_locations(
        &mut result,
        std::iter::once(&diagnostic.primary)
            .chain(&diagnostic.related)
            .filter_map(|label| {
                label
                    .diagnostic_location()
                    .map(|location| (location, label.span()))
            }),
        sources,
    )?;
    Ok(result)
}

/// Dispatches a file failure to its existing compile-time phase adapter.
///
/// Source files remain borrowed from the failure owner. Runtime failures are
/// deliberately excluded and must use the separate runtime reporting interface.
///
/// # Errors
/// Returns an unsupported cause or missing source context. Legacy bare
/// syntax failures do not identify their owning
/// source; graph-loading failures retain that context and use the graph adapter.
pub fn compile_file_diagnostics(
    failure: &crate::driver::FileFailure,
) -> Result<Vec<CompileDiagnostic<'_>>, PresentationError> {
    let mut sources: Vec<_> = failure.sources().iter().collect();
    let prebuilt = match failure {
        crate::driver::FileFailure::Pipeline(context) => context.prebuilt_syntax_sources(),
        _ => &[],
    };
    sources.extend(prebuilt.iter().map(std::sync::Arc::as_ref));
    let mut diagnostics = compile_file_diagnostics_with_sources(failure, &sources)?;
    if !prebuilt.is_empty() {
        for diagnostic in &mut diagnostics {
            for label in diagnostic.primary.iter_mut().chain(&mut diagnostic.related) {
                if let LabelLocation::Source {
                    source,
                    show_excerpt,
                    ..
                } = &mut label.location
                    && prebuilt.iter().any(|snapshot| snapshot.id() == source.id())
                {
                    *show_excerpt = false;
                }
            }
        }
    }
    Ok(diagnostics)
}

fn compile_file_diagnostics_with_sources<'a>(
    failure: &'a crate::driver::FileFailure,
    sources: &[&'a SourceFile],
) -> Result<Vec<CompileDiagnostic<'a>>, PresentationError> {
    use crate::{
        driver::{FileFailure, PipelineFailure},
        elaborate::TypeError,
    };
    let diagnostic = match failure {
        FileFailure::Graph(context) => return compile_graph_diagnostics(context),
        FileFailure::Read { path, kind } => compile_input_diagnostic(path, Some(*kind)),
        FileFailure::InvalidUtf8 { path } => compile_input_diagnostic(path, None),
        FileFailure::SynthesisInput(detail) => compile_synthesis_input_diagnostic(detail),
        FileFailure::Source(error) => compile_source_model_error(
            error,
            crate::source::SourceOperation::Admission,
            None,
            "input.source-model",
        ),
        FileFailure::Pipeline(context) => match context.failure() {
            PipelineFailure::SyntaxExpansion(error) => {
                compile_syntax_expansion_failure(error, sources)?
            }
            PipelineFailure::SyntaxRuntime(error) => {
                compile_syntax_runtime_failure(error, sources, context.provenance_fallbacks())?
            }
            PipelineFailure::SyntaxParse(error) => {
                let mut diagnostics = compile_syntax_diagnostics(
                    &[],
                    &error.diagnostics,
                    error.resource,
                    sources,
                    None,
                )?;
                for diagnostic in &mut diagnostics {
                    for (span, relationship, message) in [
                        (
                            error.invocation,
                            "syntax_invocation",
                            Message::syntax_invocation_frame(),
                        ),
                        (
                            error.definition,
                            "syntax_definition",
                            Message::syntax_definition_frame(),
                        ),
                    ] {
                        let label =
                            resolve_source_label(span, sources, message, relationship, Vec::new())?;
                        if diagnostic.primary.is_none() && relationship == "syntax_invocation" {
                            diagnostic.primary = Some(label);
                        } else {
                            diagnostic.related.push(label);
                        }
                    }
                }
                if let Some(diagnostic) = diagnostics.first_mut() {
                    add_syntax_teardown(diagnostic, error.teardown(), error.invocation, sources)?;
                }
                return Ok(diagnostics);
            }
            PipelineFailure::Resolution(error) => compile_resolve_diagnostic_with_provenance(
                error,
                sources,
                context.provenance_fallbacks(),
            )?,
            PipelineFailure::Kind(error) => compile_kind_failure_with_provenance(
                error,
                sources,
                context.provenance_fallbacks(),
            )?,
            PipelineFailure::Typing(TypeError::Source(error)) => {
                compile_type_diagnostic_with_provenance(
                    error,
                    sources,
                    context.provenance_fallbacks(),
                )?
            }
            PipelineFailure::Typing(TypeError::Interface(error)) => {
                compile_interface_diagnostic_with_provenance(
                    error,
                    sources,
                    context.provenance_fallbacks(),
                )?
            }
            PipelineFailure::Typing(TypeError::Mismatch(error)) => {
                compile_type_mismatch_diagnostic(error, sources)?
            }
            PipelineFailure::Typing(TypeError::Internal(error)) => {
                compile_elaboration_failure(error, sources)?
            }
            PipelineFailure::Entry(error) => compile_entry_diagnostic(error, sources)?,
            PipelineFailure::EvidenceValidation(error) => compile_evidence_failure(error, sources)?,
            PipelineFailure::Validation(error) => compile_core_validation_failure(error, sources)?,
            PipelineFailure::Runtime(_) => return Err(PresentationError::Unsupported),
            PipelineFailure::SourceModel(error) => compile_source_model_error(
                error,
                crate::source::SourceOperation::SpanConstruction,
                None,
                "internal.source-model",
            ),
            PipelineFailure::Projection(error) => compile_projection_error(error, None),
            PipelineFailure::Syntax(error) => {
                return compile_syntax_diagnostics(
                    &error.lexical,
                    &error.parser,
                    error.resource,
                    sources,
                    None,
                );
            }
        },
    };
    Ok(vec![diagnostic])
}

fn add_syntax_teardown<'a>(
    diagnostic: &mut CompileDiagnostic<'a>,
    teardown: Option<crate::eval::ResourceFailure>,
    invocation: Span,
    sources: &[&'a SourceFile],
) -> Result<(), PresentationError> {
    let Some(teardown) = teardown else {
        return Ok(());
    };
    diagnostic.related.push(resolve_source_label(
        invocation,
        sources,
        Message::syntax_teardown_failed(teardown.cause.reason_code()),
        "syntax_teardown",
        Vec::new(),
    )?);
    for (name, kind, value) in [
        ("teardown_cause", "reason", teardown.cause.reason_code()),
        ("teardown_phase", "runtime-phase", teardown.phase.label()),
        (
            "teardown_resource",
            "runtime-resource",
            teardown.resource.label(),
        ),
        ("cleanup", "cleanup-status", "incomplete"),
    ] {
        diagnostic.facts.push(Fact {
            name,
            kind,
            value: FactValue::Text(value),
        });
    }
    for (name, value) in [
        ("teardown_requested", teardown.requested),
        ("teardown_available", teardown.available),
    ] {
        if let Some(value) = value {
            diagnostic.facts.push(Fact {
                name,
                kind: "integer",
                value: FactValue::Integer(value),
            });
        }
    }
    Ok(())
}

fn compile_syntax_expansion_failure<'a>(
    failure: &'a crate::driver::SyntaxExpansionFailure,
    sources: &[&'a SourceFile],
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let label = |span: Span, relationship, message| {
        resolve_source_label(span, sources, message, relationship, Vec::new())
    };
    let primary = label(
        failure.primary_span(),
        "syntax_rejection",
        Message::syntax_rejection_site(),
    )?;
    let mut related = Vec::new();
    for (span, relationship) in failure.related_spans() {
        let message = match relationship {
            "syntax_invocation" => Message::syntax_invocation_frame(),
            "syntax_definition" => Message::syntax_definition_frame(),
            _ => Message::syntax_rejection_cause(),
        };
        related.push(label(span, relationship, message)?);
    }
    let mut diagnostic = CompileDiagnostic {
        reason: "syntax.rejected".into(),
        responsibility: "source",
        message: Message::syntax_expansion_rejected(failure.message()),
        primary: Some(primary),
        related,
        facts: vec![Fact {
            name: "message",
            kind: "text",
            value: FactValue::Text(failure.message()),
        }],
    };
    if let Some(location) = failure.invocation_location.as_deref() {
        append_diagnostic_locations(
            &mut diagnostic,
            std::iter::once((location, failure.primary_span())),
            sources,
        )?;
    }
    add_syntax_teardown(
        &mut diagnostic,
        failure.teardown(),
        failure.invocation,
        sources,
    )?;
    Ok(diagnostic)
}

fn compile_syntax_runtime_failure<'a>(
    failure: &'a crate::driver::SyntaxRuntimeFailure,
    sources: &[&'a SourceFile],
    provenance_fallbacks: &'a ProvenanceFallbacks,
) -> Result<CompileDiagnostic<'a>, PresentationError> {
    let label = |span: Span, relationship, message| {
        resolve_label_with_provenance(
            span,
            None,
            sources,
            provenance_fallbacks,
            message,
            relationship,
            Vec::new(),
        )
    };
    let cause = failure.cause().reason_code();
    let mut diagnostic = CompileDiagnostic {
        reason: "syntax.transformer-failed".into(),
        responsibility: "compiler",
        message: Message::syntax_transformer_failed(cause),
        primary: Some(label(
            failure.invocation,
            "syntax_invocation",
            Message::syntax_invocation_frame(),
        )?),
        related: vec![label(
            failure.definition,
            "syntax_definition",
            Message::syntax_definition_frame(),
        )?],
        facts: vec![Fact {
            name: "cause",
            kind: "runtime-reason",
            value: FactValue::Text(cause),
        }],
    };
    if let Some(step) = failure.step {
        diagnostic.related.push(label(
            step.primary,
            "generator_step_origin",
            Message::syntax_generator_step_origin(),
        )?);
        if let Some(definition) = step.definition {
            diagnostic.related.push(label(
                definition,
                "generator_step_definition",
                Message::syntax_generator_step_definition(),
            )?);
        }
    }
    let teardown = match failure.cause() {
        crate::eval::RuntimeFailure::Report(report) => report.teardown.or_else(|| {
            report
                .primary
                .resource()
                .filter(|resource| resource.phase == crate::eval::RuntimePhase::Teardown)
        }),
        _ => None,
    };
    add_syntax_teardown(&mut diagnostic, teardown, failure.invocation, sources)?;
    Ok(diagnostic)
}

fn compile_projection_error<'a>(
    error: &crate::parser::ProjectionError,
    path: Option<&'a str>,
) -> CompileDiagnostic<'a> {
    let mut facts = Vec::new();
    if let Some(path) = path {
        facts.push(Fact {
            name: "source_path",
            kind: "path-display",
            value: FactValue::Text(path),
        });
    }
    match error {
        crate::parser::ProjectionError::ResourceLimit(
            ResourceFailure::StructuralDepth { limit } | ResourceFailure::SyntaxWork { limit },
        ) => facts.push(Fact {
            name: "limit",
            kind: "integer",
            value: FactValue::Integer(*limit),
        }),
        crate::parser::ProjectionError::RecoveryNodesPresent => facts.push(Fact {
            name: "cause",
            kind: "projection",
            value: FactValue::Text("recovery-nodes"),
        }),
        crate::parser::ProjectionError::MalformedTree(cause) => facts.push(Fact {
            name: "cause",
            kind: "projection",
            value: FactValue::Text(cause.diagnostic_name()),
        }),
    }
    CompileDiagnostic {
        reason: error.reason_code().into(),
        responsibility: "compiler",
        message: path.map_or_else(|| error.message_without_path(), |path| error.message(path)),
        primary: None,
        related: Vec::new(),
        facts,
    }
}

fn compile_source_model_error<'a>(
    error: &crate::source::SourceError,
    operation: crate::source::SourceOperation,
    path: Option<&'a std::path::Path>,
    reason: &'static str,
) -> CompileDiagnostic<'a> {
    let mut facts = Vec::new();
    if let Some(path) = path {
        facts.push(Fact {
            name: "path",
            kind: "path",
            value: FactValue::Path(path),
        });
    }
    facts.push(Fact {
        name: "cause",
        kind: "source-model",
        value: FactValue::Text(error.diagnostic_name()),
    });
    let mut quantity = |name, value: u32| {
        facts.push(Fact {
            name,
            kind: "integer",
            value: FactValue::Integer(value as usize),
        })
    };
    match error {
        SourceError::RangeOutsideSource { range, source_len } => {
            quantity("start", range.start());
            quantity("end", range.end());
            quantity("source_len", *source_len);
        }
        SourceError::ForeignSpan { expected, found } => {
            quantity("expected_source", expected.value());
            quantity("found_source", found.value());
        }
        SourceError::OffsetOutsideSource { offset, source_len } => {
            quantity("offset", *offset);
            quantity("source_len", *source_len);
        }
        SourceError::OffsetSplitsCodePoint { offset } => quantity("offset", *offset),
        SourceError::SourceIdExhausted
        | SourceError::DisplayPathTooLarge
        | SourceError::TextTooLarge
        | SourceError::TooManyLines
        | SourceError::LineTooLong
        | SourceError::InvalidLineState => {}
    }
    CompileDiagnostic {
        reason: reason.into(),
        responsibility: error.responsibility(operation),
        message: path.map_or_else(
            || error.message_without_path(operation),
            |path| error.message(path, operation),
        ),
        primary: None,
        related: Vec::new(),
        facts: {
            facts.push(Fact {
                name: "operation",
                kind: "source-operation",
                value: FactValue::Text(match operation {
                    crate::source::SourceOperation::Admission => "admission",
                    crate::source::SourceOperation::SpanConstruction => "span-construction",
                }),
            });
            facts
        },
    }
}

/// Presents the executable's invocation grammar without inventing source labels.
#[must_use]
pub fn compile_usage_diagnostic() -> CompileDiagnostic<'static> {
    CompileDiagnostic {
        reason: "invocation.usage".into(),
        responsibility: "invocation",
        message: Message::invocation_usage(),
        primary: None,
        related: Vec::new(),
        facts: Vec::new(),
    }
}

pub(crate) fn compile_standalone_usage_diagnostic() -> CompileDiagnostic<'static> {
    CompileDiagnostic {
        message: Message::standalone_usage(),
        ..compile_usage_diagnostic()
    }
}

/// Presents a rejected explicit Core artifact with the dependency error detail.
#[must_use]
pub fn compile_core_artifact_diagnostic(detail: &str) -> CompileDiagnostic<'_> {
    CompileDiagnostic {
        reason: "dependency.core-artifact".into(),
        responsibility: "dependency",
        message: Message::core_artifact_failure(detail),
        primary: None,
        related: Vec::new(),
        facts: vec![Fact {
            name: "detail",
            kind: "core-artifact-detail",
            value: FactValue::Text(detail),
        }],
    }
}

/// Presents an unreadable or malformed external source-hole input.
#[must_use]
pub fn compile_synthesis_input_diagnostic(detail: &str) -> CompileDiagnostic<'_> {
    CompileDiagnostic {
        reason: "synthesis.input".into(),
        responsibility: "invocation",
        message: Message::synthesis_input_failure(detail),
        primary: None,
        related: Vec::new(),
        facts: vec![Fact {
            name: "detail",
            kind: "synthesis-input-detail",
            value: FactValue::Text(detail),
        }],
    }
}

/// Presents native build failures while retaining their stage and tool-log path.
/// Source-pipeline failures use their original source diagnostic instead.
#[must_use]
pub fn compile_build_diagnostic<'a>(
    failure: &'a crate::build::BuildFailure,
    detail: &'a str,
) -> CompileDiagnostic<'a> {
    let mut facts = vec![Fact {
        name: "detail",
        kind: "build-detail",
        value: FactValue::Text(detail),
    }];
    if let Some(log) = failure.build_log() {
        facts.push(Fact {
            name: "build_log",
            kind: "path",
            value: FactValue::Path(log),
        });
    }
    CompileDiagnostic {
        reason: failure.reason().into(),
        responsibility: failure.responsibility(),
        message: Message::build_failure(detail),
        primary: None,
        related: Vec::new(),
        facts,
    }
}

/// Presents the executable's failed standard-output write.
#[must_use]
pub fn compile_output_write_diagnostic() -> CompileDiagnostic<'static> {
    CompileDiagnostic {
        reason: "internal.output-write".into(),
        responsibility: "compiler",
        message: Message::output_write(),
        primary: None,
        related: Vec::new(),
        facts: Vec::new(),
    }
}

/// Writes retained legacy details when required presentation context is missing.
///
/// This explicitly marked fallback is not presentation coverage. It emits JSON
/// in every format and retains the original reason and existing diagnostic
/// details without parsing them. Runtime failures must not use this allocating path.
///
/// # Errors
/// Stops at the first serialization, write or flush failure without retry.
pub fn write_unadapted_file_diagnostic(
    writer: &mut impl Write,
    failure: &crate::driver::FileFailure,
    error: PresentationError,
) -> Result<(), RenderError> {
    if matches!(
        failure.pipeline_failure(),
        Some(crate::driver::PipelineFailure::Runtime(_))
    ) {
        return Err(RenderError::Write(io::ErrorKind::InvalidInput.into()));
    }
    let writer = &mut crate::render::DiagnosticWriter(writer);
    let responsibility = match failure {
        crate::driver::FileFailure::Source(error) => {
            error.responsibility(crate::source::SourceOperation::Admission)
        }
        crate::driver::FileFailure::Read { .. }
        | crate::driver::FileFailure::InvalidUtf8 { .. } => "input",
        crate::driver::FileFailure::Graph(context) => match context.failure() {
            LoadGraphError::Module(error) => error.responsibility(),
            LoadGraphError::Read { .. } | LoadGraphError::InvalidUtf8 { .. } => "input",
            LoadGraphError::SourceModel {
                error, operation, ..
            } => error.responsibility(*operation),
            _ if failure.is_source_rejection() => "source",
            _ => "compiler",
        },
        _ if failure.is_source_rejection() => "source",
        _ => "compiler",
    };
    let retained_facts = match failure.pipeline_failure() {
        Some(crate::driver::PipelineFailure::Resolution(error)) => resolve_facts(error),
        _ => Vec::new(),
    };
    let data = serde_json::json!({
        "schema_version": 1,
        "reason": failure.reason_code(),
        "responsibility": responsibility,
        "facts": facts(&retained_facts),
        "labels": [],
        "developer_details": {
            "presentation_error": match error {
                PresentationError::Unsupported => "unsupported",
                PresentationError::MissingFact => "missing-fact",
                PresentationError::MissingSource => "missing-source",
            },
            "retained_diagnostic": crate::render::file_failure(failure),
        },
    });
    serde_json::to_writer(&mut *writer, &data).map_err(RenderError::Json)?;
    writer.write_all(b"\n")?;
    writer.flush().map_err(RenderError::Write)
}

/// Exposes input and graph failure facts. Syntax collections keep their causal order.
///
/// # Errors
/// Returns an unsupported family or missing admitted source context.
pub fn compile_graph_diagnostics(
    context: &GraphDiagnostic,
) -> Result<Vec<CompileDiagnostic<'_>>, PresentationError> {
    let failure = context.failure();
    if let LoadGraphError::Projection { source, error, .. } = failure {
        let mut diagnostic = compile_projection_error(error, Some(source.display_path()));
        diagnostic.primary = import_label(context, "import_context")?;
        return Ok(vec![diagnostic]);
    }
    if let LoadGraphError::SourceModel {
        path,
        error,
        operation,
        ..
    } = failure
    {
        let mut diagnostic =
            compile_source_model_error(error, *operation, Some(path), "input.source-model");
        diagnostic.primary = import_label(context, "import_target")?;
        return Ok(vec![diagnostic]);
    }
    if let LoadGraphError::Module(failure) = failure {
        let message = failure.message().ok_or(PresentationError::Unsupported)?;
        let mut facts = Vec::new();
        if let Some(root) = failure.root() {
            facts.push(Fact {
                name: "root",
                kind: "identifier",
                value: FactValue::Text(root),
            });
        }
        if let Some(path) = failure.path() {
            facts.push(Fact {
                name: "path",
                kind: "path",
                value: FactValue::Path(path),
            });
        }
        if let Some(resource) = failure.resource_kind() {
            facts.push(Fact {
                name: "resource",
                kind: "resource",
                value: FactValue::Text(resource.diagnostic_name()),
            });
        }
        if let Some(kind) = failure.io_kind() {
            facts.push(Fact {
                name: "io_kind",
                kind: "io",
                value: FactValue::Text(io_kind_name(kind)),
            });
        }
        if let Some(cause) = failure.path_cause_name() {
            facts.push(Fact {
                name: "cause",
                kind: "module-path",
                value: FactValue::Text(cause),
            });
        }
        return Ok(vec![CompileDiagnostic {
            reason: failure.reason().to_string(),
            responsibility: failure.responsibility(),
            message,
            primary: import_label(context, "import_target")?,
            related: Vec::new(),
            facts,
        }]);
    }
    if let LoadGraphError::Syntax(failure) = failure {
        return compile_graph_syntax(context, failure);
    }
    let mut diagnostic = match failure {
        LoadGraphError::Read { path, kind, .. } => compile_input_diagnostic(path, Some(*kind)),
        LoadGraphError::InvalidUtf8 { path, .. } => compile_input_diagnostic(path, None),
        _ => return Err(PresentationError::Unsupported),
    };
    diagnostic.primary = import_label(context, "import_target")?;
    Ok(vec![diagnostic])
}

fn compile_input_diagnostic(path: &Path, kind: Option<io::ErrorKind>) -> CompileDiagnostic<'_> {
    let (reason, message) = match kind {
        Some(kind) => ("input.read", Message::input_read(path, kind)),
        None => ("input.invalid-utf8", Message::input_invalid_utf8(path)),
    };
    let mut facts = vec![Fact {
        name: "path",
        kind: "path",
        value: FactValue::Path(path),
    }];
    if let Some(kind) = kind {
        facts.push(Fact {
            name: "io_kind",
            kind: "io",
            value: FactValue::Text(io_kind_name(kind)),
        });
    }
    CompileDiagnostic {
        reason: reason.into(),
        responsibility: "input",
        message,
        primary: None,
        related: Vec::new(),
        facts,
    }
}

fn import_label<'a>(
    context: &'a GraphDiagnostic,
    relationship: &'static str,
) -> Result<Option<Label<'a>>, PresentationError> {
    if let Some(provenance) = context.import_provenance() {
        return Ok(Some(Label::from_provenance(
            provenance,
            Message::import_target(),
            relationship,
            Vec::new(),
        )));
    }
    context
        .failure()
        .import_span()
        .map(|span| {
            let source = context
                .sources()
                .find(|source| source.id() == span.source())
                .ok_or(PresentationError::MissingSource)?;
            source
                .location(span)
                .map_err(|_| PresentationError::MissingSource)?;
            Ok(Label::from_source(
                source,
                span,
                Message::import_target(),
                relationship,
                Vec::new(),
            ))
        })
        .transpose()
}

fn compile_graph_syntax<'a>(
    context: &'a GraphDiagnostic,
    failure: &'a ModuleSyntaxFailure,
) -> Result<Vec<CompileDiagnostic<'a>>, PresentationError> {
    let sources: Vec<_> = context.sources().collect();
    let mut diagnostics = compile_syntax_diagnostics(
        &failure.lexical,
        &failure.parser,
        failure.resource,
        &sources,
        Some(failure.source.display_path()),
    )?;
    if let (Some(_), Some(location), Some(diagnostic)) = (
        failure.resource,
        context.resource_location(),
        diagnostics.first_mut(),
    ) {
        append_diagnostic_locations(
            diagnostic,
            std::iter::once((location, location.primary.primary())),
            &sources,
        )?;
    }
    for diagnostic in &mut diagnostics {
        if let Some(import) = import_label(context, "import_context")? {
            diagnostic.related.push(import);
        }
    }
    Ok(diagnostics)
}

fn compile_syntax_diagnostics<'a>(
    lexical: &'a [Diagnostic<LexReason>],
    parser: &'a [ParseDiagnostic],
    resource: Option<ResourceFailure>,
    sources: &[&'a SourceFile],
    path: Option<&'a str>,
) -> Result<Vec<CompileDiagnostic<'a>>, PresentationError> {
    let mut diagnostics = Vec::new();
    if let Some(resource) = resource {
        let (limit, message) = match resource {
            ResourceFailure::StructuralDepth { limit } => (
                limit,
                path.map_or_else(
                    || Message::syntax_depth_unlocated(limit),
                    |path| Message::syntax_depth(path, limit),
                ),
            ),
            ResourceFailure::SyntaxWork { limit } => (
                limit,
                path.map_or_else(
                    || Message::syntax_work_unlocated(limit),
                    |path| Message::syntax_work(path, limit),
                ),
            ),
        };
        diagnostics.push(CompileDiagnostic {
            reason: resource.reason_code().into(),
            responsibility: "compiler",
            message,
            primary: None,
            related: Vec::new(),
            facts: {
                let mut facts = vec![Fact {
                    name: "limit",
                    kind: "integer",
                    value: FactValue::Integer(limit),
                }];
                if let Some(path) = path {
                    facts.push(Fact {
                        name: "source_path",
                        kind: "path-display",
                        value: FactValue::Text(path),
                    });
                }
                facts
            },
        });
    }
    // Merge the retained streams exactly as the established syntax reporter does.
    // Do not globally sort: parser insertion order also carries recovery causality.
    let mut lexical = lexical.iter().peekable();
    let mut parser = parser.iter().peekable();
    while lexical.peek().is_some() || parser.peek().is_some() {
        let take_parser = match (lexical.peek(), parser.peek()) {
            (Some(lexical), Some(parser)) => {
                compare_source_spans(parser.primary.span(), lexical.primary.span()).is_lt()
            }
            (None, Some(_)) => true,
            _ => false,
        };
        diagnostics.push(if take_parser {
            compile_parse_diagnostic(parser.next().expect("observed parser diagnostic"), sources)?
        } else {
            compile_lex_diagnostic(
                lexical.next().expect("observed lexical diagnostic"),
                sources,
            )?
        });
    }
    if diagnostics.is_empty() {
        return Err(PresentationError::MissingFact);
    }
    Ok(diagnostics)
}

/// A renderer failure, distinct from the diagnostic being presented.
#[derive(Debug)]
pub enum RenderError {
    /// The output channel failed.
    Write(io::Error),
    /// The embedded message contract failed.
    Catalogue(CatalogueError),
    /// JSON serialization or its writer failed.
    Json(serde_json::Error),
}

impl From<io::Error> for RenderError {
    fn from(error: io::Error) -> Self {
        Self::Write(error)
    }
}

impl From<CatalogueError> for RenderError {
    fn from(error: CatalogueError) -> Self {
        Self::Catalogue(error)
    }
}

/// Writes one source-aware human diagnostic.
///
/// # Errors
/// Returns a catalogue or output failure without retrying the diagnostic.
pub fn write_human(
    writer: &mut impl Write,
    diagnostic: &CompileDiagnostic<'_>,
    catalogue: &Catalogue,
) -> Result<(), RenderError> {
    // Finish catalogue work before publishing any text. A failed catalogue can
    // then fall back without leaving a half-written localized diagnostic.
    let message = catalogue.format(&diagnostic.message)?;
    let label_messages = diagnostic
        .primary
        .iter()
        .chain(&diagnostic.related)
        .map(|label| catalogue.format(&label.message))
        .collect::<Result<Vec<_>, _>>()?;
    let writer = &mut crate::render::DiagnosticWriter(writer);
    writeln!(writer, "{message}")?;
    for (label, message) in diagnostic
        .primary
        .iter()
        .chain(&diagnostic.related)
        .zip(label_messages)
    {
        let location = label.location();
        let line = location.start().line();
        let column = location.start().column();
        writeln!(writer, "  --> {}:{line}:{column}", label.display_path())?;
        match label.location {
            LabelLocation::Source {
                source,
                show_excerpt: true,
                ..
            } => {
                write_human_excerpt(writer, source.text(), location, &message)?;
            }
            LabelLocation::Source {
                show_excerpt: false,
                ..
            } => writeln!(writer, "   | {message}")?,
            LabelLocation::Provenance(provenance) => {
                if let Some(text) = lazy_load_source_text(provenance) {
                    write_human_excerpt(writer, &text, location, &message)?;
                } else {
                    writeln!(writer, "   | {message}")?;
                }
            }
        }
    }
    writeln!(writer, "reason: {}", diagnostic.reason)?;
    Ok(())
}

const MAX_LAZY_SOURCE_BYTES: usize = 4 * 1024 * 1024;

fn lazy_load_source_text(provenance: &DeclarationProvenance) -> Option<String> {
    use std::io::Read;

    let path = provenance.canonical_module().canonical_path()?;
    let range = provenance.byte_range();
    if !path.is_absolute() || usize::try_from(range.end()).ok()? > MAX_LAZY_SOURCE_BYTES {
        return None;
    }
    let max_bytes = MAX_LAZY_SOURCE_BYTES as u64;
    let link_meta = std::fs::symlink_metadata(path).ok()?;
    if !link_meta.file_type().is_file() || link_meta.len() > max_bytes {
        return None;
    }
    let file = std::fs::File::open(path).ok()?;
    let open_meta = file.metadata().ok()?;
    if !open_meta.file_type().is_file() || open_meta.len() > max_bytes {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if open_meta.dev() != link_meta.dev() || open_meta.ino() != link_meta.ino() {
            return None;
        }
    }
    let reserve_len = usize::try_from(open_meta.len())
        .ok()?
        .min(MAX_LAZY_SOURCE_BYTES);
    let mut bytes = Vec::new();
    bytes.try_reserve(reserve_len).ok()?;
    file.take(max_bytes + 1).read_to_end(&mut bytes).ok()?;
    if bytes.len() > MAX_LAZY_SOURCE_BYTES {
        return None;
    }
    let text = String::from_utf8(bytes).ok()?;
    let expected = provenance.location();
    let start = line_column_in_text(&text, range.start())?;
    let end = line_column_in_text(&text, range.end())?;
    if start != expected.start() || end != expected.end() {
        return None;
    }
    Some(text)
}

fn write_human_excerpt(
    writer: &mut impl Write,
    text: &str,
    location: SourceLocation,
    message: &str,
) -> io::Result<()> {
    let line = location.start().line();
    let column = location.start().column();
    let mut last_line = location.end().line();
    if last_line > line && location.end().column() == 1 {
        last_line -= 1; // The span excludes the beginning of this line.
    }
    for (offset, excerpt) in text
        .split('\n')
        .skip((line - 1) as usize)
        .take((last_line - line + 1) as usize)
        .enumerate()
    {
        let excerpt = excerpt.strip_suffix('\r').unwrap_or(excerpt);
        let prefix: String = excerpt
            .chars()
            .take(if offset == 0 {
                (column - 1) as usize
            } else {
                0
            })
            .collect();
        let indent = unicode_width::UnicodeWidthStr::width(expand_tabs(&prefix).as_str());
        let excerpt = expand_tabs(excerpt);
        let displayed_line = line as usize + offset;
        let gutter = displayed_line.to_string().len();
        writeln!(writer, "{displayed_line} | {excerpt}")?;
        writeln!(
            writer,
            "{} | {}^ {}",
            " ".repeat(gutter),
            " ".repeat(indent),
            message
        )?;
    }
    Ok(())
}

fn expand_tabs(line: &str) -> String {
    let mut expanded = String::new();
    let mut width = 0;
    for (index, part) in line.split('\t').enumerate() {
        if index != 0 {
            let spaces = 4 - width % 4;
            expanded.extend(std::iter::repeat_n(' ', spaces));
            width += spaces;
        }
        expanded.push_str(part);
        width += unicode_width::UnicodeWidthStr::width(part);
    }
    expanded
}

/// Writes one compact localized diagnostic.
///
/// # Errors
/// Returns a catalogue or output failure without retrying the diagnostic.
pub fn write_short(
    writer: &mut impl Write,
    diagnostic: &CompileDiagnostic<'_>,
    catalogue: &Catalogue,
) -> Result<(), RenderError> {
    let message = catalogue.format(&diagnostic.message)?;
    let teardown = diagnostic
        .related
        .iter()
        .find(|label| label.relationship == "syntax_teardown")
        .map(|label| catalogue.format(&label.message))
        .transpose()?;
    let writer = &mut crate::render::DiagnosticWriter(writer);
    if let Some(label) = &diagnostic.primary {
        let location = label.location();
        write!(
            writer,
            "{}:{}:{}: ",
            label.display_path(),
            location.start().line(),
            location.start().column()
        )?;
    }
    if let Some(teardown) = teardown {
        writeln!(writer, "{} [{}]; {teardown}", message, diagnostic.reason)?;
    } else {
        writeln!(writer, "{} [{}]", message, diagnostic.reason)?;
    }
    Ok(())
}

#[derive(serde::Serialize)]
struct JsonFact<'a> {
    name: &'static str,
    kind: &'static str,
    value: FactValue<'a>,
}

fn facts<'a>(source: &[Fact<'a>]) -> Vec<JsonFact<'a>> {
    source
        .iter()
        .map(|fact| JsonFact {
            name: fact.name,
            kind: fact.kind,
            value: fact.value,
        })
        .collect()
}

#[derive(serde::Serialize)]
struct JsonLabel<'a> {
    role: &'static str,
    relationship: &'static str,
    path: &'a str,
    byte_start: u32,
    byte_end: u32,
    facts: Vec<JsonFact<'a>>,
}

#[derive(serde::Serialize)]
struct JsonDiagnostic<'a> {
    schema_version: u8,
    reason: String,
    responsibility: &'static str,
    facts: Vec<JsonFact<'a>>,
    labels: Vec<JsonLabel<'a>>,
}

/// Writes one locale-independent compile-time JSON diagnostic and newline.
///
/// # Errors
/// Returns serialization or output failure; this allocating DTO path is not
/// suitable for reporting runtime resource failures.
pub fn write_json(
    writer: &mut impl Write,
    diagnostic: &CompileDiagnostic<'_>,
) -> Result<(), RenderError> {
    let writer = &mut crate::render::DiagnosticWriter(writer);
    let labels = diagnostic
        .primary
        .iter()
        .map(|label| ("primary", label))
        .chain(diagnostic.related.iter().map(|label| ("related", label)))
        .map(|(role, label)| {
            let range = label.byte_range();
            JsonLabel {
                role,
                relationship: label.relationship,
                path: label.display_path(),
                byte_start: range.start(),
                byte_end: range.end(),
                facts: facts(&label.facts),
            }
        })
        .collect();
    let data = JsonDiagnostic {
        schema_version: crate::render::DIAGNOSTIC_SCHEMA_VERSION,
        reason: diagnostic.reason.to_string(),
        responsibility: diagnostic.responsibility,
        facts: facts(&diagnostic.facts),
        labels,
    };
    serde_json::to_writer(&mut *writer, &data).map_err(RenderError::Json)?;
    writer.write_all(b"\n")?;
    Ok(())
}

/// Writes and flushes one compile-time diagnostic in the selected format.
///
/// An absent or defective catalogue falls back to the same locale-independent
/// JSON record, preserving the original reason, facts and labels. JSON output
/// never needs a catalogue. This allocating compile-time interface must not be
/// used for runtime resource failures.
///
/// # Errors
/// Returns the first output failure without retrying, flushing after a failed
/// write, or recursively reporting the reporting failure.
pub fn write_compile_diagnostic(
    writer: &mut impl Write,
    diagnostic: &CompileDiagnostic<'_>,
    format: crate::diagnostic_options::MessageFormat,
    catalogue: Option<&Catalogue>,
) -> Result<(), RenderError> {
    use crate::diagnostic_options::MessageFormat;
    let result = match (format, catalogue) {
        (MessageFormat::Json, _) | (_, None) => write_json(writer, diagnostic),
        (MessageFormat::Human, Some(catalogue)) => write_human(writer, diagnostic, catalogue),
        (MessageFormat::Short, Some(catalogue)) => write_short(writer, diagnostic, catalogue),
    };
    match result {
        Err(RenderError::Catalogue(_)) => write_json(writer, diagnostic)?,
        other => other?,
    }
    writer.flush().map_err(RenderError::Write)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        diagnostic::SourceLabel,
        elaborate::TypeReason,
        message::Locale,
        module::CanonicalModuleId,
        resolve::{ResolveError, ResolveReason},
        source::{ByteRange, DeclarationProvenance},
    };
    use std::path::PathBuf;

    #[test]
    fn changing_presentation_messages_cannot_change_json_facts() {
        let source = SourceFile::new("test.ash", "Bool 1").unwrap();
        let mut diagnostic = Diagnostic::new(
            TypeReason::BindingInitializer,
            SourceLabel::new(
                source.span(ByteRange::new(5, 6).unwrap()).unwrap(),
                "ignored",
            ),
        );
        diagnostic.related.push(SourceLabel::new(
            source.span(ByteRange::new(0, 4).unwrap()).unwrap(),
            "ignored",
        ));
        diagnostic.expected = Some("Bool".into());
        diagnostic.found = Some("Int".into());
        let diagnostic = diagnostic.into();
        let mut view = compile_type_diagnostic(&diagnostic, &[&source]).unwrap();
        let mut before = Vec::new();
        write_json(&mut before, &view).unwrap();
        view.message = Message::initializer("presentation-only");
        view.primary.as_mut().unwrap().message = Message::binding_annotation("presentation-only");
        let mut after = Vec::new();
        write_json(&mut after, &view).unwrap();
        assert_eq!(before, after);
    }

    #[test]
    fn source_absent_related_label_preserves_json_short_and_renders_human_coordinates() {
        let entry = SourceFile::new("entry.ash", "main () = dep_fn(1)\n").unwrap();
        let dep_text = "pub dep_fn : Bool -> Int\ndep_fn x = 0\n";
        let dep = SourceFile::new("@builtin.integer", dep_text).unwrap();
        let entry_span = entry.span(ByteRange::new(17, 18).unwrap()).unwrap();
        let dep_span = dep.span(ByteRange::new(13, 17).unwrap()).unwrap();
        let canonical = CanonicalModuleId::builtin("@builtin.integer");
        let provenance = DeclarationProvenance::from_source(&canonical, &dep, dep_span).unwrap();

        // Without provenance, omitting dep still fails with MissingSource.
        let mut without_prov = Diagnostic::new(
            TypeReason::BindingInitializer,
            SourceLabel::new(entry_span, "ignored"),
        );
        without_prov
            .related
            .push(SourceLabel::new(dep_span, "ignored"));
        without_prov.expected = Some("Bool".into());
        without_prov.found = Some("Int".into());
        let without_prov_diag = without_prov.into();
        assert!(matches!(
            compile_type_diagnostic(&without_prov_diag, &[&entry]),
            Err(PresentationError::MissingSource)
        ));

        // With provenance, loaded-source and source-absent diagnostics match in JSON and short.
        let mut with_prov = Diagnostic::new(
            TypeReason::BindingInitializer,
            SourceLabel::new(entry_span, "ignored"),
        );
        with_prov
            .related
            .push(SourceLabel::new(dep_span, "ignored").with_provenance(provenance));
        with_prov.expected = Some("Bool".into());
        with_prov.found = Some("Int".into());
        let with_prov_diag = with_prov.into();

        let loaded = compile_type_diagnostic(&with_prov_diag, &[&entry, &dep]).unwrap();
        let absent = compile_type_diagnostic(&with_prov_diag, &[&entry]).unwrap();

        let mut loaded_json = Vec::new();
        let mut absent_json = Vec::new();
        write_json(&mut loaded_json, &loaded).unwrap();
        write_json(&mut absent_json, &absent).unwrap();
        assert_eq!(loaded_json, absent_json);

        let parsed: serde_json::Value = serde_json::from_slice(&absent_json).unwrap();
        assert_eq!(parsed["labels"][1]["role"], "related");
        assert_eq!(parsed["labels"][1]["relationship"], "binding_annotation");
        assert_eq!(parsed["labels"][1]["path"], "@builtin.integer");
        assert_eq!(parsed["labels"][1]["byte_start"], 13);
        assert_eq!(parsed["labels"][1]["byte_end"], 17);
        assert_eq!(
            parsed["labels"][1]["facts"],
            serde_json::json!([{"name": "expected", "kind": "code", "value": "Bool"}])
        );

        for locale in [Locale::English, Locale::Bulgarian] {
            let catalogue = Catalogue::new(locale).unwrap();
            let mut loaded_short = Vec::new();
            let mut absent_short = Vec::new();
            write_short(&mut loaded_short, &loaded, &catalogue).unwrap();
            write_short(&mut absent_short, &absent, &catalogue).unwrap();
            assert_eq!(loaded_short, absent_short);

            let mut absent_human = Vec::new();
            write_human(&mut absent_human, &absent, &catalogue).unwrap();
            let rendered = String::from_utf8(absent_human).unwrap();
            let expected_related_msg = catalogue
                .format(&Message::binding_annotation("Bool"))
                .unwrap();
            assert!(
                rendered.contains(&format!(
                    "  --> @builtin.integer:1:14\n   | {expected_related_msg}\n"
                )),
                "unexpected human rendering:\n{rendered}"
            );
            assert!(
                !rendered.contains("pub dep_fn : Bool -> Int"),
                "source-absent builtin label must not print a source gutter excerpt:\n{rendered}"
            );
        }
    }

    #[test]
    fn source_absent_related_labels_work_in_resolve_and_direct_push() {
        let entry = SourceFile::new("entry.ash", "type T = Dep.Eff<Int>\n").unwrap();
        let dep = SourceFile::new("@ash.prelude", "pub effect Eff<A, B> {}\n").unwrap();
        let entry_span = entry.span(ByteRange::new(9, 21).unwrap()).unwrap();
        let dep_span = dep.span(ByteRange::new(14, 20).unwrap()).unwrap();
        let provenance =
            DeclarationProvenance::from_source(&CanonicalModuleId::Prelude, &dep, dep_span)
                .unwrap();

        // Resolve diagnostic with source-absent related label.
        let mut resolve_diag = Diagnostic::new(
            ResolveReason::DuplicateType,
            SourceLabel::new(entry_span, "ignored"),
        );
        resolve_diag.found = Some("Eff".into());
        resolve_diag
            .related
            .push(SourceLabel::new(dep_span, "ignored").with_provenance(provenance.clone()));
        let resolve_error = ResolveError::from(resolve_diag);
        let resolve_loaded = compile_resolve_diagnostic(&resolve_error, &[&entry, &dep]).unwrap();
        let resolve_absent = compile_resolve_diagnostic(&resolve_error, &[&entry]).unwrap();
        let mut loaded_json = Vec::new();
        let mut absent_json = Vec::new();
        write_json(&mut loaded_json, &resolve_loaded).unwrap();
        write_json(&mut absent_json, &resolve_absent).unwrap();
        assert_eq!(loaded_json, absent_json);

        let catalogue = Catalogue::new(Locale::English).unwrap();
        let mut loaded_short = Vec::new();
        let mut absent_short = Vec::new();
        write_short(&mut loaded_short, &resolve_loaded, &catalogue).unwrap();
        write_short(&mut absent_short, &resolve_absent, &catalogue).unwrap();
        assert_eq!(loaded_short, absent_short);

        // Direct push_related_provenance helper on CompileDiagnostic.
        let mut direct = compile_usage_diagnostic();
        direct.push_related_provenance(
            &provenance,
            Message::effect_parameters(),
            "effect_parameters",
        );
        let mut direct_human = Vec::new();
        write_human(&mut direct_human, &direct, &catalogue).unwrap();
        let direct_text = String::from_utf8(direct_human).unwrap();
        assert!(direct_text.contains("  --> @ash.prelude:1:15\n   | "));
    }

    #[test]
    fn write_human_lazy_disk_fallback_and_safe_degradation_on_disk_changes() {
        use std::sync::atomic::{AtomicU64, Ordering};

        static IDS: AtomicU64 = AtomicU64::new(0);
        let dir = loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "ash-presentation-lazy-disk-{}-{id}",
                std::process::id()
            ));
            match std::fs::create_dir(&path) {
                Ok(()) => break path,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("temp dir creation failed: {error}"),
            }
        };
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(dir.clone());

        let dep_path = dir.join("dep.ash");
        let dep_text = "pub first : Int -> Int\npub second : Bool -> Int\n";
        std::fs::write(&dep_path, dep_text).unwrap();
        let canonical_dep = std::fs::canonicalize(&dep_path).unwrap();
        let display_dep = canonical_dep.to_string_lossy().into_owned();

        let entry = SourceFile::new("entry.ash", "main () = second(1)\n").unwrap();
        let dep = SourceFile::new(display_dep.clone(), dep_text).unwrap();
        let entry_span = entry.span(ByteRange::new(17, 18).unwrap()).unwrap();
        let bool_offset = u32::try_from(dep_text.find("Bool").unwrap()).unwrap();
        let dep_span = dep
            .span(ByteRange::new(bool_offset, bool_offset + 4).unwrap())
            .unwrap();
        let canonical = CanonicalModuleId::CanonicalPath(canonical_dep);
        let provenance = DeclarationProvenance::from_source(&canonical, &dep, dep_span).unwrap();

        let mut diag = Diagnostic::new(
            TypeReason::BindingInitializer,
            SourceLabel::new(entry_span, "ignored"),
        );
        diag.related
            .push(SourceLabel::new(dep_span, "ignored").with_provenance(provenance));
        diag.expected = Some("Bool".into());
        diag.found = Some("Int".into());
        let diag = diag.into();

        let loaded = compile_type_diagnostic(&diag, &[&entry, &dep]).unwrap();
        let absent = compile_type_diagnostic(&diag, &[&entry]).unwrap();
        let catalogue = Catalogue::new(Locale::English).unwrap();

        let mut loaded_human = Vec::new();
        write_human(&mut loaded_human, &loaded, &catalogue).unwrap();
        let mut loaded_json = Vec::new();
        write_json(&mut loaded_json, &loaded).unwrap();
        let mut loaded_short = Vec::new();
        write_short(&mut loaded_short, &loaded, &catalogue).unwrap();

        // 1. File present and matching on disk: lazy disk read matches loaded-source human output byte-for-byte.
        let mut lazy_human = Vec::new();
        write_human(&mut lazy_human, &absent, &catalogue).unwrap();
        assert_eq!(lazy_human, loaded_human);

        let expected_related_msg = catalogue
            .format(&Message::binding_annotation("Bool"))
            .unwrap();
        let expected_coordinate_only =
            format!("  --> {display_dep}:2:14\n   | {expected_related_msg}\n");

        // 2. File modified so lines shift before the span: degrades cleanly to coordinate-only.
        std::fs::write(
            &dep_path,
            "a\nb\nc\npub first : Int -> Int\npub second : Bool -> Int\n",
        )
        .unwrap();
        let mut shifted_human = Vec::new();
        write_human(&mut shifted_human, &absent, &catalogue).unwrap();
        let shifted_text = String::from_utf8(shifted_human).unwrap();
        assert!(
            shifted_text.contains(&expected_coordinate_only),
            "expected coordinate-only fallback on modified file:\n{shifted_text}"
        );

        // 3. File truncated shorter than byte_range.end(): degrades cleanly to coordinate-only.
        std::fs::write(&dep_path, "short").unwrap();
        let mut short_file_human = Vec::new();
        write_human(&mut short_file_human, &absent, &catalogue).unwrap();
        let short_file_text = String::from_utf8(short_file_human).unwrap();
        assert!(
            short_file_text.contains(&expected_coordinate_only),
            "expected coordinate-only fallback on truncated file:\n{short_file_text}"
        );

        // 4. File deleted from disk: degrades cleanly to coordinate-only.
        std::fs::remove_file(&dep_path).unwrap();
        let mut deleted_human = Vec::new();
        write_human(&mut deleted_human, &absent, &catalogue).unwrap();
        let deleted_text = String::from_utf8(deleted_human).unwrap();
        assert!(
            deleted_text.contains(&expected_coordinate_only),
            "expected coordinate-only fallback on missing file:\n{deleted_text}"
        );

        // JSON and short remain byte-identical even after disk file deletion.
        let mut absent_json = Vec::new();
        write_json(&mut absent_json, &absent).unwrap();
        assert_eq!(absent_json, loaded_json);
        let mut absent_short = Vec::new();
        write_short(&mut absent_short, &absent, &catalogue).unwrap();
        assert_eq!(absent_short, loaded_short);
    }

    #[test]
    fn lazy_load_source_text_rejects_oversized_invalid_utf8_directory_symlink_and_relative_paths() {
        use std::sync::atomic::{AtomicU64, Ordering};

        static IDS: AtomicU64 = AtomicU64::new(0);
        let dir = loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "ash-presentation-lazy-neg-{}-{id}",
                std::process::id()
            ));
            match std::fs::create_dir(&path) {
                Ok(()) => break path,
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("temp dir creation failed: {error}"),
            }
        };
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(dir.clone());
        let canonical_dir = std::fs::canonicalize(&dir).unwrap();
        let catalogue = Catalogue::new(Locale::English).unwrap();

        let render_coordinate_only_check = |provenance: &DeclarationProvenance| {
            assert!(
                lazy_load_source_text(provenance).is_none(),
                "lazy_load_source_text should refuse {}",
                provenance.display_path()
            );
            let mut diag = compile_usage_diagnostic();
            diag.push_related_provenance(
                provenance,
                Message::binding_annotation("Bool"),
                "binding_annotation",
            );
            let mut out = Vec::new();
            write_human(&mut out, &diag, &catalogue).unwrap();
            let rendered = String::from_utf8(out).unwrap();
            let expected_msg = catalogue
                .format(&Message::binding_annotation("Bool"))
                .unwrap();
            assert!(
                rendered.contains(&format!(
                    "  --> {}:{}:{}\n   | {expected_msg}\n",
                    provenance.display_path(),
                    provenance.start_line(),
                    provenance.start_column(),
                )),
                "expected coordinate-only fallback:\n{rendered}"
            );
        };

        // 1. File exceeding MAX_LAZY_SOURCE_BYTES.
        let big_path = canonical_dir.join("oversized.ash");
        let big_file = std::fs::File::create(&big_path).unwrap();
        big_file
            .set_len((MAX_LAZY_SOURCE_BYTES as u64) + 1)
            .unwrap();
        drop(big_file);
        let big_prov = DeclarationProvenance::new(
            CanonicalModuleId::CanonicalPath(big_path.clone()),
            big_path.to_string_lossy(),
            1,
            1,
            1,
            5,
            ByteRange::new(0, 4).unwrap(),
        )
        .unwrap();
        render_coordinate_only_check(&big_prov);

        // 2. Invalid UTF-8 bytes on disk.
        let invalid_utf8_path = canonical_dir.join("invalid_utf8.ash");
        std::fs::write(&invalid_utf8_path, b"pub \xff\xfe : Bool\n").unwrap();
        let invalid_utf8_prov = DeclarationProvenance::new(
            CanonicalModuleId::CanonicalPath(invalid_utf8_path.clone()),
            invalid_utf8_path.to_string_lossy(),
            1,
            1,
            1,
            4,
            ByteRange::new(0, 3).unwrap(),
        )
        .unwrap();
        render_coordinate_only_check(&invalid_utf8_prov);

        // 3. Directory at path.
        let dir_prov = DeclarationProvenance::new(
            CanonicalModuleId::CanonicalPath(canonical_dir.clone()),
            canonical_dir.to_string_lossy(),
            1,
            1,
            1,
            4,
            ByteRange::new(0, 3).unwrap(),
        )
        .unwrap();
        render_coordinate_only_check(&dir_prov);

        // 4. Symlink at path pointing to a valid matching file.
        #[cfg(unix)]
        {
            let target_path = canonical_dir.join("real.ash");
            std::fs::write(&target_path, "pub x : Bool\n").unwrap();
            let link_path = canonical_dir.join("link.ash");
            std::os::unix::fs::symlink(&target_path, &link_path).unwrap();
            let link_prov = DeclarationProvenance::new(
                CanonicalModuleId::CanonicalPath(link_path.clone()),
                link_path.to_string_lossy(),
                1,
                9,
                1,
                13,
                ByteRange::new(8, 12).unwrap(),
            )
            .unwrap();
            render_coordinate_only_check(&link_prov);
        }

        // 5. Relative CanonicalPath (even when the relative file exists on disk).
        let rel_prov = DeclarationProvenance::new(
            CanonicalModuleId::CanonicalPath(PathBuf::from("Cargo.toml")),
            "Cargo.toml",
            1,
            1,
            1,
            5,
            ByteRange::new(0, 4).unwrap(),
        )
        .unwrap();
        render_coordinate_only_check(&rel_prov);
    }
}
