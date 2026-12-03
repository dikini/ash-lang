//! Structured diagnostics kept separate from their presentation.

use std::{cmp::Ordering, fmt};

use crate::source::{DeclarationProvenance, Span};

/// Orders diagnostic locations by admitted source identity and byte range.
///
/// A single syntax failure normally compares spans from one source. Retaining
/// the source identity in the ordering keeps this helper deterministic if a
/// later multi-source presentation uses it.
pub(crate) fn compare_source_spans(left: Span, right: Span) -> Ordering {
    left.source()
        .value()
        .cmp(&right.source().value())
        .then_with(|| left.range().start().cmp(&right.range().start()))
        .then_with(|| left.range().end().cmp(&right.range().end()))
}

/// A source span and the explanation attached to that location.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceLabel {
    span: Span,
    message: String,
    diagnostic: Option<Box<crate::syntax::DiagnosticLocation>>,
    provenance: Option<Box<DeclarationProvenance>>,
}

impl SourceLabel {
    /// Creates a label for a checked source span.
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            diagnostic: None,
            provenance: None,
        }
    }

    /// Attaches [`SourceId`](crate::source::SourceId)-independent declaration
    /// provenance coordinates used when the referenced source file is absent
    /// during diagnostic presentation.
    #[must_use]
    pub fn with_provenance(mut self, provenance: DeclarationProvenance) -> Self {
        self.provenance = Some(Box::new(provenance));
        self
    }

    /// Returns compact declaration provenance coordinates, when retained.
    #[must_use]
    pub fn provenance(&self) -> Option<&DeclarationProvenance> {
        self.provenance.as_deref()
    }

    pub(crate) fn with_location(
        mut self,
        location: Option<&crate::syntax::DiagnosticLocation>,
    ) -> Self {
        if let Some(location) = location {
            self.span = location.primary.primary();
            self.diagnostic = Some(Box::new(location.clone()));
        }
        self
    }

    pub(crate) fn with_location_preserving_span(
        mut self,
        location: Option<&crate::syntax::DiagnosticLocation>,
    ) -> Self {
        self.diagnostic = location.cloned().map(Box::new);
        self
    }

    pub(crate) fn diagnostic_location(&self) -> Option<&crate::syntax::DiagnosticLocation> {
        self.diagnostic.as_deref()
    }

    pub(crate) fn inherit_frames(
        &mut self,
        frames: &[std::sync::Arc<crate::syntax::ExpansionFrame>],
    ) {
        if frames.is_empty() {
            return;
        }
        let span = self.span;
        let location = self
            .diagnostic
            .get_or_insert_with(|| Box::new(crate::syntax::DiagnosticLocation::new(span.into())));
        for frame in frames {
            location.add_frame(frame);
        }
    }

    pub(crate) fn add_cause(&mut self, cause: &crate::syntax::DiagnosticLocation) {
        let span = self.span;
        self.diagnostic
            .get_or_insert_with(|| Box::new(crate::syntax::DiagnosticLocation::new(span.into())))
            .add_cause(cause);
    }

    /// Returns the source span carrying this label.
    #[must_use]
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the explanation attached to this location.
    #[must_use]
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// A structured compiler diagnostic whose semantic reason is preserved as `R`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic<R> {
    /// The phase-owned semantic reason for the failure.
    pub reason: R,
    /// The location that most directly caused the failure.
    pub primary: SourceLabel,
    /// Other locations needed to explain the causal relationship.
    pub related: Vec<SourceLabel>,
    /// The expected user-facing form, when relevant.
    pub expected: Option<String>,
    /// The form found by the compiler, when relevant.
    pub found: Option<String>,
    /// A correction justified by established compiler facts, when available.
    pub help: Option<String>,
}

impl<R> Diagnostic<R> {
    /// Creates a diagnostic with one primary label and no optional context.
    pub fn new(reason: R, primary: SourceLabel) -> Self {
        Self {
            reason,
            primary,
            related: Vec::new(),
            expected: None,
            found: None,
            help: None,
        }
    }
}

impl<R: fmt::Display> Diagnostic<R> {
    /// Renders a minimal, stable plain-text view of the structured fields.
    ///
    /// Later presentation code may add source excerpts without changing the
    /// semantic reason or labels stored here.
    #[must_use]
    pub fn render_plain(&self) -> String {
        let mut output = self.reason.to_string();
        append_label(&mut output, "primary", &self.primary);

        for label in &self.related {
            append_label(&mut output, "related", label);
        }
        if let Some(expected) = &self.expected {
            output.push_str("\nexpected ");
            output.push_str(expected);
        }
        if let Some(found) = &self.found {
            output.push_str("\nfound ");
            output.push_str(found);
        }
        if let Some(help) = &self.help {
            output.push_str("\nhelp: ");
            output.push_str(help);
        }

        output
    }
}

fn append_label(output: &mut String, kind: &str, label: &SourceLabel) {
    let span = label.span();
    output.push('\n');
    output.push_str(kind);
    output.push_str(": source ");
    output.push_str(&span.source().value().to_string());
    output.push(' ');
    output.push_str(&span.range().start().to_string());
    output.push_str("..");
    output.push_str(&span.range().end().to_string());
    output.push_str(": ");
    output.push_str(label.message());
}
