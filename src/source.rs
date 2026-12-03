//! Stable source identities and checked half-open byte ranges.

use std::{
    error::Error,
    fmt,
    sync::atomic::{AtomicU32, Ordering},
};

/// Identifies one admitted source file.
///
/// The process allocator assigns values in `0..u32::MAX`. The value
/// `u32::MAX` is reserved as the allocator's exhaustion sentinel and is never
/// exposed as a [`SourceId`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SourceId(u32);

impl SourceId {
    const fn new(value: u32) -> Self {
        Self(value)
    }

    /// Returns the allocator-provided value in `0..u32::MAX`.
    #[must_use]
    pub const fn value(self) -> u32 {
        self.0
    }

    /// Allocates a unique `SourceId` for a cached or source-absent module so
    /// its remapped spans never collide with resident `SourceFile`s.
    pub(crate) fn allocate_synthetic() -> Result<Self, SourceError> {
        SOURCE_IDS.allocate()
    }
}

static SOURCE_IDS: SourceIdAllocator = SourceIdAllocator::with_next(0);

struct SourceIdAllocator {
    next: AtomicU32,
}

impl SourceIdAllocator {
    const fn with_next(next: u32) -> Self {
        Self {
            next: AtomicU32::new(next),
        }
    }

    fn allocate(&self) -> Result<SourceId, SourceError> {
        self.next
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, checked_add_one)
            .map(SourceId::new)
            .map_err(|_| SourceError::SourceIdExhausted)
    }
}

const fn checked_add_one(value: u32) -> Option<u32> {
    value.checked_add(1)
}

/// A half-open range of UTF-8 byte offsets.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ByteRange {
    start: u32,
    end: u32,
}

impl ByteRange {
    /// Creates an ordered half-open byte range.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidByteRange`] when `start` is greater than `end`.
    pub const fn new(start: u32, end: u32) -> Result<Self, InvalidByteRange> {
        if start > end {
            return Err(InvalidByteRange { start, end });
        }

        Ok(Self { start, end })
    }

    /// Returns the inclusive start offset.
    #[must_use]
    pub const fn start(self) -> u32 {
        self.start
    }

    /// Returns the exclusive end offset.
    #[must_use]
    pub const fn end(self) -> u32 {
        self.end
    }
}

/// An attempt to create a byte range whose end precedes its start.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidByteRange {
    start: u32,
    end: u32,
}

impl InvalidByteRange {
    /// Returns the rejected start offset.
    #[must_use]
    pub const fn start(self) -> u32 {
        self.start
    }

    /// Returns the rejected end offset.
    #[must_use]
    pub const fn end(self) -> u32 {
        self.end
    }
}

impl fmt::Display for InvalidByteRange {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "byte range start {} exceeds end {}",
            self.start, self.end
        )
    }
}

impl Error for InvalidByteRange {}

/// A checked byte range in one admitted source file.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Span {
    source: SourceId,
    range: ByteRange,
}

impl Span {
    pub(crate) const fn new(source: SourceId, range: ByteRange) -> Self {
        Self { source, range }
    }

    #[cfg(test)]
    pub(crate) const fn unchecked_for_test(source: SourceId, range: ByteRange) -> Self {
        Self { source, range }
    }

    /// Returns the source containing this span.
    #[must_use]
    pub const fn source(self) -> SourceId {
        self.source
    }

    /// Returns this span's half-open byte range.
    #[must_use]
    pub const fn range(self) -> ByteRange {
        self.range
    }

    /// Returns the smallest span covering both inputs when they share a source.
    pub(crate) fn cover(self, other: Self) -> Option<Self> {
        if self.source != other.source {
            return None;
        }
        Some(Self {
            source: self.source,
            range: ByteRange {
                start: self.range.start.min(other.range.start),
                end: self.range.end.max(other.range.end),
            },
        })
    }
}

/// Why a compiler-owned node was generated from a source construct.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum GeneratedReason {
    /// A source function presentation was lowered to a function node.
    FunctionLowering,
    /// A source binding presentation was lowered to a binding node.
    BindingLowering,
    /// A simultaneous recursive binding group was lowered to one Core node.
    RecursiveBindingLowering,
    /// A node records checking against a source-supplied type.
    TypeChecking,
    /// A generated literal replaces a literal primitive operation.
    ConstantFolding,
}

impl fmt::Display for GeneratedReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::FunctionLowering => "function lowering",
            Self::BindingLowering => "binding lowering",
            Self::RecursiveBindingLowering => "recursive binding lowering",
            Self::TypeChecking => "type checking",
            Self::ConstantFolding => "constant folding",
        })
    }
}

/// Source provenance retained by parsed and generated compiler nodes.
#[derive(Debug, Eq, PartialEq)]
pub enum Origin {
    /// A node corresponds directly to one source span.
    Source(Span),
    /// A template construct was introduced at an invocation.
    Expansion {
        /// The invocation which caused this occurrence.
        invocation: Span,
        /// The template construct used to make this occurrence.
        definition: Span,
    },
    /// A compiler-owned node was generated because of another origin.
    Generated {
        /// The source or generated construct that caused this node.
        cause: Box<Origin>,
        /// The compiler operation that generated this node.
        reason: GeneratedReason,
    },
    /// A primary origin participates in a relation with other source spans.
    Related {
        /// The origin that remains primary for diagnostics.
        primary: Box<Origin>,
        /// The source spans related to the primary origin.
        related: Vec<Span>,
    },
}

impl Clone for Origin {
    fn clone(&self) -> Self {
        enum Frame<'a> {
            Generated(GeneratedReason),
            Related(&'a [Span]),
        }

        let mut current = self;
        let mut inline = [None, None, None, None];
        let mut available = inline.iter_mut();
        let mut spill = Vec::new();
        let mut cloned = loop {
            let frame = match current {
                Self::Source(span) => break Self::Source(*span),
                Self::Expansion {
                    invocation,
                    definition,
                } => {
                    break Self::Expansion {
                        invocation: *invocation,
                        definition: *definition,
                    };
                }
                Self::Generated { cause, reason } => {
                    current = cause;
                    Frame::Generated(*reason)
                }
                Self::Related { primary, related } => {
                    current = primary;
                    Frame::Related(related)
                }
            };
            if let Some(slot) = available.next() {
                *slot = Some(frame);
            } else {
                spill.push(frame);
            }
        };

        for frame in spill
            .into_iter()
            .rev()
            .chain(inline.into_iter().rev().flatten())
        {
            cloned = match frame {
                Frame::Generated(reason) => Self::Generated {
                    cause: Box::new(cloned),
                    reason,
                },
                Frame::Related(related) => Self::Related {
                    primary: Box::new(cloned),
                    related: related.to_vec(),
                },
            };
        }
        cloned
    }
}

/// Destroys owned provenance without following host-language recursion.
pub(crate) fn discard_origin_iteratively(root: Origin) {
    let mut current = root;
    loop {
        match current {
            Origin::Source(_) | Origin::Expansion { .. } => return,
            Origin::Generated { cause, .. } => current = *cause,
            Origin::Related { primary, .. } => current = *primary,
        }
    }
}

impl Origin {
    /// Returns the causal source span at the base of this origin.
    #[must_use]
    pub fn primary_span(&self) -> Span {
        let mut current = self;
        loop {
            match current {
                Self::Source(span) => return *span,
                Self::Expansion { invocation, .. } => return *invocation,
                Self::Generated { cause, .. } => current = cause,
                Self::Related { primary, .. } => current = primary,
            }
        }
    }

    /// Returns the first retained relation while following the primary cause.
    #[must_use]
    pub fn related_spans(&self) -> &[Span] {
        let mut current = self;
        loop {
            match current {
                Self::Source(_) | Self::Expansion { .. } => return &[],
                Self::Generated { cause, .. } => current = cause,
                Self::Related { related, .. } => return related,
            }
        }
    }

    /// Returns the first generation reason while following the primary cause.
    #[must_use]
    pub fn generated_reason(&self) -> Option<GeneratedReason> {
        let mut current = self;
        loop {
            match current {
                Self::Source(_) | Self::Expansion { .. } => return None,
                Self::Generated { reason, .. } => return Some(*reason),
                Self::Related { primary, .. } => current = primary,
            }
        }
    }
}

/// UTF-8 source text admitted to the compiler.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceFile {
    id: SourceId,
    display_path: String,
    text: String,
    line_starts: Vec<u32>,
}

#[derive(Debug)]
pub(crate) enum SourceBuildFailure {
    Representation(SourceError),
    Resource,
}

impl std::fmt::Display for SourceBuildFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Representation(error) => std::fmt::Display::fmt(error, formatter),
            Self::Resource => formatter
                .write_str("embedded source indexing exceeded its work or storage allowance"),
        }
    }
}

impl SourceFile {
    /// Restores embedded provenance with fresh identity and bounded line indexing.
    /// The caller has already admitted owned UTF-8 strings; this reads no path.
    pub(crate) fn new_with_budget(
        display_path: String,
        text: String,
        work: &mut crate::types::TypeWorkBudget,
    ) -> Result<Self, SourceBuildFailure> {
        use SourceBuildFailure::{Representation, Resource};
        u32::try_from(display_path.len())
            .map_err(|_| Representation(SourceError::DisplayPathTooLarge))?;
        u32::try_from(text.len()).map_err(|_| Representation(SourceError::TextTooLarge))?;
        work.charge(text.len().checked_add(1).ok_or(Resource)?)
            .map_err(|()| Resource)?;
        let mut line_starts = Vec::new();
        line_starts.try_reserve(1).map_err(|_| Resource)?;
        line_starts.push(0);
        for (offset, character) in text.char_indices() {
            if character == '\n' {
                work.charge(1).map_err(|()| Resource)?;
                let next_line = offset
                    .checked_add(character.len_utf8())
                    .and_then(|offset| u32::try_from(offset).ok())
                    .ok_or(Representation(SourceError::TextTooLarge))?;
                if line_starts.len() == line_starts.capacity() {
                    line_starts.try_reserve(1).map_err(|_| Resource)?;
                }
                line_starts.push(next_line);
            }
        }
        u32::try_from(line_starts.len()).map_err(|_| Representation(SourceError::TooManyLines))?;
        let id = SOURCE_IDS.allocate().map_err(Representation)?;
        Ok(Self {
            id,
            display_path,
            text,
            line_starts,
        })
    }

    pub(crate) fn snapshot_work(&self) -> Result<usize, ()> {
        self.display_path
            .len()
            .checked_add(self.text.len())
            .ok_or(())?
            .checked_add(self.line_starts.len())
            .ok_or(())
    }

    /// Admits a UTF-8 source file after checking representation limits.
    ///
    /// # Errors
    ///
    /// Returns [`SourceError::DisplayPathTooLarge`],
    /// [`SourceError::TextTooLarge`], [`SourceError::TooManyLines`], or
    /// [`SourceError::SourceIdExhausted`] when the corresponding source state
    /// cannot be represented by the source model.
    pub fn new(
        display_path: impl Into<String>,
        text: impl Into<String>,
    ) -> Result<Self, SourceError> {
        let display_path = display_path.into();
        let text = text.into();
        u32::try_from(display_path.len()).map_err(|_| SourceError::DisplayPathTooLarge)?;
        u32::try_from(text.len()).map_err(|_| SourceError::TextTooLarge)?;

        let mut line_starts = vec![0];
        for (offset, character) in text.char_indices() {
            if character == '\n' {
                let next_line = offset
                    .checked_add(character.len_utf8())
                    .and_then(|offset| u32::try_from(offset).ok())
                    .ok_or(SourceError::TextTooLarge)?;
                line_starts.push(next_line);
            }
        }
        u32::try_from(line_starts.len()).map_err(|_| SourceError::TooManyLines)?;
        let id = SOURCE_IDS.allocate()?;

        Ok(Self {
            id,
            display_path,
            text,
            line_starts,
        })
    }

    /// Returns this file's source identity.
    #[must_use]
    pub const fn id(&self) -> SourceId {
        self.id
    }

    /// Returns the path used in diagnostics.
    #[must_use]
    pub fn display_path(&self) -> &str {
        &self.display_path
    }

    /// Returns the admitted UTF-8 text.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Associates an ordered range with this source file.
    ///
    /// # Errors
    ///
    /// Returns [`SourceError::RangeOutsideSource`] when the range ends after
    /// the admitted text. Returns [`SourceError::OffsetSplitsCodePoint`] when
    /// either boundary lies inside a UTF-8 scalar. [`SourceError::TextTooLarge`]
    /// and [`SourceError::InvalidLineState`] report an inconsistent stored
    /// source invariant rather than an invalid caller-supplied range.
    pub fn span(&self, range: ByteRange) -> Result<Span, SourceError> {
        let source_len = u32::try_from(self.text.len()).map_err(|_| SourceError::TextTooLarge)?;
        if range.end() > source_len {
            return Err(SourceError::RangeOutsideSource { range, source_len });
        }
        let start = usize::try_from(range.start()).map_err(|_| SourceError::InvalidLineState)?;
        if !self.text.is_char_boundary(start) {
            return Err(SourceError::OffsetSplitsCodePoint {
                offset: range.start(),
            });
        }
        let end = usize::try_from(range.end()).map_err(|_| SourceError::InvalidLineState)?;
        if !self.text.is_char_boundary(end) {
            return Err(SourceError::OffsetSplitsCodePoint {
                offset: range.end(),
            });
        }

        Ok(Span {
            source: self.id,
            range,
        })
    }

    /// Derives one-based line and Unicode-scalar columns for a checked span.
    ///
    /// The span remains a half-open byte range; this method creates only a
    /// display view.
    ///
    /// # Errors
    ///
    /// Returns [`SourceError::ForeignSpan`] when another source admitted the
    /// span, or a position error when either boundary cannot be rendered.
    pub fn location(&self, span: Span) -> Result<SourceLocation, SourceError> {
        if span.source() != self.id {
            return Err(SourceError::ForeignSpan {
                expected: self.id,
                found: span.source(),
            });
        }

        Ok(SourceLocation {
            start: self.line_column(span.range().start())?,
            end: self.line_column(span.range().end())?,
        })
    }

    /// Derives a one-based line and Unicode-scalar column from a byte offset.
    ///
    /// # Errors
    ///
    /// Returns an error when the offset is outside the source or splits a
    /// UTF-8 code point.
    pub fn line_column(&self, offset: u32) -> Result<LineColumn, SourceError> {
        let byte_offset = offset;
        let source_len = u32::try_from(self.text.len()).map_err(|_| SourceError::TextTooLarge)?;
        if offset > source_len {
            return Err(SourceError::OffsetOutsideSource { offset, source_len });
        }
        let offset = usize::try_from(offset).map_err(|_| SourceError::InvalidLineState)?;
        if !self.text.is_char_boundary(offset) {
            return Err(SourceError::OffsetSplitsCodePoint {
                offset: byte_offset,
            });
        }

        let (line_index, line_start) = self
            .line_starts
            .iter()
            .enumerate()
            .rev()
            .find(|(_, start)| usize::try_from(**start).is_ok_and(|start| start <= offset))
            .ok_or(SourceError::InvalidLineState)?;
        let line_start = usize::try_from(*line_start).map_err(|_| SourceError::InvalidLineState)?;
        let line = u32::try_from(line_index)
            .ok()
            .and_then(|line| line.checked_add(1))
            .ok_or(SourceError::TooManyLines)?;
        let line_prefix = self
            .text
            .get(line_start..offset)
            .ok_or(SourceError::InvalidLineState)?;
        let column = u32::try_from(line_prefix.chars().count())
            .ok()
            .and_then(|column| column.checked_add(1))
            .ok_or(SourceError::LineTooLong)?;

        Ok(LineColumn { line, column })
    }
}

/// A one-based display position derived from a UTF-8 byte offset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LineColumn {
    line: u32,
    column: u32,
}

impl LineColumn {
    /// Returns the one-based line number.
    #[must_use]
    pub const fn line(self) -> u32 {
        self.line
    }

    /// Returns the one-based Unicode-scalar column number.
    #[must_use]
    pub const fn column(self) -> u32 {
        self.column
    }
}

/// The display positions at both boundaries of a half-open span.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceLocation {
    start: LineColumn,
    end: LineColumn,
}

impl SourceLocation {
    /// Returns the display position at the span's inclusive start.
    #[must_use]
    pub const fn start(self) -> LineColumn {
        self.start
    }

    /// Returns the display position at the span's exclusive end.
    #[must_use]
    pub const fn end(self) -> LineColumn {
        self.end
    }
}

/// Derives a one-based line and Unicode-scalar column from UTF-8 text without
/// allocating a [`SourceId`].
pub(crate) fn line_column_in_text(text: &str, offset: u32) -> Option<LineColumn> {
    let offset = usize::try_from(offset).ok()?;
    if offset > text.len() || !text.is_char_boundary(offset) {
        return None;
    }
    let prefix = text.get(..offset)?;
    let mut line: u32 = 1;
    let mut line_start: usize = 0;
    for (index, character) in prefix.char_indices() {
        if character == '\n' {
            line = line.checked_add(1)?;
            line_start = index.checked_add(character.len_utf8())?;
        }
    }
    let column = u32::try_from(prefix.get(line_start..)?.chars().count())
        .ok()?
        .checked_add(1)?;
    Some(LineColumn { line, column })
}

/// Compact, [`SourceId`]-independent declaration provenance coordinates.
///
/// Stores the canonical module identity, display path, one-based start and end
/// line/column positions, and UTF-8 half-open byte range so diagnostics can
/// reference declarations from cached dependencies without loading dependency
/// [`SourceFile`]s.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct DeclarationProvenance {
    canonical_module: crate::module::CanonicalModuleId,
    display_path: String,
    start_line: u32,
    start_column: u32,
    end_line: u32,
    end_column: u32,
    byte_range: ByteRange,
}

impl DeclarationProvenance {
    /// Extracts compact declaration provenance coordinates from a checked span
    /// in an admitted [`SourceFile`].
    ///
    /// # Errors
    ///
    /// Returns any [`SourceError`] reported by [`SourceFile::location`].
    pub fn from_source(
        canonical_module: &crate::module::CanonicalModuleId,
        source: &SourceFile,
        span: Span,
    ) -> Result<Self, SourceError> {
        let location = source.location(span)?;
        Ok(Self {
            canonical_module: canonical_module.clone(),
            display_path: source.display_path().to_owned(),
            start_line: location.start().line(),
            start_column: location.start().column(),
            end_line: location.end().line(),
            end_column: location.end().column(),
            byte_range: span.range(),
        })
    }

    /// Constructs compact declaration provenance coordinates after checking
    /// basic coordinate invariants.
    ///
    /// # Errors
    ///
    /// Returns [`SourceError::DisplayPathTooLarge`] when `display_path` exceeds
    /// the source model's limit, or [`SourceError::InvalidLineState`] when any
    /// line or column is zero, the end precedes the start, or the line/column
    /// coordinates are inconsistent with `byte_range`.
    pub fn new(
        canonical_module: crate::module::CanonicalModuleId,
        display_path: impl Into<String>,
        start_line: u32,
        start_column: u32,
        end_line: u32,
        end_column: u32,
        byte_range: ByteRange,
    ) -> Result<Self, SourceError> {
        let display_path = display_path.into();
        u32::try_from(display_path.len()).map_err(|_| SourceError::DisplayPathTooLarge)?;
        if start_line == 0
            || start_column == 0
            || end_line == 0
            || end_column == 0
            || (end_line, end_column) < (start_line, start_column)
        {
            return Err(SourceError::InvalidLineState);
        }
        let min_start_bytes = u64::from(start_line - 1) + u64::from(start_column - 1);
        if min_start_bytes > u64::from(byte_range.start()) {
            return Err(SourceError::InvalidLineState);
        }
        let byte_len = u64::from(byte_range.end() - byte_range.start());
        if byte_len == 0 {
            if (end_line, end_column) != (start_line, start_column) {
                return Err(SourceError::InvalidLineState);
            }
        } else {
            let reachable = if end_line == start_line {
                end_column > start_column && u64::from(end_column - start_column) <= byte_len
            } else {
                u64::from(end_line - start_line) + u64::from(end_column - 1) <= byte_len
            };
            if !reachable {
                return Err(SourceError::InvalidLineState);
            }
        }
        Ok(Self {
            canonical_module,
            display_path,
            start_line,
            start_column,
            end_line,
            end_column,
            byte_range,
        })
    }

    /// Returns the defining module's canonical identity.
    #[must_use]
    pub const fn canonical_module(&self) -> &crate::module::CanonicalModuleId {
        &self.canonical_module
    }

    /// Returns the path rendered in diagnostics.
    #[must_use]
    pub fn display_path(&self) -> &str {
        &self.display_path
    }

    /// Returns the one-based inclusive start line.
    #[must_use]
    pub const fn start_line(&self) -> u32 {
        self.start_line
    }

    /// Returns the one-based inclusive start Unicode-scalar column.
    #[must_use]
    pub const fn start_column(&self) -> u32 {
        self.start_column
    }

    /// Returns the one-based exclusive end line.
    #[must_use]
    pub const fn end_line(&self) -> u32 {
        self.end_line
    }

    /// Returns the one-based exclusive end Unicode-scalar column.
    #[must_use]
    pub const fn end_column(&self) -> u32 {
        self.end_column
    }

    /// Returns the one-based start and end display positions.
    #[must_use]
    pub const fn location(&self) -> SourceLocation {
        SourceLocation {
            start: LineColumn {
                line: self.start_line,
                column: self.start_column,
            },
            end: LineColumn {
                line: self.end_line,
                column: self.end_column,
            },
        }
    }

    /// Returns the half-open UTF-8 byte range in the defining source.
    #[must_use]
    pub const fn byte_range(&self) -> ByteRange {
        self.byte_range
    }
}

/// A source file or span cannot be represented safely.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceError {
    /// The allocatable `0..u32::MAX` identity domain is exhausted.
    ///
    /// `u32::MAX` is reserved as the allocator's exhaustion sentinel.
    SourceIdExhausted,
    /// The diagnostic display path exceeds the source model's limit.
    DisplayPathTooLarge,
    /// The UTF-8 text exceeds the source model's limit.
    TextTooLarge,
    /// The source contains more lines than the display model can represent.
    TooManyLines,
    /// One source line contains more columns than the display model can represent.
    LineTooLong,
    /// A range ends beyond its source text.
    RangeOutsideSource {
        /// The rejected range.
        range: ByteRange,
        /// The admitted source length in bytes.
        source_len: u32,
    },
    /// A source was asked to render a span admitted by another source.
    ForeignSpan {
        /// The source identity expected by the renderer.
        expected: SourceId,
        /// The source identity carried by the span.
        found: SourceId,
    },
    /// A byte offset lies beyond the admitted source text.
    OffsetOutsideSource {
        /// The rejected byte offset.
        offset: u32,
        /// The admitted source length in bytes.
        source_len: u32,
    },
    /// A byte offset lies inside a UTF-8 code point.
    OffsetSplitsCodePoint {
        /// The rejected byte offset.
        offset: u32,
    },
    /// The stored line index is inconsistent with the admitted source.
    InvalidLineState,
}

/// The operation that produced a source-model error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceOperation {
    /// Validating new text before admitting a source file.
    Admission,
    /// Constructing token spans against an already admitted source.
    SpanConstruction,
}

impl SourceError {
    pub(crate) const fn diagnostic_name(&self) -> &'static str {
        match self {
            Self::SourceIdExhausted => "source-id-exhausted",
            Self::DisplayPathTooLarge => "display-path-too-large",
            Self::TextTooLarge => "text-too-large",
            Self::TooManyLines => "too-many-lines",
            Self::LineTooLong => "line-too-long",
            Self::RangeOutsideSource { .. } => "range-outside-source",
            Self::ForeignSpan { .. } => "foreign-span",
            Self::OffsetOutsideSource { .. } => "offset-outside-source",
            Self::OffsetSplitsCodePoint { .. } => "offset-splits-code-point",
            Self::InvalidLineState => "invalid-line-state",
        }
    }
    pub(crate) const fn responsibility(&self, operation: SourceOperation) -> &'static str {
        if matches!(operation, SourceOperation::SpanConstruction) {
            return "compiler";
        }
        match self {
            Self::DisplayPathTooLarge
            | Self::TextTooLarge
            | Self::TooManyLines
            | Self::LineTooLong => "input",
            Self::SourceIdExhausted
            | Self::RangeOutsideSource { .. }
            | Self::ForeignSpan { .. }
            | Self::OffsetOutsideSource { .. }
            | Self::OffsetSplitsCodePoint { .. }
            | Self::InvalidLineState => "compiler",
        }
    }
    pub(crate) fn message<'a>(
        &self,
        path: &'a std::path::Path,
        operation: SourceOperation,
    ) -> crate::message::Message<'a> {
        use crate::message::Message;
        if matches!(
            (self, operation),
            (Self::TextTooLarge, SourceOperation::SpanConstruction)
        ) {
            return Message::source_unrepresentable_span(path);
        }
        match self {
            Self::SourceIdExhausted => Message::source_ids(path),
            Self::DisplayPathTooLarge => Message::source_path_limit(path),
            Self::TextTooLarge => Message::source_text_limit(path),
            Self::TooManyLines => Message::source_line_limit(path),
            Self::LineTooLong => Message::source_column_limit(path),
            Self::RangeOutsideSource { range, source_len } => Message::source_range(
                path,
                range.start() as usize,
                range.end() as usize,
                *source_len as usize,
            ),
            Self::ForeignSpan { expected, found } => Message::source_foreign_span(
                path,
                expected.value() as usize,
                found.value() as usize,
            ),
            Self::OffsetOutsideSource { offset, source_len } => {
                Message::source_offset(path, *offset as usize, *source_len as usize)
            }
            Self::OffsetSplitsCodePoint { offset } => {
                Message::source_code_point(path, *offset as usize)
            }
            Self::InvalidLineState => Message::source_line_state(path),
        }
    }

    pub(crate) fn message_without_path(
        &self,
        operation: SourceOperation,
    ) -> crate::message::Message<'static> {
        use crate::message::Message;
        match self {
            Self::TextTooLarge if operation == SourceOperation::SpanConstruction => {
                Message::source_unrepresentable_span_unlocated()
            }
            Self::SourceIdExhausted => Message::source_ids_unlocated(),
            Self::DisplayPathTooLarge => Message::source_path_limit_unlocated(),
            Self::TextTooLarge => Message::source_text_limit_unlocated(),
            Self::TooManyLines => Message::source_line_limit_unlocated(),
            Self::LineTooLong => Message::source_column_limit_unlocated(),
            Self::RangeOutsideSource { range, source_len } => Message::source_range_unlocated(
                range.start() as usize,
                range.end() as usize,
                *source_len as usize,
            ),
            Self::ForeignSpan { expected, found } => Message::source_foreign_span_unlocated(
                expected.value() as usize,
                found.value() as usize,
            ),
            Self::OffsetOutsideSource { offset, source_len } => {
                Message::source_offset_unlocated(*offset as usize, *source_len as usize)
            }
            Self::OffsetSplitsCodePoint { offset } => {
                Message::source_code_point_unlocated(*offset as usize)
            }
            Self::InvalidLineState => Message::source_line_state_unlocated(),
        }
    }
}

impl fmt::Display for SourceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SourceIdExhausted => {
                formatter.write_str("allocatable source identity space is exhausted")
            }
            Self::DisplayPathTooLarge => formatter.write_str("display path exceeds source limits"),
            Self::TextTooLarge => formatter.write_str("source text exceeds source limits"),
            Self::TooManyLines => formatter.write_str("source contains too many lines"),
            Self::LineTooLong => formatter.write_str("source line contains too many columns"),
            Self::RangeOutsideSource { range, source_len } => write!(
                formatter,
                "byte range {}..{} exceeds source length {source_len}",
                range.start(),
                range.end()
            ),
            Self::ForeignSpan { expected, found } => write!(
                formatter,
                "source {} cannot render a span from source {}",
                expected.value(),
                found.value()
            ),
            Self::OffsetOutsideSource { offset, source_len } => {
                write!(
                    formatter,
                    "byte offset {offset} exceeds source length {source_len}"
                )
            }
            Self::OffsetSplitsCodePoint { offset } => {
                write!(formatter, "byte offset {offset} splits a UTF-8 code point")
            }
            Self::InvalidLineState => formatter.write_str("source line index is inconsistent"),
        }
    }
}

impl Error for SourceError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::CanonicalModuleId;
    use std::path::PathBuf;

    #[test]
    fn source_id_allocation_reserves_maximum_as_the_exhaustion_sentinel() {
        let allocator = SourceIdAllocator::with_next(u32::MAX);

        assert_eq!(allocator.allocate(), Err(SourceError::SourceIdExhausted));
    }

    #[test]
    fn declaration_provenance_extracts_coordinates_and_checks_invariants() {
        let text = "pub id : Int -> Int\npub f : String -> Int\n";
        let source = SourceFile::new("/tmp/dep.ash", text).unwrap();
        let start = u32::try_from(text.find("f :").unwrap()).unwrap();
        let end = start + 15;
        let span = source.span(ByteRange::new(start, end).unwrap()).unwrap();
        let canonical = CanonicalModuleId::CanonicalPath(PathBuf::from("/tmp/dep.ash"));

        let provenance = DeclarationProvenance::from_source(&canonical, &source, span).unwrap();
        assert_eq!(provenance.canonical_module(), &canonical);
        assert_eq!(provenance.display_path(), "/tmp/dep.ash");
        assert_eq!(provenance.start_line(), 2);
        assert_eq!(provenance.start_column(), 5);
        assert_eq!(provenance.end_line(), 2);
        assert_eq!(provenance.end_column(), 20);
        assert_eq!(provenance.byte_range(), span.range());
        assert_eq!(provenance.location(), source.location(span).unwrap());

        let other = SourceFile::new("/tmp/other.ash", "x").unwrap();
        assert!(matches!(
            DeclarationProvenance::from_source(&canonical, &other, span),
            Err(SourceError::ForeignSpan { .. })
        ));

        // Valid boundary cases: empty range and exact-byte multiline range.
        assert!(
            DeclarationProvenance::new(
                canonical.clone(),
                "/tmp/dep.ash",
                1,
                1,
                1,
                1,
                ByteRange::new(0, 0).unwrap(),
            )
            .is_ok()
        );
        assert!(
            DeclarationProvenance::new(
                canonical.clone(),
                "/tmp/dep.ash",
                2,
                3,
                4,
                2,
                ByteRange::new(3, 6).unwrap(),
            )
            .is_ok()
        );

        // Invalid coordinates: zero fields, reversed bounds, empty/non-empty mismatch,
        // and unreachable start or end coordinates.
        let invalid_cases = [
            // Zero start_line / start_column / end_line / end_column.
            (0, 1, 1, 1, (0, 0)),
            (1, 0, 1, 1, (0, 0)),
            (1, 1, 0, 1, (0, 0)),
            (1, 1, 1, 0, (0, 0)),
            // end_line < start_line and end_column < start_column on same line.
            (3, 1, 2, 5, (10, 15)),
            (2, 5, 2, 4, (10, 15)),
            // Empty byte_range with non-empty (line, col) delta.
            (1, 1, 1, 2, (0, 0)),
            (1, 1, 2, 1, (0, 0)),
            // Non-empty byte_range with equal (line, col).
            (1, 1, 1, 1, (0, 1)),
            (2, 3, 2, 3, (10, 14)),
            // Unreachable start coordinate.
            (1, 5, 1, 6, (3, 4)),
            (3, 2, 3, 3, (2, 3)),
            // Unreachable end coordinate on same line or across lines.
            (1, 1, 1, 5, (0, 3)),
            (1, 1, 3, 3, (0, 3)),
        ];
        for (start_line, start_column, end_line, end_column, (byte_start, byte_end)) in
            invalid_cases
        {
            assert_eq!(
                DeclarationProvenance::new(
                    canonical.clone(),
                    "/tmp/dep.ash",
                    start_line,
                    start_column,
                    end_line,
                    end_column,
                    ByteRange::new(byte_start, byte_end).unwrap(),
                ),
                Err(SourceError::InvalidLineState),
                "expected InvalidLineState for ({start_line}:{start_column}..{end_line}:{end_column}, {byte_start}..{byte_end})"
            );
        }
    }

    #[test]
    fn line_column_in_text_matches_source_file_across_utf8_and_newlines() {
        let text = "alpha\nбългарски\r\nend";
        let source = SourceFile::new("utf8.ash", text).unwrap();
        for offset in 0..=text.len() {
            let offset_u32 = u32::try_from(offset).unwrap();
            let expected = source.line_column(offset_u32).ok();
            assert_eq!(line_column_in_text(text, offset_u32), expected);
        }
        assert_eq!(
            line_column_in_text(text, u32::try_from(text.len() + 1).unwrap()),
            None
        );
    }
}
