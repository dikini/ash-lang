use std::{collections::HashMap, sync::Arc};

use crate::{
    lexer::TokenKind,
    module::ModuleId,
    parser::STRUCTURAL_DEPTH_LIMIT,
    surface::SurfaceName,
    syntax::{DiagnosticLocation, ExpansionFrame, MacroOrigin, MacroOutputNode, QuoteTemplate},
    types::TypeWorkBudget,
};

use super::{
    ContainerError,
    codec::{SectionDecoder, SectionEncoder, try_vec},
    syntax_codec::{
        decode_surface_name, encode_surface_name, infix_op_from_tag, infix_op_tag,
        macro_delimiter_from_tag, macro_delimiter_tag, read_token_kind, write_token_kind,
    },
};

#[derive(Default)]
pub(super) struct QuoteWriter {
    frames: HashMap<*const ExpansionFrame, usize>,
}

impl QuoteWriter {
    pub(super) fn write(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        template: &QuoteTemplate,
        slots: &[ModuleId],
    ) -> Result<(), ContainerError> {
        enc.body.write_len(template.ordinal)?;
        enc.write_span(template.origin)?;
        enc.body.write_len(template.holes)?;
        self.nodes(enc, &template.contents, slots)
    }

    fn frame(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        frame: &Arc<ExpansionFrame>,
    ) -> Result<(), ContainerError> {
        let next = self.frames.len();
        let pointer = Arc::as_ptr(frame);
        if let Some(&index) = self.frames.get(&pointer) {
            enc.body.write_len(index)?;
        } else {
            enc.body.write_len(next)?;
            enc.write_span(frame.invocation)?;
            enc.write_span(frame.definition)?;
            self.frames.insert(pointer, next);
        }
        Ok(())
    }

    fn origin(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        origin: &MacroOrigin,
    ) -> Result<(), ContainerError> {
        let mut pending = vec![origin];
        while let Some(origin) = pending.pop() {
            match origin {
                MacroOrigin::Source(span) => {
                    enc.body.write_u8(0);
                    enc.write_span(*span)?;
                }
                MacroOrigin::Combined { inputs, frame, .. } => {
                    enc.body.write_u8(1);
                    self.frame(enc, frame)?;
                    enc.body.write_len(inputs.len())?;
                    pending.extend(inputs.iter().rev());
                }
            }
        }
        Ok(())
    }

    pub(super) fn name(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        name: &SurfaceName,
    ) -> Result<(), ContainerError> {
        encode_surface_name(enc, name)?;
        self.diagnostic(enc, name.diagnostic.as_deref())
    }

    pub(super) fn diagnostic(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        location: Option<&DiagnosticLocation>,
    ) -> Result<(), ContainerError> {
        enc.body.write_bool(location.is_some());
        if let Some(location) = location {
            self.origin(enc, &location.primary)?;
            enc.body.write_len(location.related.len())?;
            for related in &location.related {
                self.origin(enc, related)?;
            }
            enc.body.write_len(location.frames.len())?;
            for frame in &location.frames {
                self.frame(enc, frame)?;
            }
            enc.body.write_bool(location.token_cause);
            enc.body.write_bool(location.captured_expression);
        }
        Ok(())
    }

    fn nodes(
        &mut self,
        enc: &mut SectionEncoder<'_>,
        nodes: &[MacroOutputNode],
        slots: &[ModuleId],
    ) -> Result<(), ContainerError> {
        enc.body.write_len(nodes.len())?;
        let mut pending = nodes.iter().rev().collect::<Vec<_>>();
        while let Some(node) = pending.pop() {
            match node {
                MacroOutputNode::Token(TokenKind::QuoteInfix(op, Some(owner)), text, origin) => {
                    enc.body.write_u8(4);
                    enc.body.write_u8(infix_op_tag(*op));
                    enc.write_module_id(*slots.get(*owner).ok_or(ContainerError::InvalidRecord)?)?;
                    enc.body.write_str(text)?;
                    self.origin(enc, origin)?;
                }
                MacroOutputNode::Token(kind, text, origin) => {
                    enc.body.write_u8(0);
                    write_token_kind(&mut enc.body, kind)?;
                    enc.body.write_str(text)?;
                    self.origin(enc, origin)?;
                }
                MacroOutputNode::Group(delimiter, children, origin) => {
                    enc.body.write_u8(1);
                    enc.body.write_u8(macro_delimiter_tag(delimiter.clone()));
                    self.origin(enc, origin)?;
                    enc.body.write_len(children.len())?;
                    pending.extend(children.iter().rev());
                }
                MacroOutputNode::Splice(name) => {
                    enc.body.write_u8(2);
                    self.name(enc, name)?;
                }
                MacroOutputNode::Identifier(name, origin) => {
                    enc.body.write_u8(3);
                    self.name(enc, name)?;
                    self.origin(enc, origin)?;
                }
                _ => return Err(ContainerError::InvalidRecord),
            }
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct QuoteReader {
    frames: Vec<Arc<ExpansionFrame>>,
}

impl QuoteReader {
    pub(super) fn read(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        slots: &HashMap<ModuleId, usize>,
        work: &mut TypeWorkBudget,
    ) -> Result<QuoteTemplate, ContainerError> {
        Ok(QuoteTemplate {
            ordinal: dec.reader.read_u32()? as usize,
            origin: dec.read_span()?,
            holes: dec.reader.read_u32()? as usize,
            contents: self.nodes(dec, slots, work)?.into_boxed_slice(),
        })
    }

    fn frame(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<Arc<ExpansionFrame>, ContainerError> {
        let index = dec.reader.read_u32()? as usize;
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        if let Some(frame) = self.frames.get(index) {
            return Ok(Arc::clone(frame));
        }
        if index != self.frames.len() {
            return Err(ContainerError::InvalidRecord);
        }
        let frame = Arc::new(ExpansionFrame {
            invocation: dec.read_span()?,
            definition: dec.read_span()?,
        });
        self.frames
            .try_reserve(1)
            .map_err(|_| ContainerError::ResourceExhausted)?;
        self.frames.push(Arc::clone(&frame));
        Ok(frame)
    }

    fn origin(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<MacroOrigin, ContainerError> {
        read_tree(
            1,
            work,
            |work| match dec.reader.read_u8()? {
                0 => Ok(WireNode::Leaf(MacroOrigin::Source(dec.read_span()?))),
                1 => {
                    let frame = self.frame(dec, work)?;
                    let len = dec.reader.read_count(1, work)?;
                    Ok(WireNode::Group(frame, len))
                }
                _ => Err(ContainerError::InvalidRecord),
            },
            |frame, inputs| {
                MacroOrigin::combined(inputs, frame).ok_or(ContainerError::InvalidRecord)
            },
        )?
        .pop()
        .ok_or(ContainerError::InvalidRecord)
    }

    pub(super) fn name(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<SurfaceName, ContainerError> {
        let mut name = decode_surface_name(dec, work)?;
        name.diagnostic = self.diagnostic(dec, work)?;
        Ok(name)
    }

    pub(super) fn diagnostic(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        work: &mut TypeWorkBudget,
    ) -> Result<Option<Box<DiagnosticLocation>>, ContainerError> {
        if dec.reader.read_bool()? {
            let primary = self.origin(dec, work)?;
            let len = dec.reader.read_count(1, work)?;
            let mut related = try_vec(len, work)?;
            for _ in 0..len {
                related.push(self.origin(dec, work)?);
            }
            let len = dec.reader.read_count(4, work)?;
            let mut frames = try_vec(len, work)?;
            for _ in 0..len {
                frames.push(self.frame(dec, work)?);
            }
            return Ok(Some(Box::new(DiagnosticLocation {
                primary,
                related,
                frames,
                token_cause: dec.reader.read_bool()?,
                captured_expression: dec.reader.read_bool()?,
            })));
        }
        Ok(None)
    }

    fn nodes(
        &mut self,
        dec: &mut SectionDecoder<'_>,
        slots: &HashMap<ModuleId, usize>,
        work: &mut TypeWorkBudget,
    ) -> Result<Vec<MacroOutputNode>, ContainerError> {
        let len = dec.reader.read_count(1, work)?;
        read_tree(
            len,
            work,
            |work| {
                let tag = dec.reader.read_u8()?;
                let node = match tag {
                    0 | 4 => {
                        let kind = if tag == 4 {
                            let op = infix_op_from_tag(dec.reader.read_u8()?)?;
                            let module = dec.read_module_id()?;
                            let owner = *slots
                                .get(&module)
                                .ok_or(ContainerError::UnmappedCanonicalModule)?;
                            TokenKind::QuoteInfix(op, Some(owner))
                        } else {
                            let kind = read_token_kind(&mut dec.reader, work)?;
                            if matches!(
                                kind,
                                TokenKind::QuoteInfix(_, Some(_)) | TokenKind::ContextualInfix(..)
                            ) {
                                return Err(ContainerError::InvalidRecord);
                            }
                            kind
                        };
                        let text = dec.reader.read_str(work)?.into();
                        MacroOutputNode::Token(kind, text, self.origin(dec, work)?)
                    }
                    1 => {
                        let delimiter = macro_delimiter_from_tag(dec.reader.read_u8()?)?;
                        let origin = self.origin(dec, work)?;
                        let len = dec.reader.read_count(1, work)?;
                        return Ok(WireNode::Group((delimiter, origin), len));
                    }
                    2 => MacroOutputNode::Splice(self.name(dec, work)?),
                    3 => {
                        MacroOutputNode::Identifier(self.name(dec, work)?, self.origin(dec, work)?)
                    }
                    _ => return Err(ContainerError::InvalidRecord),
                };
                Ok(WireNode::Leaf(node))
            },
            |(delimiter, origin), children| Ok(MacroOutputNode::Group(delimiter, children, origin)),
        )
    }
}

enum WireNode<T, G> {
    Leaf(T),
    Group(G, usize),
}

fn read_tree<T, G>(
    root_len: usize,
    work: &mut TypeWorkBudget,
    mut read: impl FnMut(&mut TypeWorkBudget) -> Result<WireNode<T, G>, ContainerError>,
    finish: impl Fn(G, Vec<T>) -> Result<T, ContainerError>,
) -> Result<Vec<T>, ContainerError> {
    let mut parents: Vec<(G, Vec<T>, usize)> = Vec::new();
    let mut nodes = try_vec(root_len, work)?;
    let mut remaining = root_len;
    loop {
        if remaining == 0 {
            let Some((group, mut parent_nodes, parent_remaining)) = parents.pop() else {
                return Ok(nodes);
            };
            parent_nodes.push(finish(group, nodes)?);
            nodes = parent_nodes;
            remaining = parent_remaining;
            continue;
        }
        remaining -= 1;
        work.charge(1)
            .map_err(|()| ContainerError::ResourceExhausted)?;
        match read(work)? {
            WireNode::Leaf(node) => nodes.push(node),
            WireNode::Group(group, len) => {
                if parents.len() == STRUCTURAL_DEPTH_LIMIT {
                    return Err(ContainerError::InvalidRecord);
                }
                parents
                    .try_reserve(1)
                    .map_err(|_| ContainerError::ResourceExhausted)?;
                parents.push((group, nodes, remaining));
                nodes = try_vec(len, work)?;
                remaining = len;
            }
        }
    }
}
