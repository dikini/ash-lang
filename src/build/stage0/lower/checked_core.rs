//! Borrow the independently validated graph without creating a second arena.

use crate::{
    core::{
        EffectExprKind, EffectOperation, LoweredCall, NodeId, PureExprKind, TupleParameters,
        dialect::{CoreProgram, PureOperationFamily},
        effect::EffectOperationFamily,
    },
    resolved::{BinderId, ResolvedRegistry},
    types::Type,
};

#[derive(Clone, Copy)]
pub(super) enum CheckedCore<'a> {
    Pure(&'a CoreProgram<PureOperationFamily>),
    Effect(&'a CoreProgram<EffectOperationFamily>),
}

pub(super) struct Node<'a> {
    pub ty: &'a Type,
    pub kind: NodeKind<'a>,
}

pub(super) enum NodeKind<'a> {
    Pure(&'a PureExprKind),
    Operation(&'a EffectOperation),
}

impl<'a> CheckedCore<'a> {
    pub fn root(self) -> NodeId {
        match self {
            Self::Pure(core) => core.root(),
            Self::Effect(core) => core.root(),
        }
    }

    pub fn registry(self) -> &'a ResolvedRegistry {
        match self {
            Self::Pure(core) => core.registry(),
            Self::Effect(core) => core.registry(),
        }
    }

    pub fn node(self, id: NodeId) -> Option<Node<'a>> {
        match self {
            Self::Pure(core) => {
                let node = core.node(id)?;
                Some(Node {
                    ty: &node.ty,
                    kind: NodeKind::Pure(&node.kind),
                })
            }
            Self::Effect(core) => {
                let node = core.node(id)?;
                let kind = match &node.kind {
                    EffectExprKind::Pure(pure) => NodeKind::Pure(pure),
                    EffectExprKind::Operation(operation) => NodeKind::Operation(operation),
                };
                Some(Node { ty: &node.ty, kind })
            }
        }
    }

    pub fn function_capture_binders(self, id: NodeId) -> Option<&'a [BinderId]> {
        match self {
            Self::Pure(core) => core.function_capture_binders(id),
            Self::Effect(core) => core.function_capture_binders(id),
        }
    }

    pub fn type_abstraction_capture_binders(self, id: NodeId) -> Option<&'a [BinderId]> {
        match self {
            Self::Pure(core) => core.type_abstraction_capture_binders(id),
            Self::Effect(core) => core.type_abstraction_capture_binders(id),
        }
    }

    pub fn tuple_parameters(self, body: NodeId, parameter: BinderId) -> Option<TupleParameters> {
        match self {
            Self::Pure(core) => core.tuple_parameters(body, parameter),
            Self::Effect(core) => core.tuple_parameters(body, parameter),
        }
    }

    pub fn lowered_integer_call(self, id: NodeId) -> Option<LoweredCall> {
        match self {
            Self::Pure(core) => core.lowered_integer_call(id),
            Self::Effect(core) => core.lowered_integer_call(id),
        }
    }
}
