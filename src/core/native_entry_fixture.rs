//! Unchecked native-boundary relocation retaining the complete admitted graph.

use super::{EffectExprKind, EffectOperation, UnvalidatedEffectProgram, ValidatedEffectProgram};
use crate::types::{EffectRow, TypeWorkBudget};

pub(crate) fn nest(program: &ValidatedEffectProgram) -> UnvalidatedEffectProgram {
    let mut rebuilt = super::transform::identity_effect_traversal(program).unwrap();
    let original = rebuilt.root;
    assert_eq!(original.value() as usize + 1, rebuilt.nodes.len());
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
        &rebuilt.nodes[original.value() as usize].kind
    else {
        panic!("native root expected")
    };
    let entry = boundary.body();
    let EffectExprKind::Operation(EffectOperation::Region(scope)) =
        &mut rebuilt.nodes[entry.value() as usize].kind
    else {
        panic!("host entry expected")
    };
    assert!(scope.entry);
    let body = std::mem::replace(&mut scope.body, original);
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
        &mut rebuilt.nodes[original.value() as usize].kind
    else {
        unreachable!()
    };
    boundary.body = body;
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
        &rebuilt.nodes[original.value() as usize].kind
    else {
        unreachable!()
    };
    let outward = super::effect::native_interpret_outward_row(
        &rebuilt.nodes[body.value() as usize].effects,
        boundary.interpretations(),
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    rebuilt.nodes[original.value() as usize].effects = outward;
    rebuilt.nodes[entry.value() as usize].effects = EffectRow::empty();
    rebuilt.root = entry;
    rebuilt
}
