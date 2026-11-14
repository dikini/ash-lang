//! Unchecked native-boundary relocation retaining the complete admitted graph.

use super::{
    EffectExprKind, EffectOperation, PureComputation, PureExprKind, UnvalidatedEffectProgram,
    ValidatedEffectProgram, recursion::RecursiveBindingNode,
};
use crate::types::TypeWorkBudget;

pub(crate) fn nest(program: &ValidatedEffectProgram) -> UnvalidatedEffectProgram {
    let mut rebuilt = super::transform::identity_effect_traversal(program).unwrap();
    let original = rebuilt.root;
    assert_eq!(original.value() as usize + 1, rebuilt.nodes.len());
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
        &rebuilt.nodes[original.value() as usize].kind
    else {
        panic!("native root expected")
    };
    assert!(!boundary.interpretations().is_empty());
    let entry = boundary.body();
    let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(group))) =
        &rebuilt.nodes[entry.value() as usize].kind
    else {
        panic!("common module recursive binding expected")
    };
    let body = group.body();
    assert_eq!(
        rebuilt.nodes[original.value() as usize].ty,
        rebuilt.nodes[body.value() as usize].ty
    );
    assert_eq!(
        rebuilt.nodes[entry.value() as usize].ty,
        rebuilt.nodes[body.value() as usize].ty
    );
    let mut original_row = rebuilt.nodes[body.value() as usize].effects.clone();
    let outward = super::effect::native_interpret_outward_row(
        &original_row,
        boundary.interpretations(),
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let mut group_row = outward.clone();
    for member in group.members() {
        let initializer = &rebuilt.nodes[member.initializer().value() as usize];
        assert!(
            initializer.effects.is_empty(),
            "fixture members have empty creation rows"
        );
        original_row = original_row.union(&initializer.effects).unwrap();
        group_row = group_row.union(&initializer.effects).unwrap();
    }
    assert_eq!(original_row, rebuilt.nodes[entry.value() as usize].effects);
    assert!(
        outward.is_empty(),
        "the exact supplied interpretations discharge this fixture body"
    );
    let relocated = RecursiveBindingNode::new(group.members().to_vec(), original);
    let EffectExprKind::Operation(EffectOperation::NativeInterpret(boundary)) =
        &mut rebuilt.nodes[original.value() as usize].kind
    else {
        unreachable!()
    };
    boundary.body = body;
    rebuilt.nodes[original.value() as usize].effects = outward;
    let EffectExprKind::Pure(PureExprKind::Computation(PureComputation::RecursiveBind(group))) =
        &mut rebuilt.nodes[entry.value() as usize].kind
    else {
        unreachable!()
    };
    *group = relocated;
    rebuilt.nodes[entry.value() as usize].effects = group_row;
    rebuilt.root = entry;
    rebuilt
}
