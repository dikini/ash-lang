//! Feature detection is separate from declaration or Core admission.

use super::*;
use crate::{
    core::{
        dialect::{ArenaId, DialectId, PureOperationFamily},
        function::FunctionNode,
        literal::UnitNode,
        type_ops::{TypeAbstractionNode, TypeApplicationNode},
    },
    interface::{RequirementId, RequirementOwner},
    resolved::{ResolvedNominalDeclarationKind, ResolvedNominalType, ResolvedTypeVariable},
    source::{ByteRange, Origin, SourceFile},
    types::{Kind, NominalTypeId, ScopeAtom, ScopeSupport, SupportAtom, TypeVariableId},
};

fn registry(atoms: Vec<SupportAtom>, usage: ValueUsage) -> ResolvedRegistry {
    let source = SourceFile::new("usage-activation.ash", "type Box<A> = Box(A)").unwrap();
    let owner = NominalTypeId::new(source.id(), 0);
    let origin = Origin::Source(source.span(ByteRange::new(0, 20).unwrap()).unwrap());
    ResolvedRegistry::new(
        vec![ResolvedNominalType {
            id: owner,
            declaration_kind: ResolvedNominalDeclarationKind::Data,
            usage,
            support: Some(
                ScopeSupport::new_with_budget(atoms, &mut TypeWorkBudget::unbounded()).unwrap(),
            ),
            spelling: "Box".to_owned(),
            constructors: Box::new([]),
            representation: None,
            representation_provenance: None,
            origin: origin.clone(),
        }],
        Vec::new(),
    )
    .with_type_parameters(vec![(
        owner,
        vec![ResolvedTypeVariable {
            id: TypeVariableId::generated(1),
            spelling: "A".to_owned(),
            kind: Kind::Type,
            origin,
        }],
    )])
}

#[test]
fn ordinary_parametric_support_does_not_select_the_new_control_rules() {
    let registry = registry(
        vec![SupportAtom::TypeParameter(TypeVariableId::generated(1))],
        ValueUsage::Unrestricted,
    );
    assert!(!requires_check(&registry, &mut TypeWorkBudget::unbounded()).unwrap());
}

#[test]
fn concrete_scope_and_evidence_support_still_select_the_new_rules() {
    let requirement = RequirementId::new(RequirementOwner::Global(BinderId::generated(0)), 0);
    for atom in [
        SupportAtom::Scope(ScopeAtom::Variable(TypeVariableId::generated(2))),
        SupportAtom::Evidence(requirement),
    ] {
        let registry = registry(vec![atom], ValueUsage::Unrestricted);
        assert!(requires_check(&registry, &mut TypeWorkBudget::unbounded()).unwrap());
    }
}

#[test]
fn restricted_permissions_still_select_the_new_rules_without_scope_support() {
    for usage in [ValueUsage::Linear, ValueUsage::Affine] {
        assert!(
            requires_check(
                &registry(Vec::new(), usage),
                &mut TypeWorkBudget::unbounded()
            )
            .unwrap()
        );
    }
}

#[test]
fn registry_activation_uses_the_existing_cumulative_budget() {
    let registry = registry(
        vec![SupportAtom::TypeParameter(TypeVariableId::generated(1))],
        ValueUsage::Unrestricted,
    );
    let mut measured = TypeWorkBudget::unbounded();
    measured.charge(7).unwrap();
    assert!(!requires_check(&registry, &mut measured).unwrap());
    for limit in 7..measured.used() {
        let mut short = TypeWorkBudget::with_limit(limit);
        short.charge(7).unwrap();
        assert!(requires_check(&registry, &mut short).unwrap_err().resource);
        assert!(short.used() <= limit);
    }
    let mut exact = TypeWorkBudget::with_limit(measured.used());
    exact.charge(7).unwrap();
    assert!(!requires_check(&registry, &mut exact).unwrap());
    assert_eq!(exact.used(), measured.used());
}

fn append(
    nodes: &mut Vec<StoredNode<PureOperationFamily>>,
    ty: Type,
    kind: PureExprKind,
) -> NodeId {
    let source = SourceFile::new("usage-code.ash", "()").unwrap();
    let id = NodeId::new(ArenaId::new(900), u32::try_from(nodes.len()).unwrap());
    nodes.push(StoredNode {
        dialect: DialectId::PURE,
        ty,
        effects: (),
        origin: Some(Origin::Source(
            source.span(ByteRange::new(0, 2).unwrap()).unwrap(),
        )),
        kind,
    });
    id
}

#[test]
fn generated_scope_binders_cannot_bypass_latent_code_name_checking() {
    let scope = TypeVariableId::generated(8);
    let local = TypeVariableId::generated(9);
    let mut nodes = Vec::new();
    let empty = append(
        &mut nodes,
        Type::Unit,
        PureExprKind::Value(PureValue::Unit(UnitNode)),
    );
    let polymorphic = append(
        &mut nodes,
        Type::Forall(Box::new([(local, Kind::Scope)]), Box::new(Type::Unit)),
        PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
            vec![(local, Kind::Scope)],
            empty,
        ))),
    );
    let body = append(
        &mut nodes,
        Type::Unit,
        PureExprKind::Computation(PureComputation::TypeApplication(TypeApplicationNode::new(
            polymorphic,
            vec![Type::Variable(scope)],
        ))),
    );
    let origin = nodes[0].origin.as_ref().unwrap().clone();
    let callable = Type::function(Type::Unit, Type::Unit);
    let function = append(
        &mut nodes,
        callable.clone(),
        PureExprKind::Value(PureValue::Function(FunctionNode::new(
            TypedBinder::new(
                ArenaId::new(900),
                BinderId::generated(0),
                Type::Unit,
                origin,
            ),
            body,
        ))),
    );
    let root = append(
        &mut nodes,
        Type::Forall(Box::new([(scope, Kind::Scope)]), Box::new(callable)),
        PureExprKind::Computation(PureComputation::TypeAbstraction(TypeAbstractionNode::new(
            vec![(scope, Kind::Scope)],
            function,
        ))),
    );
    let registry = ResolvedRegistry::default();
    let direct = super::super::qualified::check(
        &nodes,
        &[root],
        &registry,
        &HashMap::new(),
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap_err();
    assert!(!direct.resource);
    let error = check(
        &nodes,
        &[root],
        &registry,
        &super::super::dialect::MethodEvidenceCatalog::default(),
        &[],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap_err();
    assert!(!error.resource);
}
