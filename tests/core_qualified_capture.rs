//! Independent Core reconstructs capture demand instead of trusting q labels.
use ash::{
    core::{
        CoreBuilder, CoreMatchArm, CorePattern, CorePatternKind, NodeId, ValidationReason, validate,
    },
    eval::evaluate,
    integer::Integer,
    resolved::{
        BinderId, ResolvedConstructor, ResolvedNominalDeclarationKind, ResolvedNominalType,
        ResolvedRegistry,
    },
    source::{ByteRange, Origin, SourceFile},
    types::{ConstructorId, NominalTypeId, ScopeSupport, Type, ValueUsage},
};
use std::sync::Arc;

#[derive(Clone, Copy)]
enum Use {
    Once,
    Drop,
    RepeatedCallEdge,
    ReuseCaptured,
    RepeatedBodyEdge,
}

fn consume(
    builder: &mut CoreBuilder,
    captured: BinderId,
    ticket: NominalTypeId,
    constructor: ConstructorId,
    origin: &Origin,
) -> NodeId {
    let value = builder
        .variable(captured, Type::Nominal(ticket), origin.clone())
        .unwrap();
    let answer = builder
        .integer(
            Integer::parse_decimal("21").unwrap(),
            Type::Int,
            origin.clone(),
        )
        .unwrap();
    let arm = CoreMatchArm::new(
        CorePattern::new(
            Type::Nominal(ticket),
            origin.clone(),
            CorePatternKind::Constructor {
                constructor,
                payload: None,
            },
        ),
        answer,
        origin.clone(),
    );
    builder
        .match_expression(value, vec![arm], Type::Int, origin.clone())
        .unwrap()
}

fn tuple_type() -> Type {
    Type::Tuple(Box::new([Type::Int, Type::Int]))
}

fn fixture(
    nominal_usage: ValueUsage,
    callable_usage: ValueUsage,
    usage: Use,
) -> (ash::core::UnvalidatedProgram, SourceFile) {
    fixture_with_support(
        nominal_usage,
        callable_usage,
        usage,
        Some(ScopeSupport::empty()),
    )
}

fn fixture_with_support(
    nominal_usage: ValueUsage,
    callable_usage: ValueUsage,
    usage: Use,
    support: Option<ScopeSupport>,
) -> (ash::core::UnvalidatedProgram, SourceFile) {
    let text = match nominal_usage {
        ValueUsage::Linear => "linear type Ticket = Ticket\n",
        ValueUsage::Affine => "affine type Ticket = Ticket\n",
        ValueUsage::Unrestricted => "type Ticket = Ticket\n",
    };
    let source = SourceFile::new("core-qualified-capture.ash", text).unwrap();
    let origin = Origin::Source(
        source
            .span(ByteRange::new(0, text.len() as u32 - 1).unwrap())
            .unwrap(),
    );
    let constructor_origin = Origin::Source(
        source
            .span(
                ByteRange::new(text.rfind("Ticket").unwrap() as u32, text.len() as u32 - 1)
                    .unwrap(),
            )
            .unwrap(),
    );
    let ticket = NominalTypeId::new(source.id(), 0);
    let constructor = ConstructorId::new(ticket, 0);
    let registry = Arc::new(
        ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: ticket,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: nominal_usage,
                support,
                spelling: "Ticket".to_owned(),
                constructors: Box::new([constructor]),
                representation: None,
                representation_provenance: None,
                origin: origin.clone(),
            }],
            vec![ResolvedConstructor {
                id: constructor,
                owner: ticket,
                spelling: "Ticket".to_owned(),
                payload: None,
                origin: constructor_origin,
            }],
        )
        .with_type_parameters(vec![(ticket, Vec::new())]),
    );
    let mut builder = CoreBuilder::with_registry(registry);
    let captured = builder
        .binder(Type::Nominal(ticket), origin.clone())
        .unwrap();
    let captured_id = captured.id();
    let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
    let body = consume(&mut builder, captured_id, ticket, constructor, &origin);
    let (body, result) = if matches!(usage, Use::RepeatedBodyEdge) {
        (
            builder
                .tuple(vec![body, body], tuple_type(), origin.clone())
                .unwrap(),
            tuple_type(),
        )
    } else {
        (body, Type::Int)
    };
    let callable_type = Type::Qualified(
        Box::new(Type::function(Type::Unit, result.clone())),
        callable_usage,
        ScopeSupport::empty(),
    );
    let function = builder
        .function(parameter, body, callable_type.clone(), origin.clone())
        .unwrap();
    let callback = builder
        .binder(callable_type.clone(), origin.clone())
        .unwrap();
    let callback_id = callback.id();
    let call = if matches!(usage, Use::Drop) {
        None
    } else {
        let variable = builder
            .variable(callback_id, callable_type, origin.clone())
            .unwrap();
        let unit = builder.unit(Type::Unit, origin.clone()).unwrap();
        Some(
            builder
                .application(variable, unit, result.clone(), origin.clone())
                .unwrap(),
        )
    };
    let (after, result) = match usage {
        Use::Once | Use::RepeatedBodyEdge => (call.unwrap(), result),
        Use::Drop => (
            builder
                .integer(
                    Integer::parse_decimal("0").unwrap(),
                    Type::Int,
                    origin.clone(),
                )
                .unwrap(),
            Type::Int,
        ),
        Use::RepeatedCallEdge => (
            builder
                .tuple(
                    vec![call.unwrap(), call.unwrap()],
                    tuple_type(),
                    origin.clone(),
                )
                .unwrap(),
            tuple_type(),
        ),
        Use::ReuseCaptured => {
            let reused = consume(&mut builder, captured_id, ticket, constructor, &origin);
            (
                builder
                    .tuple(vec![call.unwrap(), reused], tuple_type(), origin.clone())
                    .unwrap(),
                tuple_type(),
            )
        }
    };
    let bound = builder
        .binding(callback, function, after, result.clone(), origin.clone())
        .unwrap();
    let value = builder
        .constructor(constructor, Type::Nominal(ticket), origin.clone())
        .unwrap();
    let root = builder
        .binding(captured, value, bound, result, origin)
        .unwrap();
    (builder.finish(root).unwrap(), source)
}

#[test]
fn independent_core_accepts_one_linear_capture_transfer_and_invocation() {
    let (unchecked, source) = fixture(ValueUsage::Linear, ValueUsage::Linear, Use::Once);
    let checked = validate(unchecked, &[&source]).expect("actual L capture is used once");
    assert_eq!(evaluate(&checked).unwrap().value.to_string(), "21");
}

#[test]
fn independent_core_allows_affine_discard_or_one_invocation() {
    for usage in [Use::Drop, Use::Once] {
        let (unchecked, source) = fixture(ValueUsage::Affine, ValueUsage::Affine, usage);
        validate(unchecked, &[&source])
            .expect("actual A captures permit discard or one invocation");
    }
}

#[test]
fn independent_core_rejects_dropped_or_reused_linear_capture_authority() {
    for usage in [
        Use::Drop,
        Use::RepeatedCallEdge,
        Use::ReuseCaptured,
        Use::RepeatedBodyEdge,
    ] {
        let (unchecked, source) = fixture(ValueUsage::Linear, ValueUsage::Linear, usage);
        let error = validate(unchecked, &[&source]).expect_err("L demand must be reconstructed");
        assert_eq!(error.reason(), ValidationReason::NodeType);
    }
}

#[test]
fn independent_core_rejects_unrestricted_capture_label_and_affine_replay() {
    for (nominal, callable, usage) in [
        (ValueUsage::Linear, ValueUsage::Unrestricted, Use::Once),
        (
            ValueUsage::Affine,
            ValueUsage::Affine,
            Use::RepeatedCallEdge,
        ),
    ] {
        let (unchecked, source) = fixture(nominal, callable, usage);
        let error =
            validate(unchecked, &[&source]).expect_err("q label cannot grant capture permissions");
        assert_eq!(error.reason(), ValidationReason::NodeType);
    }
}

#[test]
fn closed_capture_admission_requires_known_support_even_for_unrestricted_fields() {
    let (known, source) = fixture(ValueUsage::Unrestricted, ValueUsage::Affine, Use::Once);
    let checked =
        validate(known, &[&source]).expect("known empty U capture may be restricted to A");
    assert_eq!(evaluate(&checked).unwrap().value.to_string(), "21");

    let (unknown, source) = fixture_with_support(
        ValueUsage::Unrestricted,
        ValueUsage::Affine,
        Use::Once,
        None,
    );
    let error = validate(unknown, &[&source])
        .expect_err("U permission does not prove that its retained support is empty");
    assert_eq!(error.reason(), ValidationReason::NodeType);
}
