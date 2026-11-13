//! Lossless original-provenance carrier and portable map ordering controls.
use super::*;
use crate::resolved::{ResolvedTypeProvenance, ResolvedTypeProvenanceNode as P};

fn encoder<'a>(source: &SourceFile, work: &'a mut TypeWorkBudget) -> Encoder<'a> {
    let encoder = Encoder {
        image: PureImage {
            effect_dialect: true,
            ..PureImage::default()
        },
        structural: HashMap::new(),
        kind_records: HashMap::new(),
        quantifier_vectors: HashMap::new(),
        qualification_vectors: HashMap::new(),
        modules: HashMap::new(),
        sources: HashMap::new(),
        binders: HashMap::new(),
        remapped: Vec::new(),
        prepared_libraries: HashMap::new(),
        native_symbols: HashMap::new(),

        origin_records: HashMap::new(),
        origin_spans: HashMap::new(),
        original_native_symbols: Vec::new(),
        work,
    };
    let mut encoder = encoder;
    encoder.sources.insert(source.id(), 0);
    encoder.modules.insert(ModuleId::from(source.id()), 0);
    encoder
}
fn image(
    source: &SourceFile,
    originals: &[ResolvedTypeProvenance],
    work: &mut TypeWorkBudget,
) -> Result<PureImage, ImageFailure> {
    let mut encoder = encoder(source, work);
    for original in originals {
        encoder.encode_provenance(original)?;
    }
    encoder.image.native_fact_prefixes = Some(NativeFactPrefixes::seal(&encoder.image)?);
    Ok(encoder.image)
}
fn restore(
    image: &PureImage,
    source: &SourceFile,
    work: &mut TypeWorkBudget,
) -> Result<RestoredProvenance, ImageFailure> {
    let modules = [ModuleId::from(source.id())];
    let mut decoder = Decoder {
        image,
        expected_fact_prefixes: None,
        sources: CoordinateStorage::Borrowed(std::slice::from_ref(source)),
        modules: CoordinateStorage::Borrowed(&modules),
        source_declaration_catalogs: HashMap::new(),
        decoded_types: HashMap::new(),
        decoded_rows: HashMap::new(),
        work,
    };
    decoder
        .provenance_arena()?
        .ok_or(ImageFailure::InvalidRecord)
}
fn original_views(source: &SourceFile) -> Vec<ResolvedTypeProvenance> {
    let a = source.span(ByteRange::new(0, 1).unwrap()).unwrap();
    let b = source.span(ByteRange::new(2, 3).unwrap()).unwrap();
    let c = source.span(ByteRange::new(4, 5).unwrap()).unwrap();
    let original = ResolvedTypeProvenance::new(
        vec![
            P::Fact(a),
            P::Fact(b),
            P::Tuple {
                span: a,
                elements: vec![0, 1].into_boxed_slice(),
            },
            P::Fact(c),
        ],
        2,
    );
    // The last Fact is deliberately outside root2's reachable graph. Existing
    // complete-arena equality still observes it; this carrier must preserve it.
    let view = original
        .image_view(0, &mut TypeWorkBudget::default())
        .unwrap();
    vec![original, view]
}
#[test]
fn complete_arenas_and_occurrence_roots_reencode_without_expansion() {
    let source = SourceFile::new("complete-arena.ash", "A B C").unwrap();
    let originals = original_views(&source);
    let original = image(&source, &originals, &mut TypeWorkBudget::default()).unwrap();
    assert_eq!(original.provenance.len(), 8);
    assert_eq!(original.provenance_children.len(), 4);
    let wire = original
        .encode_bytes(&mut TypeWorkBudget::default())
        .unwrap();
    let facts = original
        .encode_native_expectations(&mut TypeWorkBudget::default())
        .unwrap();
    let decoded = PureImage::decode_bytes(&wire, &mut TypeWorkBudget::default()).unwrap();
    decoded
        .admit_expected_native_facts(&facts, &mut TypeWorkBudget::default())
        .unwrap();
    let restored = restore(&decoded, &source, &mut TypeWorkBudget::default()).unwrap();
    for (original, restored) in originals.iter().zip(&restored.views) {
        assert!(
            crate::resolved::same_resolved_type_provenance_with_budget(
                original,
                restored,
                &mut TypeWorkBudget::default()
            )
            .unwrap()
        );
        assert_eq!(restored.nodes().len(), 4);
    }
    let rebuilt = image(&source, &restored.views, &mut TypeWorkBudget::default()).unwrap();
    assert_eq!(
        rebuilt
            .encode_bytes(&mut TypeWorkBudget::default())
            .unwrap(),
        wire
    );
    assert_eq!(
        rebuilt
            .encode_native_expectations(&mut TypeWorkBudget::default())
            .unwrap(),
        facts
    );
    let mut donor = original_views(&source);
    donor[0] = ResolvedTypeProvenance::new(
        vec![
            P::Fact(source.span(ByteRange::new(0, 1).unwrap()).unwrap()),
            P::Fact(source.span(ByteRange::new(2, 3).unwrap()).unwrap()),
            P::Tuple {
                span: source.span(ByteRange::new(0, 1).unwrap()).unwrap(),
                elements: vec![0, 1].into_boxed_slice(),
            },
            P::Fact(source.span(ByteRange::new(0, 1).unwrap()).unwrap()),
        ],
        2,
    );
    assert!(
        !crate::resolved::same_resolved_type_provenance_with_budget(
            &originals[0],
            &donor[0],
            &mut TypeWorkBudget::default()
        )
        .unwrap()
    );
    let donor = image(&source, &donor, &mut TypeWorkBudget::default()).unwrap();
    assert!(matches!(
        donor.admit_expected_native_facts(&facts, &mut TypeWorkBudget::default()),
        Err(ImageFailure::InvalidRecord)
    ));
    let mut root_donor = image(&source, &originals, &mut TypeWorkBudget::default()).unwrap();
    root_donor.provenance_views[0].root = 0;
    let root_views = restore(&root_donor, &source, &mut TypeWorkBudget::default()).unwrap();
    assert!(
        !crate::resolved::same_resolved_type_provenance_with_budget(
            &originals[0],
            &root_views.views[0],
            &mut TypeWorkBudget::default()
        )
        .unwrap()
    );
    assert!(matches!(
        root_donor.admit_expected_native_facts(&facts, &mut TypeWorkBudget::default()),
        Err(ImageFailure::InvalidRecord)
    ));
}
#[test]
fn complete_arena_ranges_edges_and_coverage_refuse_malformed_data() {
    let source = SourceFile::new("complete-arena-bounds.ash", "A B C").unwrap();
    let originals = original_views(&source);
    let original = image(&source, &originals, &mut TypeWorkBudget::default()).unwrap();
    restore(&original, &source, &mut TypeWorkBudget::default()).unwrap();
    for mutation in 0..13 {
        let mut donor = image(&source, &originals, &mut TypeWorkBudget::default()).unwrap();
        match mutation {
            0 => donor.provenance_views[0].nodes.start = 1,
            1 => donor.provenance_views[0].nodes.len = 0,
            2 => donor.provenance_views[0].root = 4,
            3 => donor.provenance_views[0].children.start = 1,
            4 => donor.provenance_views[0].children.len = 3,
            5 => {
                let ProvenanceRecord::Tuple { elements, .. } = &mut donor.provenance[2] else {
                    panic!("tuple")
                };
                elements.start = 2;
            }
            6 => donor.provenance_children[0] = 4,
            7 => {
                donor.provenance_views.pop();
            }
            8 => donor.provenance_children[2] = 0,
            9 => donor.provenance_children[0] = 2,
            10 => donor.provenance_children.push(0),
            11 => donor.provenance_views.push(donor.provenance_views[0]),
            _ => donor.provenance.push(donor.provenance[0]),
        }
        assert!(
            matches!(
                restore(&donor, &source, &mut TypeWorkBudget::default()),
                Err(ImageFailure::InvalidRecord)
            ),
            "mutation{mutation}"
        );
    }
}
#[test]
fn complete_arena_reconstruction_carries_exact_short_spent_and_fresh_work() {
    let source = SourceFile::new("complete-arena-work.ash", "A B C").unwrap();
    let originals = original_views(&source);
    let original = image(&source, &originals, &mut TypeWorkBudget::default()).unwrap();
    let mut measured = TypeWorkBudget::default();
    restore(&original, &source, &mut measured).unwrap();
    let cost = measured.used();
    for prefix in [0, 7] {
        let mut short = TypeWorkBudget::with_limit(prefix + cost - 1);
        short.charge(prefix).unwrap();
        assert!(matches!(
            restore(&original, &source, &mut short),
            Err(ImageFailure::Resource)
        ));
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(prefix + cost);
            exact.charge(prefix).unwrap();
            restore(&original, &source, &mut exact).unwrap();
            assert_eq!(exact.used(), prefix + cost);
            assert!(matches!(
                restore(&original, &source, &mut exact),
                Err(ImageFailure::Resource)
            ));
        }
    }
}
#[test]
fn portable_identity_sort_ignores_insertion_and_process_module_order() {
    fn ordered(
        raw: [u32; 2],
        reverse: bool,
        work: &mut TypeWorkBudget,
    ) -> Result<Vec<(NominalId, u32)>, ImageFailure> {
        let mut modules = HashMap::new();
        modules.insert(ModuleId::new(raw[0]), 0u32);
        modules.insert(ModuleId::new(raw[1]), 1u32);
        let mut items = Vec::new();
        for i in if reverse { [1, 0] } else { [0, 1] } {
            charge(work, 1)?;
            let portable = *modules.get(&ModuleId::new(raw[i])).unwrap();
            push(
                &mut items,
                (
                    NominalId {
                        module: portable,
                        local: 3,
                        lexical: false,
                    },
                    portable + 20,
                ),
                work,
            )?;
        }
        sort_image_records(&mut items, |entry| entry.0, work)?;
        Ok(items)
    }
    let mut measured = TypeWorkBudget::default();
    let expected = ordered([100, 2], false, &mut measured).unwrap();
    assert_eq!(
        ordered([1, 200], true, &mut TypeWorkBudget::default()).unwrap(),
        expected
    );
    let cost = measured.used();
    let mut short = TypeWorkBudget::with_limit(cost - 1);
    assert!(matches!(
        ordered([100, 2], false, &mut short),
        Err(ImageFailure::Resource)
    ));
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(cost);
        assert_eq!(ordered([1, 200], true, &mut exact).unwrap(), expected);
        assert!(matches!(
            ordered([1, 200], true, &mut exact),
            Err(ImageFailure::Resource)
        ));
    }
    let resolved = TypeVariableIdentity::Resolved {
        module: 0,
        local: 3,
    };
    let generated = TypeVariableIdentity::Generated(3);
    let mut tags = [(generated, 2u32), (resolved, 1)];
    sort_image_records(&mut tags, |entry| entry.0, &mut TypeWorkBudget::default()).unwrap();
    assert_eq!(tags[0].0, resolved);
    assert_eq!(tags[1].0, generated);
}

fn portable_row_wire(raw: [u32; 2], work: &mut TypeWorkBudget) -> Result<Vec<u8>, ImageFailure> {
    use crate::types::{EffectId, EffectInstance, EffectRow, EffectRowVariable, KindedArgument};
    let source = SourceFile::new("portable-row-order.ash", "A B").unwrap();
    let modules = raw.map(ModuleId::new);
    let instance = |module| EffectInstance::new(EffectId::new(module, 0), Box::new([]));
    // The same outer effect has nested row arguments whose native ordering flips.
    let nested =
        EffectRow::closed(vec![instance(modules[0]), instance(modules[1])].into_boxed_slice());
    let first = EffectInstance::new_kinded(
        EffectId::new(modules[0], 1),
        vec![
            KindedArgument::RowArg(nested),
            KindedArgument::TypeArg(Type::Int),
        ]
        .into_boxed_slice(),
    );
    let second = EffectInstance::new_kinded(
        EffectId::new(modules[0], 1),
        vec![
            KindedArgument::RowArg(EffectRow::singleton(instance(modules[1]))),
            KindedArgument::TypeArg(Type::Bool),
        ]
        .into_boxed_slice(),
    );
    let row = EffectRow::with_tail(
        vec![first, second, instance(modules[1])].into_boxed_slice(),
        EffectRowVariable::Rigid(crate::types::TypeVariableId::Generated(7)),
        vec![instance(modules[0])].into_boxed_slice(),
    );
    let mut encoder = encoder(&source, work);
    encoder.modules.insert(modules[0], 0);
    encoder.modules.insert(modules[1], 1);
    encoder.encode_structural(StructuralInput::Row(&row))?;
    encoder.image.native_fact_prefixes = Some(NativeFactPrefixes::seal(&encoder.image)?);
    encoder.image.encode_bytes(encoder.work)
}

#[test]
fn portable_row_wire_orders_complete_nested_instances_before_interning() {
    let mut measured = TypeWorkBudget::default();
    let expected = portable_row_wire([2, 100], &mut measured).unwrap();
    assert_eq!(
        portable_row_wire([100, 2], &mut TypeWorkBudget::default()).unwrap(),
        expected
    );
    let cost = measured.used();
    let mut short = TypeWorkBudget::with_limit(cost - 1);
    assert!(matches!(
        portable_row_wire([2, 100], &mut short),
        Err(ImageFailure::Resource)
    ));
    for _ in 0..2 {
        let mut exact = TypeWorkBudget::with_limit(cost);
        assert_eq!(portable_row_wire([2, 100], &mut exact).unwrap(), expected);
        assert_eq!(exact.used(), cost);
        assert!(matches!(
            portable_row_wire([2, 100], &mut exact),
            Err(ImageFailure::Resource)
        ));
    }
}

#[test]
fn portable_row_keys_preserve_ordered_actuals_kinds_tails_and_depth() {
    use crate::types::{
        ComputationType, EffectId, EffectInstance, EffectRow, EffectRowVariable, Kind,
        KindedArgument, TypeVariableId,
    };
    let source = SourceFile::new("portable-row-keys.ash", "A B").unwrap();
    let mut work = TypeWorkBudget::default();
    let mut encoder = encoder(&source, &mut work);
    let module = ModuleId::new(4);
    encoder.modules.insert(module, 0);
    let effect = EffectId::new(module, 3);
    let key = |encoder: &mut Encoder<'_>, instance: &EffectInstance, depth| {
        encoder.row_order_key(StructuralInput::Instance(instance), depth)
    };
    let left = EffectInstance::new(effect, vec![Type::Int, Type::Bool].into_boxed_slice());
    let right = EffectInstance::new(effect, vec![Type::Bool, Type::Int].into_boxed_slice());
    assert_ne!(
        key(&mut encoder, &left, 0).unwrap(),
        key(&mut encoder, &right, 0).unwrap()
    );
    let pure = EffectInstance::new(
        effect,
        vec![Type::function(Type::Int, Type::Bool)].into_boxed_slice(),
    );
    let empty = EffectInstance::new(
        effect,
        vec![Type::EffectfulFunction(
            Box::new(Type::Int),
            Box::new(ComputationType::new(Type::Bool, EffectRow::empty())),
        )]
        .into_boxed_slice(),
    );
    assert_eq!(
        key(&mut encoder, &pure, 0).unwrap(),
        key(&mut encoder, &empty, 0).unwrap()
    );
    let quantified = |kind| {
        EffectInstance::new(
            effect,
            vec![Type::Forall(
                vec![(TypeVariableId::Generated(2), kind)].into_boxed_slice(),
                Box::new(Type::Unit),
            )]
            .into_boxed_slice(),
        )
    };
    assert_ne!(
        key(&mut encoder, &quantified(Kind::Type), 0).unwrap(),
        key(
            &mut encoder,
            &quantified(Kind::Arrow(Box::new(Kind::Type), Box::new(Kind::EffectRow))),
            0
        )
        .unwrap()
    );
    let tail = |id| {
        EffectInstance::new_kinded(
            effect,
            vec![KindedArgument::RowArg(EffectRow::open(
                EffectRowVariable::Rigid(id),
                Box::new([]),
            ))]
            .into_boxed_slice(),
        )
    };
    assert_ne!(
        key(&mut encoder, &tail(TypeVariableId::Generated(2)), 0).unwrap(),
        key(
            &mut encoder,
            &tail(TypeVariableId::Resolved { module, local: 2 }),
            0
        )
        .unwrap()
    );
    assert!(matches!(
        key(&mut encoder, &pure, crate::core::CORE_PAYLOAD_DEPTH_LIMIT),
        Err(ImageFailure::Resource)
    ));
    let unknown = EffectInstance::new(EffectId::new(ModuleId::new(44), 0), Box::new([]));
    assert!(key(&mut encoder, &unknown, 0).is_err());
    let inference = crate::types::InferenceVariableId::new(33);
    let pending = EffectInstance::new_kinded(
        effect,
        vec![KindedArgument::RowArg(EffectRow::open(
            EffectRowVariable::Inference(inference),
            Box::new([]),
        ))]
        .into_boxed_slice(),
    );
    assert!(matches!(
        key(&mut encoder, &pending, 0),
        Err(ImageFailure::Unsupported(Unsupported::Type))
    ));
    // Source-only inference placeholders have no private-image admission route.
    assert!(matches!(
        key(&mut encoder, &pending, 0),
        Err(ImageFailure::Unsupported(Unsupported::Type))
    ));
}

fn qualified_type(first: ModuleId, second: ModuleId) -> Type {
    use crate::{
        interface::{ImplId, RequirementId, RequirementOwner},
        types::{
            AuthorityContract, AuthorityStep, EffectRow, Kind, ScopeAtom, ScopePhase, ScopeSupport,
            SupportAtom, TypeVariableId, ValueUsage,
        },
    };
    let s = TypeVariableId::resolved(first, 3);
    let lexical = ScopeAtom::Nominal(NominalTypeId::lexical(second, 5));
    let support = ScopeSupport::new_with_budget(
        [
            SupportAtom::Scope(ScopeAtom::Variable(s)),
            SupportAtom::Scope(lexical),
            SupportAtom::TypeParameter(TypeVariableId::resolved(second, 4)),
            SupportAtom::Evidence(RequirementId::new(
                RequirementOwner::Global(BinderId::Resolved {
                    module: second,
                    local: 7,
                }),
                2,
            )),
            SupportAtom::Evidence(RequirementId::new(
                RequirementOwner::Impl(ImplId::new(first, 2)),
                1,
            )),
            SupportAtom::Evidence(RequirementId::new(
                RequirementOwner::ResourceFamily(crate::types::ResourceDefinitionId::new(
                    second, 8,
                )),
                0,
            )),
        ],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let authority = AuthorityContract::with_apartness_with_budget(
        [
            AuthorityStep::new(ScopeAtom::Variable(s), ScopePhase::Live, ScopePhase::Closed),
            AuthorityStep::new(lexical, ScopePhase::Live, ScopePhase::Live),
        ],
        [(ScopeAtom::Variable(s), lexical)],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    Type::Forall(
        vec![
            (s, Kind::Scope),
            (TypeVariableId::resolved(second, 4), Kind::Type),
        ]
        .into_boxed_slice(),
        Box::new(Type::Qualified(
            Box::new(Type::function_computation(
                Type::Unit,
                crate::types::ComputationType::with_authority(
                    Type::Int,
                    EffectRow::empty(),
                    authority,
                ),
            )),
            ValueUsage::Linear,
            support,
        )),
    )
}

#[test]
fn qualified_image_refuses_scope_inference_in_every_metadata_position() {
    use crate::types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectId, EffectInstance, EffectRow,
        EffectRowVariable, InferenceVariableId, ScopeAtom, ScopePhase, ScopeSupport, SupportAtom,
        TypeVariableId, ValueUsage,
    };
    let flexible = ScopeAtom::Inference(InferenceVariableId::new(901));
    let supported = || {
        Type::Qualified(
            Box::new(Type::Int),
            ValueUsage::Unrestricted,
            ScopeSupport::new_with_budget(
                [SupportAtom::Scope(flexible)],
                &mut TypeWorkBudget::unbounded(),
            )
            .unwrap(),
        )
    };
    let phased = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            flexible,
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let apart = AuthorityContract::with_apartness_with_budget(
        [],
        [(
            flexible,
            ScopeAtom::Variable(TypeVariableId::generated(700)),
        )],
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    let with_authority = |authority| {
        Type::function_computation(
            Type::Unit,
            ComputationType::with_authority(Type::Int, EffectRow::empty(), authority),
        )
    };
    let source = SourceFile::new("scope-meta-image.ash", "").unwrap();
    let mut cases = vec![supported(), with_authority(phased), with_authority(apart)];
    for in_lacks in [false, true] {
        let instance =
            EffectInstance::new(EffectId::new(ModuleId::new(1), 0), Box::new([supported()]));
        let row = if in_lacks {
            EffectRow::open(
                EffectRowVariable::rigid(TypeVariableId::generated(701)),
                Box::new([instance]),
            )
        } else {
            EffectRow::singleton(instance)
        };
        cases.push(Type::function_computation(
            Type::Unit,
            ComputationType::new(Type::Int, row),
        ));
    }
    for ty in cases {
        assert!(matches!(
            qualified_image(&source, &ty, &mut TypeWorkBudget::unbounded()),
            Err(ImageFailure::Unsupported(Unsupported::Type))
        ));
    }
}

fn qualified_image(
    source: &SourceFile,
    ty: &Type,
    work: &mut TypeWorkBudget,
) -> Result<(PureImage, u32), ImageFailure> {
    let mut encoder = encoder(source, work);
    encoder.modules.insert(ModuleId::new(1), 0);
    encoder.modules.insert(ModuleId::new(9), 1);
    let root = encoder.encode_structural(StructuralInput::Type(ty))?;
    encoder.image.native_fact_prefixes = Some(NativeFactPrefixes::seal(&encoder.image)?);
    Ok((encoder.image, root))
}
fn qualified_decode(
    image: &PureImage,
    root: u32,
    modules: &[ModuleId],
    work: &mut TypeWorkBudget,
) -> Result<IterativeTypeOwner, ImageFailure> {
    let mut decoder = Decoder {
        image,
        expected_fact_prefixes: None,
        sources: CoordinateStorage::Borrowed(&[]),
        modules: CoordinateStorage::Borrowed(modules),
        source_declaration_catalogs: HashMap::new(),
        decoded_types: HashMap::new(),
        decoded_rows: HashMap::new(),
        work,
    };
    decoder.structural(root)?.ty()
}
#[test]
fn qualified_contract_image_round_trip_relocates_exact_support_and_authority() {
    let source = SourceFile::new("qualified-wire.ash", "()").unwrap();
    let ty = IterativeTypeOwner::new(qualified_type(ModuleId::new(1), ModuleId::new(9)));
    let mut work = TypeWorkBudget::default();
    let (image, root) = qualified_image(&source, &ty, &mut work).unwrap();
    let bytes = image.encode_bytes(&mut work).unwrap();
    let wire = PureImage::decode_bytes(&bytes, &mut work).unwrap();
    // The target identity ordering reverses the portable module order.
    let target = [ModuleId::new(91), ModuleId::new(7)];
    let decoded = qualified_decode(&wire, root, &target, &mut work).unwrap();
    let expected = IterativeTypeOwner::new(qualified_type(target[0], target[1]));
    assert_eq!(*decoded, *expected);
    assert_ne!(*decoded, *ty);
}
#[test]
fn qualified_contract_image_rejects_invalid_permissions_and_phase_payloads() {
    let source = SourceFile::new("qualified-wire-invalid.ash", "()").unwrap();
    let ty = IterativeTypeOwner::new(qualified_type(ModuleId::new(1), ModuleId::new(9)));
    let (mut image, root) = qualified_image(&source, &ty, &mut TypeWorkBudget::default()).unwrap();
    let slot = image
        .types
        .iter()
        .position(|record| matches!(record.tag, TypeTag::Qualified { .. }))
        .unwrap();
    let saved = image.types[slot];
    if let TypeTag::Qualified { support, .. } = saved.tag {
        image.types[slot].tag = TypeTag::Qualified { usage: 9, support };
    }
    assert!(matches!(
        qualified_decode(
            &image,
            root,
            &[ModuleId::new(1), ModuleId::new(9)],
            &mut TypeWorkBudget::default()
        ),
        Err(ImageFailure::InvalidRecord)
    ));
    image.types[slot] = saved;
    let authority = image
        .types
        .iter()
        .find_map(|record| {
            if let TypeTag::ContractFunction { authority } = record.tag {
                Some(authority)
            } else {
                None
            }
        })
        .unwrap();
    // First step: count, variable-scope tag, resolved-variable tag, module, local, before, after.
    let phase = usize::try_from(authority.start).unwrap() + 5;
    image.type_children[phase] = 9;
    assert!(matches!(
        qualified_decode(
            &image,
            root,
            &[ModuleId::new(1), ModuleId::new(9)],
            &mut TypeWorkBudget::default()
        ),
        Err(ImageFailure::InvalidRecord)
    ));
}
#[test]
fn qualified_contract_image_encoding_preserves_exact_work_boundaries() {
    let source = SourceFile::new("qualified-wire-budget.ash", "()").unwrap();
    let ty = IterativeTypeOwner::new(qualified_type(ModuleId::new(1), ModuleId::new(9)));
    let mut measured = TypeWorkBudget::default();
    qualified_image(&source, &ty, &mut measured).unwrap();
    for prefix in [0, 13] {
        let mut short = TypeWorkBudget::with_limit(prefix + measured.used() - 1);
        short.charge(prefix).unwrap();
        assert!(matches!(
            qualified_image(&source, &ty, &mut short),
            Err(ImageFailure::Resource)
        ));
        for _ in 0..2 {
            let mut exact = TypeWorkBudget::with_limit(prefix + measured.used());
            exact.charge(prefix).unwrap();
            qualified_image(&source, &ty, &mut exact).unwrap();
            assert_eq!(exact.used(), prefix + measured.used());
        }
    }
}

#[test]
fn qualified_contract_portable_order_keys_preserve_full_metadata() {
    use crate::types::{
        AuthorityContract, AuthorityStep, EffectRow, ScopeAtom, ScopePhase, ScopeSupport,
        TypeVariableId, ValueUsage,
    };
    let source = SourceFile::new("qualified-order.ash", "()").unwrap();
    let mut work = TypeWorkBudget::default();
    let mut encoder = encoder(&source, &mut work);
    encoder.modules.insert(ModuleId::new(1), 0);
    encoder.modules.insert(ModuleId::new(9), 1);
    let original = IterativeTypeOwner::new(qualified_type(ModuleId::new(1), ModuleId::new(9)));
    let before = encoder
        .row_order_key(StructuralInput::Type(&original), 0)
        .unwrap();
    encoder.modules.insert(ModuleId::new(91), 0);
    encoder.modules.insert(ModuleId::new(7), 1);
    let relocated = IterativeTypeOwner::new(qualified_type(ModuleId::new(91), ModuleId::new(7)));
    assert_eq!(
        before,
        encoder
            .row_order_key(StructuralInput::Type(&relocated), 0)
            .unwrap()
    );
    let bare = Type::function(Type::Unit, Type::Int);
    let bare_key = encoder
        .row_order_key(StructuralInput::Type(&bare), 0)
        .unwrap();
    let qualified = Type::Qualified(
        Box::new(bare.clone()),
        ValueUsage::Linear,
        ScopeSupport::empty(),
    );
    assert_ne!(
        bare_key,
        encoder
            .row_order_key(StructuralInput::Type(&qualified), 0)
            .unwrap()
    );
    let authority = AuthorityContract::new_with_budget(
        [AuthorityStep::new(
            ScopeAtom::Variable(TypeVariableId::generated(700)),
            ScopePhase::Live,
            ScopePhase::Live,
        )],
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let live = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::with_authority(Type::Int, EffectRow::empty(), authority),
    );
    assert_ne!(
        bare_key,
        encoder
            .row_order_key(StructuralInput::Type(&live), 0)
            .unwrap()
    );
    let identity = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::new(Type::Int, EffectRow::empty()),
    );
    assert_eq!(
        bare_key,
        encoder
            .row_order_key(StructuralInput::Type(&identity), 0)
            .unwrap()
    );
    let live_key = encoder
        .row_order_key(StructuralInput::Type(&live), 0)
        .unwrap();
    let closed = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::with_authority(
            Type::Int,
            EffectRow::empty(),
            AuthorityContract::new_with_budget(
                [AuthorityStep::new(
                    ScopeAtom::Variable(TypeVariableId::generated(700)),
                    ScopePhase::Live,
                    ScopePhase::Closed,
                )],
                &mut TypeWorkBudget::default(),
            )
            .unwrap(),
        ),
    );
    assert_ne!(
        live_key,
        encoder
            .row_order_key(StructuralInput::Type(&closed), 0)
            .unwrap()
    );
    let apart = Type::function_computation(
        Type::Unit,
        crate::types::ComputationType::with_authority(
            Type::Int,
            EffectRow::empty(),
            AuthorityContract::with_apartness_with_budget(
                [],
                [(
                    ScopeAtom::Variable(TypeVariableId::generated(700)),
                    ScopeAtom::Variable(TypeVariableId::generated(701)),
                )],
                &mut TypeWorkBudget::default(),
            )
            .unwrap(),
        ),
    );
    let apart_key = encoder
        .row_order_key(StructuralInput::Type(&apart), 0)
        .unwrap();
    assert_ne!(bare_key, apart_key);
    assert_ne!(live_key, apart_key);
}

fn qualified_authority_view(source: &SourceFile) -> ResolvedTypeProvenance {
    use crate::{
        resolved::{ResolvedAuthorityOccurrence, ResolvedSupportOccurrence},
        types::{AuthorityStep, ScopeAtom, ScopePhase, TypeVariableId, ValueUsage},
    };
    let span = |start, end| source.span(ByteRange::new(start, end).unwrap()).unwrap();
    let all = span(0, 13);
    let module = ModuleId::from(source.id());
    let s = ScopeAtom::Variable(TypeVariableId::resolved(module, 0));
    let t = ScopeAtom::Variable(TypeVariableId::resolved(module, 1));
    ResolvedTypeProvenance::new(
        vec![
            P::Fact(span(8, 9)),
            P::Qualified {
                span: all,
                ty: 0,
                usage: Some(ValueUsage::Linear),
                support: Some(
                    vec![
                        ResolvedSupportOccurrence {
                            atom: crate::types::SupportAtom::Scope(t),
                            span: span(2, 3),
                        },
                        ResolvedSupportOccurrence {
                            atom: crate::types::SupportAtom::Scope(s),
                            span: span(0, 1),
                        },
                        ResolvedSupportOccurrence {
                            atom: crate::types::SupportAtom::TypeParameter(
                                TypeVariableId::resolved(module, 2),
                            ),
                            span: span(4, 5),
                        },
                    ]
                    .into_boxed_slice(),
                ),
            },
            P::Qualified {
                span: all,
                ty: 1,
                usage: None,
                support: Some(Box::new([])),
            },
            P::Qualified {
                span: all,
                ty: 2,
                usage: Some(ValueUsage::Affine),
                support: None,
            },
            P::Function {
                span: all,
                domain: 0,
                codomain: 3,
                effect_arguments: Box::new([0, 2]),
                authority: vec![
                    ResolvedAuthorityOccurrence {
                        step: AuthorityStep::new(t, ScopePhase::Live, ScopePhase::Live),
                        span: span(2, 7),
                        before_span: span(4, 5),
                        after_span: span(6, 7),
                    },
                    ResolvedAuthorityOccurrence {
                        step: AuthorityStep::new(s, ScopePhase::Unissued, ScopePhase::Closed),
                        span: span(0, 13),
                        before_span: span(10, 11),
                        after_span: span(12, 13),
                    },
                ]
                .into_boxed_slice(),
            },
        ],
        4,
    )
}

#[test]
fn qualified_authority_provenance_round_trips_written_order_and_omission() {
    let source = SourceFile::new("qualified-provenance.ash", "S T L C x y z").unwrap();
    let originals = [qualified_authority_view(&source)];
    let original = image(&source, &originals, &mut TypeWorkBudget::unbounded()).unwrap();
    let wire = original
        .encode_bytes(&mut TypeWorkBudget::unbounded())
        .unwrap();
    let facts = original
        .encode_native_expectations(&mut TypeWorkBudget::unbounded())
        .unwrap();
    let decoded = PureImage::decode_bytes(&wire, &mut TypeWorkBudget::unbounded()).unwrap();
    decoded
        .admit_expected_native_facts(&facts, &mut TypeWorkBudget::unbounded())
        .unwrap();
    let restored = restore(&decoded, &source, &mut TypeWorkBudget::unbounded()).unwrap();
    assert!(
        crate::resolved::same_resolved_type_provenance_with_budget(
            &originals[0],
            &restored.views[0],
            &mut TypeWorkBudget::unbounded()
        )
        .unwrap()
    );
    let rebuilt = image(&source, &restored.views, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(
        rebuilt
            .encode_bytes(&mut TypeWorkBudget::unbounded())
            .unwrap(),
        wire
    );
    assert_eq!(
        rebuilt
            .encode_native_expectations(&mut TypeWorkBudget::unbounded())
            .unwrap(),
        facts
    );
    // A valid permission mutation still cannot match the sealed original facts.
    let mut donor = image(&source, &originals, &mut TypeWorkBudget::unbounded()).unwrap();
    let ProvenanceRecord::Qualified { usage, .. } = &mut donor.provenance[1] else {
        panic!()
    };
    *usage = Some(0);
    assert!(matches!(
        donor.admit_expected_native_facts(&facts, &mut TypeWorkBudget::unbounded()),
        Err(ImageFailure::InvalidRecord)
    ));
}

#[test]
fn qualified_authority_provenance_refuses_bad_roots_words_and_tags() {
    let source = SourceFile::new("qualified-provenance.ash", "S T L C x y z").unwrap();
    let originals = [qualified_authority_view(&source)];
    for mutation in 0..4 {
        let mut donor = image(&source, &originals, &mut TypeWorkBudget::unbounded()).unwrap();
        match mutation {
            0 => {
                let ProvenanceRecord::Qualified { ty, .. } = &mut donor.provenance[1] else {
                    panic!()
                };
                *ty = 1; // Provenance may reference only earlier arena nodes.
            }
            1 => {
                let ProvenanceRecord::Qualified { usage, .. } = &mut donor.provenance[1] else {
                    panic!()
                };
                *usage = Some(255);
            }
            2 => {
                let ProvenanceRecord::Qualified { support, .. } = &mut donor.provenance[1] else {
                    panic!()
                };
                *support = Some(Slice {
                    start: u32::MAX,
                    len: 1,
                });
            }
            3 => {
                let ProvenanceRecord::Function { authority, .. } = donor.provenance[4] else {
                    panic!()
                };
                // Variable Scope atom: atom tag, resolved tag, module, local.
                donor.type_children[authority.start as usize + 4] = 99;
            }
            _ => unreachable!(),
        }
        assert!(
            matches!(
                restore(&donor, &source, &mut TypeWorkBudget::unbounded()),
                Err(ImageFailure::InvalidRecord)
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn qualified_authority_provenance_charges_every_short_prefix_and_exact_retry() {
    let source = SourceFile::new("qualified-provenance.ash", "S T L C x y z").unwrap();
    let originals = [qualified_authority_view(&source)];
    let mut measured = TypeWorkBudget::unbounded();
    let encoded = image(&source, &originals, &mut measured).unwrap();
    let required = measured.used();
    assert!(required > 1);
    for remaining in 0..required {
        let mut short = TypeWorkBudget::with_limit(7 + remaining);
        short.charge(7).unwrap();
        assert!(matches!(
            image(&source, &originals, &mut short),
            Err(ImageFailure::Resource)
        ));
    }
    let mut exact = TypeWorkBudget::with_limit(7 + required);
    exact.charge(7).unwrap();
    image(&source, &originals, &mut exact).unwrap();
    assert_eq!(exact.used(), 7 + required);
    let mut measured = TypeWorkBudget::unbounded();
    restore(&encoded, &source, &mut measured).unwrap();
    let required = measured.used();
    assert!(required > 1);
    for remaining in 0..required {
        let mut short = TypeWorkBudget::with_limit(11 + remaining);
        short.charge(11).unwrap();
        assert!(matches!(
            restore(&encoded, &source, &mut short),
            Err(ImageFailure::Resource)
        ));
    }
    let mut exact = TypeWorkBudget::with_limit(11 + required);
    exact.charge(11).unwrap();
    restore(&encoded, &source, &mut exact).unwrap();
    assert_eq!(exact.used(), 11 + required);
}

#[test]
fn lexical_scope_wire_tag_is_distinct_from_retained_control() {
    fn round_trip(tag: NodeTag) -> NodeTag {
        let mut work = TypeWorkBudget::unbounded();
        let mut writer = WireWriter {
            output: WireOutput::Encoded(Vec::new()),
            work: &mut work,
        };
        tag.write(&mut writer).unwrap();
        let WireOutput::Encoded(bytes) = writer.output else {
            unreachable!()
        };
        let mut reader = WireReader {
            bytes: &bytes,
            offset: 0,
            work: &mut work,
        };
        let decoded = NodeTag::read(&mut reader).unwrap();
        assert_eq!(reader.offset, bytes.len());
        decoded
    }
    assert!(matches!(
        round_trip(NodeTag::LocalNominalScope {
            owner: NominalId {
                module: 0,
                local: 3,
                lexical: true
            },
            body: 17,
        }),
        NodeTag::LocalNominalScope {
            owner: NominalId {
                module: 0,
                local: 3,
                lexical: true
            },
            body: 17,
        }
    ));
    assert!(matches!(
        round_trip(NodeTag::Continue {
            store: 1,
            key: 2,
            answer: 3,
            some: 4,
            none: 5
        }),
        NodeTag::Continue {
            store: 1,
            key: 2,
            answer: 3,
            some: 4,
            none: 5
        }
    ));
}
