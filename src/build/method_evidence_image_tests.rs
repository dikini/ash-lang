//! Concrete source evidence survives compiler-private image relocation.

use super::super::{CoordinateStorage, PureImage, encode_effect_for_build};
use super::*;
use crate::{
    driver::{RunConfiguration, compile_path},
    interface::EvidenceNode,
    module::ModuleRoots,
};
use std::{
    collections::HashMap,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new(imported: bool) -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "ash-concrete-method-image-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&root).unwrap();
        let declarations = concat!(
            "pub type Option<A> =\nNone\n| Some(A)\n",
            "pub interface Equal<A> {\n    equal<X> : (A,A,X) -> Bool\n}\n",
            "pub impl Equal<Int> {\n    equal (left,right,ignored) = left == right\n}\n",
            "pub impl Equal<Option<A>> where Equal<A> {\n",
            "    equal (None,None,ignored) = true\n",
            "    equal (Some(left),Some(right),ignored) = equal((left,right,ignored))\n",
            "    equal pair = false\n}\n",
        );
        if imported {
            fs::write(root.join("helper.ash"), declarations).unwrap();
            fs::write(
                root.join("entry.ash"),
                concat!(
                    "import helper as H\nimport helper (equal, impl Equal)\n",
                    "interface Local<A> {\n    local<X> : (A,X) -> Bool\n}\n",
                    "impl Local<Int> {\n    local (value,ignored) = true\n}\n",
                    "main : Unit -> Bool\nmain () = match local((0,true)) {\n",
                    "    true => equal((H.Some(42),H.Some(42),true))\n    false => false\n}\n",
                ),
            )
            .unwrap();
        } else {
            fs::write(
                root.join("entry.ash"),
                format!(
                    "{declarations}main : Unit -> Bool\nmain () = equal((Some(42),Some(42),true))\n"
                ),
            )
            .unwrap();
        }
        Self(root)
    }
    fn configuration(&self) -> RunConfiguration {
        RunConfiguration {
            entry: self.0.join("entry.ash"),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        }
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn inventory(catalog: &MethodEvidenceCatalog) -> [usize; 7] {
    [
        catalog.methods().len(),
        catalog.implementation_owners().len(),
        catalog.domains().len(),
        catalog.occurrences().len(),
        catalog.adapters().len(),
        catalog.concrete_sources().len(),
        catalog.expectations().len(),
    ]
}

#[test]
fn concrete_implementation_and_prerequisite_evidence_roundtrip_without_sources() {
    for imported in [false, true] {
        let fixture = Fixture::new(imported);
        let compiled = compile_path(fixture.configuration()).unwrap();
        let (program, provenance) = compiled.effect_build_input().unwrap();
        let catalog = program.method_evidence();
        let expected_inventory = inventory(catalog);
        assert!(
            expected_inventory[1] > 0,
            "actual implementation owners: imported={imported}, inventory={expected_inventory:?}"
        );
        assert!(
            catalog
                .adapters()
                .iter()
                .any(|adapter| !adapter.prerequisites.is_empty()),
            "actual typed adapter prerequisite edges: imported={imported}, inventory={expected_inventory:?}"
        );
        assert!(catalog.occurrences().iter().any(|occurrence| {
            (0..occurrence.selection.node_count()).any(|slot| {
                matches!(
                    occurrence.selection.node(EvidenceNodeId::new(slot)),
                    Some(EvidenceNode::Implementation { prerequisites, .. }) if !prerequisites.is_empty()
                )
            })
        }), "actual implementation selection prerequisites: imported={imported}, inventory={expected_inventory:?}");
        if imported {
            let first = catalog.implementation_owners()[0]
                .implementation
                .implementation()
                .module();
            assert!(
                catalog.implementation_owners().iter().any(|owner| owner
                    .implementation
                    .implementation()
                    .module()
                    != first),
                "actual implementation owners from distinct source modules: inventory={expected_inventory:?}"
            );
        }
        let anchors = program.method_evidence_anchors().len();
        let build = encode_effect_for_build(
            program,
            provenance,
            compiled.effect_build_quote_guards().unwrap(),
            crate::build::NATIVE_TARGET,
            &mut TypeWorkBudget::default(),
        )
        .unwrap();
        let quote_guards = build.quote_guards;
        let image = build.image;
        let bytes = image.encode_bytes(&mut TypeWorkBudget::default()).unwrap();
        let expected = image
            .encode_native_expectations(&mut TypeWorkBudget::default())
            .unwrap();
        drop(image);
        drop(compiled);
        drop(fixture);
        let mut work = TypeWorkBudget::default();
        let image = PureImage::decode_bytes(&bytes, &mut work).unwrap();
        let restored = image
            .restore_effect_checked(&expected, &quote_guards, &mut work)
            .unwrap();
        let actual = restored.program.method_evidence();
        assert_eq!(inventory(actual), expected_inventory);
        assert_eq!(restored.program.method_evidence_anchors().len(), anchors);
        assert!(
            actual
                .implementation_owners()
                .windows(2)
                .all(|pair| pair[0].implementation < pair[1].implementation)
        );
        assert!(
            actual
                .concrete_sources()
                .iter()
                .all(|source| actual.occurrence(source.occurrence).is_some()),
            "concrete source wire ordinals must relocate to retained fresh occurrence keys"
        );
        assert_eq!(
            crate::eval::evaluate_effect(&restored.program)
                .unwrap()
                .value
                .to_string(),
            "true"
        );
    }
}

#[test]
fn concrete_method_image_encoding_and_restore_keep_the_cumulative_budget() {
    let fixture = Fixture::new(false);
    let compiled = compile_path(fixture.configuration()).unwrap();
    let (program, provenance) = compiled.effect_build_input().unwrap();
    let encode = |work: &mut TypeWorkBudget| {
        encode_effect_for_build(
            program,
            provenance,
            compiled.effect_build_quote_guards().unwrap(),
            crate::build::NATIVE_TARGET,
            work,
        )
    };
    let mut measured = TypeWorkBudget::default();
    let build = encode(&mut measured).unwrap();
    let total = measured.used();
    for prefix in [0, 17] {
        let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
        short.charge(prefix).unwrap();
        assert!(matches!(
            encode(&mut short),
            Err(super::super::NativeImageFailure::Image(
                ImageFailure::Resource
            ))
        ));
        let mut exact = TypeWorkBudget::with_limit(prefix + total);
        exact.charge(prefix).unwrap();
        encode(&mut exact).unwrap();
        assert_eq!(exact.used(), prefix + total);
    }
    let bytes = build
        .image
        .encode_bytes(&mut TypeWorkBudget::default())
        .unwrap();
    let expected = build
        .image
        .encode_native_expectations(&mut TypeWorkBudget::default())
        .unwrap();
    let restore = |work: &mut TypeWorkBudget| {
        let image = PureImage::decode_bytes(&bytes, work)?;
        image.restore_effect_checked(&expected, &build.quote_guards, work)
    };
    let mut measured = TypeWorkBudget::default();
    restore(&mut measured).unwrap();
    let total = measured.used();
    for prefix in [0, 17] {
        let mut short = TypeWorkBudget::with_limit(prefix + total - 1);
        short.charge(prefix).unwrap();
        let result = restore(&mut short).map(|_| ());
        assert!(
            matches!(
                result,
                Err(ImageFailure::Resource
                    | ImageFailure::CoreAdmission(crate::core::BuildError::TypeWorkExceeded))
            ),
            "restore one-short: prefix={prefix}, measured={total}, used={}, result={result:?}",
            short.used()
        );
        let mut exact = TypeWorkBudget::with_limit(prefix + total);
        exact.charge(prefix).unwrap();
        restore(&mut exact).unwrap();
        assert_eq!(exact.used(), prefix + total);
    }
}

#[test]
fn implementation_evidence_cannot_name_a_forward_or_self_prerequisite_node() {
    let module = crate::module::ModuleId::new(219);
    let image = PureImage::default();
    let mut bytes = Vec::new();
    let mut work = TypeWorkBudget::default();
    put(
        &mut bytes,
        InterfaceIdentity {
            module: 0,
            local: 0,
        },
        &mut work,
    )
    .unwrap();
    put(&mut bytes, Slice { start: 0, len: 0 }, &mut work).unwrap();
    put(&mut bytes, 1u32, &mut work).unwrap(); // one node
    put(&mut bytes, 0u32, &mut work).unwrap(); // root
    put(&mut bytes, 2u8, &mut work).unwrap(); // implementation node
    // ImplementationIdentity is two u32 coordinates, not an allocation key.
    put(&mut bytes, 0u32, &mut work).unwrap();
    put(&mut bytes, 0u32, &mut work).unwrap();
    put(&mut bytes, 0u32, &mut work).unwrap(); // no substitution
    put(&mut bytes, 1u32, &mut work).unwrap(); // one prerequisite
    put(&mut bytes, 0u32, &mut work).unwrap(); // self, not an earlier node
    put(&mut bytes, 0u32, &mut work).unwrap(); // no methods
    let modules = [module];
    let mut work = TypeWorkBudget::default();
    let mut decoder = Decoder {
        image: &image,
        expected_fact_prefixes: None,
        sources: CoordinateStorage::Borrowed(&[]),
        modules: CoordinateStorage::Borrowed(&modules),
        source_declaration_catalogs: HashMap::new(),
        decoded_types: HashMap::new(),
        decoded_rows: HashMap::new(),
        work: &mut work,
    };
    let mut offset = 0;
    assert!(matches!(
        decoder.take_method_selection(&bytes, &mut offset),
        Err(ImageFailure::InvalidRecord)
    ));
}
// Append to method_evidence_image_tests.rs; uses its existing Fixture and inventory helpers.
#[test]
fn fixed_head_monomorphic_prerequisite_retains_concrete_source_through_image() {
    let fixture = Fixture::new(false);
    // This retained source shape also has a direct evidence-validation control:
    // a method-polymorphic adapter consumes a fixed-head monomorphic producer.
    fs::write(
        fixture.0.join("entry.ash"),
        concat!(
            "type Wrap<A> = Wrap(A)\n\n",
            "interface Base<I> {\nbase : I -> I\n}\n\n",
            "interface Convert<I> {\nconvert<X> : (I, X) -> I\n}\n\n",
            "impl Base<Int> {\nbase value = value\n}\n\n",
            "impl<A> Convert<Wrap<A>> where Base<A> {\n",
            "convert (Wrap(value), ignored) = Wrap(base(value))\n",
            "}\n\n",
            "main : Unit -> Bool\n",
            "main () = match convert((Wrap(42), true)) {\n",
            "    Wrap(value) => value == 42\n}\n",
        ),
    )
    .unwrap();
    let compiled = compile_path(fixture.configuration()).unwrap();
    let (program, provenance) = compiled.effect_build_input().unwrap();
    let catalog = program.method_evidence();
    let expected_inventory = inventory(catalog);
    assert!(
        expected_inventory[5] > 0,
        "actual fixed-head monomorphic concrete-source record: {expected_inventory:?}"
    );
    assert!(catalog.adapters().iter().any(|adapter| {
        adapter.prerequisites.iter().any(|edge| {
            matches!(
                edge.producer,
                crate::core::dialect::MethodEvidenceExpectedProducer::Monomorphic {
                    producer: MethodEvidenceProducer::Adapter { .. },
                    ..
                }
            )
        })
    }));
    let build = encode_effect_for_build(
        program,
        provenance,
        compiled.effect_build_quote_guards().unwrap(),
        crate::build::NATIVE_TARGET,
        &mut TypeWorkBudget::default(),
    )
    .unwrap();
    let quote_guards = build.quote_guards;
    let image = build.image;
    let bytes = image.encode_bytes(&mut TypeWorkBudget::default()).unwrap();
    let expected = image
        .encode_native_expectations(&mut TypeWorkBudget::default())
        .unwrap();
    drop(image);
    drop(compiled);
    drop(fixture);
    let mut work = TypeWorkBudget::default();
    let image = PureImage::decode_bytes(&bytes, &mut work).unwrap();
    let restored = image
        .restore_effect_checked(&expected, &quote_guards, &mut work)
        .unwrap();
    let actual = restored.program.method_evidence();
    assert_eq!(inventory(actual), expected_inventory);
    for source in actual.concrete_sources() {
        let occurrence = actual
            .occurrence(source.occurrence)
            .expect("concrete-source wire ordinal relocates to its fresh occurrence key");
        assert!(matches!(
            occurrence.selection.node(source.selection_node),
            Some(EvidenceNode::Implementation { .. })
        ));
    }
    assert_eq!(
        crate::eval::evaluate_effect(&restored.program)
            .unwrap()
            .value
            .to_string(),
        "true"
    );
}
