//! Exact declaration facts and malformed Scope records on the connected image path.
//! This private carrier reconstructs checked compiler output; these controls do
//! not assert that startup reruns semantic validation of an arbitrary Core graph.

use super::*;
use crate::{
    driver::{RunConfiguration, compile_path},
    module::ModuleRoots,
};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        let id = IDS.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "ash-qualified-image-admission-{}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        for (name, text) in [
            (
                "entry.ash",
                include_str!("../../tests/fixtures/value-usage/scoped_entry.ash"),
            ),
            (
                "scoped_native.ash",
                include_str!("../../tests/fixtures/value-usage/scoped_native.ash"),
            ),
            (
                "scoped_resource.ash",
                include_str!("../../tests/fixtures/value-usage/scoped_resource.ash"),
            ),
        ] {
            fs::write(path.join(name), text).unwrap();
        }
        Self(path)
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn connected_wire() -> (Vec<u8>, Vec<u8>, Vec<u32>) {
    let fixture = Fixture::new();
    let compiled = compile_path(RunConfiguration {
        entry: fixture.0.join("entry.ash"),
        roots: ModuleRoots::empty(),
    })
    .unwrap();
    let (program, provenance) = compiled.effect_build_input().unwrap();
    let build = encode_effect_for_build(
        program,
        provenance,
        compiled.effect_build_quote_guards().unwrap(),
        super::super::NATIVE_TARGET,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    assert!(
        build
            .image
            .nominals
            .iter()
            .any(|record| record.declaration_kind == 1)
    );
    assert!(
        build
            .image
            .nominals
            .iter()
            .any(|record| record.declaration_kind == 2)
    );
    assert!(
        build
            .image
            .nodes
            .iter()
            .any(|record| matches!(record.tag, NodeTag::LocalNominalScope { .. }))
    );
    let bytes = build
        .image
        .encode_bytes(&mut TypeWorkBudget::unbounded())
        .unwrap();
    let facts = build
        .image
        .encode_native_expectations(&mut TypeWorkBudget::unbounded())
        .unwrap();
    let quote_guards = build.quote_guards;
    drop(build.image);
    drop(compiled);
    drop(fixture);
    (bytes, facts, quote_guards)
}
fn decoded(bytes: &[u8]) -> PureImage {
    PureImage::decode_bytes(bytes, &mut TypeWorkBudget::unbounded()).unwrap()
}

#[test]
fn scoped_nominal_roles_erasure_support_and_original_roots_match_exact_expected_facts() {
    let (bytes, facts, quote_guards) = connected_wire();
    let baseline = decoded(&bytes);
    baseline
        .admit_expected_native_facts(&facts, &mut TypeWorkBudget::unbounded())
        .unwrap();
    baseline
        .restore_effect_checked(&facts, &quote_guards, &mut TypeWorkBudget::unbounded())
        .unwrap();
    let foreign = baseline
        .nominals
        .iter()
        .position(|record| record.declaration_kind == 1 && record.usage == 2)
        .expect("actual constructorless linear native authority");
    let scope = baseline
        .nominals
        .iter()
        .position(|record| record.declaration_kind == 2 && record.id.lexical)
        .expect("actual lexical Scope declaration");
    assert!(baseline.nominals[foreign].representation.is_some());
    assert!(baseline.nominals[foreign].support.unwrap().len > 0);
    let view = baseline.nominals[foreign]
        .representation_provenance
        .unwrap() as usize;
    assert_ne!(
        baseline.provenance_views[view].root, 0,
        "qualified erasure retains a distinct original root"
    );
    for mutation in 0..9 {
        let mut changed = decoded(&bytes);
        match mutation {
            0 => changed.nominals[foreign].declaration_kind = 0,
            1 => changed.nominals[foreign].representation = None,
            2 => changed.nominals[foreign].representation_provenance = None,
            3 => changed.nominals[foreign].usage = 0,
            4 => changed.nominals[foreign].support.as_mut().unwrap().len = 0,
            5 => changed.nominals[scope].id.lexical = false,
            6 => changed.nominals[scope].declaration_kind = 0,
            7 => changed.provenance_views[view].root = 0,
            8 => changed.nominals[foreign].id.lexical = true,
            _ => unreachable!(),
        }
        assert!(
            matches!(
                changed.admit_expected_native_facts(&facts, &mut TypeWorkBudget::unbounded()),
                Err(ImageFailure::InvalidRecord)
            ),
            "mutation {mutation} must not replace the exact checked declaration facts"
        );
    }
}

#[test]
fn malformed_scope_node_owners_are_refused_separately_from_native_fact_comparison() {
    let (bytes, facts, quote_guards) = connected_wire();
    let baseline = decoded(&bytes);
    let scope_node = baseline
        .nodes
        .iter()
        .position(|record| matches!(record.tag, NodeTag::LocalNominalScope { .. }))
        .unwrap();
    let non_scope = baseline
        .nominals
        .iter()
        .find(|record| record.declaration_kind == 1 && !record.id.lexical)
        .unwrap()
        .id;
    for mutation in 0..4 {
        let mut changed = decoded(&bytes);
        let NodeTag::LocalNominalScope { owner, body } = &mut changed.nodes[scope_node].tag else {
            unreachable!()
        };
        match mutation {
            0 => owner.lexical = false,
            1 => owner.local = u32::MAX,
            2 => *owner = non_scope,
            3 => *body = u32::MAX,
            _ => unreachable!(),
        }
        // Executable node records are outside the separately embedded native facts.
        changed
            .admit_expected_native_facts(&facts, &mut TypeWorkBudget::unbounded())
            .unwrap();
        assert!(
            matches!(
                changed.restore_effect_checked(
                    &facts,
                    &quote_guards,
                    &mut TypeWorkBudget::unbounded()
                ),
                Err(ImageFailure::InvalidRecord)
                    | Err(ImageFailure::Unsupported(Unsupported::RegistryMetadata))
            ),
            "malformed Scope record {mutation} must not reconstruct a valid scope inventory/node"
        );
    }
}
