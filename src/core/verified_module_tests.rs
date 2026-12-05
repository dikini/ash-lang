use std::{
    collections::HashMap,
    fs,
    path::{Path, PathBuf},
    sync::Arc,
};

use crate::{
    build::stage0_lower_effect,
    core::{
        CoreDialectKind, DirectIntrinsicAlias, DirectIntrinsicOp, ExternalVerifiedDefinition,
        LinkValidationReason, Primitive, ProducerValidationOptions, ValidationReason,
        VerifiedEffectModule, VerifiedModuleSummary, VerifiedPureModule,
        link_verified_effect_modules, link_verified_pure_modules, validate_effect_module,
        validate_effect_module_with_options, validate_pure_module, validate_verified_link,
        verified_module::{ProvenanceKey, with_body_visit_tracking},
    },
    driver::{
        CheckedModuleSnapshot, RunConfiguration, check_path_modules_for_test,
        check_path_modules_with_synthesis_for_test, check_path_pure_modules_for_test, compile_path,
        compile_path_verified_modular, execute, synthesis::SynthesisSession,
        verify_path_modules_for_test,
    },
    eval::{evaluate, evaluate_effect},
    module::{CanonicalModuleId, ModuleId, ModuleRoots},
    resolved::{AvailableImplementation, BinderId},
    source::{ByteRange, DeclarationProvenance},
    types::{Type, TypeWorkBudget, ValueUsage},
};

fn fixture_path(relative: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(relative)
}

fn temp_test_dir(tag: &str) -> PathBuf {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let seq = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ash-verified-module-test-{}-{}-{seq}",
        std::process::id(),
        tag
    ));
    if dir.exists() {
        let _ = fs::remove_dir_all(&dir);
    }
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn write_module_file(dir: &Path, name: &str, contents: &str) -> PathBuf {
    let path = dir.join(name);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create module parent dir");
    }
    fs::write(&path, contents).expect("write module fixture");
    path
}

fn config_for(entry: PathBuf) -> RunConfiguration {
    RunConfiguration {
        entry,
        roots: ModuleRoots::default(),
        cache_dir: None,
    }
}

fn verify_snapshot_effect(
    snapshot: &CheckedModuleSnapshot,
    verified_by_id: &HashMap<ModuleId, &VerifiedEffectModule>,
    options: ProducerValidationOptions<'_>,
) -> Result<VerifiedEffectModule, crate::core::ValidationError> {
    let deps: Vec<&VerifiedModuleSummary> = snapshot
        .checked
        .direct_dependencies()
        .iter()
        .map(|dep| {
            verified_by_id
                .get(&dep.target())
                .expect("dependency verified before importer")
                .summary()
                .as_ref()
        })
        .collect();
    validate_effect_module_with_options(
        &snapshot.checked,
        snapshot.canonical_id.clone(),
        &snapshot.source,
        &deps,
        options,
    )
}

fn summary_refs(modules: &[VerifiedEffectModule]) -> Vec<&VerifiedModuleSummary> {
    modules.iter().map(|m| m.summary().as_ref()).collect()
}

#[test]
fn private_index_key_survives_verification_and_missing_restriction_fails() {
    let dir = temp_test_dir("private-index-key");
    let path = write_module_file(
        &dir,
        "entry.ash",
        &format!(
            "{}\nmain : Unit -> Int\nmain () = forward ()\n",
            include_str!("../../tests/fixtures/polymorphism/private-index-key.ash")
        ),
    );
    let config = config_for(path);
    let (mut snapshots, entry) = check_path_modules_for_test(config).unwrap();
    let mut verified = HashMap::new();
    for snapshot in &mut snapshots {
        let lookup = verified.iter().map(|(&id, module)| (id, module)).collect();
        let accepted =
            verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                .unwrap();
        if snapshot.module == entry {
            let forward = accepted
                .summary()
                .definition_by_spelling("forward")
                .unwrap();
            assert_eq!(forward.scheme.index_free_parameters(), &[0]);
            let checked =
                Arc::get_mut(&mut snapshot.checked).expect("fixture holds the checked module");
            let forward = checked
                .schemes_mut_for_test()
                .iter_mut()
                .find(|scheme| scheme.spelling == "forward")
                .unwrap();
            forward.scheme.index_free_parameters = Box::new([]);
            let error =
                verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                    .expect_err("the producer must reject the missing restriction");
            assert_eq!(error.reason(), ValidationReason::Registry);
            break;
        }
        verified.insert(snapshot.module, accepted);
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn module_producer_authenticates_the_inferred_actual_at_an_erased_call() {
    let dir = temp_test_dir("private-index-inferred-call");
    let path = write_module_file(
        &dir,
        "entry.ash",
        &format!(
            "no prelude\n{}\nmain : Unit -> Int\nmain () = forward ()\n",
            include_str!("../../tests/fixtures/polymorphism/private-index-key.ash")
        ),
    );
    for replacement in [None, Some(Type::Unit)] {
        let (mut snapshots, entry) = check_path_modules_for_test(config_for(path.clone())).unwrap();
        let snapshot = snapshots
            .iter_mut()
            .find(|snapshot| snapshot.module == entry)
            .unwrap();
        let checked =
            Arc::get_mut(&mut snapshot.checked).expect("fixture holds the checked module");
        let pick = checked
            .schemes()
            .iter()
            .find(|scheme| scheme.spelling == "pick")
            .unwrap()
            .binder;
        let forward = checked
            .schemes_mut_for_test()
            .iter_mut()
            .find(|scheme| scheme.spelling == "forward")
            .unwrap();
        let owner = forward.binder;
        forward.scheme.index_free_parameters = Box::new([]);
        checked
            .typed_fragment_mut_for_test()
            .corrupt_index_use_for_test(owner, Some(pick), replacement);
        let error = verify_snapshot_effect(
            snapshot,
            &HashMap::new(),
            ProducerValidationOptions::default(),
        )
        .expect_err("a forged inferred actual must fail even when the claimed restriction agrees");
        assert_eq!(error.reason(), ValidationReason::Registry);
    }
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn module_producer_authenticates_a_deferred_handler_key_from_a_filled_hole() {
    let dir = temp_test_dir("private-index-filled-hole");
    let path = write_module_file(
        &dir,
        "entry.ash",
        "no prelude
interface IFailure<H, P, A> {
    fail : (H, P) -> A
}
effect First<E> handler<H, A> uses IFailure<H, H, A>
effect Second<E> handler<H, A> uses IFailure<H, A, A>
impl IFailure<Int, Int, Bool> {
    fail (_, _) = true
}
impl IFailure<Int, Bool, Bool> {
    fail (_, value) = value
}
run : ((Int, Int, Bool -> Bool) -> Bool) -> Bool
run body = body (10, 20, finish)
finish : Bool -> Bool
finish value = value
main : Unit -> Bool
main () = ?chosen
",
    );
    let input = write_module_file(
        &dir,
        "offers.json",
        r#"{"holes":[{"file":"entry.ash","label":"chosen","candidates":["handle (Second<Unit>, First<Int>) matching (IFailure.fail : Int, IFailure.fail : Bool) using (run) {\n    match true {\n        true => perform First<Int>.fail (10)\n        false => perform Second<Unit>.fail (true)\n    }\n}"]}]}"#,
    );
    let synthesis = SynthesisSession::from_input(Some(&input), false, true).unwrap();
    let (mut snapshots, entry) =
        check_path_modules_with_synthesis_for_test(config_for(path), true, Some(&synthesis))
            .unwrap();
    let snapshot = snapshots
        .iter_mut()
        .find(|snapshot| snapshot.module == entry)
        .unwrap();
    verify_snapshot_effect(
        snapshot,
        &HashMap::new(),
        ProducerValidationOptions::default(),
    )
    .unwrap();
    let checked = Arc::get_mut(&mut snapshot.checked).expect("fixture holds the checked module");
    let owner = checked
        .schemes()
        .iter()
        .find(|scheme| scheme.spelling == "main")
        .unwrap()
        .binder;
    checked
        .typed_fragment_mut_for_test()
        .corrupt_index_use_for_test(owner, None, None);
    let error = verify_snapshot_effect(
        snapshot,
        &HashMap::new(),
        ProducerValidationOptions::default(),
    )
    .expect_err("an omitted deferred handler key from a filled expression must fail");
    assert_eq!(error.reason(), ValidationReason::Registry);
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn a_body_only_index_restriction_changes_the_verified_semantic_hash() {
    let dir = temp_test_dir("private-index-summary-hash");
    let generic = include_str!("../../tests/fixtures/polymorphism/private-index-key.ash");
    let constant =
        generic
            .replace("Pass<E>", "Pass<Unit>")
            .replacen("effect Pass<Unit>", "effect Pass<E>", 1);
    let mut hashes = Vec::new();
    for (producer, positions) in [(generic, &[0][..]), (&constant, &[][..])] {
        let path = write_module_file(
            &dir,
            "entry.ash",
            &format!("{producer}\nmain : Unit -> Int\nmain () = forward ()\n",),
        );
        let (modules, entry) = verify_path_modules_for_test(config_for(path)).unwrap();
        let summary = modules
            .iter()
            .find(|module| module.summary().module_id() == entry)
            .unwrap()
            .summary();
        assert_eq!(
            summary
                .definition_by_spelling("forward")
                .unwrap()
                .scheme
                .index_free_parameters(),
            positions
        );
        hashes.push(summary.semantic_hash());
    }
    assert_ne!(hashes[0], hashes[1]);
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn copying_an_imported_indexed_type_requires_a_paid_ledger() {
    let dir = temp_test_dir("indexed-import-copy-budget");
    let trace = format!("{}Read", "Read, ".repeat(255));
    let source = format!(
        "index event Read\ntype Plan<T : Trace> = Plan(Unit)\npub item : Unit -> Plan<[{trace}]>\nitem () = Plan(())\nmain : Unit -> Int\nmain () = 42\n",
    );
    let path = write_module_file(&dir, "entry.ash", &source);
    let (modules, entry) = verify_path_modules_for_test(config_for(path)).unwrap();
    let summary = modules
        .iter()
        .find(|module| module.summary().module_id() == entry)
        .unwrap()
        .summary();
    let mut paid = TypeWorkBudget::unbounded();
    assert_eq!(
        summary
            .exported_external_definitions_with_budget(&mut paid)
            .unwrap()
            .len(),
        1
    );
    assert!(paid.used() >= 256);
    assert!(
        summary
            .exported_external_definitions_with_budget(&mut TypeWorkBudget::with_limit(255))
            .is_err()
    );
    let _ = fs::remove_dir_all(dir);
}

#[test]
fn warm_index_importer_checks_against_an_opaque_producer() {
    let dir = temp_test_dir("private-index-warm");
    write_module_file(
        &dir,
        "plan.ash",
        include_str!("../../tests/fixtures/polymorphism/indexed-plan.ash"),
    );
    const ENTRY: &str = "import plan as PlanApi\nmain : Unit -> Int\nmain () = PlanApi.consumeSecret(PlanApi.makeSecret(()))\n";
    let path = write_module_file(&dir, "entry.ash", ENTRY);
    let config = config_for(path.clone()).with_cache_dir(dir.join("cache"));
    let cold = compile_path(config.clone()).unwrap();
    assert_eq!(execute(&cold).unwrap().value_display(), "23");
    fs::write(&path, format!("\n{ENTRY}")).unwrap();
    let mut stats = crate::driver::IncrementalCacheStats::default();
    let warm = crate::driver::incremental_cache::compile_path_incremental_with_stats(
        config,
        crate::driver::ProvenanceRetention::Retain,
        None,
        Some(&mut stats),
        None,
    )
    .unwrap();
    assert_eq!(execute(&warm).unwrap().value_display(), "23");
    assert_eq!(stats.checked_modules.len(), 1);
    assert!(stats.cache_hits >= 2, "{stats:?}");
    let _ = fs::remove_dir_all(dir);
}

fn assert_modular_matches_whole_and_stage0(label: &str, config: RunConfiguration) {
    let whole = compile_path(config.clone())
        .unwrap_or_else(|err| panic!("whole-program compile failed for {label}: {err:?}"));
    let modular = compile_path_verified_modular(config.clone())
        .unwrap_or_else(|err| panic!("verified modular compile failed for {label}: {err:?}"));

    let whole_obs = execute(&whole)
        .unwrap_or_else(|err| panic!("whole-program execute failed for {label}: {err:?}"));
    let modular_obs = execute(&modular)
        .unwrap_or_else(|err| panic!("verified modular execute failed for {label}: {err:?}"));

    assert_eq!(
        modular_obs.value().to_string(),
        whole_obs.value().to_string(),
        "value mismatch for {label}"
    );
    assert_eq!(
        modular_obs.type_display(),
        whole_obs.type_display(),
        "type display mismatch for {label}"
    );

    let cache_dir = temp_test_dir("corpus-cache");
    let cached_config = config.with_cache_dir(cache_dir.clone());
    let cold = compile_path(cached_config.clone())
        .unwrap_or_else(|err| panic!("cold cache compile failed for {label}: {err:?}"));
    let mut warm_stats = crate::driver::IncrementalCacheStats::default();
    let warm = crate::driver::incremental_cache::compile_path_incremental_with_stats(
        cached_config,
        crate::driver::ProvenanceRetention::Retain,
        None,
        Some(&mut warm_stats),
        None,
    )
    .unwrap_or_else(|err| panic!("warm cache compile failed for {label}: {err:?}"));
    assert!(warm_stats.cache_hits > 0, "no warm cache hits for {label}");
    assert_eq!(warm_stats.cache_misses, 0, "warm cache miss for {label}");
    for (phase, compiled) in [("cold", &cold), ("warm", &warm)] {
        let observed = execute(compiled)
            .unwrap_or_else(|err| panic!("{phase} cache execute failed for {label}: {err:?}"));
        assert_eq!(
            observed.value_display(),
            whole_obs.value_display(),
            "{phase} value for {label}"
        );
        assert_eq!(
            observed.type_display(),
            whole_obs.type_display(),
            "{phase} type for {label}"
        );
    }
    fs::remove_dir_all(cache_dir).expect("remove corpus cache test directory");

    let (fast_effect, _) = modular
        .effect_build_input()
        .unwrap_or_else(|| panic!("expected Effect Core for {label}"));
    let mut work = TypeWorkBudget::unbounded();
    stage0_lower_effect(fast_effect, &[], &mut work)
        .unwrap_or_else(|err| panic!("stage0::lower::lower_effect failed for {label}: {err:?}"));
}

#[test]
fn corpus_equivalence_fast_path_matches_whole_program_and_lowers_to_stage0() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let std_roots =
        ModuleRoots::new([("std", manifest_dir.join("libraries/std"))]).expect("std module roots");
    let lib_roots =
        ModuleRoots::new([("lib", manifest_dir.join("libraries"))]).expect("lib module roots");

    // 1. All 17 valid corpus fixtures + default-root multi-module/interface/value-usage/numerics/macro fixtures.
    let default_root_fixtures = [
        // Complete VALID_CASES corpus (exercises @ash.prelude DirectIntrinsicAlias, recursion, kinds, newtypes, facades)
        "first-stratum/valid/v001-precedence.ash",
        "first-stratum/valid/v002-equational.ash",
        "first-stratum/valid/v002-operational.ash",
        "first-stratum/valid/v003-local-shadowing.ash",
        "first-stratum/valid/v004-capture.ash",
        "first-stratum/valid/v005-higher-order.ash",
        "first-stratum/valid/v006-unit.ash",
        "first-stratum/valid/v007-equality.ash",
        "first-stratum/valid/v008-mixed.ash",
        "recursion/valid/global-mutual.ash",
        "recursion/valid/local-mutual.ash",
        "first-stratum/valid/local-polymorphic-function.ash",
        "explicit-kinds/migration-explicit-inline-binder.ash",
        "explicit-kinds/ordinary-type-nominal.ash",
        "module-newtypes/nominal-observation.ash",
        "module-newtypes/private-hidden/entry.ash",
        "module-newtypes/transparent-facade/entry.ash",
        // Interfaces: relational determination & implications
        "relational-interfaces/linked-composite/entry.ash",
        "interface-implications/entry.ash",
        // Qualified values
        "value-usage/entry.ash",
        // Direct checked I32 machine numerics
        "machine-numerics/direct_checked_operands.ash",
        // Unreachable procedural transformer in same module remains valid
        "surface-macros/unused_private_transformer.ash",
    ];
    for relative in default_root_fixtures {
        assert_modular_matches_whole_and_stage0(relative, config_for(fixture_path(relative)));
    }

    // 2. Standard-library effect & interface-effect fixtures.
    let std_root_fixtures = [
        "interface-effects/typed_fixed_choice.ash",
        "interface-effects/determined_fixed_choice.ash",
        "interface-effects/bare_fixed_choice.ash",
        "interface-effects/nested_handler_syntax.ash",
        "interface-effects/closed_nested_fixed_choice.ash",
    ];
    for relative in std_root_fixtures {
        assert_modular_matches_whole_and_stage0(
            relative,
            RunConfiguration {
                entry: fixture_path(relative),
                roots: std_roots.clone(),
                cache_dir: None,
            },
        );
    }

    // 3. Checked numeric library fixtures (`@lib`).
    let lib_root_fixtures = [
        "machine-numerics/checked.ash",
        "machine-numerics/direct_checked.ash",
    ];
    for relative in lib_root_fixtures {
        assert_modular_matches_whole_and_stage0(
            relative,
            RunConfiguration {
                entry: fixture_path(relative),
                roots: lib_roots.clone(),
                cache_dir: None,
            },
        );
    }

    // 4. Higher-kinded interface with method type parameters (`method-parameters/linked-product`).
    {
        let dir = temp_test_dir("linked-product");
        let base = fixture_path("method-parameters/linked-product");
        write_module_file(
            &dir,
            "api.ash",
            &fs::read_to_string(base.join("interface.ash")).expect("read interface.ash"),
        );
        write_module_file(
            &dir,
            "carrier.ash",
            &fs::read_to_string(base.join("implementation.ash")).expect("read implementation.ash"),
        );
        let entry = write_module_file(
            &dir,
            "entry.ash",
            &fs::read_to_string(base.join("entry.ash")).expect("read entry.ash"),
        );
        assert_modular_matches_whole_and_stage0(
            "method-parameters/linked-product",
            config_for(entry),
        );
        let _ = fs::remove_dir_all(&dir);
    }

    // 5. Generic capture & projected requirements across module boundaries.
    for (tag, provider_file, entry_file) in [
        ("gc-data", "data_provider.ash", "data_entry.ash"),
        ("gc-newtype", "newtype_provider.ash", "newtype_entry.ash"),
        (
            "gc-projected",
            "projected_requirement_provider.ash",
            "projected_requirement_entry.ash",
        ),
        (
            "gc-summary-mirror",
            "summary_mirror_provider.ash",
            "summary_mirror_entry.ash",
        ),
    ] {
        let dir = temp_test_dir(tag);
        let base = fixture_path("generic-capture");
        write_module_file(
            &dir,
            "provider.ash",
            &fs::read_to_string(base.join(provider_file)).expect("read provider"),
        );
        let entry = write_module_file(
            &dir,
            "entry.ash",
            &fs::read_to_string(base.join(entry_file)).expect("read entry"),
        );
        assert_modular_matches_whole_and_stage0(tag, config_for(entry));
        let _ = fs::remove_dir_all(&dir);
    }

    // 6. Foreign callable & scoped foreign resource fixtures: compile equivalence + stage0 lowering.
    let assert_foreign_compile_and_stage0 = |label: &str, config: RunConfiguration| {
        let whole_foreign = compile_path(config.clone())
            .unwrap_or_else(|err| panic!("whole-program compile failed for {label}: {err:?}"));
        let modular_foreign = compile_path_verified_modular(config)
            .unwrap_or_else(|err| panic!("verified modular compile failed for {label}: {err:?}"));
        let (whole_effect, _) = whole_foreign
            .effect_build_input()
            .unwrap_or_else(|| panic!("whole foreign effect core for {label}"));
        let (modular_effect, _) = modular_foreign
            .effect_build_input()
            .unwrap_or_else(|| panic!("modular foreign effect core for {label}"));
        let whole_root_ty = &whole_effect
            .node(whole_effect.root())
            .expect("whole foreign root")
            .ty;
        let modular_root_ty = &modular_effect
            .node(modular_effect.root())
            .expect("modular foreign root")
            .ty;
        assert_eq!(
            modular_effect.registry().display_type(modular_root_ty),
            whole_effect.registry().display_type(whole_root_ty),
            "foreign entry root type mismatch for {label}"
        );
        let mut work = TypeWorkBudget::unbounded();
        stage0_lower_effect(modular_effect, &[], &mut work).unwrap_or_else(|err| {
            panic!("stage0::lower::lower_effect failed for {label}: {err:?}")
        });
    };
    {
        let dir = temp_test_dir("source-native-binding");
        let base = fixture_path("source-native");
        write_module_file(
            &dir,
            "native.ash",
            &fs::read_to_string(base.join("native.ash")).expect("read native.ash"),
        );
        write_module_file(
            &dir,
            "binding.ash",
            &fs::read_to_string(base.join("binding.ash")).expect("read binding.ash"),
        );
        let entry = write_module_file(
            &dir,
            "entry.ash",
            &fs::read_to_string(base.join("cases/binding.ash")).expect("read cases/binding.ash"),
        );
        assert_foreign_compile_and_stage0("source-native/cases/binding.ash", config_for(entry));
        let _ = fs::remove_dir_all(&dir);
    }
    for relative in [
        "value-usage/scoped_entry.ash",
        "value-usage/scoped_access_entry.ash",
        "value-usage/scoped_reader_entry.ash",
    ] {
        assert_foreign_compile_and_stage0(relative, config_for(fixture_path(relative)));
    }
}

#[test]
fn zero_producer_body_visits_for_direct_import_facade_and_intrinsic_forwarder() {
    let dir = temp_test_dir("zero-visits");
    let _producer_path = write_module_file(
        &dir,
        "producer.ash",
        r#"
import @builtin.integer as Integer

pub add_pair : (Int, Int) -> Int
add_pair pair = Integer.add pair

pub triple_plus_one : Int -> Int
triple_plus_one n = add_pair (add_pair (n, n), add_pair (n, 1))
"#,
    );
    let _facade_path = write_module_file(
        &dir,
        "facade.ash",
        r#"
pub import producer (add_pair, triple_plus_one)
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import producer as Direct
import facade as Facade

main : Unit -> Int
main () = Direct.add_pair (Facade.add_pair (10, 20), Facade.triple_plus_one 4) + 2
"#,
    );

    let (snapshots, entry_id) =
        check_path_modules_for_test(config_for(entry_path)).expect("check temp module graph");

    let producer_id = snapshots
        .iter()
        .find(|s| matches!(s.canonical_id, CanonicalModuleId::CanonicalPath(ref p) if p.ends_with("producer.ash")))
        .expect("producer snapshot")
        .module;
    let facade_id = snapshots
        .iter()
        .find(|s| matches!(s.canonical_id, CanonicalModuleId::CanonicalPath(ref p) if p.ends_with("facade.ash")))
        .expect("facade snapshot")
        .module;
    let prelude_id = snapshots
        .iter()
        .find(|s| matches!(s.canonical_id, CanonicalModuleId::Prelude))
        .expect("prelude snapshot")
        .module;

    // Phase 1: Verify producer and its dependencies once (outside instrumentation).
    let mut verified_modules: Vec<VerifiedEffectModule> = Vec::new();
    let mut by_id: HashMap<ModuleId, usize> = HashMap::new();
    for snapshot in &snapshots {
        if snapshot.module == facade_id || snapshot.module == entry_id {
            continue;
        }
        let lookup: HashMap<ModuleId, &VerifiedEffectModule> = by_id
            .iter()
            .map(|(&id, &idx)| (id, &verified_modules[idx]))
            .collect();
        let verified =
            verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                .expect("verify upstream producer module");
        by_id.insert(snapshot.module, verified_modules.len());
        verified_modules.push(verified);
    }

    // Verify producer published the DirectIntrinsicAlias for `add_pair` and
    // verify provenance changes do NOT affect `semantic_hash`.
    let producer_summary = verified_modules[by_id[&producer_id]].summary();
    assert!(
        producer_summary
            .direct_intrinsic_aliases()
            .iter()
            .any(|alias| alias.operation == DirectIntrinsicOp::Integer(Primitive::Add)),
        "producer should publish verified DirectIntrinsicAlias for add_pair"
    );
    let original_hash = producer_summary.semantic_hash();
    let mutated_prov = producer_summary.mutate_for_test(false, |m| {
        m.provenance.entries.push((
            ProvenanceKey::Module,
            DeclarationProvenance::new(
                CanonicalModuleId::Builtin("synthetic.provenance.only".to_owned()),
                "synthetic.ash",
                1,
                1,
                1,
                2,
                ByteRange::new(0, 1).expect("valid byte range"),
            )
            .expect("valid provenance"),
        ));
    });
    assert_eq!(
        mutated_prov.compute_semantic_hash(),
        original_hash,
        "provenance-only changes must not change semantic_hash"
    );
    assert!(
        mutated_prov.verify_semantic_hash(),
        "provenance mutation must preserve semantic hash verification"
    );

    // Phase 2: Under instrumentation, verify facade + entry (receiving only
    // VerifiedModuleSummary) and fast-path link all modules.
    let (linked, visits) = with_body_visit_tracking(|| {
        for target_id in [facade_id, entry_id] {
            let snapshot = snapshots
                .iter()
                .find(|s| s.module == target_id)
                .expect("target snapshot");
            let lookup: HashMap<ModuleId, &VerifiedEffectModule> = by_id
                .iter()
                .map(|(&id, &idx)| (id, &verified_modules[idx]))
                .collect();
            let verified =
                verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                    .expect("verify facade/entry against producer summary only");
            by_id.insert(snapshot.module, verified_modules.len());
            verified_modules.push(verified);
        }
        let ordered_refs: Vec<&VerifiedEffectModule> = snapshots
            .iter()
            .map(|s| &verified_modules[by_id[&s.module]])
            .collect();
        link_verified_effect_modules(&ordered_refs, entry_id)
            .expect("fast-path link should succeed")
    });

    // Zero visits to producer or @ash.prelude bodies during importer verification + linking!
    assert_eq!(
        visits.whole_program_execution_metadata_nodes(),
        0,
        "fast-path linking must never invoke whole-program execution_metadata"
    );
    let producer_visits = visits.get(&producer_id).copied().unwrap_or_default();
    assert_eq!(
        producer_visits.total(),
        0,
        "producer body must never be visited during importer verification or fast-path linking: {producer_visits:?}"
    );
    let prelude_visits = visits.get(&prelude_id).copied().unwrap_or_default();
    assert_eq!(
        prelude_visits.total(),
        0,
        "prelude body must never be visited during importer verification or fast-path linking: {prelude_visits:?}"
    );
    // Sanity check: entry itself WAS visited once during its own producer verification.
    let entry_visits = visits.get(&entry_id).copied().unwrap_or_default();
    assert!(
        entry_visits.core_validation_nodes > 0,
        "entry should have been validated during phase 2"
    );

    // Confirm body-free DirectIntrinsicAlias lowered calls in the fast-path program.
    let shared_linked = linked.shared();
    let lowered_count = (0..linked.node_count())
        .filter(|&i| {
            linked
                .node_id_at(u32::try_from(i).expect("node index fits u32"))
                .and_then(|id| shared_linked.lowered_integer_call(id))
                .is_some()
        })
        .count();
    assert!(
        lowered_count >= 3,
        "expected lowered integer calls for direct import, facade re-export, and prelude `+`, got {lowered_count}"
    );

    // Confirm Core evaluator produces exact result: (10 + 20) + (4 + 4 + 4 + 1) + 2 = 45.
    let eval = evaluate_effect(&linked).expect("evaluate fast-path linked program");
    assert_eq!(eval.value.to_string(), "45");

    // Confirm stage0 standalone lowering accepts the fast-path ValidatedEffectProgram.
    let mut work = TypeWorkBudget::default();
    stage0_lower_effect(&linked, &[], &mut work)
        .expect("stage0::lower::lower_effect should accept fast-path linked program");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_forged_summary_wrong_scheme_premise_mismatch_and_usage_modifier() {
    let dir = temp_test_dir("forged-summary");
    let _provider_path = write_module_file(
        &dir,
        "provider.ash",
        r#"
pub linear type Token = Token(Int)

pub make_token : Int -> Token
make_token n = Token(n)

pub consume_token : Token -> Int
consume_token t = match t {
    Token(n) => n
}

pub inc : Int -> Int
inc x = x + 1
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import provider as P

main : Unit -> Int
main () = P.inc (P.consume_token (P.make_token 7))
"#,
    );

    let (snapshots, entry_id) =
        check_path_modules_for_test(config_for(entry_path)).expect("check graph");
    let mut verified_modules: Vec<VerifiedEffectModule> = Vec::new();
    let mut by_id: HashMap<ModuleId, usize> = HashMap::new();
    for snapshot in &snapshots {
        let lookup: HashMap<ModuleId, &VerifiedEffectModule> = by_id
            .iter()
            .map(|(&id, &idx)| (id, &verified_modules[idx]))
            .collect();
        let verified =
            verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                .expect("verify graph");
        by_id.insert(snapshot.module, verified_modules.len());
        verified_modules.push(verified);
    }

    let provider_idx = verified_modules
        .iter()
        .position(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("provider.ash")))
        .expect("provider module");
    let provider_id = verified_modules[provider_idx].summary().module_id();
    let entry_idx = verified_modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry module");

    // 1. Mutate callable scheme WITHOUT rehashing -> TamperedSummary at link validation.
    let tampered_summary = Arc::new(verified_modules[provider_idx].summary().mutate_for_test(
        false,
        |m| {
            for def in &mut m.definitions {
                if def.spelling == "inc" {
                    def.scheme.value_type = Type::Bool;
                    def.core_type = Type::Bool;
                }
            }
        },
    ));
    let original_provider_summary = Arc::clone(verified_modules[provider_idx].summary());
    verified_modules[provider_idx].with_forged_summary_for_test(tampered_summary);
    let srefs = summary_refs(&verified_modules);
    let err = validate_verified_link(&srefs, entry_id, CoreDialectKind::Effect)
        .expect_err("un-rehashed tampered summary must fail link validation");
    assert_eq!(err.reason(), LinkValidationReason::TamperedSummary);

    // 2. Rehash mutated callable scheme -> PremiseMismatch at link validation
    //    AND NodeType error at importer producer validation!
    let rehashed_wrong_scheme = Arc::new(original_provider_summary.mutate_for_test(true, |m| {
        for def in &mut m.definitions {
            if def.spelling == "inc" {
                def.scheme.value_type = Type::Bool;
                def.core_type = Type::Bool;
            }
        }
    }));
    verified_modules[provider_idx].with_forged_summary_for_test(Arc::clone(&rehashed_wrong_scheme));
    let srefs = summary_refs(&verified_modules);
    let err = validate_verified_link(&srefs, entry_id, CoreDialectKind::Effect)
        .expect_err("rehashed summary with changed scheme must fail premise match at link");
    assert_eq!(err.reason(), LinkValidationReason::PremiseMismatch);

    // Pass the rehashed forged summary directly into entry's producer validation.
    let entry_snapshot = snapshots
        .iter()
        .find(|s| s.module == entry_id)
        .expect("entry snapshot");
    let entry_deps: Vec<&VerifiedModuleSummary> = entry_snapshot
        .checked
        .direct_dependencies()
        .iter()
        .map(|dep| {
            if dep.target() == provider_id {
                rehashed_wrong_scheme.as_ref()
            } else {
                verified_modules
                    .iter()
                    .find(|m| m.summary().module_id() == dep.target())
                    .expect("dep verified")
                    .summary()
                    .as_ref()
            }
        })
        .collect();
    let err = validate_effect_module(
        &entry_snapshot.checked,
        entry_snapshot.canonical_id.clone(),
        &entry_snapshot.source,
        &entry_deps,
    )
    .expect_err("forged callable scheme must be rejected by importer Core validation");
    assert_eq!(err.reason(), ValidationReason::NodeType);

    // 3. Alter nominal usage modifier (`linear` -> `Unrestricted`) in provider summary
    //    and pass to importer Core validation -> rejected with ValidationReason::Registry!
    let forged_usage = Arc::new(original_provider_summary.mutate_for_test(true, |m| {
        for nom in &mut m.nominals {
            if nom.usage == ValueUsage::Linear {
                nom.usage = ValueUsage::Unrestricted;
            }
        }
    }));
    let entry_deps_usage: Vec<&VerifiedModuleSummary> = entry_snapshot
        .checked
        .direct_dependencies()
        .iter()
        .map(|dep| {
            if dep.target() == provider_id {
                forged_usage.as_ref()
            } else {
                verified_modules
                    .iter()
                    .find(|m| m.summary().module_id() == dep.target())
                    .expect("dep verified")
                    .summary()
                    .as_ref()
            }
        })
        .collect();
    let err = validate_effect_module(
        &entry_snapshot.checked,
        entry_snapshot.canonical_id.clone(),
        &entry_snapshot.source,
        &entry_deps_usage,
    )
    .expect_err("forged nominal usage modifier must be rejected by importer Core validation");
    assert_eq!(err.reason(), ValidationReason::Registry);

    // 4. Restore provider, mutate entry's recorded premise fingerprint -> PremiseMismatch.
    verified_modules[provider_idx].with_forged_summary_for_test(original_provider_summary);
    let forged_entry_premise = Arc::new(verified_modules[entry_idx].summary().mutate_for_test(
        true,
        |m| {
            for premise in &mut m.premises {
                if premise.module_id == provider_id {
                    premise.semantic_fingerprint[0] ^= 0xff;
                }
            }
        },
    ));
    verified_modules[entry_idx].with_forged_summary_for_test(forged_entry_premise);
    let srefs = summary_refs(&verified_modules);
    let err = validate_verified_link(&srefs, entry_id, CoreDialectKind::Effect)
        .expect_err("mismatched imported premise must fail link validation");
    assert_eq!(err.reason(), LinkValidationReason::PremiseMismatch);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_broken_impl_authorization_route_rejected_at_link_validation() {
    let dir = temp_test_dir("broken-impl-route");
    let _iface_path = write_module_file(
        &dir,
        "iface.ash",
        r#"
pub interface Score<A> {
    score : A -> Int
}
"#,
    );
    let _impl_path = write_module_file(
        &dir,
        "impls.ash",
        r#"
pub import iface (Score, score)

pub type Boxed = Boxed(Int)

pub impl Score<Boxed> {
    score value = match value {
        Boxed(n) => n
    }
}
"#,
    );
    let _facade_path = write_module_file(
        &dir,
        "facade.ash",
        r#"
pub import iface (Score, score)
pub import impls (Boxed, impl Score)
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import facade (Boxed, score, impl Score)

main : Unit -> Int
main () = score (Boxed(99))
"#,
    );

    let (mut verified_modules, entry_id) =
        verify_path_modules_for_test(config_for(entry_path)).expect("verify impl facade graph");

    // Sanity check: unmodified link validation succeeds.
    let srefs = summary_refs(&verified_modules);
    validate_verified_link(&srefs, entry_id, CoreDialectKind::Effect)
        .expect("unmodified impl facade should link");

    let facade_idx = verified_modules
        .iter()
        .position(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("facade.ash")))
        .expect("facade module");
    let facade_id = verified_modules[facade_idx].summary().module_id();
    let entry_idx = verified_modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry module");

    // Forge facade's available implementation authorization route to claim Local
    // (claiming facade itself owns an implementation actually owned by `impls`).
    let forged_facade = Arc::new(verified_modules[facade_idx].summary().mutate_for_test(
        true,
        |m| {
            for avail in &mut m.available_implementations {
                *avail = AvailableImplementation::local(avail.id());
            }
        },
    ));
    let new_facade_hash = forged_facade.semantic_hash();
    verified_modules[facade_idx].with_forged_summary_for_test(forged_facade);
    // Update entry's premise hash so link validation reaches the impl-route check.
    let updated_entry = Arc::new(verified_modules[entry_idx].summary().mutate_for_test(
        true,
        |m| {
            for premise in &mut m.premises {
                if premise.module_id == facade_id {
                    premise.semantic_fingerprint = new_facade_hash;
                }
            }
        },
    ));
    verified_modules[entry_idx].with_forged_summary_for_test(updated_entry);

    let srefs = summary_refs(&verified_modules);
    let err = validate_verified_link(&srefs, entry_id, CoreDialectKind::Effect)
        .expect_err("forged ImplId authorization route must be rejected at link validation");
    assert_eq!(
        err.reason(),
        LinkValidationReason::InvalidImplementationRoute
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_runtime_reachable_compiler_syntax_host_rejected_without_visiting_producer_body() {
    let dir = temp_test_dir("compiler-host");
    let _host_mod_path = write_module_file(
        &dir,
        "host_mod.ash",
        r#"
import @builtin.compiler.syntax as Syntax

pub safe_helper : Int -> Int
safe_helper n = n + 10

pub unsafe_host : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
unsafe_host input = {
    let origin = Syntax.invocation_origin(input)
    Syntax.Rejected(Syntax.MacroDiagnostic("host op", origin, Syntax.NoOrigins))
}

pub call_unsafe_indirect : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}
call_unsafe_indirect input = unsafe_host input
"#,
    );
    let safe_entry_path = write_module_file(
        &dir,
        "safe_entry.ash",
        r#"
import host_mod as H

main : Unit -> Int
main () = H.safe_helper 32
"#,
    );
    let unsafe_entry_path = write_module_file(
        &dir,
        "unsafe_entry.ash",
        r#"
import host_mod as H
import @builtin.compiler.syntax as Syntax

main : Unit -> (Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops})
main () = H.call_unsafe_indirect
"#,
    );

    // 1. Safe entry: unreachable host definitions in `host_mod` remain allowed,
    //    and fast-path linking visits 0 nodes of `host_mod`.
    let safe_config = config_for(safe_entry_path);
    let (safe_modules, safe_entry_id) =
        verify_path_modules_for_test(safe_config.clone()).expect("verify safe entry");
    let safe_host_mod = safe_modules
        .iter()
        .find(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("host_mod.ash")))
        .expect("host_mod verified");
    let safe_host_id = safe_host_mod.summary().module_id();
    let safe_helper_fact = safe_host_mod
        .summary()
        .definitions()
        .iter()
        .find(|d| d.spelling == "safe_helper")
        .expect("safe_helper fact");
    let unsafe_host_fact = safe_host_mod
        .summary()
        .definitions()
        .iter()
        .find(|d| d.spelling == "unsafe_host")
        .expect("unsafe_host fact");
    let indirect_fact = safe_host_mod
        .summary()
        .definitions()
        .iter()
        .find(|d| d.spelling == "call_unsafe_indirect")
        .expect("call_unsafe_indirect fact");
    assert!(
        safe_helper_fact.runtime_safe,
        "safe_helper must be runtime_safe"
    );
    assert!(
        !unsafe_host_fact.runtime_safe,
        "unsafe_host must be marked !runtime_safe"
    );
    assert!(
        !indirect_fact.runtime_safe,
        "call_unsafe_indirect must inherit !runtime_safe transitively"
    );

    let (safe_linked, safe_visits) = with_body_visit_tracking(|| {
        let refs: Vec<&VerifiedEffectModule> = safe_modules.iter().collect();
        link_verified_effect_modules(&refs, safe_entry_id)
            .expect("safe entry should link even when host_mod defines unused host ops")
    });
    assert_eq!(
        safe_visits.whole_program_execution_metadata_nodes(),
        0,
        "safe fast-path link must never invoke whole-program execution_metadata"
    );
    assert_eq!(
        safe_visits
            .get(&safe_host_id)
            .copied()
            .unwrap_or_default()
            .total(),
        0,
        "safe link must not visit host_mod body"
    );
    let syntax_requests = safe_linked
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                &node.kind,
                crate::core::effect::EffectExprKind::Operation(
                    crate::core::effect::EffectOperation::Request(req)
                ) if req.effect().effect().module().is_builtin_compiler_syntax()
            )
        })
        .count();
    assert_eq!(
        syntax_requests, 0,
        "compacted safe_linked must contain zero @builtin.compiler.syntax Request nodes"
    );
    let eval = evaluate_effect(&safe_linked).expect("evaluate safe entry");
    assert_eq!(eval.value.to_string(), "42");

    let cached_config = safe_config.with_cache_dir(dir.join("cache"));
    let (cold, cold_visits) = with_body_visit_tracking(|| compile_path(cached_config.clone()));
    assert_eq!(execute(&cold.unwrap()).unwrap().value_display(), "42");
    assert!(cold_visits.runtime_reachability_nodes() > 0);

    let mut warm_stats = crate::driver::IncrementalCacheStats::default();
    let (warm, warm_visits) = with_body_visit_tracking(|| {
        crate::driver::incremental_cache::compile_path_incremental_with_stats(
            cached_config,
            crate::driver::ProvenanceRetention::Retain,
            None,
            Some(&mut warm_stats),
            None,
        )
    });
    assert_eq!(execute(&warm.unwrap()).unwrap().value_display(), "42");
    assert_eq!(warm_stats.cache_misses, 0);
    assert_eq!(warm_visits.runtime_reachability_nodes(), 0);
    crate::build::stage0_lower_effect(
        &safe_linked,
        &[],
        &mut crate::types::TypeWorkBudget::unbounded(),
    )
    .expect("compacted safe_linked must pass stage0_lower_effect");

    // 2. Unsafe entry: reaches `call_unsafe_indirect` -> rejected at fast-path
    //    link using summary reachability flags with 0 producer body visits!
    let (mut unsafe_modules, unsafe_entry_id) =
        verify_path_modules_for_test(config_for(unsafe_entry_path))
            .expect("producer verification of unsafe entry modules should succeed");
    let unsafe_host_idx = unsafe_modules
        .iter()
        .position(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("host_mod.ash")))
        .expect("host_mod");
    let unsafe_host_id = unsafe_modules[unsafe_host_idx].summary().module_id();

    let (link_result, unsafe_visits) = with_body_visit_tracking(|| {
        let refs: Vec<&VerifiedEffectModule> = unsafe_modules.iter().collect();
        link_verified_effect_modules(&refs, unsafe_entry_id)
    });
    let err = link_result
        .expect_err("runtime-reachable @builtin.compiler.syntax host call must fail link");
    assert_eq!(
        err.reason(),
        LinkValidationReason::RuntimeCompilerHostReachable
    );
    assert_eq!(
        unsafe_visits.whole_program_execution_metadata_nodes(),
        0,
        "host-reachability rejection must not invoke whole-program execution_metadata"
    );
    assert_eq!(
        unsafe_visits
            .get(&unsafe_host_id)
            .copied()
            .unwrap_or_default()
            .total(),
        0,
        "host-reachability rejection must use summary flags without visiting host_mod body"
    );

    // 3. Forged `runtime_safe: true` on intermediate caller `call_unsafe_indirect`
    //    in a rehashed summary must still be rejected transitively via `unsafe_host`.
    let forged_host_summary = Arc::new(unsafe_modules[unsafe_host_idx].summary().mutate_for_test(
        true,
        |m| {
            let indirect = m
                .definitions
                .iter_mut()
                .find(|d| d.spelling == "call_unsafe_indirect")
                .expect("call_unsafe_indirect");
            indirect.runtime_safe = true;
        },
    ));
    let forged_hash = forged_host_summary.semantic_hash();
    unsafe_modules[unsafe_host_idx].with_forged_summary_for_test(forged_host_summary);
    // Update entry's imported premise hash so the link reaches transitive reachability.
    let unsafe_entry_idx = unsafe_modules
        .iter()
        .position(|m| m.summary().module_id() == unsafe_entry_id)
        .expect("entry");
    let rehashed_entry = Arc::new(unsafe_modules[unsafe_entry_idx].summary().mutate_for_test(
        true,
        |m| {
            for premise in &mut m.premises {
                if premise.module_id == unsafe_host_id {
                    premise.semantic_fingerprint = forged_hash;
                }
            }
        },
    ));
    unsafe_modules[unsafe_entry_idx].with_forged_summary_for_test(rehashed_entry);
    let refs: Vec<&VerifiedEffectModule> = unsafe_modules.iter().collect();
    let err = link_verified_effect_modules(&refs, unsafe_entry_id)
        .expect_err("forged runtime_safe on intermediate caller must still fail transitively");
    assert_eq!(
        err.reason(),
        LinkValidationReason::RuntimeCompilerHostReachable
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_false_direct_intrinsic_alias_and_external_definition_mismatch() {
    let dir = temp_test_dir("producer-negative");
    let _producer_path = write_module_file(
        &dir,
        "producer.ash",
        r#"
pub not_an_intrinsic : (Int, Int) -> Int
not_an_intrinsic (x, y) = x
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import producer as P

main : Unit -> Int
main () = P.not_an_intrinsic (1, 2)
"#,
    );

    let (snapshots, entry_id) =
        check_path_modules_for_test(config_for(entry_path)).expect("check graph");
    let producer_snapshot = snapshots
        .iter()
        .find(|s| matches!(s.canonical_id, CanonicalModuleId::CanonicalPath(ref p) if p.ends_with("producer.ash")))
        .expect("producer snapshot");

    // Verify all dependencies of producer first.
    let mut verified_modules: Vec<VerifiedEffectModule> = Vec::new();
    let mut by_id: HashMap<ModuleId, usize> = HashMap::new();
    for snapshot in &snapshots {
        if snapshot.module == producer_snapshot.module || snapshot.module == entry_id {
            continue;
        }
        let lookup: HashMap<ModuleId, &VerifiedEffectModule> = by_id
            .iter()
            .map(|(&id, &idx)| (id, &verified_modules[idx]))
            .collect();
        let verified =
            verify_snapshot_effect(snapshot, &lookup, ProducerValidationOptions::default())
                .expect("verify upstream");
        by_id.insert(snapshot.module, verified_modules.len());
        verified_modules.push(verified);
    }

    // 1. False DirectIntrinsicAlias claim rejected at producer verification.
    let not_intrinsic_binder = producer_snapshot
        .checked
        .exports()
        .term("not_an_intrinsic")
        .expect("not_an_intrinsic export")
        .binder;
    let false_claim = DirectIntrinsicAlias {
        binder: not_intrinsic_binder,
        defining_module: producer_snapshot.canonical_id.clone(),
        operation: DirectIntrinsicOp::Integer(Primitive::Add),
    };
    let lookup: HashMap<ModuleId, &VerifiedEffectModule> = by_id
        .iter()
        .map(|(&id, &idx)| (id, &verified_modules[idx]))
        .collect();
    let err = verify_snapshot_effect(
        producer_snapshot,
        &lookup,
        ProducerValidationOptions {
            extra_external_definitions: &[],
            claimed_direct_intrinsics: Some(&[false_claim]),
        },
    )
    .expect_err("false DirectIntrinsicAlias claim must fail producer validation");
    assert_eq!(err.reason(), ValidationReason::Registry);

    // 2. Verify producer legitimately, then inject conflicting `extra_external_definitions`
    //    while producer's summary already exports `not_an_intrinsic` -> rejected with Registry.
    let producer_verified = verify_snapshot_effect(
        producer_snapshot,
        &lookup,
        ProducerValidationOptions::default(),
    )
    .expect("legitimate producer verification");
    let producer_idx = verified_modules.len();
    by_id.insert(producer_snapshot.module, producer_idx);
    verified_modules.push(producer_verified);

    let entry_snapshot = snapshots
        .iter()
        .find(|s| s.module == entry_id)
        .expect("entry snapshot");
    let wrong_external_def = ExternalVerifiedDefinition {
        source_scheme: None,
        index_free_parameters: Box::new([]),
        binder: BinderId::Resolved {
            module: producer_snapshot.module,
            local: match not_intrinsic_binder {
                BinderId::Resolved { local, .. } => local,
                BinderId::Generated(_) => panic!("expected resolved binder"),
            },
        },
        defining_module: producer_snapshot.canonical_id.clone(),
        core_type: Type::Function(
            Box::new(Type::Tuple(Box::new([Type::Int, Type::Int]))),
            Box::new(Type::Bool),
        ),
        runtime_safe: true,
        direct_intrinsic: None,
    };
    let wrong_row_def = ExternalVerifiedDefinition {
        source_scheme: None,
        index_free_parameters: Box::new([]),
        binder: wrong_external_def.binder,
        defining_module: producer_snapshot.canonical_id.clone(),
        core_type: Type::EffectfulFunction(
            Box::new(Type::Tuple(Box::new([Type::Int, Type::Int]))),
            Box::new(crate::types::ComputationType::new(
                Type::Int,
                crate::types::EffectRow::closed(Box::new([crate::types::EffectInstance::new(
                    crate::types::EffectId::new(producer_snapshot.module, 0),
                    Box::new([]),
                )])),
            )),
        ),
        runtime_safe: true,
        direct_intrinsic: None,
    };
    let lookup_with_producer: HashMap<ModuleId, &VerifiedEffectModule> = by_id
        .iter()
        .map(|(&id, &idx)| (id, &verified_modules[idx]))
        .collect();
    let err = verify_snapshot_effect(
        entry_snapshot,
        &lookup_with_producer,
        ProducerValidationOptions {
            extra_external_definitions: std::slice::from_ref(&wrong_external_def),
            claimed_direct_intrinsics: None,
        },
    )
    .expect_err("conflicting extra_external_definitions override must fail closed");
    assert_eq!(err.reason(), ValidationReason::Registry);

    let conflicting_flag_def = ExternalVerifiedDefinition {
        source_scheme: None,
        index_free_parameters: Box::new([]),
        binder: wrong_external_def.binder,
        defining_module: producer_snapshot.canonical_id.clone(),
        core_type: Type::Function(
            Box::new(Type::Tuple(Box::new([Type::Int, Type::Int]))),
            Box::new(Type::Int),
        ),
        runtime_safe: false,
        direct_intrinsic: None,
    };
    let err = verify_snapshot_effect(
        entry_snapshot,
        &lookup_with_producer,
        ProducerValidationOptions {
            extra_external_definitions: &[conflicting_flag_def],
            claimed_direct_intrinsics: None,
        },
    )
    .expect_err("conflicting extra_external_definitions runtime_safe must fail closed");
    assert_eq!(err.reason(), ValidationReason::Registry);

    // 3. Standalone external verified definition mismatch (when the binder is supplied
    //    only via `extra_external_definitions`, as for standalone native callables):
    //    both type mismatch and effect-row mismatch must fail Core validation with NodeType.
    let stripped_producer = Arc::new(verified_modules[producer_idx].summary().mutate_for_test(
        true,
        |m| {
            m.definitions.clear();
        },
    ));
    let mut deps_without_producer_def: Vec<&VerifiedModuleSummary> = Vec::new();
    let mut seen_dep = std::collections::HashSet::new();
    for dep in entry_snapshot.checked.direct_dependencies() {
        if !seen_dep.insert(dep.target()) {
            continue;
        }
        if dep.target() == producer_snapshot.module {
            deps_without_producer_def.push(stripped_producer.as_ref());
        } else {
            deps_without_producer_def.push(lookup_with_producer[&dep.target()].summary().as_ref());
        }
    }

    let err = crate::core::validate::validate_effect_module_with_options(
        &entry_snapshot.checked,
        entry_snapshot.canonical_id.clone(),
        &entry_snapshot.source,
        &deps_without_producer_def,
        ProducerValidationOptions {
            extra_external_definitions: &[wrong_external_def],
            claimed_direct_intrinsics: None,
        },
    )
    .expect_err(
        "mismatched standalone external verified definition type must fail Core validation",
    );
    assert_eq!(err.reason(), ValidationReason::NodeType);

    let err = crate::core::validate::validate_effect_module_with_options(
        &entry_snapshot.checked,
        entry_snapshot.canonical_id.clone(),
        &entry_snapshot.source,
        &deps_without_producer_def,
        ProducerValidationOptions {
            extra_external_definitions: &[wrong_row_def],
            claimed_direct_intrinsics: None,
        },
    )
    .expect_err(
        "mismatched standalone external verified definition effect row must fail Core validation",
    );
    assert_eq!(err.reason(), ValidationReason::NodeType);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_dialect_producer_validation_and_fast_path_link() {
    let dir = temp_test_dir("pure-dialect");
    let _helper_path = write_module_file(
        &dir,
        "helper.ash",
        r#"
pub double : Int -> Int
double x = x + x
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import helper as H

main : Unit -> Int
main () = H.double 21
"#,
    );

    let (snapshots, entry_id) =
        check_path_pure_modules_for_test(config_for(entry_path)).expect("check pure graph");
    let mut verified_pure: Vec<VerifiedPureModule> = Vec::new();
    let mut by_id: HashMap<ModuleId, usize> = HashMap::new();
    for snapshot in &snapshots {
        let deps: Vec<&VerifiedModuleSummary> = snapshot
            .checked
            .direct_dependencies()
            .iter()
            .map(|dep| verified_pure[by_id[&dep.target()]].summary().as_ref())
            .collect();
        let verified = validate_pure_module(
            &snapshot.checked,
            snapshot.canonical_id.clone(),
            &snapshot.source,
            &deps,
        )
        .expect("validate pure module");
        by_id.insert(snapshot.module, verified_pure.len());
        verified_pure.push(verified);
    }

    let refs: Vec<&VerifiedPureModule> = verified_pure.iter().collect();
    let linked = link_verified_pure_modules(&refs, entry_id).expect("link verified pure modules");
    let eval = evaluate(&linked).expect("evaluate fast-path Pure program");
    assert_eq!(eval.value.to_string(), "42");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_incoherent_implementations_including_determination_positions() {
    let dir = temp_test_dir("incoherent-impls");
    let _iface_path = write_module_file(
        &dir,
        "iface.ash",
        r#"
pub interface Score<X, Y> {
    score : (X, Y) -> Int
}

pub interface Convert<X, Y, Out> where (X, Y) -> Out {
    convert : (X, Y) -> Out
}

pub impl<B> Score<Int, B> {
    score _ = 1
}

pub impl<B> Convert<Int, B, String> {
    convert _ = "a"
}

pub touch_a : Unit -> Int
touch_a () = 1
"#,
    );
    let _impl_b_path = write_module_file(
        &dir,
        "impl_b.ash",
        r#"
import iface (Score, score, Convert, convert)

pub type Tag = Tag

pub impl<A> Score<A, Tag> {
    score _ = 2
}

pub impl<A> Convert<A, Tag, Bool> {
    convert _ = true
}

pub touch_b : Unit -> Int
touch_b () = 2
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import iface (touch_a)
import impl_b (touch_b)

main : Unit -> Int
main () = touch_a () + touch_b ()
"#,
    );

    let (modules, entry_id) =
        verify_path_modules_for_test(config_for(entry_path)).expect("verify modules");
    let mod_a = modules
        .iter()
        .find(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("iface.ash")))
        .expect("iface");
    let mod_b = modules
        .iter()
        .find(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("impl_b.ash")))
        .expect("impl_b");
    let score_iface = mod_a
        .summary()
        .interfaces()
        .iter()
        .find(|i| i.methods.iter().any(|m| m.spelling == "score"))
        .expect("Score")
        .id;
    let convert_iface = mod_a
        .summary()
        .interfaces()
        .iter()
        .find(|i| i.methods.iter().any(|m| m.spelling == "convert"))
        .expect("Convert")
        .id;

    let score_a = mod_a
        .summary()
        .implementations()
        .iter()
        .find(|imp| imp.interface == score_iface && imp.is_local)
        .expect("Score<A> in iface");
    let score_b = mod_b
        .summary()
        .implementations()
        .iter()
        .find(|imp| imp.interface == score_iface && imp.is_local)
        .expect("Score<Tag> in impl_b");
    let convert_a = mod_a
        .summary()
        .implementations()
        .iter()
        .find(|imp| imp.interface == convert_iface && imp.is_local)
        .expect("Convert<A, String> in iface");
    let convert_b = mod_b
        .summary()
        .implementations()
        .iter()
        .find(|imp| imp.interface == convert_iface && imp.is_local)
        .expect("Convert<Tag, Bool> in impl_b");

    let entry_idx = modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry idx");
    let auth_to = |target_mod: ModuleId| {
        let route = modules[entry_idx]
            .summary()
            .direct_dependencies()
            .iter()
            .find(|dep| dep.target() == target_mod)
            .expect("direct dependency route");
        let mut cw = crate::interface::InterfaceConstraintBudget::with_limit(usize::MAX);
        crate::resolved::ImplementationAuthorization::prepend(
            entry_id,
            target_mod,
            route.import_span(),
            &crate::resolved::ImplementationAuthorization::local(),
            &mut cw,
        )
        .expect("prepend route hop")
    };

    // 1. Plain overlapping heads across modules (`Score<Int>` vs `Score<Int>`).
    let entry_with_score_overlap =
        Arc::new(modules[entry_idx].summary().mutate_for_test(true, |m| {
            m.available_implementations
                .push(crate::resolved::AvailableImplementation::imported(
                    score_a.id,
                    auth_to(mod_a.summary().module_id()),
                ));
            m.available_implementations
                .push(crate::resolved::AvailableImplementation::imported(
                    score_b.id,
                    auth_to(mod_b.summary().module_id()),
                ));
        }));
    let summaries_overlap: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if i == entry_idx {
                entry_with_score_overlap.as_ref()
            } else {
                m.summary().as_ref()
            }
        })
        .collect();
    let err = validate_verified_link(&summaries_overlap, entry_id, CoreDialectKind::Effect)
        .expect_err("overlapping Score<Int> implementations must fail link validation");
    assert_eq!(
        err.reason(),
        LinkValidationReason::IncoherentImplementations
    );

    // 2. Determination-key overlap (`Convert<Int, String>` vs `Convert<Int, Bool>` under `where A -> B`).
    //    Full heads differ (`String` vs `Bool`), but determination key `[A]` overlaps on `Int`!
    let entry_with_det_overlap =
        Arc::new(modules[entry_idx].summary().mutate_for_test(true, |m| {
            m.available_implementations
                .push(crate::resolved::AvailableImplementation::imported(
                    convert_a.id,
                    auth_to(mod_a.summary().module_id()),
                ));
            m.available_implementations
                .push(crate::resolved::AvailableImplementation::imported(
                    convert_b.id,
                    auth_to(mod_b.summary().module_id()),
                ));
        }));
    let summaries_det: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if i == entry_idx {
                entry_with_det_overlap.as_ref()
            } else {
                m.summary().as_ref()
            }
        })
        .collect();
    let err = validate_verified_link(&summaries_det, entry_id, CoreDialectKind::Effect).expect_err(
        "determination-key overlapping Convert<Int, String> / Convert<Int, Bool> must fail",
    );
    assert_eq!(
        err.reason(),
        LinkValidationReason::IncoherentImplementations
    );

    // 3. Public `summary.implementations()` overlap even when omitted from `available_implementations`.
    let mut tw = crate::types::TypeWorkBudget::unbounded();
    let entry_with_pub_overlap =
        Arc::new(modules[entry_idx].summary().mutate_for_test(true, |m| {
            m.implementations
                .push(crate::core::verified_module::VerifiedImplementationFact {
                    id: convert_a.id,
                    interface: convert_a.interface,
                    application: convert_a.application.clone_with_budget(&mut tw).unwrap(),
                    head_parameters: convert_a.head_parameters.clone(),
                    prerequisites: Box::new([]),
                    methods: Box::new([]),
                    authorization: auth_to(mod_a.summary().module_id()),
                    is_local: false,
                    is_public: true,
                });
            m.implementations
                .push(crate::core::verified_module::VerifiedImplementationFact {
                    id: convert_b.id,
                    interface: convert_b.interface,
                    application: convert_b.application.clone_with_budget(&mut tw).unwrap(),
                    head_parameters: convert_b.head_parameters.clone(),
                    prerequisites: Box::new([]),
                    methods: Box::new([]),
                    authorization: auth_to(mod_b.summary().module_id()),
                    is_local: false,
                    is_public: true,
                });
        }));
    let summaries_pub: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if i == entry_idx {
                entry_with_pub_overlap.as_ref()
            } else {
                m.summary().as_ref()
            }
        })
        .collect();
    let err = validate_verified_link(&summaries_pub, entry_id, CoreDialectKind::Effect)
        .expect_err("overlapping public summary.implementations() must fail link validation");
    assert_eq!(
        err.reason(),
        LinkValidationReason::IncoherentImplementations
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_diamond_canonical_module_id_mismatch() {
    let dir = temp_test_dir("diamond-mismatch");
    let _base_path = write_module_file(
        &dir,
        "base.ash",
        r#"
pub base_val : Unit -> Int
base_val () = 7
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import base as B

main : Unit -> Int
main () = B.base_val ()
"#,
    );

    let (modules, entry_id) =
        verify_path_modules_for_test(config_for(entry_path)).expect("verify modules");
    let base_id = modules
        .iter()
        .find(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("base.ash")))
        .expect("base")
        .summary()
        .module_id();
    let entry_idx = modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry");

    let mutated_entry = Arc::new(modules[entry_idx].summary().mutate_for_test(true, |m| {
        let premise = m
            .premises
            .iter_mut()
            .find(|p| p.module_id == base_id)
            .expect("base premise");
        premise.canonical_id = CanonicalModuleId::CanonicalPath(PathBuf::from("/forged/other.ash"));
    }));
    let summaries: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if i == entry_idx {
                mutated_entry.as_ref()
            } else {
                m.summary().as_ref()
            }
        })
        .collect();
    let err = validate_verified_link(&summaries, entry_id, CoreDialectKind::Effect)
        .expect_err("mismatched CanonicalModuleId in premise must fail link validation");
    assert_eq!(err.reason(), LinkValidationReason::DiamondIdentityMismatch);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_adapter_method_id_mismatch() {
    let dir = temp_test_dir("adapter-mismatch");
    let _iface_path = write_module_file(
        &dir,
        "iface.ash",
        r#"
pub interface Score<T> {
    score : T -> Int
    bonus : T -> Int
}

pub impl Score<Int> {
    score x = x
    bonus x = x + 1
}
"#,
    );
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import iface (Score, score, impl Score)

main : Unit -> Int
main () = score 41
"#,
    );

    let (modules, entry_id) =
        verify_path_modules_for_test(config_for(entry_path)).expect("verify modules");
    let entry_idx = modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry");
    let iface_mod = modules
        .iter()
        .find(|m| matches!(m.summary().canonical_id(), CanonicalModuleId::CanonicalPath(p) if p.ends_with("iface.ash")))
        .expect("iface");
    let score_iface = iface_mod
        .summary()
        .interfaces()
        .iter()
        .find(|i| i.methods.iter().any(|m| m.spelling == "score"))
        .expect("Score");
    let score_impl = iface_mod
        .summary()
        .implementations()
        .iter()
        .find(|imp| imp.interface == score_iface.id && imp.is_local)
        .expect("Score<Int>");
    let score_method = score_iface.methods[0].id;
    let bonus_impl_method = score_impl.methods[1].id;

    // Inject an adapter reference pairing `score` MethodId with `bonus` ImplMethodId.
    let mutated_entry = Arc::new(modules[entry_idx].summary().mutate_for_test(true, |m| {
        m.adapter_references
            .push(crate::core::verified_module::VerifiedAdapterReference {
                implementation: score_impl.id,
                method: score_method,
                impl_method: bonus_impl_method,
            });
    }));
    let summaries: Vec<&VerifiedModuleSummary> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if i == entry_idx {
                mutated_entry.as_ref()
            } else {
                m.summary().as_ref()
            }
        })
        .collect();
    let err = validate_verified_link(&summaries, entry_id, CoreDialectKind::Effect)
        .expect_err("mismatched MethodId / ImplMethodId adapter reference must fail");
    assert_eq!(err.reason(), LinkValidationReason::AdapterMismatch);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn negative_invalid_entry_main_and_effects() {
    let dir = temp_test_dir("invalid-entry");
    let entry_path = write_module_file(
        &dir,
        "entry.ash",
        r#"
import @builtin.compiler.syntax as Syntax

main : Unit -> Int
main () = 42
"#,
    );

    let (modules, entry_id) =
        verify_path_modules_for_test(config_for(entry_path)).expect("verify modules");
    let entry_idx = modules
        .iter()
        .position(|m| m.summary().module_id() == entry_id)
        .expect("entry");
    let local_fail_id = modules
        .iter()
        .find_map(|m| {
            m.summary()
                .effects()
                .iter()
                .find(|e| e.id.module().is_builtin_compiler_syntax())
                .map(|e| e.id)
        })
        .expect("compiler syntax effect");

    let check_with_entry = |entry_summary: &VerifiedModuleSummary| {
        let summaries: Vec<&VerifiedModuleSummary> = modules
            .iter()
            .enumerate()
            .map(|(i, m)| {
                if i == entry_idx {
                    entry_summary
                } else {
                    m.summary().as_ref()
                }
            })
            .collect();
        validate_verified_link(&summaries, entry_id, CoreDialectKind::Effect)
    };

    // 1. `main_def.core_type != main_def.scheme.value_type` -> InvalidEntryMain.
    let bad_core_type = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = Type::Function(Box::new(Type::Unit), Box::new(Type::Bool));
    });
    assert_eq!(
        check_with_entry(&bad_core_type)
            .expect_err("mismatched main core_type must fail")
            .reason(),
        LinkValidationReason::InvalidEntryMain
    );

    // 2a. Open effect row tail nested in `main`'s return type -> InvalidEntryMain.
    let open_row_return = Type::Function(
        Box::new(Type::Unit),
        Box::new(Type::EffectfulFunction(
            Box::new(Type::Unit),
            Box::new(crate::types::ComputationType::new(
                Type::Int,
                crate::types::EffectRow::open(
                    crate::types::EffectRowVariable::rigid(
                        crate::types::TypeVariableId::generated(0),
                    ),
                    Box::new([]),
                ),
            )),
        )),
    );
    let bad_open_result = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = open_row_return.clone();
        main.scheme.value_type = open_row_return.clone();
    });
    assert_eq!(
        check_with_entry(&bad_open_result)
            .expect_err("open row tail in main result type must fail")
            .reason(),
        LinkValidationReason::InvalidEntryMain
    );

    // 2b. Open type variable inside a `known()` effect argument of `main`'s return type -> InvalidEntryMain.
    let open_known_arg_return = Type::Function(
        Box::new(Type::Unit),
        Box::new(Type::EffectfulFunction(
            Box::new(Type::Unit),
            Box::new(crate::types::ComputationType::new(
                Type::Int,
                crate::types::EffectRow::closed(Box::new([crate::types::EffectInstance::new(
                    local_fail_id,
                    Box::new([Type::Variable(crate::types::TypeVariableId::generated(2))]),
                )])),
            )),
        )),
    );
    let bad_open_known_arg = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = open_known_arg_return.clone();
        main.scheme.value_type = open_known_arg_return.clone();
    });
    assert_eq!(
        check_with_entry(&bad_open_known_arg)
            .expect_err("open type variable inside known effect arg of main result must fail")
            .reason(),
        LinkValidationReason::InvalidEntryMain
    );

    // 3. Non-identity authority contract on `main` -> InvalidEntryEffects.
    let mut tw = crate::types::TypeWorkBudget::unbounded();
    let scope_atom = crate::types::ScopeAtom::Variable(crate::types::TypeVariableId::generated(1));
    let non_empty_authority = crate::types::AuthorityContract::new_with_budget(
        [crate::types::AuthorityStep::new(
            scope_atom,
            crate::types::ScopePhase::Live,
            crate::types::ScopePhase::Closed,
        )],
        &mut tw,
    )
    .expect("authority contract");
    let auth_main_ty = Type::EffectfulFunction(
        Box::new(Type::Unit),
        Box::new(crate::types::ComputationType::with_authority(
            Type::Int,
            crate::types::EffectRow::empty(),
            non_empty_authority,
        )),
    );
    let bad_authority = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = auth_main_ty.clone();
        main.scheme.value_type = auth_main_ty.clone();
    });
    assert_eq!(
        check_with_entry(&bad_authority)
            .expect_err("non-identity authority on main must fail")
            .reason(),
        LinkValidationReason::InvalidEntryEffects
    );

    // 4. Non-native effect on `main` -> InvalidEntryEffects.
    let non_native_main_ty = Type::EffectfulFunction(
        Box::new(Type::Unit),
        Box::new(crate::types::ComputationType::new(
            Type::Int,
            crate::types::EffectRow::closed(Box::new([crate::types::EffectInstance::new(
                local_fail_id,
                Box::new([]),
            )])),
        )),
    );
    let bad_non_native = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = non_native_main_ty.clone();
        main.scheme.value_type = non_native_main_ty.clone();
    });
    assert_eq!(
        check_with_entry(&bad_non_native)
            .expect_err("non-native effect on main must fail")
            .reason(),
        LinkValidationReason::InvalidEntryEffects
    );

    // 5. Open effect row directly on `main` -> InvalidEntryEffects.
    let open_main_ty = Type::EffectfulFunction(
        Box::new(Type::Unit),
        Box::new(crate::types::ComputationType::new(
            Type::Int,
            crate::types::EffectRow::open(
                crate::types::EffectRowVariable::rigid(crate::types::TypeVariableId::generated(3)),
                Box::new([]),
            ),
        )),
    );
    let bad_open_main = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = open_main_ty.clone();
        main.scheme.value_type = open_main_ty.clone();
    });
    assert_eq!(
        check_with_entry(&bad_open_main)
            .expect_err("open effect row on main must fail")
            .reason(),
        LinkValidationReason::InvalidEntryEffects
    );

    // 6. Unknown effect ID on `main` -> InvalidEntryEffects.
    let unknown_eff_ty = Type::EffectfulFunction(
        Box::new(Type::Unit),
        Box::new(crate::types::ComputationType::new(
            Type::Int,
            crate::types::EffectRow::closed(Box::new([crate::types::EffectInstance::new(
                crate::types::EffectId::new(entry_id, 99),
                Box::new([]),
            )])),
        )),
    );
    let bad_unknown_eff = modules[entry_idx].summary().mutate_for_test(true, |m| {
        let main = m
            .definitions
            .iter_mut()
            .find(|d| d.spelling == "main")
            .expect("main");
        main.core_type = unknown_eff_ty.clone();
        main.scheme.value_type = unknown_eff_ty.clone();
    });
    assert_eq!(
        check_with_entry(&bad_unknown_eff)
            .expect_err("unknown effect on main must fail")
            .reason(),
        LinkValidationReason::InvalidEntryEffects
    );

    let _ = fs::remove_dir_all(&dir);
}
