//! Comprehensive tests for verified Core module containers, canonical
//! `semantic_hash`, selective section reading, opt-in incremental caching,
//! source-absent consumer admission, corruption recovery, untrusted decoding
//! budget refusal, and `AD-0019` budget calibration (`TASK-0078`).

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use crate::{
    build::module_cache::{ModuleCache, PrebuiltModuleError, PrebuiltModuleProvider},
    core::module_container::{
        ContainerError, MODULE_CONTAINER_FORMAT_VERSION, MODULE_CONTAINER_MAGIC,
        ModuleContainerReader, ModuleRemapper, SectionTag, with_section_read_tracking,
    },
    diagnostic_options::MessageFormat,
    driver::{
        IncrementalCacheStats, PrebuiltCompileError, RunConfiguration, compile_path,
        compile_path_with_local_artifacts, compile_path_with_prebuilt_modules, execute,
    },
    message::{Catalogue, Locale},
    module::{CanonicalModuleId, ModuleRoots},
    presentation,
    types::TypeWorkBudget,
};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("ash-modcache-{tag}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self(fs::canonicalize(&path).expect("canonicalize temp dir"))
    }

    fn path(&self) -> &Path {
        &self.0
    }

    fn write(&self, rel: &str, contents: &str) -> PathBuf {
        let path = self.0.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&path, contents).expect("write fixture file");
        fs::canonicalize(&path).expect("canonicalize written file")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_incremental_stats(
    config: RunConfiguration,
    prebuilt: Option<&PrebuiltModuleProvider>,
    diagnostic_ceiling: Option<usize>,
) -> Result<(crate::driver::CompiledProgram, IncrementalCacheStats), PrebuiltCompileError> {
    let mut stats = IncrementalCacheStats::default();
    let program = crate::driver::incremental_cache::compile_path_incremental_with_stats(
        config,
        crate::driver::ProvenanceRetention::Retain,
        prebuilt,
        Some(&mut stats),
        diagnostic_ceiling,
    )?;
    Ok((program, stats))
}

fn find_cached_container_for(cache_dir: &Path, canonical: &CanonicalModuleId) -> Option<PathBuf> {
    let core_dir = ModuleCache::new(cache_dir.to_path_buf()).core_cache_dir();
    let entries = fs::read_dir(core_dir).ok()?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("ashm") {
            continue;
        }
        let Ok(bytes) = fs::read(&path) else {
            continue;
        };
        let Ok(reader) = ModuleContainerReader::open(&bytes) else {
            continue;
        };
        if reader.header().canonical_id == *canonical {
            return Some(path);
        }
    }
    None
}

fn render_failure(failure: &crate::driver::FileFailure, format: MessageFormat) -> Vec<u8> {
    let catalogue = if format == MessageFormat::Json {
        None
    } else {
        Catalogue::new(Locale::English).ok()
    };
    let diagnostics =
        presentation::compile_file_diagnostics(failure).expect("diagnostic presentation succeeds");
    let mut out = Vec::new();
    for diagnostic in &diagnostics {
        presentation::write_compile_diagnostic(&mut out, diagnostic, format, catalogue.as_ref())
            .expect("write diagnostic");
    }
    out
}

// ---------------------------------------------------------------------------
// 1. Cold vs warm incremental cache equivalence & @ash.prelude cache hit
// ---------------------------------------------------------------------------

#[test]
fn cold_and_warm_incremental_cache_equivalence_and_prelude_hit() {
    let dir = TempDir::new("cold-warm");
    let cache = TempDir::new("cold-warm-cache");

    let dep = dir.write(
        "dep.ash",
        "pub type Pair<A> = Pair((A, A))\n\
         pub add_pair : Pair<Int> -> Int\n\
         add_pair (Pair (x, y)) = x + y\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import dep (Pair, add_pair)\n\
         main : Unit -> Int\n\
         main () = add_pair (Pair (19, 23))\n",
    );

    // Baseline without cache_dir must write nothing to disk.
    let no_cache_dir = dir.path().join("unused_cache");
    let baseline = compile_path(RunConfiguration::new(entry.clone(), ModuleRoots::empty()))
        .expect("baseline compile succeeds");
    assert_eq!(execute(&baseline).unwrap().value_display(), "42");
    assert!(!no_cache_dir.exists());

    // Cold cached build: populates cache for entry, dep, @ash.prelude, and builtins.
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (cold, cold_stats) =
        compile_incremental_stats(cfg.clone(), None, None).expect("cold incremental build");
    assert_eq!(execute(&cold).unwrap().value_display(), "42");
    assert_eq!(cold_stats.cache_hits, 0);
    assert!(cold_stats.cache_misses >= 3);
    assert!(!cold_stats.prelude_hit);
    assert!(
        find_cached_container_for(cache.path(), &CanonicalModuleId::Prelude).is_some(),
        "@ash.prelude must be cached through the same container path"
    );
    assert!(
        find_cached_container_for(cache.path(), &CanonicalModuleId::CanonicalPath(dep)).is_some()
    );

    // Warm cached build: every module including @ash.prelude is a cache hit!
    let (warm, warm_stats) =
        compile_incremental_stats(cfg, None, None).expect("warm incremental build");
    assert_eq!(execute(&warm).unwrap().value_display(), "42");
    assert_eq!(warm_stats.cache_misses, 0);
    assert_eq!(warm_stats.producer_body_visits, 0);
    assert!(
        warm_stats.prelude_hit,
        "@ash.prelude must hit cache on warm build"
    );
    assert!(warm_stats.cache_hits >= 3);
}

#[test]
fn private_cache_rebuilds_an_older_container_at_the_current_key() {
    let dir = TempDir::new("stale-entry");
    let old_cache = TempDir::new("stale-entry-old-cache");
    let current_cache = TempDir::new("stale-entry-current-cache");
    let entry = dir.write("entry.ash", "main : Unit -> Int\nmain () = 21\n");
    let canonical = CanonicalModuleId::CanonicalPath(entry.clone());
    let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
    compile_incremental_stats(
        config
            .clone()
            .with_cache_dir(old_cache.path().to_path_buf()),
        None,
        None,
    )
    .expect("compile the older source revision");
    let old = find_cached_container_for(old_cache.path(), &canonical).expect("older entry");

    fs::write(&entry, "main : Unit -> Int\nmain () = 42\n").expect("edit only the body");
    let config = config.with_cache_dir(current_cache.path().to_path_buf());
    compile_incremental_stats(config.clone(), None, None).expect("compile the current revision");
    let current =
        find_cached_container_for(current_cache.path(), &canonical).expect("current entry");
    fs::copy(old, current).expect("simulate a misplaced cache entry");

    let (program, stats) =
        compile_incremental_stats(config, None, None).expect("rebuild the current revision");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
    assert_eq!(stats.corrupt_quarantined, 1);
    assert!(stats.checked_modules.contains(&canonical));
}

// ---------------------------------------------------------------------------
// 2. Cross-graph canonical remapping & graph-order-independent semantic_hash
// ---------------------------------------------------------------------------

#[test]
fn cross_graph_canonical_remapping_preserves_semantic_hash_and_execution() {
    let dir = TempDir::new("cross-graph");
    let cache = TempDir::new("cross-graph-cache");

    let shared = dir.write(
        "shared.ash",
        "pub type Boxed<A> = Boxed(A)\n\
         pub unbox_add : Boxed<Int> -> Int\n\
         unbox_add (Boxed n) = n + 7\n",
    );
    let _other = dir.write(
        "other.ash",
        "pub extra : Int -> Int\n\
         extra x = x * 2\n",
    );
    let entry_a = dir.write(
        "entry_a.ash",
        "import shared (Boxed, unbox_add)\n\
         main : Unit -> Int\n\
         main () = unbox_add (Boxed 35)\n",
    );
    // Graph B imports `other` BEFORE `shared`, shifting `shared`'s graph-local ModuleId!
    let entry_b = dir.write(
        "entry_b.ash",
        "import other (extra)\n\
         import shared (Boxed, unbox_add)\n\
         main : Unit -> Int\n\
         main () = extra (unbox_add (Boxed 14))\n",
    );

    let cfg_a = RunConfiguration::new(entry_a, ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (prog_a, _) = compile_incremental_stats(cfg_a, None, None).expect("compile graph A");
    assert_eq!(execute(&prog_a).unwrap().value_display(), "42");

    let shared_canon = CanonicalModuleId::CanonicalPath(shared.clone());
    let container_a =
        find_cached_container_for(cache.path(), &shared_canon).expect("shared cached in graph A");
    let hash_a = ModuleContainerReader::open(&fs::read(&container_a).unwrap())
        .unwrap()
        .header()
        .semantic_hash;

    // Graph B loads `shared` directly from graph A's cache despite different local ModuleId!
    let cfg_b = RunConfiguration::new(entry_b.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (prog_b, stats_b) = compile_incremental_stats(cfg_b, None, None)
        .expect("compile graph B reusing graph A cache");
    assert_eq!(execute(&prog_b).unwrap().value_display(), "42");
    assert!(
        stats_b.hit_modules.contains(&shared_canon),
        "shared module cached in graph A must be reused in graph B with different local ModuleId"
    );

    // Also confirm rebuilding graph B cold into a fresh cache produces the EXACT same semantic_hash!
    let cache_fresh = TempDir::new("cross-graph-fresh");
    let cfg_b_fresh = RunConfiguration::new(entry_b, ModuleRoots::empty())
        .with_cache_dir(cache_fresh.path().to_path_buf());
    let _ = compile_incremental_stats(cfg_b_fresh, None, None).expect("cold graph B");
    let container_b = find_cached_container_for(cache_fresh.path(), &shared_canon)
        .expect("shared cached in fresh graph B");
    let hash_b = ModuleContainerReader::open(&fs::read(&container_b).unwrap())
        .unwrap()
        .header()
        .semantic_hash;
    assert_eq!(
        hash_a, hash_b,
        "semantic_hash must be canonical and independent of graph discovery order"
    );
}

// ---------------------------------------------------------------------------
// 3. Body-only producer edit preserves semantic_hash; dependent stays cached
// ---------------------------------------------------------------------------

#[test]
fn body_only_producer_edit_preserves_semantic_hash_and_reuses_dependent() {
    let dir = TempDir::new("body-edit");
    let cache = TempDir::new("body-edit-cache");

    let producer = dir.write(
        "producer.ash",
        "helper : Int -> Int\n\
         helper x = x + 1\n\
         pub compute : Int -> Int\n\
         compute x = helper x\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import producer (compute)\n\
         main : Unit -> Int\n\
         main () = compute 40\n",
    );

    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (p1, _) = compile_incremental_stats(cfg.clone(), None, None).expect("initial build");
    assert_eq!(execute(&p1).unwrap().value_display(), "41");

    let prod_canon = CanonicalModuleId::CanonicalPath(producer.clone());
    let entry_canon = CanonicalModuleId::CanonicalPath(entry.clone());
    let hash1 = ModuleContainerReader::open(
        &fs::read(find_cached_container_for(cache.path(), &prod_canon).unwrap()).unwrap(),
    )
    .unwrap()
    .header()
    .semantic_hash;

    // Edit ONLY producer's private helper body (exported signature unchanged).
    fs::write(
        &producer,
        "helper : Int -> Int\n\
         helper x = x + 2\n\
         pub compute : Int -> Int\n\
         compute x = helper x\n",
    )
    .unwrap();

    let (p2, stats2) = compile_incremental_stats(cfg, None, None).expect("incremental rebuild");
    assert_eq!(execute(&p2).unwrap().value_display(), "42");
    assert!(
        stats2.checked_modules.contains(&prod_canon),
        "edited producer must re-check"
    );
    assert!(
        stats2.hit_modules.contains(&entry_canon),
        "dependent must be a cache HIT (0 re-checking/re-verifying) when producer semantic_hash is unchanged"
    );
    assert_eq!(
        stats2.producer_body_visits, 1,
        "only the edited producer should visit its body"
    );

    // Verify both producer containers carry the identical semantic_hash.
    let core_dir = ModuleCache::new(cache.path().to_path_buf()).core_cache_dir();
    let prod_hashes: Vec<[u8; 32]> = fs::read_dir(core_dir)
        .unwrap()
        .flatten()
        .filter_map(|e| {
            let bytes = fs::read(e.path()).ok()?;
            let reader = ModuleContainerReader::open(&bytes).ok()?;
            (reader.header().canonical_id == prod_canon).then_some(reader.header().semantic_hash)
        })
        .collect();
    assert_eq!(prod_hashes.len(), 2);
    assert_eq!(prod_hashes[0], hash1);
    assert_eq!(prod_hashes[1], hash1);
}

#[test]
fn private_assumption_edit_reuses_dependent_contract_check_and_reapplies_policy() {
    use crate::driver::{
        incremental_cache::compile_path_incremental_with_policy_stats,
        synthesis::{AssumptionPolicy, SynthesisSession},
    };

    const PRODUCER: &str = "no prelude\n\
        helper : Int -> Int ensures 0 <= result\n\
        helper x = 42\n\
        pub compute : Int -> Int ensures 0 <= result\n\
        compute x = helper x\n\
        pub accept : Int -> Int requires 0 <= arg\n\
        accept x = x\n";
    let dir = TempDir::new("contract-body-edit");
    let cache = TempDir::new("contract-body-edit-cache");
    let producer = dir.write("producer.ash", PRODUCER);
    let entry = dir.write(
        "entry.ash",
        "no prelude\n\
         import producer as P\n\
         main : Unit -> Int\n\
         main () = P.accept(P.compute(40))\n",
    );
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().into());
    let compile = |policy| {
        let session = SynthesisSession::default().with_assumption_policy(policy);
        let mut stats = IncrementalCacheStats::default();
        let result = compile_path_incremental_with_policy_stats(cfg.clone(), &session, &mut stats);
        (result, stats, session.assumption_notices())
    };
    let (cold, cold_stats, notices) = compile(AssumptionPolicy::Allow);
    assert_eq!(
        execute(&cold.expect("initial contract build"))
            .unwrap()
            .value_display(),
        "42"
    );
    assert!(notices.is_empty());

    let mut edited = PRODUCER.replace("helper x = 42", "helper x = 43");
    edited.push_str("private : Unit -> Int ensures result = 99 by unsafe assume\nprivate () = 0\n");
    fs::write(&producer, &edited).unwrap();

    let (allowed, allow_stats, notices) = compile(AssumptionPolicy::Allow);
    let observation = execute(&allowed.expect("allow edited producer")).unwrap();
    assert_eq!(observation.value_display(), "43");
    assert_eq!(observation.type_display(), "Int");
    let [notice] = notices.as_slice() else {
        panic!("expected one new private assumption: {notices:?}");
    };
    let producer_path = producer.display().to_string();
    let entry_path = entry.display().to_string();
    assert_eq!(notice.code, "contract.assumed");
    assert_eq!(notice.file.as_deref(), Some(producer_path.as_str()));
    assert_eq!(
        notice.offset,
        Some(edited.find("result = 99").unwrap() as u32)
    );
    assert_eq!(notice.route, [entry_path.clone(), producer_path.clone()]);

    let (denied, deny_stats, _) = compile(AssumptionPolicy::Deny);
    let PrebuiltCompileError::Compile(denied) = denied.expect_err("deny new private assumption")
    else {
        panic!("strict policy must reject the source graph");
    };
    assert!(denied.is_source_rejection());
    let diagnostic: serde_json::Value =
        serde_json::from_slice(&render_failure(&denied, MessageFormat::Json)).unwrap();
    assert_eq!(diagnostic["reason"], "contract.assumed");
    assert_eq!(diagnostic["labels"][0]["relationship"], "assumption_origin");
    assert_eq!(diagnostic["labels"][0]["path"], producer_path);
    assert_eq!(diagnostic["labels"][1]["relationship"], "assumption_import");
    assert_eq!(diagnostic["labels"][1]["path"], entry_path);

    let importer = CanonicalModuleId::CanonicalPath(entry);
    assert!(
        cold_stats.checked_modules.contains(&importer),
        "{cold_stats:?}"
    );
    assert!(
        allow_stats
            .checked_modules
            .contains(&CanonicalModuleId::CanonicalPath(producer.clone())),
        "edited producer must be checked from source: {allow_stats:?}"
    );
    for (policy, stats) in [("allow", allow_stats), ("deny", deny_stats)] {
        assert!(
            stats.hit_modules.contains(&importer) && !stats.checked_modules.contains(&importer),
            "{policy} must reuse the importer check on unchanged public premises: {stats:?}"
        );
    }

    fs::write(
        &producer,
        edited.replace("requires 0 <= arg", "requires 44 <= arg"),
    )
    .unwrap();
    let (changed, changed_stats, _) = compile(AssumptionPolicy::Allow);
    let PrebuiltCompileError::Compile(changed) = changed.expect_err("changed public premise")
    else {
        panic!("the changed precondition must be checked against the source call");
    };
    let diagnostic: serde_json::Value =
        serde_json::from_slice(&render_failure(&changed, MessageFormat::Json)).unwrap();
    assert_eq!(diagnostic["reason"], "contract.precondition");
    assert!(
        !changed_stats.hit_modules.contains(&importer),
        "{changed_stats:?}"
    );
}

// ---------------------------------------------------------------------------
// 4. Comment/whitespace-only producer edit shifting line:col keeps dependent cached
// ---------------------------------------------------------------------------

#[test]
fn comment_and_whitespace_edit_shifting_line_col_keeps_semantic_hash_and_dependent_cached() {
    let dir = TempDir::new("comment-edit");
    let cache = TempDir::new("comment-edit-cache");

    let producer = dir.write(
        "producer.ash",
        "pub value : Int -> Int\n\
         value x = x + 10\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import producer (value)\n\
         main : Unit -> Int\n\
         main () = value 32\n",
    );

    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (p1, _) = compile_incremental_stats(cfg.clone(), None, None).expect("build 1");
    assert_eq!(execute(&p1).unwrap().value_display(), "42");

    let prod_canon = CanonicalModuleId::CanonicalPath(producer.clone());
    let entry_canon = CanonicalModuleId::CanonicalPath(entry.clone());

    // Shift every line:col in producer.ash with leading blank lines and whitespace!
    // (Ash intentionally excludes comments; leading newlines + horizontal padding
    // shift every declaration's line:col and byte offsets.)
    fs::write(
        &producer,
        "\n\n\n\
         pub   value  :  Int  ->  Int\n\n\
         value   x   =   x   +   10\n",
    )
    .unwrap();

    let (p2, stats2) = compile_incremental_stats(cfg, None, None).expect("build 2");
    assert_eq!(execute(&p2).unwrap().value_display(), "42");
    assert!(
        stats2.hit_modules.contains(&entry_canon),
        "comment/whitespace-only producer edit shifting line:col must not invalidate dependent"
    );
    assert!(stats2.checked_modules.contains(&prod_canon));
    assert_eq!(stats2.producer_body_visits, 1);
}

// ---------------------------------------------------------------------------
// 5. Procedural-transformer private helper edit invalidates macro consumer
//    while non-macro consumer stays cached!
// ---------------------------------------------------------------------------

#[test]
fn procedural_transformer_private_helper_edit_invalidates_macro_consumer_only() {
    let dir = TempDir::new("proc-macro-invalidation");
    let cache = TempDir::new("proc-macro-cache");

    let macro_mod = dir.write(
        "macros.ash",
        "import @builtin.compiler.syntax as Syntax\n\
         pub syntax magic $x:expr => using expand_magic\n\
         pub plain : Int -> Int\n\
         plain x = x + 1\n\
         helper_digits : Unit -> String\n\
         helper_digits () = \"10\"\n\
         expand_magic : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}\n\
         expand_magic input = {\n\
             let origin = Syntax.invocation_origin(input)\n\
             match Syntax.make_token(Syntax.IntegerLiteral, helper_digits ()) {\n\
                 Syntax.MadeToken(tok) => Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.TokenNode(tok, origin), Syntax.NoNodes)))\n\
                 _ => Syntax.Rejected(Syntax.MacroDiagnostic(\"bad token\", origin, Syntax.NoOrigins))\n\
             }\n\
         }\n",
    );
    let macro_user = dir.write(
        "macro_user.ash",
        "import macros (syntax magic)\n\
         main : Unit -> Int\n\
         main () = magic 0\n",
    );
    let plain_user = dir.write(
        "plain_user.ash",
        "import macros (plain)\n\
         main : Unit -> Int\n\
         main () = plain 41\n",
    );

    let cfg_macro = RunConfiguration::new(macro_user.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let cfg_plain = RunConfiguration::new(plain_user.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());

    let (m1, _) = compile_incremental_stats(cfg_macro.clone(), None, None).expect("macro build 1");
    assert_eq!(execute(&m1).unwrap().value_display(), "10");
    let (pl1, _) = compile_incremental_stats(cfg_plain.clone(), None, None).expect("plain build 1");
    assert_eq!(execute(&pl1).unwrap().value_display(), "42");

    // Edit ONLY the private helper called by expand_magic!
    fs::write(
        &macro_mod,
        "import @builtin.compiler.syntax as Syntax\n\
         pub syntax magic $x:expr => using expand_magic\n\
         pub plain : Int -> Int\n\
         plain x = x + 1\n\
         helper_digits : Unit -> String\n\
         helper_digits () = \"99\"\n\
         expand_magic : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}\n\
         expand_magic input = {\n\
             let origin = Syntax.invocation_origin(input)\n\
             match Syntax.make_token(Syntax.IntegerLiteral, helper_digits ()) {\n\
                 Syntax.MadeToken(tok) => Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.TokenNode(tok, origin), Syntax.NoNodes)))\n\
                 _ => Syntax.Rejected(Syntax.MacroDiagnostic(\"bad token\", origin, Syntax.NoOrigins))\n\
             }\n\
         }\n",
    )
    .unwrap();

    // Macro consumer MUST invalidate (syntax_hash changed) and see new expanded value 99!
    let macro_user_canon = CanonicalModuleId::CanonicalPath(macro_user);
    let plain_user_canon = CanonicalModuleId::CanonicalPath(plain_user);
    let (m2, m2_stats) = compile_incremental_stats(cfg_macro, None, None).expect("macro build 2");
    assert_eq!(execute(&m2).unwrap().value_display(), "99");
    assert!(
        m2_stats.checked_modules.contains(&macro_user_canon),
        "macro consumer must invalidate when procedural transformer private helper changes"
    );

    // Non-macro consumer MUST stay cached (semantic_hash unchanged, no syntax imported)!
    let (pl2, pl2_stats) = compile_incremental_stats(cfg_plain, None, None).expect("plain build 2");
    assert_eq!(execute(&pl2).unwrap().value_display(), "42");
    assert!(
        pl2_stats.hit_modules.contains(&plain_user_canon),
        "non-macro consumer must remain cached when procedural transformer private helper changes"
    );
}

// ---------------------------------------------------------------------------
// 6. Selective section reading proof (Header + Summary only; Syntax only when
//    syntax is imported; 0 Provenance reads on happy path)
// ---------------------------------------------------------------------------

#[test]
fn selective_section_reading_skips_unused_sections() {
    let dir = TempDir::new("selective-read");
    let cache = TempDir::new("selective-read-cache");

    let dep = dir.write(
        "dep.ash",
        "pub syntax dbl $x:expr => {\n    $x + $x\n}\n\
         pub inc : Int -> Int\n\
         inc x = x + 1\n",
    );
    let plain_consumer = dir.write(
        "plain.ash",
        "import dep (inc)\n\
         main : Unit -> Int\n\
         main () = inc 41\n",
    );
    let syntax_consumer = dir.write(
        "syn.ash",
        "import dep (syntax dbl)\n\
         main : Unit -> Int\n\
         main () = dbl 21\n",
    );

    // Warm cache with dep.
    let cfg_plain = RunConfiguration::new(plain_consumer.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let _ = compile_incremental_stats(cfg_plain.clone(), None, None).expect("cold plain");

    // Edit plain_consumer so it must re-check against cached `dep` (importing NO syntax).
    fs::write(
        &plain_consumer,
        "import dep (inc)\n\
         main : Unit -> Int\n\
         main () = inc 99\n",
    )
    .unwrap();

    let dep_canon = CanonicalModuleId::CanonicalPath(dep);
    let (res_plain, report_plain) = with_section_read_tracking(|| {
        compile_incremental_stats(cfg_plain, None, None).expect("rebuild plain")
    });
    assert_eq!(execute(&res_plain.0).unwrap().value_display(), "100");
    assert_eq!(
        report_plain.count(&dep_canon, SectionTag::Summary),
        1,
        "importer must read dep's Summary section"
    );
    assert_eq!(
        report_plain.count(&dep_canon, SectionTag::Syntax),
        0,
        "non-syntax importer must NOT read dep's Syntax section"
    );
    assert_eq!(
        report_plain.total_reads_for_tag(SectionTag::Provenance),
        0,
        "happy path must NEVER read Provenance section"
    );

    // Now build syntax_consumer (imports `syntax dbl` from cached `dep`):
    // MUST read `Summary` + `Syntax`, still 0 reads of `Provenance`.
    let cfg_syn = RunConfiguration::new(syntax_consumer, ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (res_syn, report_syn) = with_section_read_tracking(|| {
        compile_incremental_stats(cfg_syn, None, None).expect("build syntax consumer")
    });
    assert_eq!(execute(&res_syn.0).unwrap().value_display(), "42");
    assert_eq!(report_syn.count(&dep_canon, SectionTag::Summary), 1);
    assert_eq!(
        report_syn.count(&dep_canon, SectionTag::Syntax),
        1,
        "syntax importer reads dep's Syntax section"
    );
    assert_eq!(report_syn.total_reads_for_tag(SectionTag::Provenance), 0);

    // Also verify a standalone Summary-only read touches ZERO CoreIR/ExecMeta/Syntax/Provenance.
    let dep_path = find_cached_container_for(cache.path(), &dep_canon).unwrap();
    let dep_bytes = fs::read(&dep_path).unwrap();
    let (_, report_summary_only) = with_section_read_tracking(|| {
        let reader = ModuleContainerReader::open(&dep_bytes).unwrap();
        let mut remapper = ModuleRemapper::new();
        let _ = reader.read_summary(&mut remapper).unwrap();
    });
    assert_eq!(
        report_summary_only.count(&dep_canon, SectionTag::Summary),
        1
    );
    assert_eq!(report_summary_only.count(&dep_canon, SectionTag::Syntax), 0);
    assert_eq!(
        report_summary_only.count(&dep_canon, SectionTag::Provenance),
        0
    );
    assert_eq!(report_summary_only.count(&dep_canon, SectionTag::CoreIr), 0);
    assert_eq!(
        report_summary_only.count(&dep_canon, SectionTag::ExecMeta),
        0
    );
}

// ---------------------------------------------------------------------------
// 7. Source-absent consumer admission: happy path, byte-identical json/short
//    diagnostics + coordinate-only human label, and strict container rejection
// ---------------------------------------------------------------------------

#[test]
fn source_absent_consumer_admission_diagnostics_and_strict_rejection() {
    let dir = TempDir::new("source-absent");
    let cache = TempDir::new("source-absent-cache");

    let dep = dir.write(
        "dep.ash",
        "pub opaque type Secret = Secret(Int)\n\
         pub make_secret : Int -> Secret\n\
         make_secret n = Secret(n)\n\
         pub read_secret : Secret -> Int\n\
         read_secret (Secret n) = n\n",
    );
    let ok_entry = dir.write(
        "ok_entry.ash",
        "import dep (make_secret, read_secret)\n\
         main : Unit -> Int\n\
         main () = read_secret (make_secret 42)\n",
    );
    // Error entry triggers a cross-module type/resolution diagnostic referencing dep.ash
    // (trying to import a non-existent or type-mismatched item / opaque constructor).
    let err_entry = dir.write(
        "err_entry.ash",
        "import dep (make_secret)\n\
         main : Unit -> Int\n\
         main () = make_secret true\n",
    );

    // Build once with source present to produce the verified container for dep.ash.
    let cfg_ok = RunConfiguration::new(ok_entry.clone(), ModuleRoots::empty());
    let (_, mut prebuilt) =
        compile_path_with_local_artifacts(cfg_ok.clone()).expect("verify dep.ash");
    let dep_canon = CanonicalModuleId::CanonicalPath(dep.clone());
    let artifact = prebuilt.artifact(&dep_canon).unwrap().clone();
    let dep_container_bytes = artifact.as_bytes();
    let dep_container_path = cache.path().join("dep.ashm");
    fs::write(&dep_container_path, dep_container_bytes).unwrap();
    prebuilt.insert_file(&artifact, dep_container_path.clone());

    // Capture baseline source-present diagnostics for err_entry.
    let source_present_err = compile_path(RunConfiguration::new(
        err_entry.clone(),
        ModuleRoots::empty(),
    ))
    .expect_err("err_entry must fail type checking");
    let baseline_json = render_failure(&source_present_err, MessageFormat::Json);
    let baseline_short = render_failure(&source_present_err, MessageFormat::Short);

    // DELETE dep.ash from disk!
    fs::remove_file(&dep).expect("remove dep.ash");
    assert!(!dep.exists());

    // 7a. Happy path succeeds with dep.ash completely absent on disk!
    let compiled = compile_path_with_prebuilt_modules(
        RunConfiguration::new(ok_entry.clone(), ModuleRoots::empty()),
        &prebuilt,
    )
    .expect("source-absent consumer compiles cleanly from verified container");
    assert_eq!(execute(&compiled).unwrap().value_display(), "42");

    // 7b. Error path: byte-identical json/short diagnostics and coordinate-only human label!
    let PrebuiltCompileError::Compile(source_absent_err) = compile_path_with_prebuilt_modules(
        RunConfiguration::new(err_entry.clone(), ModuleRoots::empty()),
        &prebuilt,
    )
    .expect_err("err_entry must fail type checking") else {
        panic!("expected Compile error, not Prebuilt error");
    };
    let absent_json = render_failure(&source_absent_err, MessageFormat::Json);
    let absent_short = render_failure(&source_absent_err, MessageFormat::Short);
    let absent_human = String::from_utf8(render_failure(&source_absent_err, MessageFormat::Human))
        .expect("utf-8 human diagnostic");
    assert_eq!(
        absent_json, baseline_json,
        "source-absent JSON diagnostics must be byte-identical to source-present"
    );
    assert_eq!(
        absent_short, baseline_short,
        "source-absent short diagnostics must be byte-identical to source-present"
    );
    assert!(
        absent_human.contains("err_entry.ash"),
        "human diagnostic must render primary location: {absent_human}"
    );

    // Also test a diagnostic with an explicit cross-module `related` label into source-absent dep.ash
    // (importing an opaque constructor triggers a related label pointing to dep.ash!).
    let opaque_err_entry = dir.write(
        "opaque_err.ash",
        "import dep (Secret)\n\
         main : Unit -> Int\n\
         main () = match Secret(1) {\n\
             Secret(n) => n\n\
         }\n",
    );
    // Restore dep.ash momentarily to capture baseline for opaque_err.ash, then delete again.
    fs::write(
        &dep,
        "pub opaque type Secret = Secret(Int)\n\
         pub make_secret : Int -> Secret\n\
         make_secret n = Secret(n)\n\
         pub read_secret : Secret -> Int\n\
         read_secret (Secret n) = n\n",
    )
    .unwrap();
    let opaque_present_err = compile_path(RunConfiguration::new(
        opaque_err_entry.clone(),
        ModuleRoots::empty(),
    ))
    .expect_err("opaque_err must fail");
    let opaque_baseline_json = render_failure(&opaque_present_err, MessageFormat::Json);
    let opaque_baseline_short = render_failure(&opaque_present_err, MessageFormat::Short);
    fs::remove_file(&dep).unwrap();

    let (opaque_absent_res, prov_report) = with_section_read_tracking(|| {
        compile_path_with_prebuilt_modules(
            RunConfiguration::new(opaque_err_entry, ModuleRoots::empty()),
            &prebuilt,
        )
    });
    let PrebuiltCompileError::Compile(opaque_absent_err) =
        opaque_absent_res.expect_err("opaque_err must fail source-absent too")
    else {
        panic!("expected Compile error");
    };
    assert!(
        prov_report.count(&dep_canon, SectionTag::Provenance) >= 1,
        "Provenance section must be lazily read on error for source-absent dependency"
    );
    assert_eq!(
        render_failure(&opaque_absent_err, MessageFormat::Json),
        opaque_baseline_json
    );
    assert_eq!(
        render_failure(&opaque_absent_err, MessageFormat::Short),
        opaque_baseline_short
    );
    let opaque_human =
        String::from_utf8(render_failure(&opaque_absent_err, MessageFormat::Human)).unwrap();
    assert!(opaque_human.contains("opaque_err.ash"), "{opaque_human}");
    assert!(
        !opaque_human.contains("pub opaque type Secret"),
        "source-absent human diagnostic must not fabricate a deleted dependency source gutter: {opaque_human}"
    );

    // 7c. Strict rejection when container is missing, corrupt, or tampered (NO source fallback!).
    let empty_provider = PrebuiltModuleProvider::new();
    match compile_path_with_prebuilt_modules(
        RunConfiguration::new(ok_entry.clone(), ModuleRoots::empty()),
        &empty_provider,
    ) {
        Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Missing(id))) => {
            assert_eq!(id, dep_canon);
        }
        other => panic!("expected Prebuilt(Missing), got {other:?}"),
    }

    // Tamper 1 byte inside container payload -> must strictly fail with Corrupt!
    let mut tampered = dep_container_bytes.to_vec();
    let last = tampered.len() - 1;
    tampered[last] ^= 0xFF;
    fs::write(&dep_container_path, tampered).unwrap();
    match compile_path_with_prebuilt_modules(
        RunConfiguration::new(ok_entry.clone(), ModuleRoots::empty()),
        &prebuilt,
    ) {
        Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
            canonical_id, ..
        })) => {
            assert_eq!(canonical_id, dep_canon);
        }
        other => panic!("expected Prebuilt(Corrupt) on tampered container, got {other:?}"),
    }

    // Truncated container -> strictly fail with Corrupt!
    fs::write(&dep_container_path, &dep_container_bytes[..24]).unwrap();
    match compile_path_with_prebuilt_modules(
        RunConfiguration::new(ok_entry, ModuleRoots::empty()),
        &prebuilt,
    ) {
        Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
            canonical_id, ..
        })) => {
            assert_eq!(canonical_id, dep_canon);
        }
        other => panic!("expected Prebuilt(Corrupt) on truncated container, got {other:?}"),
    }
}

#[test]
fn a_different_valid_container_cannot_reuse_producer_authority() {
    let dir = TempDir::new("prebuilt-replaced");
    let original = "pub value : Unit -> Int\nvalue () = 42\n";
    let dep = dir.write("dep.ash", original);
    let entry = dir.write(
        "entry.ash",
        "import dep (value)\nmain : Unit -> Int\nmain () = value ()\n",
    );
    let config = RunConfiguration::new(entry, ModuleRoots::empty());
    let (_, mut provider) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let id = CanonicalModuleId::CanonicalPath(dep.clone());
    let authority = provider.artifact(&id).unwrap().clone();
    fs::write(&dep, original.replace("42", "21")).unwrap();
    let (_, replacement) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let replacement = replacement.artifact(&id).unwrap();
    let path = dir.path().join("copied.ashm");
    fs::write(&path, replacement.as_bytes()).unwrap();
    provider.insert_file(&authority, path);
    fs::remove_file(dep).unwrap();
    let (result, report) =
        with_section_read_tracking(|| compile_path_with_prebuilt_modules(config, &provider));
    assert!(
        matches!(result, Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
        canonical_id, error: ContainerError::IntegrityMismatch,
    })) if canonical_id == id)
    );
    assert_eq!(report.count(&id, SectionTag::Summary), 0);
}

#[test]
fn a_local_artifact_requires_the_checked_import_premise() {
    let dir = TempDir::new("prebuilt-premise");
    let dep = dir.write("dep.ash", "pub value : Unit -> Int\nvalue () = 42\n");
    let producer = dir.write(
        "producer.ash",
        "import dep (value)\npub result : Unit -> Int\nresult () = value ()\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import producer (result)\nmain : Unit -> Int\nmain () = result ()\n",
    );
    let config = RunConfiguration::new(entry, ModuleRoots::empty());
    let (_, mut provider) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let revised_entry = dir.write(
        "revised.ash",
        "import dep (value)\nmain : Unit -> Bool\nmain () = value ()\n",
    );
    fs::write(&dep, "pub value : Unit -> Bool\nvalue () = true\n").unwrap();
    let (_, revision) = compile_path_with_local_artifacts(RunConfiguration::new(
        revised_entry,
        ModuleRoots::empty(),
    ))
    .unwrap();
    let dep_id = CanonicalModuleId::CanonicalPath(dep.clone());
    let producer_id = CanonicalModuleId::CanonicalPath(producer.clone());
    provider.insert(revision.artifact(&dep_id).unwrap().clone());
    fs::remove_file(dep).unwrap();
    fs::remove_file(producer).unwrap();

    let (result, sections) =
        with_section_read_tracking(|| compile_path_with_prebuilt_modules(config, &provider));
    assert!(
        matches!(result, Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::PremiseMismatch {
        producer, dependency,
    })) if producer == producer_id && dependency == dep_id)
    );
    assert_eq!(sections.count(&producer_id, SectionTag::CoreIr), 0);
}

#[test]
fn a_local_artifact_requires_the_selected_syntax_revision() {
    let dir = TempDir::new("prebuilt-syntax-premise");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("docs/design/macros/fixtures/escapes/early_nested_forms.ash");
    let original = fs::read_to_string(fixture).unwrap();
    let forms = dir.write("early_nested_forms.ash", &original);
    let producer = dir.write(
        "producer.ash",
        "import early_nested_forms (syntax nested_quote)\nnested_quote first\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import producer (first)\nmain : Unit -> Int\nmain () = first(())\n",
    );
    let config = RunConfiguration::new(entry, ModuleRoots::empty());
    let (_, mut provider) = compile_path_with_local_artifacts(config.clone()).unwrap();
    fs::write(&forms, original.replace("{ 10 }", "{ 20 }")).unwrap();
    let (_, revision) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let forms_id = CanonicalModuleId::CanonicalPath(forms.clone());
    let producer_id = CanonicalModuleId::CanonicalPath(producer.clone());
    let updated = revision.artifact(&forms_id).unwrap().clone();
    assert_eq!(
        provider.artifact(&forms_id).unwrap().header().semantic_hash,
        updated.header().semantic_hash
    );
    provider.insert(updated);
    fs::remove_file(producer).unwrap();
    fs::remove_file(forms).unwrap();

    assert!(
        matches!(compile_path_with_prebuilt_modules(config, &provider),
        Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::PremiseMismatch {
            producer, dependency,
        })) if producer == producer_id && dependency == forms_id)
    );
}

#[test]
fn source_absent_quotation_failures_keep_macro_coordinates() {
    let dir = TempDir::new("prebuilt-quote-diagnostic");
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/macros/fixtures/escapes");
    let name = "generated_type_error_forms.ash";
    let producer = dir.write(name, &fs::read_to_string(fixtures.join(name)).unwrap());
    let name = "generated_type_error.ash";
    let rejecting = dir.write(name, &fs::read_to_string(fixtures.join(name)).unwrap());
    let witness = dir.write("witness.ash", "import generated_type_error_forms (syntax generated_type_error)\nmain : Unit -> Int\nmain () = 42\n");
    let (_, artifacts) =
        compile_path_with_local_artifacts(RunConfiguration::new(witness, ModuleRoots::empty()))
            .unwrap();
    let config = RunConfiguration::new(rejecting, ModuleRoots::empty());
    let present = compile_path(config.clone()).expect_err("macro generates a type error");
    fs::remove_file(producer).unwrap();
    let Err(PrebuiltCompileError::Compile(absent)) =
        compile_path_with_prebuilt_modules(config, &artifacts)
    else {
        panic!("the verified artifact must expand the same rejecting macro");
    };
    for format in [MessageFormat::Json, MessageFormat::Short] {
        assert_eq!(
            render_failure(&present, format),
            render_failure(&absent, format)
        );
    }
    let absent = String::from_utf8(render_failure(&absent, MessageFormat::Human)).unwrap();
    assert!(absent.contains("generated_type_error_forms.ash:"));
    assert!(!absent.contains("syntax { true }"));
}

#[test]
fn source_absent_generator_reports_the_actual_step_origin() {
    let dir = TempDir::new("prebuilt-generator-diagnostic");
    let step = dir.write(
        "step.ash",
        "import @builtin.compiler.syntax as Syntax\n\
        pub next_number : Int -> (Int, Syntax.ExpressionFragment)\n\
        next_number state = next_number(state)\n",
    );
    let forms = dir.write(
        "forms.ash",
        "import step as Tools\n\
        pub syntax declaration: (diverging) $( $name:ident ),+ => {\n\
            $(\n\
                pub $name : Unit -> Int\n\
                $name () = $number\n\
            )+\n\
        } with {\n\
            $number from 0 step Tools.next_number\n\
        }\n",
    );
    let witness = dir.write(
        "witness.ash",
        "import forms (syntax diverging)\nmain : Unit -> Int\nmain () = 42\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import forms (syntax diverging)\ndiverging first\nmain : Unit -> Int\nmain () = 42\n",
    );
    let (_, artifacts) =
        compile_path_with_local_artifacts(RunConfiguration::new(witness, ModuleRoots::empty()))
            .unwrap();
    let config = RunConfiguration::new(entry, ModuleRoots::empty());
    let present = compile_path(config.clone()).expect_err("generator step exhausts its budget");
    let present_json = render_failure(&present, MessageFormat::Json);
    assert!(String::from_utf8_lossy(&present_json).contains("generator_step_origin"));
    fs::remove_file(forms).unwrap();
    fs::remove_file(step).unwrap();
    let Err(PrebuiltCompileError::Compile(absent)) =
        compile_path_with_prebuilt_modules(config, &artifacts)
    else {
        panic!("the verified artifact must run the same failing generator");
    };
    assert_eq!(present_json, render_failure(&absent, MessageFormat::Json));
    assert_eq!(
        render_failure(&present, MessageFormat::Short),
        render_failure(&absent, MessageFormat::Short)
    );
}

#[cfg(unix)]
#[test]
fn source_absent_relative_edges_are_checked_against_every_owning_root() {
    let dir = TempDir::new("prebuilt-owner");
    let provider = dir.write(
        "root/pkg/shared.ash",
        "import escape.child as Child\npub value : Unit -> Int\nvalue () = Child.value ()\n",
    );
    let child = dir.write(
        "root/outside/child.ash",
        "pub value : Unit -> Int\nvalue () = 42\n",
    );
    std::os::unix::fs::symlink(
        dir.path().join("root/outside"),
        dir.path().join("root/pkg/escape"),
    )
    .expect("create relative import symlink");
    let roots = ModuleRoots::new([
        ("broad", dir.path().join("root")),
        ("narrow", dir.path().join("root/pkg")),
    ])
    .expect("configure both roots");
    let broad = "import @broad.pkg.shared as Broad\n";
    let narrow = "import @narrow.shared as Narrow\n";
    let main = "main : Unit -> Int\nmain () = Broad.value ()\n";
    let allowed = dir.write("app/allowed.ash", &format!("{broad}{main}"));
    let rejected = [
        dir.write("app/broad-first.ash", &format!("{broad}{narrow}{main}")),
        dir.write("app/narrow-first.ash", &format!("{narrow}{broad}{main}")),
    ];
    let formats = [MessageFormat::Json, MessageFormat::Short];
    let baseline = rejected.each_ref().map(|path| {
        let failure = compile_path(RunConfiguration::new(path.clone(), roots.clone()))
            .expect_err("source discovery rejects the narrow owner");
        formats.map(|format| render_failure(&failure, format))
    });
    let config = RunConfiguration::new(allowed, roots.clone());
    let (_, prebuilt) = compile_path_with_local_artifacts(config.clone())
        .expect("verify the valid broad-root graph");
    for path in [&provider, &child] {
        fs::remove_file(path).expect("remove producer source");
    }
    let (program, sections) =
        with_section_read_tracking(|| compile_path_with_prebuilt_modules(config, &prebuilt));
    let program = program.expect("the broad root still contains the relative dependency");
    assert_eq!(execute(&program).unwrap().value_display(), "42");
    for path in [&provider, &child] {
        let canonical = CanonicalModuleId::CanonicalPath(path.clone());
        assert_eq!(sections.count(&canonical, SectionTag::Provenance), 0);
    }

    for (path, expected) in rejected.into_iter().zip(baseline) {
        let failure = compile_path_with_prebuilt_modules(
            RunConfiguration::new(path, roots.clone()),
            &prebuilt,
        )
        .expect_err("the recorded relative route escapes the narrow owner");
        let PrebuiltCompileError::Compile(failure) = failure else {
            panic!("expected a graph ownership rejection: {failure:?}");
        };
        let crate::driver::FileFailure::Graph(graph) = &failure else {
            panic!("expected a graph ownership rejection: {failure:?}");
        };
        assert_eq!(
            graph.module_reason(),
            Some(crate::module::ModuleReason::PathEscape)
        );
        assert_eq!(
            graph.as_module_failure().unwrap().path(),
            Some(child.as_path())
        );
        let json = render_failure(&failure, MessageFormat::Json);
        let diagnostic: serde_json::Value = serde_json::from_slice(&json).unwrap();
        assert_eq!(diagnostic["reason"], "module.path-escape");
        for (format, expected) in formats.into_iter().zip(expected) {
            let actual = render_failure(&failure, format);
            assert!(
                actual == expected,
                "expected {}, got {}",
                String::from_utf8_lossy(&expected),
                String::from_utf8_lossy(&actual)
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 8. Private cache corruption recovery (truncate, flip payload, checksum,
//    format version, compiler fingerprint -> automatic quarantine & rebuild)
// ---------------------------------------------------------------------------

#[test]
fn private_cache_corruption_recovers_cleanly_from_source() {
    let dir = TempDir::new("corrupt-recovery");
    let cache = TempDir::new("corrupt-recovery-cache");

    let dep = dir.write(
        "dep.ash",
        "pub syntax bump $x:expr => {\n    $x + 1\n}\n\
         pub answer : Unit -> Int\n\
         answer () = 41\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import dep (answer, syntax bump)\n\
         main : Unit -> Int\n\
         main () = bump (answer ())\n",
    );

    let cfg = RunConfiguration::new(entry, ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let dep_canon = CanonicalModuleId::CanonicalPath(dep);
    let (p0, _) = compile_incremental_stats(cfg.clone(), None, None).expect("cold build");
    assert_eq!(execute(&p0).unwrap().value_display(), "42");

    let container_path =
        find_cached_container_for(cache.path(), &dep_canon).expect("dep container cached");
    let original = fs::read(&container_path).unwrap();

    // Case 1: Truncated file
    fs::write(&container_path, &original[..12]).unwrap();
    let (p1, s1) = compile_incremental_stats(cfg.clone(), None, None).expect("recover truncate");
    assert_eq!(execute(&p1).unwrap().value_display(), "42");
    assert!(s1.corrupt_quarantined >= 1);

    // Case 2: Flipped byte inside Summary section payload (checksum mismatch)
    let reader = ModuleContainerReader::open(&original).unwrap();
    let summary_entry = reader.section_entry(SectionTag::Summary).unwrap();
    let mut bad_payload = original.clone();
    bad_payload[summary_entry.offset as usize] ^= 0x55;
    fs::write(&container_path, &bad_payload).unwrap();
    let (p2, s2) =
        compile_incremental_stats(cfg.clone(), None, None).expect("recover summary flip");
    assert_eq!(execute(&p2).unwrap().value_display(), "42");
    assert!(s2.corrupt_quarantined >= 1);

    // Case 3: Flipped byte inside Syntax section payload (checksum mismatch)
    let syntax_entry = reader.section_entry(SectionTag::Syntax).unwrap();
    assert!(syntax_entry.len > 0);
    let mut bad_syntax = original.clone();
    bad_syntax[syntax_entry.offset as usize] ^= 0x55;
    fs::write(&container_path, &bad_syntax).unwrap();
    let (p_syn, s_syn) =
        compile_incremental_stats(cfg.clone(), None, None).expect("recover syntax flip");
    assert_eq!(execute(&p_syn).unwrap().value_display(), "42");
    assert!(s_syn.corrupt_quarantined >= 1);

    // Case 4: Flipped byte inside CoreIr section payload (checksum mismatch)
    let core_entry = reader.section_entry(SectionTag::CoreIr).unwrap();
    assert!(core_entry.len > 0);
    let mut bad_core = original.clone();
    bad_core[core_entry.offset as usize] ^= 0x55;
    fs::write(&container_path, &bad_core).unwrap();
    let (p_core, s_core) =
        compile_incremental_stats(cfg.clone(), None, None).expect("recover core_ir flip");
    assert_eq!(execute(&p_core).unwrap().value_display(), "42");
    assert!(s_core.corrupt_quarantined >= 1);

    // Case 5: Flipped byte inside ExecMeta section payload (checksum mismatch)
    let exec_entry = reader.section_entry(SectionTag::ExecMeta).unwrap();
    assert!(exec_entry.len > 0);
    let mut bad_exec = original.clone();
    bad_exec[exec_entry.offset as usize] ^= 0x55;
    fs::write(&container_path, &bad_exec).unwrap();
    let (p_exec, s_exec) =
        compile_incremental_stats(cfg.clone(), None, None).expect("recover exec_meta flip");
    assert_eq!(execute(&p_exec).unwrap().value_display(), "42");
    assert!(s_exec.corrupt_quarantined >= 1);

    // Case 6: Bad format version in header (bytes 8..12)
    let mut bad_ver = original.clone();
    bad_ver[8..12].copy_from_slice(&(MODULE_CONTAINER_FORMAT_VERSION + 99).to_le_bytes());
    fs::write(&container_path, &bad_ver).unwrap();
    let (p3, s3) = compile_incremental_stats(cfg.clone(), None, None).expect("recover version");
    assert_eq!(execute(&p3).unwrap().value_display(), "42");
    assert!(s3.corrupt_quarantined >= 1);

    // Case 7: Bad compiler fingerprint in header (bytes 12..44)
    let mut bad_fp = original.clone();
    bad_fp[12] ^= 0xFF;
    fs::write(&container_path, &bad_fp).unwrap();
    let (p4, s4) = compile_incremental_stats(cfg, None, None).expect("recover fingerprint");
    assert_eq!(execute(&p4).unwrap().value_display(), "42");
    assert!(s4.corrupt_quarantined >= 1);
}

// ---------------------------------------------------------------------------
// 9. Untrusted decoding budget refusal (adversarial counts rejected BEFORE
//    allocation via TypeWorkBudget!)
// ---------------------------------------------------------------------------

#[test]
fn untrusted_decoding_rejects_adversarial_counts_before_allocation() {
    // 9a. Adversarial oversized section count in header.
    let mut bad_header = Vec::new();
    bad_header.extend_from_slice(&MODULE_CONTAINER_MAGIC);
    bad_header.extend_from_slice(&MODULE_CONTAINER_FORMAT_VERSION.to_le_bytes());
    bad_header.extend_from_slice(&crate::build::runtime_fingerprint());
    bad_header.push(1); // Effect dialect
    bad_header.extend_from_slice(&super::MODULE_CONTAINER_MILESTONE);
    bad_header.extend_from_slice(&[0u8; 32]); // semantic_hash
    bad_header.extend_from_slice(&[0u8; 32]); // artifact_hash
    let canon = CanonicalModuleId::Prelude.canonical_bytes();
    bad_header.extend_from_slice(&(canon.len() as u32).to_le_bytes());
    bad_header.extend_from_slice(&canon);
    bad_header.push(0); // No private cache input key.
    bad_header.extend_from_slice(&0xFFFF_FFFFu32.to_le_bytes()); // adversarial section_count!
    assert!(matches!(
        ModuleContainerReader::open(&bad_header),
        Err(ContainerError::InvalidSectionDirectory)
    ));

    // 9b. Tiny explicit TypeWorkBudget refuses opening even a valid container before allocation.
    let dir = TempDir::new("budget-refusal");
    let cache = TempDir::new("budget-refusal-cache");
    let entry = dir.write("entry.ash", "main : Unit -> Int\nmain () = 7\n");
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let _ = compile_incremental_stats(cfg, None, None).expect("build entry");
    let entry_canon = CanonicalModuleId::CanonicalPath(entry);
    let container_bytes =
        fs::read(find_cached_container_for(cache.path(), &entry_canon).unwrap()).unwrap();

    let mut tiny = TypeWorkBudget::with_limit(2);
    assert_eq!(
        ModuleContainerReader::open_with_budget(&container_bytes, &mut tiny).unwrap_err(),
        ContainerError::ResourceExhausted
    );

    // 9c. Opening with normal budget, then decoding Summary with tiny budget -> ResourceExhausted!
    let reader = ModuleContainerReader::open(&container_bytes).unwrap();
    let mut remapper = ModuleRemapper::new();
    let mut tiny_decode = TypeWorkBudget::with_limit(4);
    assert_eq!(
        reader
            .read_summary_with_budget(&mut remapper, &mut tiny_decode)
            .unwrap_err(),
        ContainerError::ResourceExhausted
    );

    // 9d. Adversarial trailing bytes after a valid container -> rejected!
    let mut with_trailing = container_bytes.clone();
    with_trailing.push(0xAA);
    assert!(ModuleContainerReader::open(&with_trailing).is_err());
}

// ---------------------------------------------------------------------------
// 10. Pure Core container round-trip (verifies Pure dialect encode + decode)
// ---------------------------------------------------------------------------

#[test]
fn pure_core_container_round_trip_and_link() {
    let dir = TempDir::new("pure-container");
    let entry = dir.write("entry.ash", "main : Unit -> Int\nmain () = 20 + 22\n");
    let (snapshots, entry_id) = crate::driver::check_path_pure_modules_for_test(
        RunConfiguration::new(entry, ModuleRoots::empty()),
    )
    .expect("check pure modules");

    let mut module_identities = std::collections::HashMap::new();
    let mut source_identities = std::collections::HashMap::new();
    for snap in &snapshots {
        module_identities.insert(snap.module, snap.canonical_id.clone());
        source_identities.insert(
            snap.source.id(),
            (snap.canonical_id.clone(), snap.source.text().len() as u32),
        );
    }

    let mut verified_map: std::collections::HashMap<_, crate::core::VerifiedPureModule> =
        std::collections::HashMap::new();
    let mut containers = Vec::new();
    for snap in &snapshots {
        let mut dep_summaries = Vec::new();
        for dep in snap.checked.direct_dependencies() {
            if let Some(v) = verified_map.get(&dep.target()) {
                dep_summaries.push(v.summary().as_ref());
            }
        }
        let verified = crate::core::validate::validate_pure_module(
            &snap.checked,
            snap.canonical_id.clone(),
            &snap.source,
            &dep_summaries,
        )
        .expect("producer validate pure module");
        let container = super::encode_verified_pure_module(
            &verified,
            Some(snap.checked.exports()),
            Some(&snap.source),
            &module_identities,
            &source_identities,
        )
        .expect("encode pure module container");
        containers.push((snap.module, snap.canonical_id.clone(), container));
        verified_map.insert(snap.module, verified);
    }

    // Decode all Pure containers with a fresh remapper & fast-path link!
    let mut remapper = ModuleRemapper::new();
    for (mod_id, canon, _) in &containers {
        remapper.bind(canon.clone(), *mod_id, None);
    }
    let mut decoded_modules = Vec::new();
    for (_, _, container) in &containers {
        let reader = container.reader();
        let _ = reader.read_syntax(&mut remapper).unwrap();
        let decoded = container.read_verified_pure_module(&mut remapper).unwrap();
        decoded_modules.push(decoded);
    }
    let refs: Vec<_> = decoded_modules.iter().collect();
    let linked = crate::core::link_verified_pure_modules(&refs, entry_id)
        .expect("link decoded pure modules");
    let eval = crate::eval::evaluate(&linked).expect("evaluate linked pure program");
    assert_eq!(eval.value.to_string(), "42");
}

// ---------------------------------------------------------------------------
// 11. AD-0019 Resident-Input Work Budget Calibration harness (diagnostic ceiling)
// ---------------------------------------------------------------------------

#[test]
fn calibrate_ad0019_resident_input_work_budgets() {
    let cache = TempDir::new("calibration-cache");
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));

    // Representative multi-module corpus slice covering:
    // - prelude + integer arithmetic + data/newtypes
    // - polymorphic interfaces + implications + implementations + adapters
    // - algebraic effects + continuations + STM + amb + generic capture
    // - template macros + procedural transformers
    let relative_entries = [
        "tests/fixtures/interface-implications/entry.ash",
        "tests/fixtures/recursion-schemes/entry.ash",
        "tests/fixtures/continuation-control/modes_entry.ash",
        "tests/fixtures/generic-capture/pure_coroutine_entry.ash",
        "tests/fixtures/backtracking-graph/entry.ash",
        "tests/fixtures/managed-construction/entry.ash",
        "tests/fixtures/value-usage/entry.ash",
        "tests/fixtures/surface-macros/entry.ash",
        "tests/fixtures/surface-macros/entry_constructed_private.ash",
        "tests/fixtures/surface-macros/entry_acceptance_if.ash",
        "tests/fixtures/std-search/syntax_entry.ash",
        "tests/fixtures/stm/entry.ash",
        "tests/fixtures/amb/breadth_first_entry.ash",
    ];
    let entries: Vec<PathBuf> = relative_entries
        .iter()
        .map(|rel| manifest_dir.join(rel))
        .collect();
    for entry in &entries {
        assert!(
            entry.exists(),
            "missing calibration fixture {}",
            entry.display()
        );
    }

    let std_roots =
        ModuleRoots::new([("std", manifest_dir.join("libraries/std"))]).expect("std root");

    let mut max_check_ratio = 0.0_f64;
    let mut max_check_used = 0usize;
    let mut max_check_bytes = 0usize;
    let mut max_core_ratio = 0.0_f64;
    let mut max_core_used = 0usize;
    let mut max_core_bytes = 0usize;
    let mut max_decode_ratio = 0.0_f64;
    let mut max_decode_used = 0usize;
    let mut max_decode_bytes = 0usize;
    let mut max_link_ratio = 0.0_f64;
    let mut max_link_used = 0usize;
    let mut max_link_bytes = 0usize;

    let ceiling = Some(100_000_000usize);
    for entry in &entries {
        let cfg = RunConfiguration::new(entry.clone(), std_roots.clone())
            .with_cache_dir(cache.path().to_path_buf());
        // Cold pass: measures checking + producer core + fast-path link
        let (_, cold_stats) =
            compile_incremental_stats(cfg.clone(), None, ceiling).expect("calibration cold pass");
        // Warm pass: measures section decode + fast-path link
        let (_, warm_stats) =
            compile_incremental_stats(cfg, None, ceiling).expect("calibration warm pass");

        for s in [&cold_stats, &warm_stats] {
            for &(used, bytes) in &s.checking_samples {
                max_check_used = max_check_used.max(used);
                if bytes > 0 {
                    let ratio = used as f64 / bytes as f64;
                    if ratio > max_check_ratio {
                        max_check_ratio = ratio;
                        max_check_bytes = bytes;
                    }
                }
            }
            for &(used, bytes) in &s.producer_core_samples {
                max_core_used = max_core_used.max(used);
                if bytes > 0 {
                    let ratio = used as f64 / bytes as f64;
                    if ratio > max_core_ratio {
                        max_core_ratio = ratio;
                        max_core_bytes = bytes;
                    }
                }
            }
            for &(used, bytes) in &s.decode_samples {
                max_decode_used = max_decode_used.max(used);
                if bytes > 0 {
                    let ratio = used as f64 / bytes as f64;
                    if ratio > max_decode_ratio {
                        max_decode_ratio = ratio;
                        max_decode_bytes = bytes;
                    }
                }
            }
            if let Some((used, bytes)) = s.link_sample {
                max_link_used = max_link_used.max(used);
                if bytes > 0 {
                    let ratio = used as f64 / bytes as f64;
                    if ratio > max_link_ratio {
                        max_link_ratio = ratio;
                        max_link_bytes = bytes;
                    }
                }
            }
        }
    }

    eprintln!(
        "AD-0019 calibration ({} entries): \
         check max_used={max_check_used} max_ratio={max_check_ratio:.3} (at B={max_check_bytes}) | \
         core max_used={max_core_used} max_ratio={max_core_ratio:.3} (at B={max_core_bytes}) | \
         decode max_used={max_decode_used} max_ratio={max_decode_ratio:.3} (at B={max_decode_bytes}) | \
         link max_used={max_link_used} max_ratio={max_link_ratio:.3} (at B={max_link_bytes})",
        entries.len()
    );

    // Confirm every calibrated entry also passes under the production budgets (no ceiling!).
    let prod_cache = TempDir::new("calibration-prod");
    for entry in &entries {
        let cfg = RunConfiguration::new(entry.clone(), std_roots.clone())
            .with_cache_dir(prod_cache.path().to_path_buf());
        let (cold, _) = compile_incremental_stats(cfg.clone(), None, None)
            .expect("cold build passes production AD-0019 budget");
        let (warm, _) = compile_incremental_stats(cfg, None, None)
            .expect("warm build passes production AD-0019 budget");
        assert_eq!(
            execute(&cold).unwrap().value_display(),
            execute(&warm).unwrap().value_display()
        );
    }
}

// ---------------------------------------------------------------------------
// 12. Hygienic private helper signature edit invalidates template consumer
// ---------------------------------------------------------------------------

#[test]
fn hygienic_private_helper_signature_edit_invalidates_template_consumer() {
    let dir = TempDir::new("hygienic-private-sig");
    let cache = TempDir::new("hygienic-private-sig-cache");

    let macros = dir.write(
        "macros.ash",
        "helper : Int -> Int\n\
         helper x = x + 1\n\
         pub syntax wrap $x:expr => {\n\
             helper $x\n\
         }\n",
    );
    let entry = dir.write(
        "entry.ash",
        "import macros (syntax wrap)\n\
         main : Unit -> Int\n\
         main () = wrap 41\n",
    );
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let entry_canon = CanonicalModuleId::CanonicalPath(entry.clone());

    let (p1, _) = compile_incremental_stats(cfg.clone(), None, None).expect("build 1");
    assert_eq!(execute(&p1).unwrap().value_display(), "42");

    // Body-only edit to private helper (same signature Int -> Int) keeps entry cached!
    fs::write(
        &macros,
        "helper : Int -> Int\n\
         helper x = x + 2\n\
         pub syntax wrap $x:expr => {\n\
             helper $x\n\
         }\n",
    )
    .unwrap();
    let (p2, s2) = compile_incremental_stats(cfg.clone(), None, None).expect("build 2");
    assert_eq!(execute(&p2).unwrap().value_display(), "43");
    assert!(
        s2.hit_modules.contains(&entry_canon),
        "body-only edit to hygienic private helper with unchanged type must keep template consumer cached"
    );

    // Signature-changing edit to private helper (Int -> Int to String -> String)
    // WITHOUT changing template tokens MUST invalidate entry.ash!
    fs::write(
        &macros,
        "helper : String -> String\n\
         helper s = s\n\
         pub syntax wrap $x:expr => {\n\
             helper $x\n\
         }\n",
    )
    .unwrap();
    let err = compile_incremental_stats(cfg, None, None)
        .expect_err("template consumer must invalidate and detect Int vs String mismatch");
    assert!(
        matches!(err, PrebuiltCompileError::Compile(_)),
        "expected compile type mismatch error, got {err:?}"
    );

    // Updating entry.ash to match the new String -> String helper compiles cleanly.
    fs::write(
        &entry,
        "import macros (syntax wrap)\n\
         main : Unit -> String\n\
         main () = wrap \"ok\"\n",
    )
    .unwrap();
    let cfg_str = RunConfiguration::new(entry, ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (p3, _) = compile_incremental_stats(cfg_str, None, None).expect("build 3");
    assert_eq!(execute(&p3).unwrap().value_display(), "\"ok\"");
}

// ---------------------------------------------------------------------------
// 13. Cross-module procedural transformer helper edit invalidates macro
//     consumer only while macro owner and non-macro consumer stay cached
// ---------------------------------------------------------------------------

#[test]
fn cross_module_procedural_transformer_helper_edit_invalidates_macro_consumer_only() {
    let dir = TempDir::new("cross-mod-proc-macro");
    let cache = TempDir::new("cross-mod-proc-macro-cache");

    let helper_mod = dir.write(
        "helper_mod.ash",
        "pub helper_digits : Unit -> String\n\
         helper_digits () = \"10\"\n",
    );
    let _macro_mod = dir.write(
        "macros.ash",
        "import @builtin.compiler.syntax as Syntax\n\
         import helper_mod (helper_digits)\n\
         pub syntax magic $x:expr => using expand_magic\n\
         pub plain : Int -> Int\n\
         plain x = x + 1\n\
         expand_magic : Syntax.Input -> Syntax.MacroResult ! {Syntax.Ops}\n\
         expand_magic input = {\n\
             let origin = Syntax.invocation_origin(input)\n\
             match Syntax.make_token(Syntax.IntegerLiteral, helper_digits ()) {\n\
                 Syntax.MadeToken(tok) => Syntax.Expanded(Syntax.Syntax(Syntax.MoreNodes(Syntax.TokenNode(tok, origin), Syntax.NoNodes)))\n\
                 _ => Syntax.Rejected(Syntax.MacroDiagnostic(\"bad token\", origin, Syntax.NoOrigins))\n\
             }\n\
         }\n",
    );
    let macro_user = dir.write(
        "macro_user.ash",
        "import macros (syntax magic)\n\
         main : Unit -> Int\n\
         main () = magic 0\n",
    );
    let plain_user = dir.write(
        "plain_user.ash",
        "import macros (plain)\n\
         main : Unit -> Int\n\
         main () = plain 41\n",
    );

    let cfg_macro = RunConfiguration::new(macro_user.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let cfg_plain = RunConfiguration::new(plain_user.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());

    let (m1, _) = compile_incremental_stats(cfg_macro.clone(), None, None).expect("macro build 1");
    assert_eq!(execute(&m1).unwrap().value_display(), "10");
    let (pl1, _) = compile_incremental_stats(cfg_plain.clone(), None, None).expect("plain build 1");
    assert_eq!(execute(&pl1).unwrap().value_display(), "42");

    // Edit ONLY the body of the imported helper module (signature unchanged!).
    fs::write(
        &helper_mod,
        "pub helper_digits : Unit -> String\n\
         helper_digits () = \"99\"\n",
    )
    .unwrap();

    let macro_user_canon = CanonicalModuleId::CanonicalPath(macro_user);
    let plain_user_canon = CanonicalModuleId::CanonicalPath(plain_user);

    let (m2, m2_stats) = compile_incremental_stats(cfg_macro, None, None).expect("macro build 2");
    assert_eq!(execute(&m2).unwrap().value_display(), "99");
    assert!(
        m2_stats.checked_modules.contains(&macro_user_canon),
        "macro consumer must invalidate when cross-module procedural helper body changes"
    );

    let (pl2, pl2_stats) = compile_incremental_stats(cfg_plain, None, None).expect("plain build 2");
    assert_eq!(execute(&pl2).unwrap().value_display(), "42");
    assert!(
        pl2_stats.hit_modules.contains(&plain_user_canon),
        "non-macro consumer must stay cached when cross-module procedural helper body changes"
    );
}

// ---------------------------------------------------------------------------
// 14. Adversarial Origin chain exhausts decode budget before cloning blow-up
// ---------------------------------------------------------------------------

#[test]
fn adversarial_origin_chain_exhausts_decode_budget() {
    // Construct a synthetic section payload whose Origin table contains a
    // 500-node Origin::Generated chain (~3,000 bytes, quadratic clone weight
    // 500*501/2 = 125,250 > 32 * 3,000 = 96,000) and wrap it in a valid
    // container header so SHA-256 passes and decode_origin_table is exercised.
    let mut payload = Vec::new();
    // 1 module (Prelude)
    let canon = CanonicalModuleId::Prelude.canonical_bytes();
    payload.extend_from_slice(&1u32.to_le_bytes());
    payload.extend_from_slice(&(canon.len() as u32).to_le_bytes());
    payload.extend_from_slice(&canon);
    // 1 source (Some(mod 0), byte_len 10)
    payload.extend_from_slice(&1u32.to_le_bytes());
    payload.push(1);
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&10u32.to_le_bytes());
    // 0 kinds, 0 types
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&0u32.to_le_bytes());
    // 500 origins: entry 0 is Origin::Source, entries 1..500 are Origin::Generated(i - 1)
    let chain_len: u32 = 500;
    payload.extend_from_slice(&chain_len.to_le_bytes());
    payload.push(0); // Origin::Source
    payload.extend_from_slice(&0u32.to_le_bytes()); // source slot 0
    payload.extend_from_slice(&0u32.to_le_bytes()); // start
    payload.extend_from_slice(&1u32.to_le_bytes()); // end
    for i in 1..chain_len {
        payload.push(2); // Origin::Generated
        payload.extend_from_slice(&(i - 1).to_le_bytes()); // cause = i - 1
        payload.push(0); // GeneratedReason::TypeChecking
    }

    let container = super::assemble_container(
        crate::core::CoreDialectKind::Effect,
        CanonicalModuleId::Prelude,
        [0u8; 32],
        None,
        [
            (SectionTag::Summary, payload),
            (SectionTag::Syntax, Vec::new()),
            (SectionTag::Provenance, Vec::new()),
            (SectionTag::CoreIr, Vec::new()),
            (SectionTag::ExecMeta, Vec::new()),
        ],
    )
    .expect("assemble adversarial origin container");

    let reader = ModuleContainerReader::open(container.as_bytes()).expect("header valid");
    let mut remapper = ModuleRemapper::new();
    let err = reader
        .read_summary(&mut remapper)
        .expect_err("adversarial Origin chain must exhaust section_decode_work");
    assert_eq!(err, ContainerError::ResourceExhausted);
}

// ---------------------------------------------------------------------------
// 15. Forged ExecMeta Activation bounds and Summary dialect mismatch rejected
// ---------------------------------------------------------------------------

#[test]
fn forged_exec_meta_activation_bounds_and_summary_dialect_mismatch_rejected() {
    let dir = TempDir::new("forged-exec-summary");
    let cache = TempDir::new("forged-exec-summary-cache");
    let entry = dir.write(
        "entry.ash",
        "add1 : Int -> Int\n\
         add1 x = x + 1\n\
         main : Unit -> Int\n\
         main () = add1 41\n",
    );
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let _ = compile_incremental_stats(cfg, None, None).expect("build entry");
    let entry_canon = CanonicalModuleId::CanonicalPath(entry);
    let original =
        fs::read(find_cached_container_for(cache.path(), &entry_canon).unwrap()).unwrap();
    let orig_reader = ModuleContainerReader::open(&original).unwrap();
    let orig_summary = orig_reader
        .verified_section_bytes(SectionTag::Summary)
        .unwrap()
        .to_vec();
    let orig_syntax = orig_reader
        .verified_section_bytes(SectionTag::Syntax)
        .unwrap()
        .to_vec();
    let orig_prov = orig_reader
        .verified_section_bytes(SectionTag::Provenance)
        .unwrap()
        .to_vec();
    let orig_core = orig_reader
        .verified_section_bytes(SectionTag::CoreIr)
        .unwrap()
        .to_vec();

    let mut remapper = ModuleRemapper::new();
    let fragment = orig_reader.read_core_ir_effect(&mut remapper).unwrap();
    let node_count = fragment.node_count();
    let mut module_identities = std::collections::HashMap::new();
    module_identities.insert(fragment.module_id(), entry_canon.clone());

    let assert_activation_rejected =
        |label: &str, activation: crate::core::activation::Activation| {
            let forged_meta = crate::core::capture::ExecutionMetadata::from_container_parts(
                vec![None; node_count].into_boxed_slice(),
                vec![0u32; node_count].into_boxed_slice(),
                vec![activation].into_boxed_slice(),
                Box::new([]),
                Box::new([]),
                std::collections::HashMap::new(),
                vec![0u8; node_count].into_boxed_slice(),
                vec![None; node_count].into_boxed_slice(),
                Box::new([]),
            );
            let forged_bytes =
                super::core_codec::encode_exec_meta(&forged_meta, &module_identities).unwrap();
            let bad_container = super::assemble_container(
                crate::core::CoreDialectKind::Effect,
                entry_canon.clone(),
                orig_reader.header().semantic_hash,
                None,
                [
                    (SectionTag::Summary, orig_summary.clone()),
                    (SectionTag::Syntax, orig_syntax.clone()),
                    (SectionTag::Provenance, orig_prov.clone()),
                    (SectionTag::CoreIr, orig_core.clone()),
                    (SectionTag::ExecMeta, forged_bytes),
                ],
            )
            .unwrap();
            let bad_reader = ModuleContainerReader::open(bad_container.as_bytes()).unwrap();
            let mut local_remapper = ModuleRemapper::new();
            assert_eq!(
                bad_reader
                    .read_exec_meta(&fragment, &mut local_remapper)
                    .unwrap_err(),
                ContainerError::InvalidRecord,
                "expected InvalidRecord for {label}"
            );
        };

    // 15a. Forged ExecMeta with out-of-bounds Activation slot (`Operand::Slot(5)` when `slots == 1`).
    assert_activation_rejected(
        "out-of-bounds Operand::Slot",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 1,
            steps: vec![crate::core::activation::Step::Return(
                crate::core::activation::Operand::Slot(5),
            )]
            .into_boxed_slice(),
        },
    );

    // 15b. Forged ExecMeta with empty `steps` (`slen == 0`).
    assert_activation_rejected(
        "empty steps (slen == 0)",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: Box::new([]),
        },
    );

    // 15c. Forged ExecMeta with `target == slen` (Jump and Branch).
    assert_activation_rejected(
        "Jump target == slen",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: vec![
                crate::core::activation::Step::Jump(2),
                crate::core::activation::Step::Return(crate::core::activation::Operand::Slot(0)),
            ]
            .into_boxed_slice(),
        },
    );
    assert_activation_rejected(
        "Branch target == slen",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: vec![
                crate::core::activation::Step::Branch(crate::core::activation::Operand::Slot(0), 2),
                crate::core::activation::Step::Return(crate::core::activation::Operand::Slot(0)),
            ]
            .into_boxed_slice(),
        },
    );

    // 15d. Forged ExecMeta with backward/self jump (`target <= step_idx`).
    assert_activation_rejected(
        "self Jump target == step_idx",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: vec![
                crate::core::activation::Step::Jump(0),
                crate::core::activation::Step::Return(crate::core::activation::Operand::Slot(0)),
            ]
            .into_boxed_slice(),
        },
    );
    assert_activation_rejected(
        "backward Branch target < step_idx",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: vec![
                crate::core::activation::Step::Read,
                crate::core::activation::Step::Branch(crate::core::activation::Operand::Slot(0), 0),
                crate::core::activation::Step::Return(crate::core::activation::Operand::Slot(0)),
            ]
            .into_boxed_slice(),
        },
    );

    // 15e. Forged ExecMeta with non-returning final step.
    assert_activation_rejected(
        "non-returning final step",
        crate::core::activation::Activation {
            parameter: crate::resolved::BinderId::generated(0),
            inputs: 1,
            tuple: false,
            slots: 2,
            steps: vec![crate::core::activation::Step::Read].into_boxed_slice(),
        },
    );

    // 15f. Mismatched Summary dialect (header says Pure, Summary payload says Effect).
    let mismatched_dialect_container = super::assemble_container(
        crate::core::CoreDialectKind::Pure,
        entry_canon,
        orig_reader.header().semantic_hash,
        None,
        [
            (SectionTag::Summary, orig_summary),
            (SectionTag::Syntax, orig_syntax),
            (SectionTag::Provenance, orig_prov),
            (SectionTag::CoreIr, orig_core),
            (
                SectionTag::ExecMeta,
                orig_reader
                    .verified_section_bytes(SectionTag::ExecMeta)
                    .unwrap()
                    .to_vec(),
            ),
        ],
    )
    .unwrap();
    let mismatched_reader =
        ModuleContainerReader::open(mismatched_dialect_container.as_bytes()).unwrap();
    assert_eq!(
        mismatched_reader.read_summary(&mut remapper).unwrap_err(),
        ContainerError::DialectMismatch
    );
}

// ---------------------------------------------------------------------------
// 16. Cached entry module enforces full entry `main` contract on cache hit
// ---------------------------------------------------------------------------

#[test]
fn cached_entry_module_enforces_full_main_contract() {
    let dir = TempDir::new("cached-entry-contract");
    let cache = TempDir::new("cached-entry-contract-cache");

    // `bad_domain.ash` defines `pub main : Int -> Int`, valid as an imported
    // library dependency, invalid as an entry module (`MainDomain`).
    let bad_domain = dir.write(
        "bad_domain.ash",
        "pub main : Int -> Int\n\
         main x = x + 1\n",
    );
    let ok_caller = dir.write(
        "ok_caller.ash",
        "import bad_domain (main as bump)\n\
         main : Unit -> Int\n\
         main () = bump 41\n",
    );

    // Cache `bad_domain.ash` as a dependency first.
    let cfg_ok = RunConfiguration::new(ok_caller, ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (ok_prog, _) = compile_incremental_stats(cfg_ok, None, None).expect("cache bad_domain");
    assert_eq!(execute(&ok_prog).unwrap().value_display(), "42");

    // Now run `bad_domain.ash` directly as the entry module — it hits the cache,
    // and MUST still be rejected with `EntryReason::MainDomain`!
    let cfg_bad = RunConfiguration::new(bad_domain.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let bad_canon = CanonicalModuleId::CanonicalPath(bad_domain);
    let mut stats = IncrementalCacheStats::default();
    let err = crate::driver::incremental_cache::compile_path_incremental_with_stats(
        cfg_bad,
        crate::driver::ProvenanceRetention::Retain,
        None,
        Some(&mut stats),
        None,
    )
    .expect_err("cached invalid entry module must be rejected");
    assert!(
        stats.hit_modules.contains(&bad_canon),
        "bad_domain.ash should have been loaded via cache hit"
    );
    match err {
        PrebuiltCompileError::Compile(crate::driver::FileFailure::Pipeline(diag)) => {
            assert!(
                matches!(
                    diag.failure(),
                    crate::driver::PipelineFailure::Entry(entry_err)
                        if entry_err.reason() == crate::driver::EntryReason::MainDomain
                ),
                "expected EntryReason::MainDomain, got {:?}",
                diag.failure()
            );
        }
        other => panic!("expected EntryReason::MainDomain, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 17. Cached template with `template_escapes` pre-links adapters & expands
// ---------------------------------------------------------------------------

#[test]
fn cached_template_with_escapes_expands_on_warm_consumer() {
    let dir = TempDir::new("cached-template-escapes");
    let cache = TempDir::new("cached-template-escapes-cache");

    let forms = dir.write(
        "forms.ash",
        "import @builtin.compiler.syntax as Syntax\n\
         pub syntax declaration: (make_ident) $name:ident => {\n\
             pub ${ $name } : Unit -> Int\n\
             ${ $name } () = 42\n\
         }\n",
    );
    let entry_v1 = dir.write(
        "entry.ash",
        "import forms (syntax make_ident)\n\
         make_ident answer\n\
         main : Unit -> Int\n\
         main () = answer ()\n",
    );

    // Verify baseline non-incremental compile succeeds first.
    let baseline = crate::driver::compile_path(RunConfiguration::new(
        entry_v1.clone(),
        ModuleRoots::empty(),
    ))
    .expect("baseline compile_path");
    assert_eq!(execute(&baseline).unwrap().value_display(), "42");

    // Cold build caches `forms.ash` (with `template_escapes`).
    let cfg = RunConfiguration::new(entry_v1.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let (p1, _) = compile_incremental_stats(cfg.clone(), None, None).expect("cold build");
    assert_eq!(execute(&p1).unwrap().value_display(), "42");

    // Edit `entry.ash` so it MUST re-check while `forms.ash` is a cache HIT
    // (forcing `prepopulate_cached_transformers_for_selections` to pre-link
    // `forms.ash`'s `template_escapes` adapters!).
    fs::write(
        &entry_v1,
        "import forms (syntax make_ident)\n\
         make_ident compute\n\
         main : Unit -> Int\n\
         main () = compute ()\n",
    )
    .unwrap();
    let forms_canon = CanonicalModuleId::CanonicalPath(forms);
    let (p2, s2) = compile_incremental_stats(cfg, None, None).expect("warm template escape expand");
    assert_eq!(execute(&p2).unwrap().value_display(), "42");
    assert!(
        s2.hit_modules.contains(&forms_canon),
        "forms.ash must be satisfied from cache while expanding template_escapes"
    );
}

#[test]
fn quotations_and_generators_expand_in_a_rechecked_consumer_of_warm_producers() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/macros/fixtures");
    for (group, entry, producers, expected) in [
        (
            "escapes",
            "quote_roundtrip.ash",
            &["quote_roundtrip_forms.ash", "identity_forms.ash"][..],
            "42",
        ),
        (
            "escapes",
            "early_nested.ash",
            &["early_nested_forms.ash"][..],
            "44",
        ),
        ("generators", "main.ash", &["forms.ash"][..], "310"),
        ("generators", "reset.ash", &["forms.ash"][..], "1010"),
    ] {
        let fixtures = fixtures.join(group);
        let dir = TempDir::new("cached-quotation");
        let cache = TempDir::new("cached-quotation-cache");
        let contents = fs::read_to_string(fixtures.join(entry)).unwrap();
        let entry = dir.write(entry, &contents);
        let producer_ids = producers
            .iter()
            .map(|name| {
                let contents = fs::read_to_string(fixtures.join(name)).unwrap();
                CanonicalModuleId::CanonicalPath(dir.write(name, &contents))
            })
            .collect::<Vec<_>>();
        let entry_id = CanonicalModuleId::CanonicalPath(entry.clone());
        let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
            .with_cache_dir(cache.path().to_path_buf());
        let (cold, _) = compile_incremental_stats(config.clone(), None, None).expect("cold build");
        assert_eq!(execute(&cold).unwrap().value_display(), expected);

        fs::write(&entry, format!("\n{contents}")).unwrap();
        let (warm, stats) = compile_incremental_stats(config.clone(), None, None)
            .unwrap_or_else(|error| panic!("recheck {}: {error:?}", entry.display()));
        assert_eq!(execute(&warm).unwrap().value_display(), expected);
        assert!(stats.checked_modules.contains(&entry_id));
        for id in &producer_ids {
            assert!(stats.hit_modules.contains(id), "{id} must be a cache hit");
            assert!(
                !stats.checked_modules.contains(id),
                "{id} must skip checking"
            );
        }
        let expected = if expected == "44" {
            let producer = dir.path().join("early_nested_forms.ash");
            let changed = fs::read_to_string(&producer)
                .unwrap()
                .replace("{ 10 }", "{ 20 }");
            fs::write(&producer, changed).unwrap();
            let (changed, stats) = compile_incremental_stats(config.clone(), None, None)
                .expect("a same-width quote edit must invalidate the consumer");
            assert!(stats.checked_modules.contains(&entry_id));
            assert_eq!(execute(&changed).unwrap().value_display(), "84");
            "84"
        } else {
            expected
        };

        let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
        let (_, artifacts) = compile_path_with_local_artifacts(config.clone())
            .expect("verify the producer artifacts against source");
        for name in producers {
            fs::remove_file(dir.path().join(name)).unwrap();
        }
        let (absent, sections) =
            with_section_read_tracking(|| compile_path_with_prebuilt_modules(config, &artifacts));
        let absent =
            absent.unwrap_or_else(|error| panic!("source-absent {}: {error:?}", entry.display()));
        assert_eq!(execute(&absent).unwrap().value_display(), expected);
        for id in &producer_ids {
            assert_eq!(sections.count(id, SectionTag::Provenance), 0);
        }
    }
}

// ---------------------------------------------------------------------------
// 18. Adversarial `constructor_count` in untrusted Summary exhausts budget
// ---------------------------------------------------------------------------

#[test]
fn adversarial_constructor_count_exhausts_decode_budget() {
    let dir = TempDir::new("adversarial-ctor-count");
    let cache = TempDir::new("adversarial-ctor-count-cache");
    let entry = dir.write(
        "opaque_mod.ash",
        "pub opaque type AdversarialSecret = HiddenSecret\n\
         main : Unit -> Int\n\
         main () = 42\n",
    );
    let cfg = RunConfiguration::new(entry.clone(), ModuleRoots::empty())
        .with_cache_dir(cache.path().to_path_buf());
    let _ = compile_incremental_stats(cfg, None, None).expect("build opaque_mod");
    let canon = CanonicalModuleId::CanonicalPath(entry);
    let original = fs::read(find_cached_container_for(cache.path(), &canon).unwrap()).unwrap();
    let orig_reader = ModuleContainerReader::open(&original).unwrap();
    let mut summary_bytes = orig_reader
        .verified_section_bytes(SectionTag::Summary)
        .unwrap()
        .to_vec();

    // Locate the `ExportSummary::nominals` entry for `"AdversarialSecret"` (the
    // last occurrence of its length-prefixed name in `SectionTag::Summary`) and
    // forge `constructor_count = 0x1000_0000`.
    let mut needle = Vec::new();
    let name = b"AdversarialSecret";
    needle.extend_from_slice(&(name.len() as u32).to_le_bytes());
    needle.extend_from_slice(name);
    let pos = summary_bytes
        .windows(needle.len())
        .rposition(|w| w == needle.as_slice())
        .expect("find ExportSummary nominal entry");
    // Layout after name: NominalTypeId (9B: mod 4B + decl 4B + lexical 1B)
    // + kind (1B) + usage (1B) + support (1B if None, 5B if Some(empty))
    // + parameter_count (4B) + constructor_count (4B).
    let support_off = pos + needle.len() + 9 + 1 + 1;
    let support_len = match summary_bytes[support_off] {
        0 => 1,
        1 => 1 + 4,
        other => panic!("unexpected support tag {other}"),
    };
    let ctor_count_offset = support_off + support_len + 4;
    assert_eq!(
        &summary_bytes[ctor_count_offset..ctor_count_offset + 4],
        &1u32.to_le_bytes(),
        "expected original constructor_count == 1"
    );
    summary_bytes[ctor_count_offset..ctor_count_offset + 4]
        .copy_from_slice(&0x1000_0000u32.to_le_bytes());

    let forged_container = super::assemble_container(
        crate::core::CoreDialectKind::Effect,
        canon,
        orig_reader.header().semantic_hash,
        None,
        [
            (SectionTag::Summary, summary_bytes),
            (
                SectionTag::Syntax,
                orig_reader
                    .verified_section_bytes(SectionTag::Syntax)
                    .unwrap()
                    .to_vec(),
            ),
            (
                SectionTag::Provenance,
                orig_reader
                    .verified_section_bytes(SectionTag::Provenance)
                    .unwrap()
                    .to_vec(),
            ),
            (
                SectionTag::CoreIr,
                orig_reader
                    .verified_section_bytes(SectionTag::CoreIr)
                    .unwrap()
                    .to_vec(),
            ),
            (
                SectionTag::ExecMeta,
                orig_reader
                    .verified_section_bytes(SectionTag::ExecMeta)
                    .unwrap()
                    .to_vec(),
            ),
        ],
    )
    .unwrap();

    let forged_reader = ModuleContainerReader::open(forged_container.as_bytes()).unwrap();
    let mut remapper = ModuleRemapper::new();
    assert_eq!(
        forged_reader.read_summary(&mut remapper).unwrap_err(),
        ContainerError::ResourceExhausted
    );
}

#[test]
fn independent_artifact_receipt_rechecks_dependency_and_syntax_premises() {
    let dir = TempDir::new("independent-dependencies");
    let ordinary = "no prelude\npub result : Unit -> Int\nresult () = 42\n";
    let forms_source = "no prelude\npub syntax identity $value:expr => {\n    $value\n}\n";
    let imports = dir.write("imports.ash", ordinary);
    let forms = dir.write("forms.ash", forms_source);
    let producer = dir.write(
        "producer.ash",
        "no prelude\nimport imports (result)\nimport forms (syntax identity, syntax identity as also_identity)\npub answer : Unit -> Int\nanswer () = identity (result(()))\n",
    );
    let entry = dir.write(
        "entry.ash",
        "no prelude\nimport producer (answer)\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    let config = RunConfiguration::new(entry, ModuleRoots::empty());
    let (_, artifacts) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let producer_id = CanonicalModuleId::CanonicalPath(producer.clone());
    let artifact = dir.path().join("producer.ashm");
    artifacts
        .artifact(&producer_id)
        .unwrap()
        .publish(&artifact)
        .unwrap();
    fs::remove_file(producer).unwrap();
    let receipts = dir.path().join("receipts");
    let mut supplied = PrebuiltModuleProvider::new();
    supplied.insert_independent_file(producer_id.clone(), artifact, Some(receipts));

    let (cold, cold_stats) =
        compile_incremental_stats(config.clone(), Some(&supplied), None).unwrap();
    assert_eq!(execute(&cold).unwrap().value_display(), "42");
    assert_eq!(cold_stats.independent_core_checks, 1);
    assert_eq!(cold_stats.independent_receipt_hits, 0);
    let (_, warm_stats) = compile_incremental_stats(config.clone(), Some(&supplied), None).unwrap();
    assert_eq!(warm_stats.independent_core_checks, 0);
    assert_eq!(warm_stats.independent_receipt_hits, 1);

    fs::write(
        &imports,
        "no prelude\npub result : Unit -> Bool\nresult () = true\n",
    )
    .unwrap();
    let complained_about = |path| {
        assert!(matches!(
            compile_path_with_prebuilt_modules(config.clone(), &supplied),
            Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::PremiseMismatch {
                producer, dependency,
            })) if producer == producer_id && dependency == CanonicalModuleId::CanonicalPath(path)
        ));
    };
    complained_about(imports.clone());
    fs::write(&imports, format!("\n{ordinary}")).unwrap();
    complained_about(imports.clone());
    fs::write(imports, ordinary).unwrap();
    fs::write(&forms, forms_source.replace("$value\n", "21    \n")).unwrap();
    complained_about(forms.clone());

    fs::write(&forms, forms_source).unwrap();
    let mut mixed = supplied.clone();
    mixed.insert(
        artifacts
            .artifact(&CanonicalModuleId::CanonicalPath(forms))
            .unwrap()
            .clone(),
    );
    assert!(matches!(
        compile_path_with_prebuilt_modules(config, &mixed),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::Corrupt {
                error: ContainerError::IndependentProfile("source-absent syntax providers"),
                ..
            }
        ))
    ));
}

#[test]
fn independent_artifact_rejects_rehashed_summary_and_incompatible_bytes() {
    let dir = TempDir::new("independent-tamper");
    let producer_source = "no prelude\npub answer : Unit -> Int\nanswer () = 42\n";
    let producer = dir.write("producer.ash", producer_source);
    let entry = dir.write(
        "entry.ash",
        "no prelude\nimport producer (answer)\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
    let (_, artifacts) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let producer_id = CanonicalModuleId::CanonicalPath(producer.clone());
    let artifact = artifacts.artifact(&producer_id).unwrap();
    let original = artifact.as_bytes();
    let reader = artifact.reader();
    let mut remapper = ModuleRemapper::new();
    let decoded = reader.read_summary(&mut remapper).unwrap();
    let forged = decoded.summary.mutate_for_test(true, |draft| {
        let answer = &mut draft.definitions[0];
        answer.local_dependencies = Box::new([answer.binder]);
    });
    let identities = decoded
        .summary
        .module_identities()
        .iter()
        .cloned()
        .collect();
    let sources = std::collections::HashMap::from([(
        decoded.summary.provenance().source_id.unwrap(),
        (
            producer_id.clone(),
            decoded.summary.provenance().source_byte_len,
        ),
    )]);
    let forged_bytes = super::summary_codec::encode_summary_section(
        &forged,
        decoded.export_summary.as_deref(),
        &[],
        None,
        &identities,
        &sources,
        &[],
    )
    .unwrap();
    let mut payloads = [
        SectionTag::Summary,
        SectionTag::Syntax,
        SectionTag::Provenance,
        SectionTag::CoreIr,
        SectionTag::ExecMeta,
    ]
    .map(|tag| (tag, reader.verified_section_bytes(tag).unwrap().to_vec()));
    payloads[0].1 = forged_bytes;
    let forged = super::assemble_container(
        crate::core::CoreDialectKind::Effect,
        producer_id.clone(),
        forged.semantic_hash(),
        None,
        payloads,
    )
    .unwrap();
    let original_payloads = || {
        [
            SectionTag::Summary,
            SectionTag::Syntax,
            SectionTag::Provenance,
            SectionTag::CoreIr,
            SectionTag::ExecMeta,
        ]
        .map(|tag| (tag, reader.verified_section_bytes(tag).unwrap().to_vec()))
    };
    let mut bad_provenance = original_payloads();
    let mut fragment = reader.read_core_ir_effect(&mut remapper).unwrap();
    bad_provenance[2].1 = super::summary_codec::encode_provenance_section(
        &decoded.summary,
        &fragment,
        None,
        None,
        &identities,
        &sources,
    )
    .unwrap();
    fragment.resolved_binders = Box::default();
    let mut bad_inventory = original_payloads();
    bad_inventory[3].1 =
        super::core_codec::encode_core_ir_effect(&fragment, &identities, &sources, &[], [0; 32])
            .unwrap();
    let with_payloads = |payloads| {
        super::assemble_container(
            crate::core::CoreDialectKind::Effect,
            producer_id.clone(),
            decoded.summary.semantic_hash(),
            None,
            payloads,
        )
        .unwrap()
    };
    let bad_provenance = with_payloads(bad_provenance);
    let bad_inventory = with_payloads(bad_inventory);
    let private_dir = dir.path().join("private");
    let _ = compile_path(config.clone().with_cache_dir(private_dir.clone())).unwrap();
    let private_hit = find_cached_container_for(&private_dir, &producer_id).unwrap();

    let disk = dir.path().join("producer.ashm");
    let receipts = dir.path().join("receipts");
    let mut supplied = PrebuiltModuleProvider::new();
    supplied.insert_independent_file(producer_id.clone(), disk.clone(), Some(receipts.clone()));
    fs::remove_file(producer).unwrap();
    let load = |bytes: &[u8]| {
        fs::write(&disk, bytes).unwrap();
        compile_path_with_prebuilt_modules(config.clone(), &supplied)
    };
    assert!(matches!(
        load(forged.as_bytes()),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::IndependentValidation { .. }
        ))
    ));
    assert!(matches!(
        load(bad_provenance.as_bytes()),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::Corrupt { .. }
        ))
    ));
    assert!(matches!(
        load(bad_inventory.as_bytes()),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::IndependentValidation { .. }
        ))
    ));
    assert!(!receipts.exists());
    assert!(matches!(
        load(&fs::read(private_hit).unwrap()),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::Corrupt {
                error: ContainerError::IndependentProfile(_),
                ..
            }
        ))
    ));
    for (offset, error) in [
        (8, ContainerError::UnsupportedFormatVersion),
        (12, ContainerError::CompilerMismatch),
        (44, ContainerError::DialectMismatch),
        (45, ContainerError::MilestoneMismatch),
        (
            reader.section_len(SectionTag::Summary)
                + reader.section_entry(SectionTag::Summary).unwrap().offset as usize
                - 1,
            ContainerError::ChecksumMismatch(SectionTag::Summary),
        ),
    ] {
        let mut bad = original.to_vec();
        bad[offset] ^= if offset == 44 { 1 } else { 0xff };
        assert!(
            matches!(load(&bad), Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::Corrupt { error: actual, .. })) if actual == error),
            "{error:?}"
        );
    }
    assert!(matches!(
        load(&vec![0; 16 * 1024 * 1024 + 1]),
        Err(PrebuiltCompileError::Prebuilt(
            PrebuiltModuleError::Corrupt {
                error: ContainerError::ResourceExhausted,
                ..
            }
        ))
    ));
    assert!(!receipts.exists());

    let program = load(original).unwrap();
    assert_eq!(execute(&program).unwrap().value_display(), "42");
    let receipt = fs::read_dir(&receipts)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let good = fs::read(&receipt).unwrap();
    for offset in [good.len() - 64, good.len() - 1] {
        let mut wrong_receipt = good.clone();
        wrong_receipt[offset] ^= 0xff;
        fs::write(&receipt, wrong_receipt).unwrap();
        let (_, stats) = compile_incremental_stats(config.clone(), Some(&supplied), None).unwrap();
        assert_eq!(stats.independent_receipt_hits, 0);
        assert_eq!(stats.independent_core_checks, 1);
        assert_eq!(fs::read(&receipt).unwrap(), good);
    }
}

#[test]
fn independent_artifact_accepts_a_different_dependency_discovery_order() {
    let dir = TempDir::new("independent-dependency-order");
    dir.write(
        "first.ash",
        "no prelude\npub left : Unit -> Int\nleft () = 20\n",
    );
    dir.write(
        "second.ash",
        "no prelude\npub right : Unit -> Int\nright () = 22\n",
    );
    let producer = dir.write(
        "producer.ash",
        "no prelude\nimport first (left)\nimport second (right)\npub answer : Unit -> (Int, Int)\nanswer () = (left(()), right(()))\n",
    );
    let entry = dir.write(
        "entry.ash",
        "no prelude\nimport producer (answer)\nmain : Unit -> (Int, Int)\nmain () = answer(())\n",
    );
    let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
    let (_, artifacts) = compile_path_with_local_artifacts(config.clone()).unwrap();
    let producer_id = CanonicalModuleId::CanonicalPath(producer.clone());
    let artifact = dir.path().join("producer.ashm");
    artifacts
        .artifact(&producer_id)
        .unwrap()
        .publish(&artifact)
        .unwrap();
    fs::remove_file(producer).unwrap();
    fs::write(
        entry,
        "no prelude\nimport second (right)\nimport producer (answer)\nmain : Unit -> (Int, Int)\nmain () = answer(())\n",
    ).unwrap();
    let mut supplied = PrebuiltModuleProvider::new();
    supplied.insert_independent_file(producer_id, artifact, None);

    let compiled = compile_path_with_prebuilt_modules(config, &supplied).unwrap();
    assert_eq!(execute(&compiled).unwrap().value_display(), "(20, 22)");
}

#[test]
fn declaration_syntax_rechecks_the_consumer_before_a_summary_cache_hit() {
    let dir = TempDir::new("declaration-consumer-profile");
    let cache = TempDir::new("declaration-consumer-profile-cache");
    let producer = CanonicalModuleId::CanonicalPath(dir.write(
        "forms.ash",
        "pub syntax keep $value:expr => {\n$value\n}\n\
         pub syntax declaration: (constant) $name:ident => {\n\
         $name : Unit -> Int\n$name () = 42\n}\n",
    ));
    let expression = dir.write(
        "expression.ash",
        "import forms (syntax keep)\nmain : Unit -> Int\nmain () = keep 42\n",
    );
    let declaration = dir.write(
        "declaration.ash",
        "import forms (syntax constant)\nconstant answer\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    for (entry, warm_summary_hit) in [(expression, true), (declaration, false)] {
        let canonical = CanonicalModuleId::CanonicalPath(entry.clone());
        let config =
            RunConfiguration::new(entry, ModuleRoots::empty()).with_cache_dir(cache.path().into());
        let (cold, _) = compile_incremental_stats(config.clone(), None, None).unwrap();
        assert_eq!(execute(&cold).unwrap().value_display(), "42");
        let (warm, stats) = compile_incremental_stats(config, None, None).unwrap();
        assert_eq!(execute(&warm).unwrap().value_display(), "42");
        assert!(stats.hit_modules.contains(&producer));
        assert_eq!(stats.hit_modules.contains(&canonical), warm_summary_hit);
        assert_eq!(
            stats.checked_modules.contains(&canonical),
            !warm_summary_hit
        );
    }
}

#[test]
fn source_absent_selected_syntax_rechecks_the_consumer_before_a_summary_cache_hit() {
    let dir = TempDir::new("source-absent-declaration-profile");
    let cache = TempDir::new("source-absent-declaration-profile-cache");
    let forms = dir.write(
        "forms.ash",
        "pub syntax declaration: (constant) $name:ident => {\n\
         $name : Unit -> Int\n$name () = 42\n}\n",
    );
    let selected = dir.write(
        "selected.ash",
        "import forms (syntax constant)\nconstant answer\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    let passive = dir.write(
        "passive.ash",
        "import forms as Forms\nmain : Unit -> Int\nmain () = 42\n",
    );
    let (_, artifacts) = compile_path_with_local_artifacts(RunConfiguration::new(
        selected.clone(),
        ModuleRoots::empty(),
    ))
    .unwrap();
    let forms_id = CanonicalModuleId::CanonicalPath(forms.clone());
    let mut provider = PrebuiltModuleProvider::new();
    provider.insert(artifacts.artifact(&forms_id).unwrap().clone());
    fs::remove_file(forms).unwrap();

    for (entry, warm_summary_hit) in [(selected, false), (passive, true)] {
        let canonical = CanonicalModuleId::CanonicalPath(entry.clone());
        let config =
            RunConfiguration::new(entry, ModuleRoots::empty()).with_cache_dir(cache.path().into());
        let (cold, cold_stats) =
            compile_incremental_stats(config.clone(), Some(&provider), None).unwrap();
        assert_eq!(execute(&cold).unwrap().value_display(), "42");
        assert!(cold_stats.checked_modules.contains(&canonical));
        assert!(find_cached_container_for(cache.path(), &canonical).is_some());
        let (warm, stats) = compile_incremental_stats(config, Some(&provider), None).unwrap();
        assert_eq!(execute(&warm).unwrap().value_display(), "42");
        assert_eq!(stats.hit_modules.contains(&canonical), warm_summary_hit);
        assert_eq!(
            stats.checked_modules.contains(&canonical),
            !warm_summary_hit
        );
    }
}

#[test]
fn private_contract_cache_requires_source_correspondence_before_reuse() {
    let dir = TempDir::new("source-backed-contract");
    let cache = TempDir::new("source-backed-contract-cache");
    let provider = CanonicalModuleId::CanonicalPath(dir.write(
        "provider.ash",
        "pub answer : Unit -> Int ensures result = 42\nanswer () = 42\n",
    ));
    let entry = dir.write(
        "entry.ash",
        "import provider (answer)\nmain : Unit -> Int\nmain () = answer(())\n",
    );
    let config =
        RunConfiguration::new(entry, ModuleRoots::empty()).with_cache_dir(cache.path().into());

    let (_, cold) = compile_incremental_stats(config.clone(), None, None).unwrap();
    assert!(cold.source_reauthenticated_modules.is_empty());
    let (warm_program, warm) = compile_incremental_stats(config.clone(), None, None).unwrap();
    assert!(warm.checked_modules.contains(&provider));
    assert!(warm.source_reauthenticated_modules.contains(&provider));
    assert!(!warm.hit_modules.contains(&provider));
    assert_eq!(execute(&warm_program).unwrap().value_display(), "42");

    let cache_path = find_cached_container_for(cache.path(), &provider).unwrap();
    let raw = fs::read(&cache_path).unwrap();
    let reader = ModuleContainerReader::open(&raw).unwrap();
    assert!(reader.has_contract_audit());
    let header = reader.header();
    let base =
        SectionTag::REQUIRED.map(|tag| (tag, reader.verified_section_bytes(tag).unwrap().to_vec()));
    let mut forged = reader
        .verified_section_bytes(SectionTag::ContractAudit)
        .unwrap()
        .to_vec();
    let last = forged.last_mut().unwrap();
    *last ^= 1;
    let compose = |audit, key| {
        super::assemble_container_with_audit(
            header.dialect,
            header.canonical_id.clone(),
            header.semantic_hash,
            key,
            base.clone(),
            audit,
        )
        .unwrap()
    };
    let claimed_independent = compose(Some(forged.clone()), None);
    let independent_reader = ModuleContainerReader::open(claimed_independent.as_bytes()).unwrap();
    assert_eq!(
        independent_reader.check_independent_input(&provider),
        Err(ContainerError::IndependentProfile(
            "source-backed contracts"
        ))
    );

    for audit in [Some(forged), None] {
        let invalid = compose(audit, header.cache_input_key);
        fs::write(&cache_path, invalid.as_bytes()).unwrap();
        let (program, repaired) = compile_incremental_stats(config.clone(), None, None).unwrap();
        assert_eq!(execute(&program).unwrap().value_display(), "42");
        assert!(repaired.checked_modules.contains(&provider));
        assert!(!repaired.source_reauthenticated_modules.contains(&provider));
        assert!(repaired.corrupt_quarantined > 0);
        assert!(
            ModuleContainerReader::open(&fs::read(&cache_path).unwrap())
                .unwrap()
                .has_contract_audit()
        );
    }
}

#[test]
fn stripped_contract_artifact_is_admitted_only_as_runtime_core() {
    let dir = TempDir::new("source-free-runtime-only");
    let cache = TempDir::new("source-free-runtime-only-cache");
    let source = dir.write(
        "provider.ash",
        "no prelude\npub answer : Unit -> Int ensures result = 99 by unsafe assume\nanswer () = 42\n",
    );
    let provider = CanonicalModuleId::CanonicalPath(source.clone());
    let runtime_entry =
        "no prelude\nimport provider (answer)\nmain : Unit -> Int\nmain () = answer(())\n";
    let entry = dir.write("entry.ash", runtime_entry);
    let config = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
    compile_incremental_stats(
        config.clone().with_cache_dir(cache.path().into()),
        None,
        None,
    )
    .unwrap();
    let private = fs::read(find_cached_container_for(cache.path(), &provider).unwrap()).unwrap();
    let reader = ModuleContainerReader::open(&private).unwrap();
    assert!(reader.has_contract_audit());
    let header = reader.header();
    assert!(header.cache_input_key.is_some());
    let payloads =
        SectionTag::REQUIRED.map(|tag| (tag, reader.verified_section_bytes(tag).unwrap().to_vec()));
    let stripped = super::assemble_container(
        header.dialect,
        provider.clone(),
        header.semantic_hash,
        None,
        payloads,
    )
    .unwrap();
    let artifact = dir.path().join("provider.ashm");
    stripped.publish(&artifact).unwrap();
    fs::remove_file(source).unwrap();

    let mut supplied = PrebuiltModuleProvider::new();
    supplied.insert_independent_file(
        provider.clone(),
        artifact,
        Some(dir.path().join("receipts")),
    );
    let runtime = compile_path_with_prebuilt_modules(config.clone(), &supplied).unwrap();
    assert_eq!(execute(&runtime).unwrap().value_display(), "42");

    dir.write(
        "checked.ash",
        "no prelude\npub good : Unit -> Int ensures result = 0\ngood () = 0\n",
    );
    fs::write(
        entry,
        runtime_entry.replace(
            "import provider (answer)",
            "import provider (answer)\nimport checked as Checked",
        ),
    )
    .unwrap();
    assert!(matches!(
        compile_path_with_prebuilt_modules(config, &supplied),
        Err(PrebuiltCompileError::Prebuilt(PrebuiltModuleError::Corrupt {
            canonical_id,
            error: ContainerError::IndependentProfile(
                "contract graphs require authenticated producer provenance"
            ),
        })) if canonical_id == provider
    ));
}
