#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"))]

#[path = "support/warm_runtime.rs"]
mod warm_runtime;

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const SCALAR: &str = "invert : Bool -> Bool\ninvert value = match value {\n    true => false\n    false => true\n}\n\nmain : Unit -> Bool\nmain () = invert false\n";

struct Fixture(PathBuf);

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_native_nominal_observers_live_in_the_provider() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let provider = fixture.0.join("provider.ash");
    let producer = r#"pub opaque type Chain<A> = End(A)
    | More(Chain<A>)

deep : (Int, Chain<Bool>) -> Chain<Bool>
deep (n, current) = match n == 600 {
    true => current
    false => deep(n + 1, More(current))
}

pub make : Bool -> Chain<Bool>
make value = deep(0, End(value))

pub opaque type Unused = Hidden(Bool)
"#;
    fs::write(&provider, producer).unwrap();
    fs::write(
        fixture.0.join("entry.ash"),
        "import provider as P\n\nmain : Unit -> P.Chain<Bool>\nmain () = P.make true\n",
    )
    .unwrap();
    let before = fixture.build_and_compare_cached(&cache);
    let objects = fixture.cached_native_objects(&cache);
    assert_eq!(objects.len(), 2);
    let mut observer_definitions = 0;
    let mut observer_imports = 0;
    let mut provider_object = None;
    let mut caller_object = None;
    let mut observer_symbol = None;
    for path in objects.keys() {
        let symbols = Command::new("llvm-nm-21").arg(path).output().unwrap();
        check_success(&symbols);
        for line in String::from_utf8(symbols.stdout).unwrap().lines() {
            if line.contains("__ash_v2_w_") {
                observer_definitions += usize::from(line.contains(" T "));
                observer_imports += usize::from(line.contains(" U "));
                if line.contains(" T ") {
                    provider_object = Some(path.clone());
                }
                if line.contains(" U ") {
                    caller_object = Some(path.clone());
                    observer_symbol = line.split_whitespace().last().map(str::to_owned);
                }
            }
        }
    }
    assert_eq!((observer_definitions, observer_imports), (2, 1));
    let symbols = Command::new("llvm-nm-21")
        .arg(fixture.0.join("program"))
        .output()
        .unwrap();
    check_success(&symbols);
    assert_eq!(
        String::from_utf8_lossy(&symbols.stdout)
            .matches("__ash_v2_w_")
            .count(),
        1
    );

    let provider_object = provider_object.unwrap();
    let original = fs::read(&provider_object).unwrap();
    check_success(
        &Command::new("llvm-objcopy-21")
            .arg(format!("--localize-symbol={}", observer_symbol.unwrap()))
            .arg(&provider_object)
            .output()
            .unwrap(),
    );
    use sha2::{Digest, Sha256};
    let record_path = provider_object.with_extension("ashn");
    let mut record = fs::read(&record_path).unwrap();
    let digest_offset = record.len() - 32;
    record[digest_offset..].copy_from_slice(&Sha256::digest(fs::read(&provider_object).unwrap()));
    fs::write(&record_path, record).unwrap();
    assert_eq!(fixture.build_and_compare_cached(&cache), before);
    assert_eq!(fs::read(&provider_object).unwrap(), original);

    let (path, clang) = fixture.clang_probe(
        r#"#!/usr/bin/env python3
import os
import pathlib
import sys

for arg in sys.argv[1:]:
    if '-c' in sys.argv and arg.endswith('.ll') and 'define hidden { i1, ptr } @__ash_s0_f0(' in pathlib.Path(arg).read_text():
        marker = os.environ.get('ASH_ENTRY_CODEGEN')
        if marker is None:
            sys.exit('opaque provider layout change recompiled the entry object')
        pathlib.Path(marker).touch()
os.execv(os.environ['ASH_REAL_CLANG'], [os.environ['ASH_REAL_CLANG'], *sys.argv[1:]])
"#,
    );
    let entry = fixture.0.join("entry.ash");
    let output = fixture.0.join("program");
    let observed_build = || {
        let mut build = fixture.build_options(
            &output,
            true,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        );
        build
            .env("PATH", &path)
            .env("ASH_REAL_CLANG", &clang)
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&entry);
        build
    };
    // The LLVM receipt cannot admit an object whose binding record is missing.
    fs::remove_file(caller_object.unwrap().with_extension("ashn")).unwrap();
    let codegen_marker = fixture.0.join("entry-codegen");
    check_success(
        &observed_build()
            .env("ASH_ENTRY_CODEGEN", &codegen_marker)
            .output()
            .unwrap(),
    );
    assert!(codegen_marker.is_file());

    // Inserting a private constructor changes the provider's discriminants.
    // The consumer must continue to use its existing object and render via P.
    fs::write(
        &provider,
        producer.replace("= End(A)", "= Extra(Bool)\n    | End(A)"),
    )
    .unwrap();
    check_success(
        &observed_build()
            .env_remove("ASH_ENTRY_CODEGEN")
            .output()
            .unwrap(),
    );
    let native = Command::new(output).output().unwrap();
    check_success(&native);
    assert_eq!(native.stdout, before);
    let report = fixture.build_with_glue_limit(
        &cache,
        "@__ash_s0_control_limit_value = hidden constant i64 -1",
        "@__ash_s0_control_limit_value = hidden constant i64 0",
    );
    assert!(report.contains(r#""value":"complete""#), "{report}");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_native_nominal_consumers_resolve_recursive_slots() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    fs::write(
        fixture.0.join("provider.ash"),
        r#"pub type Chain = End
    | Link((Bool, Chain))

pub cycle : Unit -> Chain
cycle () = {
    let rec saved : Chain = Link((true, saved))
    saved
}
"#,
    )
    .unwrap();
    fs::write(
        fixture.0.join("entry.ash"),
        r#"import provider as P

main : Unit -> Bool
main () = match P.cycle () {
    P.End => false
    P.Link((_, next)) => match next {
        P.End => false
        P.Link((value, _)) => value
    }
}
"#,
    )
    .unwrap();
    assert_eq!(fixture.build_and_compare_cached(&cache), b"true : Bool\n");
    assert_eq!(fixture.cached_native_objects(&cache).len(), 2);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_native_newtype_observer_recovers_opaque_word() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    fs::write(
        fixture.0.join("provider.ash"),
        r#"pub opaque newtype Token = Token(Bool)

pub issue : Bool -> Token
issue value = Token(value)

pub invert : Token -> Token
invert (Token value) = match value {
    true => Token(false)
    false => Token(true)
}
"#,
    )
    .unwrap();
    fs::write(
        fixture.0.join("entry.ash"),
        "import provider as P\n\nmain : Unit -> P.Token\nmain () = P.invert(P.issue false)\n",
    )
    .unwrap();
    assert!(
        fixture
            .build_and_compare_cached(&cache)
            .starts_with(b"true : ")
    );
    assert_eq!(fixture.cached_native_objects(&cache).len(), 2);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_native_closures_cross_object_boundaries() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let provider = fixture.0.join("provider.ash");
    fs::write(
        fixture.0.join("entry.ash"),
        r#"import provider as P

deep : (Int, Bool -> Bool) -> Bool
deep (count, callback) = match count == 600 {
    true => callback true
    false => match deep(count + 1, callback) {
        true => true
        false => false
    }
}

main : Unit -> Bool
main () = match P.call(P.identity ()) {
    true => deep(0, P.capture true)
    false => false
}
"#,
    )
    .unwrap();
    let write_provider = |result| {
        fs::write(
            &provider,
            format!(
                "pub identity : Unit -> (Bool -> Bool)\nidentity () = fn(value) {{\n    value\n}}\n\n\
                 pub call : (Bool -> Bool) -> Bool\ncall callback = callback true\n\n\
                 pub capture : Bool -> (Bool -> Bool)\ncapture saved = fn(value) {{\n    match value {{\n        true => {result}\n        false => saved\n    }}\n}}\n"
            ),
        )
        .unwrap();
    };
    write_provider("saved");
    assert_eq!(fixture.build_and_compare_cached(&cache), b"true : Bool\n");
    let before = fixture.cached_native_objects(&cache);
    assert_eq!(
        before.len(),
        2,
        "provider and entry must compile separately"
    );
    write_provider("false");
    assert_eq!(fixture.build_and_compare_cached(&cache), b"false : Bool\n");
    let after = fixture.cached_native_objects(&cache);
    assert_eq!(after.len(), 3);
    for (path, modified) in before {
        assert_eq!(after.get(&path), Some(&modified));
    }
    // Both old and current producer generations are cached. Corrupt the
    // binding revision for every current-path candidate and require recovery.
    for path in after.keys() {
        let path = path.with_extension("ashn");
        let mut bytes = fs::read(&path).unwrap();
        bytes[b"ASHNAT\0".len()] = 1;
        fs::write(path, bytes).unwrap();
    }
    assert_eq!(fixture.build_and_compare_cached(&cache), b"false : Bool\n");
    assert_eq!(
        after
            .keys()
            .filter(|path| fs::read(path.with_extension("ashn")).unwrap()[b"ASHNAT\0".len()] == 2)
            .count(),
        2
    );

    fs::write(
        &provider,
        r#"pub capture : Bool -> (Bool -> Bool)
capture saved = fn(value) {
    match (18446744073709551616 + 1 == 18446744073709551617) {
        true => saved
        false => value
    }
}
"#,
    )
    .unwrap();
    fs::write(
        fixture.0.join("entry.ash"),
        "import provider as P\n\nmain : Unit -> Bool\nmain () = (P.capture true) false\n",
    )
    .unwrap();
    assert_eq!(fixture.build_and_compare_cached(&cache), b"true : Bool\n");
    let report =
        fixture.build_with_glue_limit(&cache, "i64 18446744073709551615, i32 0", "i64 1, i32 0");
    assert!(report.contains("runtime.work-budget-exhausted"), "{report}");
    assert!(report.contains(r#""value":"complete""#), "{report}");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_scalar_modules_reuse_two_callers_after_provider_edit() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let provider = fixture.0.join("provider.ash");
    let callers = ["first", "second"].map(|name| fixture.0.join(format!("{name}.ash")));
    fs::write(
        &callers[0],
        r#"import provider as P

pub forward : Bool -> Bool
forward x = P.change x

main : Unit -> Bool
main () = forward true
"#,
    )
    .unwrap();
    fs::write(
        &callers[1],
        r#"import provider as P

pub forward : Bool -> Bool
forward x = P.change x

deep : Int -> Bool
deep count = match count == 600 {
    true => forward false
    false => match deep(count + 1) {
        true => true
        false => false
    }
}

main : Unit -> Bool
main () = deep 0
"#,
    )
    .unwrap();
    let build = |caller: &Path| {
        let output = caller.with_extension("exe");
        check_success(
            &fixture
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--cache-dir")
                .arg(&cache)
                .arg(caller)
                .output()
                .unwrap(),
        );
        let output = Command::new(output).output().unwrap();
        check_success(&output);
        let core = fixture
            .ash_command()
            .arg("--cache-dir")
            .arg(&cache)
            .arg(caller)
            .output()
            .unwrap();
        check_success(&core);
        assert_eq!(output.stdout, core.stdout);
        assert_eq!(output.stderr, core.stderr);
        output.stdout
    };
    let objects = || {
        let cache = ash::build::module_cache::ModuleCache::new(cache.clone());
        fs::read_dir(cache.native_cache_dir())
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
            .map(|path| {
                (
                    path.clone(),
                    fs::metadata(path).unwrap().modified().unwrap(),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    fs::write(&provider, "pub change : Bool -> Bool\nchange x = x\n").unwrap();
    assert_eq!(build(&callers[0]), b"true : Bool\n");
    assert_eq!(build(&callers[1]), b"false : Bool\n");
    let before = objects();
    assert_eq!(before.len(), 3);
    let ir = fs::read_dir(fixture.0.join(".ash-build"))
        .unwrap()
        .flat_map(|project| fs::read_dir(project.unwrap().path()).unwrap())
        .map(|file| file.unwrap().path())
        .filter(|file| file.extension().is_some_and(|ext| ext == "ll"))
        .map(|file| fs::read_to_string(file).unwrap())
        .collect::<Vec<_>>();
    assert!(ir.iter().any(|source| {
        source
            .lines()
            .any(|line| line.contains("musttail call") && line.contains("@__ash_v2_f_"))
    }));
    assert!(ir.iter().any(|source| {
        source
            .lines()
            .any(|line| line.contains("call ptr @__ash_v2_p_") && line.contains("ptr %"))
    }));

    fs::write(
        &provider,
        r#"pub change : Bool -> Bool
change x = match 18446744073709551616 + 1 == 18446744073709551617 {
    true => match x {
        true => false
        false => true
    }
    false => x
}
"#,
    )
    .unwrap();
    assert_eq!(build(&callers[0]), b"false : Bool\n");
    assert_eq!(build(&callers[1]), b"true : Bool\n");
    let after = objects();
    assert_eq!(after.len(), 4);
    for (path, modified) in before {
        assert_eq!(after.get(&path), Some(&modified), "{}", path.display());
    }

    // The test compiler changes the invocation work limit in glue alone.
    // Both modules must still come from the already admitted cache.
    let (path, clang) = fixture.clang_probe(
        r#"#!/usr/bin/env python3
import os
import pathlib
import sys
for argument in sys.argv[1:]:
    if argument.endswith("ash-glue.ll"):
        source = pathlib.Path(argument)
        text = source.read_text()
        assert "i64 18446744073709551615, i32 0" in text
        source.write_text(text.replace("i64 18446744073709551615, i32 0", "i64 12, i32 0"))
os.execv(os.environ["ASH_REAL_CLANG"], [os.environ["ASH_REAL_CLANG"], *sys.argv[1:]])
"#,
    );
    let failed = fixture.0.join("limited");
    check_success(
        &fixture
            .build_options(
                &failed,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            )
            .env("PATH", path)
            .env("ASH_REAL_CLANG", clang)
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&callers[0])
            .output()
            .unwrap(),
    );
    let failure = Command::new(&failed)
        .args(["--message-format", "json"])
        .output()
        .unwrap();
    assert_eq!(failure.status.code(), Some(2));
    assert!(failure.stdout.is_empty());
    let report = String::from_utf8(failure.stderr).unwrap();
    assert!(report.contains("runtime.work-budget-exhausted"), "{report}");
    assert!(report.contains(r#""value":"complete""#), "{report}");
    assert_eq!(objects(), after);

    fs::remove_file(provider).unwrap();
    fs::remove_dir_all(ash::build::module_cache::ModuleCache::new(cache.clone()).core_cache_dir())
        .unwrap();
    let rejected = fixture
        .build_options(
            &fixture.0.join("native-only"),
            false,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        )
        .arg("--cache-dir")
        .arg(&cache)
        .arg(&callers[0])
        .output()
        .unwrap();
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("provider"));
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_scalar_module_admission_rebuilds_invalid_pairs() {
    use ash::build::module_cache::{ModuleCache, hash_source_bytes};
    use ash::module::CanonicalModuleId;

    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let provider = fixture.0.join("provider.ash");
    let caller = fixture.0.join("caller.ash");
    let output = fixture.0.join("program");
    fs::write(&provider, "pub change : Bool -> Bool\nchange x = x\n").unwrap();
    fs::write(
        &caller,
        "import provider as P\nmain : Unit -> Bool\nmain () = P.change true\n",
    )
    .unwrap();
    let build = || {
        check_success(
            &fixture
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--cache-dir")
                .arg(&cache)
                .arg(&caller)
                .output()
                .unwrap(),
        )
    };
    build();
    let paths = fs::read_dir(ModuleCache::new(cache.clone()).native_cache_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
        .collect::<Vec<_>>();
    assert_eq!(paths.len(), 2);
    let symbols = Command::new("llvm-nm-21").arg(&paths[0]).output().unwrap();
    check_success(&symbols);
    let (entry, object) = if String::from_utf8_lossy(&symbols.stdout).contains("__ash_s0_f0") {
        (&paths[0], &paths[1])
    } else {
        (&paths[1], &paths[0])
    };
    let sidecar = object.with_extension("ashn");
    let original = fs::read(object).unwrap();
    let record = fs::read(&sidecar).unwrap();

    fs::write(object, &original[..original.len() - 1]).unwrap();
    build();
    assert_eq!(fs::read(object).unwrap(), original);

    for offset in [b"ASHNAT\0".len(), record.len() - 33] {
        let mut altered = record.clone();
        altered[offset] ^= 1;
        fs::write(&sidecar, altered).unwrap();
        build();
        assert_eq!(fs::read(&sidecar).unwrap(), record);
    }

    for (flag, value) in [
        ("--add-symbol", "unexpected_global=.text:0,global,function"),
        (
            "--redefine-sym",
            "__ash_s0_enter_control=undeclared_external",
        ),
    ] {
        let forged = fixture.0.join("changed.o");
        check_success(
            &Command::new("llvm-objcopy-21")
                .args([flag, value])
                .arg(object)
                .arg(&forged)
                .output()
                .unwrap(),
        );
        let bytes = fs::read(forged).unwrap();
        let mut altered = record.clone();
        altered[record.len() - 32..].copy_from_slice(&hash_source_bytes(&bytes));
        fs::write(object, bytes).unwrap();
        fs::write(&sidecar, altered).unwrap();
        build();
        assert_eq!(fs::read(object).unwrap(), original);
    }

    let runtime = object.with_file_name("libash_rt_v1.a");
    let runtime_digest = object.with_file_name("libash_rt_v1.a.sha256");
    let canonical_runtime = fs::read(&runtime).unwrap();
    check_success(
        &Command::new("llvm-ar-21")
            .args(["d"])
            .arg(&runtime)
            .arg("control.o")
            .output()
            .unwrap(),
    );
    let missing_control = fs::read(&runtime).unwrap();
    let hash: String = hash_source_bytes(&missing_control)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    fs::write(runtime_digest, hash).unwrap();
    {
        let _cold = warm_runtime::ColdRuntime::allow(&fixture.0);
        build();
    }
    assert_eq!(fs::read(runtime).unwrap(), canonical_runtime);

    let entry_record = entry.with_extension("ashn");
    let original_entry = fs::read(&entry_record).unwrap();
    let id =
        CanonicalModuleId::CanonicalPath(fs::canonicalize(provider).unwrap()).canonical_bytes();
    let position = original_entry
        .windows(id.len())
        .position(|bytes| bytes == id)
        .unwrap();
    let mut broken_premise = original_entry.clone();
    broken_premise[position + id.len()] ^= 1;
    fs::write(&entry_record, broken_premise).unwrap();
    build();
    assert_eq!(fs::read(entry_record).unwrap(), original_entry);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_module_tuple_and_transitive_foreign_library_link() {
    let fixture = Fixture::new();
    let provider = fixture.0.join("provider.ash");
    let caller = fixture.0.join("caller.ash");
    let c = fixture.0.join("native.c");
    let object = fixture.0.join("native.o");
    let archive = fixture.0.join("libnative.a");
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let output = fixture.0.join("program");
    let source = r#"import @builtin.machine as M

pub foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Touch : Unit -> Unit { name "ash_task_provider" callable touch }
}

pub available : Unit -> Bool
available () = true

pub probe : (Bool, M.I32) -> Bool ! {Touch}
probe values = inspect values

inspect : (Bool, M.I32) -> Bool ! {Touch}
inspect (flag, value) = {
    let () = touch ()
    match flag {
        true => M.i32_to_int value == 42
        false => false
    }
}
"#;
    fs::write(&provider, source).unwrap();
    fs::write(
        &caller,
        r#"import @builtin.machine as M
import provider as P

main : Unit -> Bool ! {P.Touch}
main () = match M.i32_from_int 42 {
    M.I32Converted(value) => {
        let args = (true, value)
        match P.available () {
            true => P.probe args
            false => false
        }
    }
    _ => false
}
"#,
    )
    .unwrap();
    fs::write(&c, "void ash_task_provider(void) {}\n").unwrap();
    check_success(
        &Command::new("clang-21")
            .arg("-c")
            .arg(c)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap(),
    );
    check_success(
        &Command::new("llvm-ar-21")
            .arg("rcs")
            .arg(&archive)
            .arg(object)
            .output()
            .unwrap(),
    );
    let build = |input: Option<&Path>| {
        let mut command = fixture.build_options(
            &output,
            true,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        );
        if let Some(path) = input {
            command.arg("--native-static").arg(path);
        }
        command
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&caller)
            .output()
            .unwrap()
    };
    check_success(&build(Some(&archive)));
    let result = Command::new(&output).output().unwrap();
    check_success(&result);
    assert_eq!(result.stdout, b"true : Bool\n");
    let missing = build(None);
    assert!(!missing.status.success());
    assert_eq!(
        Command::new(&output).output().unwrap().stdout,
        result.stdout
    );

    let native_cache = ash::build::module_cache::ModuleCache::new(cache.clone());
    let objects = fs::read_dir(native_cache.native_cache_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
        .collect::<Vec<_>>();
    assert_eq!(objects.len(), 2);
    let selected = fixture.static_archive(
        "selected",
        r#"
#include <stdio.h>
extern void ash_task_companion(void);
void ash_task_provider(void) {
    ash_task_companion();
    puts("selected");
}
"#,
    );
    let competitor = fixture.static_archive(
        "competitor",
        r#"
#include <stdio.h>
void ash_task_companion(void) {}
void ash_task_provider(void) { puts("competitor"); }
"#,
    );
    for _ in 0..2 {
        check_success(
            &fixture
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--native-static-for")
                .arg(format!("Fixture={}", selected.display()))
                .arg("--native-static")
                .arg(&competitor)
                .arg("--cache-dir")
                .arg(&cache)
                .arg(&caller)
                .output()
                .unwrap(),
        );
        let result = Command::new(&output).output().unwrap();
        check_success(&result);
        assert_eq!(result.stdout, b"selected\ntrue : Bool\n");
    }
    let linked = fs::read_dir(fixture.0.join(".ash-build"))
        .unwrap()
        .map(|p| p.unwrap().path())
        .find(|path| {
            fs::read_to_string(path.join("native-build.log"))
                .is_ok_and(|log| log.contains("standalone modules: hits=2 codegen=0"))
                && path.join("native-archive-0.o").is_file()
        })
        .expect("warm multi-object link with selected archive");
    let symbols = Command::new("llvm-nm-21")
        .args(["--defined-only", "--extern-only"])
        .arg(linked.join("ash-program.o"))
        .output()
        .unwrap();
    check_success(&symbols);
    let names = String::from_utf8(symbols.stdout).unwrap();
    assert_eq!(names.split_whitespace().last(), Some("main"));
    assert_eq!(names.lines().count(), 1);
    let shared = fixture.0.join("libnative.so");
    check_success(
        &Command::new("clang-21")
            .args(["-shared", "-fPIC"])
            .arg(fixture.0.join("native.c"))
            .arg("-o")
            .arg(&shared)
            .output()
            .unwrap(),
    );
    check_success(
        &fixture
            .build_options(
                &output,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            )
            .arg("--native-shared-for")
            .arg(format!("Fixture={}", shared.display()))
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&caller)
            .output()
            .unwrap(),
    );
    let shared_result = Command::new(&output).output().unwrap();
    check_success(&shared_result);
    assert_eq!(shared_result.stdout, result.stdout);

    let dormant = fixture.0.join("dormant.ash");
    for effects in ["", " ! {P.Touch}"] {
        fs::write(
            &dormant,
            format!(
                "import provider as P\nmain : Unit -> Bool{effects}\nmain () = P.available ()\n",
            ),
        )
        .unwrap();
        for _ in 0..2 {
            check_success(
                &fixture
                    .build_options(
                        &output,
                        true,
                        Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                    )
                    .arg("--cache-dir")
                    .arg(&cache)
                    .arg(&dormant)
                    .output()
                    .unwrap(),
            );
            assert_eq!(
                Command::new(&output).output().unwrap().stdout,
                b"true : Bool\n"
            );
        }
    }
    let collision = objects
        .iter()
        .find_map(|path| {
            let symbols = Command::new("llvm-nm-21")
                .args(["--defined-only", "--extern-only"])
                .arg(path)
                .output()
                .unwrap();
            check_success(&symbols);
            String::from_utf8(symbols.stdout)
                .unwrap()
                .lines()
                .filter_map(|line| line.split_whitespace().last())
                .find(|name| name.starts_with("__ash_v2_f_"))
                .map(str::to_owned)
        })
        .unwrap();
    fs::write(provider, source.replace("ash_task_provider", &collision)).unwrap();
    let rejected = build(Some(&archive));
    assert!(!rejected.status.success());
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("collides with a native module export")
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_keeps_declared_provider_slots_when_entry_switches_foreign_calls() {
    let fixture = Fixture::new();
    let provider = fixture.0.join("provider.ash");
    let caller = fixture.0.join("caller.ash");
    fs::write(&provider, "pub probe : Unit -> Bool\nprobe () = true\n").unwrap();
    let archive = fixture.static_archive(
        "foreign",
        r#"#include <stdio.h>
void ash_test_a(void) { puts("a"); }
void ash_test_b(void) { puts("b"); }
"#,
    );
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    for (slot, (called, expected_hits)) in [("a", "hits=0 codegen=2"), ("b", "hits=1 codegen=1")]
        .into_iter()
        .enumerate()
    {
        fs::write(
            &caller,
            format!(
                r#"import provider as P

foreign library Foreign {{
    profile "x86_64-unknown-linux-gnu"
    symbol A : Unit -> Unit {{ name "ash_test_a" callable a }}
    symbol B : Unit -> Unit {{ name "ash_test_b" callable b }}
}}

main : Unit -> Bool ! {{A, B}}
main () = {{
    let () = {called} ()
    P.probe ()
}}
"#
            ),
        )
        .unwrap();
        let directory = fixture.0.join(called);
        fs::create_dir(&directory).unwrap();
        let output = directory.join("program");
        check_success(
            &fixture
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--native-static-for")
                .arg(format!("Foreign={}", archive.display()))
                .arg("--cache-dir")
                .arg(&cache)
                .arg(&caller)
                .output()
                .unwrap(),
        );
        let run = Command::new(output).output().unwrap();
        check_success(&run);
        assert_eq!(run.stdout, format!("{called}\ntrue : Bool\n").as_bytes());
        let project = fs::read_dir(directory.join(".ash-build"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap();
        let log = fs::read_to_string(project.path().join("native-build.log")).unwrap();
        assert!(log.contains(expected_hits), "{log}");
        let adapter = fs::read_to_string(project.path().join("native-adapter-0.ll")).unwrap();
        assert!(
            adapter.contains(&format!("@__ash_s0_provider{slot} =")),
            "{adapter}"
        );
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_reuses_caller_when_producer_switches_foreign_calls() {
    let fixture = Fixture::new();
    let producer = fixture.0.join("producer.ash");
    let caller = fixture.0.join("entry.ash");
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let archive = fixture.static_archive(
        "foreign",
        r#"#include <stdio.h>
void actual_first(void) { puts("first"); }
void actual_second(void) { puts("second"); }
"#,
    );
    // The declaration template captures the private effect identities for main.
    // The two native callables stay private to the producer.
    let source = r#"foreign library Fixture {
    profile "x86_64-unknown-linux-gnu"
    symbol First : Unit -> Unit { name "actual_first" callable first }
    symbol Second : Unit -> Unit { name "actual_second" callable second }
}

pub probe : Unit -> Bool ! {First, Second}
probe () = {
    let () = first ()
    true
}

pub syntax declaration: (make_entry) $entry:ident => {
    $entry : Unit -> Bool ! {First, Second}
    $entry () = probe ()
}
"#;
    fs::write(
        &caller,
        "import producer (syntax make_entry)\nmake_entry main\n",
    )
    .unwrap();
    let build = |called: &str, dormant: &str, expected_reuse: &str| {
        let directory = fixture.0.join(called);
        fs::create_dir(&directory).unwrap();
        let output = directory.join("program");
        check_success(
            &fixture
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--native-static-for")
                .arg(format!("Fixture={}", archive.display()))
                .arg("--cache-dir")
                .arg(&cache)
                .arg(&caller)
                .output()
                .unwrap(),
        );
        let run = Command::new(output).output().unwrap();
        check_success(&run);
        assert_eq!(run.stdout, format!("{called}\ntrue : Bool\n").as_bytes());
        let project = fs::read_dir(directory.join(".ash-build"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        let log = fs::read_to_string(project.join("native-build.log")).unwrap();
        assert!(log.contains(expected_reuse), "{log}");
        let adapter = fs::read_to_string(project.join("native-adapter-0.ll")).unwrap();
        assert!(adapter.contains(&format!("actual_{called}")), "{adapter}");
        assert!(!adapter.contains(&format!("actual_{dormant}")), "{adapter}");
        project
    };

    fs::write(&producer, source).unwrap();
    let before = build("first", "second", "hits=0 codegen=2");
    let caller_ir = fs::read_to_string(before.join("ash-module-1.ll")).unwrap();
    assert!(
        caller_ir
            .lines()
            .any(|line| { line.starts_with("define hidden ") && line.contains("@__ash_s0_f0(") })
    );

    fs::write(
        &producer,
        source.replace("let () = first ()", "let () = second ()"),
    )
    .unwrap();
    let after = build("second", "first", "hits=1 codegen=1");
    assert!(after.join("ash-module-0.ll").is_file());
    assert!(!after.join("ash-module-1.ll").exists());
    assert_eq!(
        fs::read(before.join("ash-module-1.o")).unwrap(),
        fs::read(after.join("ash-module-1.o")).unwrap(),
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_module_links_reject_incompatible_direct_foreign_signatures() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let caller = fixture.0.join("caller.ash");
    let output = fixture.0.join("program");
    fs::write(
        fixture.0.join("first.ash"),
        r#"pub foreign library First {
    profile "x86_64-unknown-linux-gnu"
    symbol Call : Unit -> Unit { name "ash_task_same" callable call }
}
"#,
    )
    .unwrap();
    fs::write(
        fixture.0.join("second.ash"),
        r#"import @builtin.machine as M
pub foreign library Second {
    profile "x86_64-unknown-linux-gnu"
    symbol Call : M.I32 -> Unit { name "ash_task_same" callable call }
}
"#,
    )
    .unwrap();
    let archive = fixture.static_archive("direct", "void ash_task_same(void) {}");
    let build = || {
        fixture
            .build_options(
                &output,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            )
            .arg("--native-static")
            .arg(&archive)
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&caller)
            .output()
            .unwrap()
    };
    let conflict = || {
        fs::write(
            &caller,
            r#"import @builtin.machine as M
import first as A
import second as B

main : Unit -> Unit ! {A.Call, B.Call}
main () = {
    let () = A.call ()
    match M.i32_from_int 7 {
        M.I32Converted(value) => B.call value
        _ => ()
    }
}
"#,
        )
        .unwrap()
    };
    let reject = || {
        let rejected = build();
        assert!(!rejected.status.success());
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            diagnostic.contains("incompatible checked signatures"),
            "{diagnostic}"
        );
    };
    conflict();
    reject();
    fs::write(
        &caller,
        "import first as A\nmain : Unit -> Unit ! {A.Call}\nmain () = A.call ()\n",
    )
    .unwrap();
    check_success(&build());
    conflict();
    reject();
    assert_eq!(
        Command::new(&output).output().unwrap().stdout,
        b"() : Unit\n"
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_module_cache_keeps_whole_program_implementation_evidence() {
    let fixture = Fixture::new();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    let caller = fixture.0.join("caller.ash");
    let output = fixture.0.join("program");
    fs::write(
        &caller,
        r#"import @builtin.machine as M

pub interface Probe<A> {
    probe : A -> Bool
}

pub impl Probe<Bool> {
    probe value = value
}

pub impl Probe<M.I32> {
    probe _ = false
}

main : Unit -> Bool
main () = probe true
"#,
    )
    .unwrap();
    check_success(
        &fixture
            .build_options(
                &output,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            )
            .arg("--cache-dir")
            .arg(&cache)
            .arg(&caller)
            .output()
            .unwrap(),
    );
    let result = Command::new(output).output().unwrap();
    check_success(&result);
    assert_eq!(result.stdout, b"true : Bool\n");
}

impl Fixture {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "ash-standalone-build-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("LLVM build fixture: {error}"),
            }
        }
    }

    fn static_archive(&self, name: &str, source: &str) -> PathBuf {
        let c = self.0.join(format!("{name}.c"));
        let object = self.0.join(format!("{name}.o"));
        let archive = self.0.join(format!("lib{name}.a"));
        fs::write(&c, source).unwrap();
        check_success(
            &Command::new("clang-21")
                .arg("-c")
                .arg(c)
                .arg("-o")
                .arg(&object)
                .output()
                .unwrap(),
        );
        check_success(
            &Command::new("llvm-ar-21")
                .arg("rcs")
                .arg(&archive)
                .arg(object)
                .output()
                .unwrap(),
        );
        archive
    }

    fn build_command(&self, entry: &Path, output: &Path, standalone: bool) -> Command {
        self.build_command_with_std(
            entry,
            output,
            standalone,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        )
    }

    fn build_command_with_std(
        &self,
        entry: &Path,
        output: &Path,
        standalone: bool,
        std: &Path,
    ) -> Command {
        let mut command = self.build_options(output, standalone, std);
        command.arg(entry);
        command
    }

    fn ash_command(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_ash"));
        command
            .env_remove("ASH_CACHE_DIR")
            .env("XDG_CACHE_HOME", self.0.join("xdg-cache"));
        command
    }

    fn build_options(&self, output: &Path, standalone: bool, std: &Path) -> Command {
        let mut command = self.ash_command();
        let cache = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target"));
        command.arg("build").arg("--output").arg(output);
        if standalone {
            command.args(["--backend", "standalone"]);
            if let Some(cache) = warm_runtime::cache_dir() {
                command.env("ASH_CACHE_DIR", cache);
            }
        } else {
            command
                .arg("--cargo-target-dir")
                .arg(cache.join("ffi-native-hosts"));
        }
        command.arg("--root").arg(format!("std={}", std.display()));
        command
    }

    fn build_and_compare_cached(&self, cache: &Path) -> Vec<u8> {
        let entry = self.0.join("entry.ash");
        let output = self.0.join("program");
        check_success(
            &self
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--cache-dir")
                .arg(cache)
                .arg(&entry)
                .output()
                .unwrap(),
        );
        let native = Command::new(output).output().unwrap();
        let core = self.ash_command().arg(entry).output().unwrap();
        check_success(&native);
        check_success(&core);
        assert_eq!(native.stdout, core.stdout);
        assert_eq!(native.stderr, core.stderr);
        native.stdout
    }

    fn cached_native_objects(
        &self,
        cache: &Path,
    ) -> std::collections::BTreeMap<PathBuf, std::time::SystemTime> {
        let directory =
            ash::build::module_cache::ModuleCache::new(cache.to_owned()).native_cache_dir();
        fs::read_dir(directory)
            .into_iter()
            .flatten()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
            .map(|path| {
                let modified = fs::metadata(&path).unwrap().modified().unwrap();
                (path, modified)
            })
            .collect()
    }

    fn build_with_glue_limit(&self, cache: &Path, from: &str, to: &str) -> String {
        let (path, clang) = self.clang_probe(
            r#"#!/usr/bin/env python3
import os
import pathlib
import sys

for arg in sys.argv[1:]:
    if '-c' in sys.argv and arg.endswith('ash-glue.ll'):
        source = pathlib.Path(arg)
        text = source.read_text()
        old, new = os.environ['ASH_LIMIT_FROM'], os.environ['ASH_LIMIT_TO']
        assert text.count(old) == 1
        source.write_text(text.replace(old, new))
os.execv(os.environ['ASH_REAL_CLANG'], [os.environ['ASH_REAL_CLANG'], *sys.argv[1:]])
"#,
        );
        let output = self.0.join("limited");
        check_success(
            &self
                .build_options(
                    &output,
                    true,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .env("PATH", path)
                .env("ASH_REAL_CLANG", clang)
                .env("ASH_LIMIT_FROM", from)
                .env("ASH_LIMIT_TO", to)
                .arg("--cache-dir")
                .arg(cache)
                .arg(self.0.join("entry.ash"))
                .output()
                .unwrap(),
        );
        let result = Command::new(output)
            .args(["--message-format", "json"])
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2));
        assert!(result.stdout.is_empty());
        String::from_utf8(result.stderr).unwrap()
    }

    fn clang_probe(&self, script: &str) -> (std::ffi::OsString, PathBuf) {
        let paths = std::env::var_os("PATH").unwrap();
        let clang = std::env::split_paths(&paths)
            .map(|directory| directory.join("clang-21"))
            .find(|candidate| candidate.is_file())
            .unwrap();
        let tools = self.0.join("tools");
        fs::create_dir_all(&tools).unwrap();
        let wrapper = tools.join("clang-21");
        fs::write(&wrapper, script).unwrap();
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o700)).unwrap();
        let path =
            std::env::join_paths(std::iter::once(tools).chain(std::env::split_paths(&paths)))
                .unwrap();
        (path, clang)
    }

    fn build(&self, entry: &Path, output: &Path, standalone: bool) -> Output {
        self.build_command(entry, output, standalone)
            .output()
            .unwrap()
    }

    fn assert_standalone_link(&self) {
        let projects = fs::read_dir(self.0.join(".ash-build")).unwrap();
        assert!(projects.filter_map(Result::ok).any(|entry| {
            let path = entry.path();
            path.join("ash-glue.o").is_file()
                && path.join("ash-program.o").is_file()
                && path.join("native-link.map").is_file()
                && !path.join("Cargo.toml").exists()
        }));
    }

    fn compare_after_source_removal(&self, source: &str) -> String {
        self.compare_modules_after_source_removal(source, &[])
    }

    fn compare_modules_after_source_removal(
        &self,
        source: &str,
        imports: &[(&str, &str)],
    ) -> String {
        let entry = self.0.join("entry.ash");
        let native = self.0.join("standalone");
        fs::write(&entry, source).unwrap();
        for (name, source) in imports {
            fs::write(self.0.join(name), source).unwrap();
        }
        let core = self
            .ash_command()
            .arg("--root")
            .arg(concat!(
                "std=",
                env!("CARGO_MANIFEST_DIR"),
                "/libraries/std"
            ))
            .arg(&entry)
            .output()
            .unwrap();
        check_success(&core);
        check_success(&self.build(&entry, &native, true));
        fs::remove_file(&entry).unwrap();
        for (name, _) in imports {
            fs::remove_file(self.0.join(name)).unwrap();
        }
        self.assert_standalone_link();
        fs::remove_dir_all(self.0.join(".ash-build")).unwrap();
        let native = Command::new(native).output().unwrap();
        check_success(&native);
        assert_eq!(native.stdout, core.stdout);
        assert_eq!(native.stderr, core.stderr);
        result_value(&native.stdout).to_owned()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
}

fn check_success(output: &Output) {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn result_value(output: &[u8]) -> &str {
    let output = std::str::from_utf8(output).unwrap();
    let (value, ty) = output
        .strip_suffix('\n')
        .unwrap()
        .rsplit_once(" : ")
        .unwrap();
    assert!(!ty.is_empty());
    value
}

fn assert_typed_result(actual: &[u8], core: &[u8]) {
    assert_eq!(
        result_value(actual).as_bytes(),
        core.strip_suffix(b"\n").unwrap()
    );
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn scalar_standalone_executable_matches_core_and_preserves_destination_on_refusal() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");
    for (source, expected) in [
        (SCALAR.to_owned(), b"true\n".as_slice()),
        (
            SCALAR.replace("invert false", "invert true"),
            b"false\n".as_slice(),
        ),
    ] {
        fs::write(&entry, source).unwrap();
        check_success(&fixture.build(&entry, &evaluator, false));
        check_success(&fixture.build(&entry, &native, true));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, expected);
        assert_typed_result(&compiled.stdout, &core.stdout);
    }
    let before = fs::read(&native).unwrap();
    fs::write(&entry, "main : Unit -> Bool\nmain () = 42\n").unwrap();
    let refused = fixture.build(&entry, &native, true);
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);

    fs::write(&entry, SCALAR).unwrap();
    let (path, clang) = fixture.clang_probe(
        r#"#!/bin/sh
for arg do
    if [ "$arg" = "-Map" ]; then
        echo 'injected native final-link refusal' >&2
        exit 91
    fi
done
exec "$ASH_TEST_LLVM_CLANG" "$@"
"#,
    );
    let refused = fixture
        .build_command(&entry, &native, true)
        .env("PATH", path)
        .env("ASH_TEST_LLVM_CLANG", clang)
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
    let ledger = fixture.0.join(".ash-build");
    let commands: Vec<_> = fs::read_dir(&ledger)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    assert!(commands.iter().any(|p| {
        fs::read_to_string(p.join("native-build.log"))
            .is_ok_and(|log| log.contains("injected native final-link refusal"))
    }));
    fixture.assert_standalone_link();
    fs::remove_file(entry).unwrap();
    fs::remove_dir_all(ledger).unwrap();
    let result = Command::new(native).output().unwrap();
    check_success(&result);
    assert_eq!(result.stdout, b"false : Bool\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_boolean_branches_and_recursive_integer_pairs_match_core() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("standalone");
    let (fibonacci, _) = include_str!("../benchmarks/pure/fibonacci.ash")
        .split_once("\nmain :")
        .unwrap();
    let cases = r#"
advance : (Int, Int) -> Int
advance (n, end) = match n == end {
    true => n
    false => advance(n + 1, end)
}

indirect : (((Int, Int) -> Int), (Int, Int)) -> Int
indirect (function, pair) = function pair

invert : Bool -> Bool
invert bit = match bit {
    false => true
    _ => false
}

main : Unit -> (Int, Int, Int, Int, Bool, Bool)
main () = (
    fibonacci(0, 22),
    advance(2305843009213693951, 2305843009213693952),
    advance({
        let start = 41
        start
    }, 42),
    indirect(advance, (40, 42)),
    invert false,
    invert true
)
"#;
    fs::write(&entry, format!("{fibonacci}\n{cases}")).unwrap();
    check_success(&fixture.build(&entry, &core, false));
    check_success(&fixture.build(&entry, &native, true));
    let scratch = fixture.0.join(".ash-build");
    fixture.assert_standalone_link();
    fs::remove_file(&entry).unwrap();
    fs::remove_dir_all(scratch).unwrap();
    let core = Command::new(core).output().unwrap();
    let native = Command::new(native).output().unwrap();
    check_success(&core);
    check_success(&native);
    assert_eq!(
        core.stdout,
        b"(17711, 2305843009213693952, 42, 42, true, false)\n"
    );
    assert_typed_result(&native.stdout, &core.stdout);
    assert_eq!(native.stderr, core.stderr);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_integer_results_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let app = fixture.0.join("app");
    let standard = fixture.0.join("standard");
    fs::create_dir(&app).unwrap();
    fs::create_dir(&standard).unwrap();
    fs::write(
        standard.join("answer.ash"),
        "pub value : Unit -> Int\nvalue () = 42\n",
    )
    .unwrap();
    let entry = app.join("main.ash");
    let cases = [
        (
            "import @std.answer as Answer\n\nmain : Unit -> Int\nmain () = Answer.value(())\n",
            "42\n",
        ),
        (
            r#"import @builtin.machine as M

main : Unit -> (Int, Int, Int, Bool)
main () = match (M.i32_from_int 0, M.i32_from_int 1) {
    (M.I32Converted(zero), M.I32Converted(one)) => match M.i32_sub(zero, one) {
        M.I32Value(negative) => {
            let minus_one = M.i32_to_int negative
            let minimum = minus_one * 2305843009213693952
            let below = minimum + minus_one
            (minus_one + minus_one, minimum + 0, below, below == minus_one * 2305843009213693953)
        }
        _ => (0, 0, 0, false)
    }
    _ => (0, 0, 0, false)
}
"#,
            "(-2, -2305843009213693952, -2305843009213693953, true)\n",
        ),
        (
            r#"main : Unit -> Int
main () = match 18446744073709551616 + 1 == 18446744073709551617 {
    true => 18446744073709551616 * 18446744073709551616
    false => 0
}
"#,
            "340282366920938463463374607431768211456\n",
        ),
    ];
    let mut executables = Vec::new();
    for (index, (source, expected)) in cases.into_iter().enumerate() {
        fs::write(&entry, source).unwrap();
        let core = fixture.0.join(format!("int-{index}-core"));
        let native = fixture.0.join(format!("int-{index}-standalone"));
        for (output, standalone) in [(&core, false), (&native, true)] {
            check_success(
                &fixture
                    .build_command_with_std(&entry, output, standalone, &standard)
                    .output()
                    .unwrap(),
            );
        }
        executables.push((core, native, expected));
    }
    fs::remove_dir_all(app).unwrap();
    fs::remove_dir_all(standard).unwrap();
    fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
    for (core, native, expected) in executables {
        let core = Command::new(core).output().unwrap();
        let native = Command::new(native).output().unwrap();
        check_success(&core);
        check_success(&native);
        assert_eq!(core.stdout, expected.as_bytes());
        assert_typed_result(&native.stdout, &core.stdout);
        assert_eq!(native.stderr, core.stderr);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_recursive_programs_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let cases = [
        (include_str!("../benchmarks/pure/factorial.ash"), None),
        (
            r#"type Chain = End
    | Link(Int, Chain)

main : Unit -> (Chain, Chain, Chain)
main () = {
    let tail = Link(1, End)
    let rec cycle : Chain = Link(2, cycle)
    (Link(3, tail), Link(4, tail), cycle)
}
"#,
            Some("(Link(3, Link(1, End)), Link(4, Link(1, End)), Link(2, <cycle>))"),
        ),
        (
            r#"count : (Int, Int) -> Int
count (n, end) = match n == end {
    true => n
    false => count(n + 1, end)
}

main : Unit -> Int
main () = count(0, 500)
"#,
            Some("500"),
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        if let Some(expected) = expected {
            assert_eq!(core, expected);
        } else {
            assert_eq!(core.len(), 869, "400! has 869 decimal digits");
        }
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_higher_order_programs_match_core_after_source_removal() {
    let fixture = Fixture::new();
    let fold = fixture
        .compare_after_source_removal(include_str!("../benchmarks/pure/boolean_map_fold.ash"));
    assert_eq!(fold, "false");
    let captures = fixture.compare_after_source_removal(
        r#"type Flag = Flag(Bool)

keep : Bool -> (Unit -> Bool)
keep flag = fn(()) {
    flag
}

apply : ((Bool -> Flag), Bool) -> Flag
apply (f, flag) = f flag

main : Unit -> (Bool, Bool, Flag)
main () = {
    let held = keep true
    let other = keep false
    (held (), other (), apply(Flag, true))
}
"#,
    );
    assert_eq!(captures, "(true, false, Flag(true))");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_generic_imports_and_packed_values_match_core() {
    let fixture = Fixture::new();
    let generic = fixture.compare_modules_after_source_removal(
        r#"import library as Library
import library (impl Equal)

main : Unit -> (Int, Bool, Bool, Bool)
main () = (Library.identity 42, Library.identity true, Library.same(1, 1), Library.same(false, false))
"#,
        &[(
            "library.ash",
            r#"pub interface Equal<A> {
    equal : (A, A) -> Bool
}

pub impl Equal<Int> {
    equal (left, right) = left == right
}

pub impl Equal<Bool> {
    equal (left, _) = left
}

pub identity : A -> A
identity value = value

pub same : (A, A) -> Bool where Equal<A>
same pair = equal pair
"#,
        )],
    );
    assert_eq!(generic, "(42, true, true, false)");
    let packed = fixture.compare_after_source_removal(
        r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (String, Bytes, Bool, Int, Int)
main () = {
    let original = "héllo 世界\0"
    let bytes = T.to_utf8 original
    match T.from_utf8 bytes {
        T.Decoded(text) => (text, bytes, T.equal(text, original), T.byte_length text, B.length bytes)
        T.InvalidUtf8 => ("", B.empty (), false, 0, 0)
    }
}
"#,
    );
    assert!(packed.ends_with(", true, 14, 14)"));
    let invalid = fixture.compare_after_source_removal(
        r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> Bool
main () = match B.append_byte(B.empty (), 255) {
    B.BytesAppended(bytes) => match T.from_utf8 bytes {
        T.InvalidUtf8 => true
        T.Decoded(_) => false
    }
    B.InvalidByte => false
}
"#,
    );
    assert_eq!(invalid, "true");
    let mapped =
        fixture.compare_after_source_removal(include_str!("../benchmarks/pure/map_fold.ash"));
    assert_eq!(mapped, "21656800");
}

const CHECKED: &str = include_str!("fixtures/program-build-llvm/checked-i32.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn checked_i32_executable_matches_core_and_add_overflow_skips_multiply() {
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");
    fs::write(&entry, CHECKED).unwrap();
    check_success(&fixture.build(&entry, &evaluator, false));
    check_success(&fixture.build(&entry, &native, true));
    let core = Command::new(&evaluator).output().unwrap();
    let compiled = Command::new(&native).output().unwrap();
    check_success(&core);
    check_success(&compiled);
    assert_eq!(core.stdout, b"true\n");
    assert_typed_result(&compiled.stdout, &core.stdout);

    let prefix = CHECKED.split_once("    let success").unwrap().0;
    let overflow_probe = format!(
        "{prefix}{}",
        r#"    overflowed (M.i32_handle (fn(_) {
        M.i32_checked_mul(M.i32_checked_add(max, one), two)
    }))
}
"#
    );
    fs::write(&entry, &overflow_probe).unwrap();

    // Instrument the real module handed to clang. If a multiply site executes,
    // the published executable traps. The successful input checks the probe.
    let (path, clang) = fixture.clang_probe(
        r#"#!/usr/bin/env python3
import os
import pathlib
import sys

arguments = sys.argv[1:]
for argument in arguments:
    if pathlib.Path(argument).name.startswith("ash-module") and argument.endswith(".ll"):
        source = pathlib.Path(argument)
        text = source.read_text()
        operation = " = mul i128 %wide_left"
        assert operation in text
        text += "\ndeclare void @llvm.trap()\n"
        lines = []
        for line in text.splitlines():
            if operation in line:
                lines.append("  call void @llvm.trap()")
            lines.append(line)
        source.write_text("\n".join(lines) + "\n")
os.execv(os.environ["ASH_TEST_LLVM_CLANG"], [os.environ["ASH_TEST_LLVM_CLANG"], *arguments])
"#,
    );
    let probe = |source: &str| {
        fs::write(&entry, source).unwrap();
        let output = fixture
            .build_command(&entry, &native, true)
            .env("PATH", &path)
            .env("ASH_TEST_LLVM_CLANG", &clang)
            .output()
            .unwrap();
        check_success(&output);
        Command::new(&native).output().unwrap()
    };
    let skipped = probe(&overflow_probe);
    check_success(&skipped);
    assert_eq!(skipped.stdout, b"true : Bool\n");
    let reached = overflow_probe.replace("i32_checked_add(max, one)", "i32_checked_add(zero, one)");
    assert!(!probe(&reached).status.success());
}

const SHARED_HANDLER: &str = include_str!("../docs/design/block-lowering/shared-handler.ash");

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_build_accepts_an_unused_fixed_handler() {
    let fixture = Fixture::new();
    let source = format!("{SHARED_HANDLER}\nmain : Unit -> Bool\nmain () = true\n");
    let core = fixture.compare_after_source_removal(&source);
    assert_eq!(core, "true");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_nominal_entry_results_match_core() {
    let fixture = Fixture::new();
    for (source, expected) in [
        (
            "import @builtin.machine as M\nmain : Unit -> M.F64\nmain () = 1.0\n",
            "1.0",
        ),
        (
            r#"import @builtin.machine as M
main : Unit -> M.I32
main () = match M.i32_from_int 42 {
    M.I32Converted(word) => word
    M.I32OutOfRange => main ()
}
"#,
            "42",
        ),
        (
            "import @builtin.foreign as F\nmain : Unit -> F.Address\nmain () = F.null ()\n",
            "<address>",
        ),
        (
            "import @builtin.foreign as F\nmain : Unit -> (F.Address, Bool)\nmain () = (F.null (), F.is_null (F.null ()))\n",
            "(<address>, true)",
        ),
    ] {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core, expected);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn cached_standalone_float_literals_match_core() {
    let fixture = Fixture::new();
    for (scalar, expected) in [("F32", "1.0 : F32\n"), ("F64", "1.0 : F64\n")] {
        let entry = fixture.0.join(format!("{scalar}.ash"));
        fs::write(
            &entry,
            format!("import @builtin.machine as M\nmain : Unit -> M.{scalar}\nmain () = 1.0\n"),
        )
        .unwrap();
        let core_cache = fixture.0.join(format!("{scalar}-core-cache"));
        let standalone_cache = fixture.0.join(format!("{scalar}-standalone-cache"));
        warm_runtime::seed(&standalone_cache);
        for mode in ["off", "cold", "warm"] {
            let _cold = (mode == "off").then(|| warm_runtime::ColdRuntime::allow(&fixture.0));
            let native = fixture.0.join(format!("{scalar}-{mode}"));
            let mut core = fixture.ash_command();
            let mut standalone = fixture.build_options(
                &native,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            );
            for command in [&mut core, &mut standalone] {
                command.env_remove("ASH_CACHE_DIR");
            }
            if mode == "off" {
                core.arg("--no-cache");
                standalone.arg("--no-cache");
            } else {
                core.arg("--cache-dir").arg(&core_cache);
                standalone.arg("--cache-dir").arg(&standalone_cache);
            }
            let evaluated = core.arg(&entry).output().unwrap();
            check_success(&evaluated);
            check_success(&standalone.arg(&entry).output().unwrap());
            let compiled = Command::new(native).output().unwrap();
            check_success(&compiled);
            assert_eq!(evaluated.stdout, expected.as_bytes(), "{scalar} {mode}");
            assert_eq!(compiled.stdout, evaluated.stdout, "{scalar} {mode}");
            assert_eq!(compiled.stderr, evaluated.stderr, "{scalar} {mode}");
        }
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn prepared_standalone_exposes_generated_llvm_with_caching() {
    use ash::{
        build::{BuildBackend, BuildConfiguration, build_prepared, prepare_program},
        driver::{RunConfiguration, compile_path},
        module::ModuleRoots,
    };

    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    fs::write(&entry, "main : Unit -> Bool\nmain () = true\n").unwrap();
    let cache = fixture.0.join("cache");
    warm_runtime::seed(&cache);
    for mode in ["off", "cold", "warm"] {
        let mut run = RunConfiguration::new(entry.clone(), ModuleRoots::empty());
        let mut build = BuildConfiguration::new(fixture.0.join(mode));
        build.backend = BuildBackend::Standalone;
        if mode != "off" {
            run = run.with_cache_dir(cache.clone());
            build.cache_dir = Some(cache.clone());
        }
        let compiled = compile_path(run).unwrap();
        let prepared = prepare_program(&compiled, build).unwrap();
        let llvm = prepared
            .generated_llvm()
            .unwrap_or_else(|| panic!("{mode}: missing LLVM"));
        assert!(llvm.contains("define "), "{mode}: {llvm}");
        if mode == "cold" {
            build_prepared(prepared).unwrap();
        }
    }
}

#[derive(serde::Deserialize)]
struct HandlerCase {
    op: String,
    inputs: [bool; 4],
    expected: bool,
    reply: Option<bool>,
}

fn handler_main(cases: &[HandlerCase], variant: &str) -> String {
    use std::fmt::Write;

    let mut main = String::from("\nmain : Unit -> Bool\nmain () = match (\n");
    for (i, case) in cases.iter().enumerate() {
        let [accept, payload, flip, mask] = case.inputs;
        write!(
            main,
            "    dispatch_{}({accept}, {payload}, {flip}, {mask})",
            case.op
        )
        .unwrap();
        main.push_str(if i + 1 == cases.len() { "\n" } else { ",\n" });
    }
    main.push_str(") {\n    (");
    for (i, case) in cases.iter().enumerate() {
        if i != 0 {
            main.push_str(", ");
        }
        let [accept, ..] = case.inputs;
        if variant == "reply" {
            match case.reply {
                Some(reply) => write!(main, "Replied({reply})").unwrap(),
                None => main.push_str("Declined"),
            }
        } else {
            let answer = match variant {
                "done_true" if !accept => true,
                "non_tail" if accept => !case.expected,
                _ => case.expected,
            };
            write!(main, "{answer}").unwrap();
        }
    }
    main.push_str(") => true\n    _ => false\n}\n");
    main
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn fixed_handler_preserves_each_checked_call_and_success_reply() {
    let cases: Vec<HandlerCase> = serde_json::from_str(include_str!(
        "../docs/design/block-lowering/shared-handler-cases.json"
    ))
    .unwrap();
    assert_eq!(cases.len(), 32);
    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let native = fixture.0.join("standalone");
    let evaluator = fixture.0.join("core");

    for variant in ["baseline", "done_true", "non_tail"] {
        let source = match variant {
            "done_true" => SHARED_HANDLER.replacen(
                "false => false\n    }\n}\n\nfinish",
                "false => true\n    }\n}\n\nfinish",
                1,
            ),
            "non_tail" => SHARED_HANDLER.replacen(
                "true => next (xor (payload, flip))",
                "true => match next (xor (payload, flip)) {\n            true => false\n            false => true\n        }",
                1,
            ),
            _ => SHARED_HANDLER.to_owned(),
        };
        if variant != "baseline" {
            assert_ne!(source, SHARED_HANDLER);
        }
        fs::write(&entry, source + &handler_main(&cases, variant)).unwrap();
        check_success(&fixture.build(&entry, &evaluator, false));
        check_success(&fixture.build(&entry, &native, true));
        let core = Command::new(&evaluator).output().unwrap();
        let compiled = Command::new(&native).output().unwrap();
        check_success(&core);
        check_success(&compiled);
        assert_eq!(core.stdout, b"true\n", "{variant}");
        assert_eq!(compiled.stdout, b"true : Bool\n", "{variant}");
    }

    let witness = SHARED_HANDLER
        .replace(
            "impl IAnswer<Bool, Bool>",
            "type Reply = Declined\n    | Replied(Bool)\n\nimpl IAnswer<Bool, Reply>",
        )
        .replace(
            "false => false\n    }\n}\n\nfinish",
            "false => Declined\n    }\n}\n\nfinish",
        )
        .replace(
            "finish : Bool -> Bool\nfinish value = value",
            "finish : Reply -> Reply\nfinish value = value",
        )
        .replace(
            "((Bool, Bool -> Bool) -> Bool) -> Bool",
            "((Bool, Reply -> Reply) -> Reply) -> Reply",
        )
        .replace("answering Bool", "answering Reply")
        .replace(
            "(Bool, Bool, Bool, Bool) -> Bool",
            "(Bool, Bool, Bool, Bool) -> Reply",
        )
        .replace("xor (reply, mask)", "Replied(reply)")
        .replace("and_bool (reply, mask)", "Replied(reply)")
        .replace(
            "(accept, payload, flip, mask) = handle",
            "(accept, payload, flip, _) = handle",
        );
    let core = fixture.compare_after_source_removal(&(witness + &handler_main(&cases, "reply")));
    assert_eq!(core, "true");

    let (_, rest) = SHARED_HANDLER
        .split_once("impl IAnswer<Bool, Bool>")
        .unwrap();
    let (_, finish) = rest.split_once("\nfinish :").unwrap();
    let unresolved = format!(
        "{}\nfinish :{finish}{}",
        SHARED_HANDLER
            .split_once("impl IAnswer<Bool, Bool>")
            .unwrap()
            .0,
        handler_main(&cases, "baseline")
    );
    let before = fs::read(&native).unwrap();
    fs::write(&entry, unresolved).unwrap();
    assert!(!fixture.build(&entry, &native, true).status.success());
    assert_eq!(fs::read(&native).unwrap(), before);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_exact_handler_routes_match_core() {
    let fixture = Fixture::new();
    let coalesced = include_str!("fixtures/interface-effects/coalesced.ash");
    let imports = [(
        "fixed_choice.ash",
        include_str!("fixtures/interface-effects/fixed_choice.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(coalesced, &imports);
    assert_eq!(outcome, "(42, 42)");

    let distinct_finish = coalesced
        .replace("run body = body (identity, identity)", "run body = body (first, second)")
        .replace(
            "identity : Int -> Int\nidentity value = value",
            "first : Int -> Int\nfirst value = value + 1\n\nsecond : Int -> Int\nsecond value = value * 2",
        );
    let outcome = fixture.compare_modules_after_source_removal(&distinct_finish, &imports);
    assert_eq!(outcome, "(43, 43)");

    let forwarding = include_str!("fixtures/interface-effects/handler_payload_forwarding.ash");
    let contracts = [(
        "contract.ash",
        include_str!("fixtures/interface-effects/handler_payload_selection.ash"),
    )];
    let outcome = fixture.compare_modules_after_source_removal(forwarding, &contracts);
    assert_eq!(outcome, "(true, true, true)");
    let swapped = forwarding.replace("body (10, 20, finish)", "body (20, 10, finish)");
    let outcome = fixture.compare_modules_after_source_removal(&swapped, &contracts);
    assert_eq!(outcome, "(false, false, true)");

    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/interface-effects/coalesced_restricted.ash"),
    )
    .unwrap();
    for standalone in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, standalone);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_standard_resume_and_decline_match_core() {
    let fixture = Fixture::new();
    let cases = [
        (
            include_str!("fixtures/interface-effects/memory_syntax.ash"),
            "(42, 42)",
        ),
        (
            include_str!("fixtures/interface-effects/exception_syntax.ash"),
            "(Err(42), Ok(42), Err(42))",
        ),
        (
            include_str!("fixtures/interface-effects/exception_outward_syntax.ash"),
            "(Err(true), Err(true))",
        ),
    ];
    for (source, expected) in cases {
        let core = fixture.compare_after_source_removal(source);
        assert_eq!(core, expected);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_retained_search_and_ticket_match_core() {
    let fixture = Fixture::new();
    let search = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/std-search/syntax_entry.ash"),
        &[("routes.ash", include_str!("fixtures/std-search/routes.ash"))],
    );
    assert_eq!(
        search,
        concat!(
            "(Solution(Route(HallExit, 5, Via(Via(FromStart, Hall), HallExit))), ",
            "Solution(Route(TollExit, 20, Via(FromStart, TollExit))), ",
            "Solution(Route(GardenExit, 2, Via(FromStart, GardenExit))), ",
            "NoSolution, NoSolution, NoSolution)"
        )
    );
    let ticket = fixture.compare_modules_after_source_removal(
        include_str!("fixtures/generic-capture/pure_coroutine_entry.ash"),
        &[(
            "pure_coroutine.ash",
            include_str!("fixtures/generic-capture/pure_coroutine.ash"),
        )],
    );
    assert_eq!(
        ticket,
        concat!(
            "((11, 101101, 10991199), (12, 101102, 10991199), (50, 104, 1099), ",
            "(1031, 101201, 102099219999), ((11, 22), (101101, 101102), 1099209921991199))"
        )
    );
    for (name, library, entry, expected) in [
        (
            "depth_first.ash",
            include_str!("fixtures/amb/depth_first.ash"),
            include_str!("fixtures/amb/depth_first_entry.ash"),
            "11",
        ),
        (
            "breadth_first.ash",
            include_str!("fixtures/amb/breadth_first.ash"),
            include_str!("fixtures/amb/breadth_first_entry.ash"),
            "20",
        ),
    ] {
        let result = fixture.compare_modules_after_source_removal(entry, &[(name, library)]);
        assert_eq!(result, expected);
    }
    let restricted = fixture.0.join("restricted.ash");
    fs::write(
        &restricted,
        include_str!("fixtures/std-search/abstract_capture.ash"),
    )
    .unwrap();
    for standalone in [false, true] {
        let output = fixture.0.join("refused");
        let refused = fixture.build(&restricted, &output, standalone);
        assert!(!refused.status.success());
        let stderr = String::from_utf8_lossy(&refused.stderr);
        assert!(stderr.contains("type.value-usage"), "{stderr}");
        assert!(!output.exists());
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain and native build cache"]
fn standalone_static_native_scalars_match_core_and_c() {
    let fixture = Fixture::new();
    let c = fixture.0.join("scalars.c");
    let object = fixture.0.join("scalars.o");
    let archive = fixture.0.join("libscalars.a");
    let reference = fixture.0.join("reference");
    let entry = fixture.0.join("entry.ash");
    let core = fixture.0.join("core");
    let native = fixture.0.join("standalone");
    let trace = fixture.0.join("calls");
    fs::write(
        &c,
        concat!(
            include_str!("fixtures/machine-numerics/scalars.c"),
            r#"
static void mark(char event) {
    FILE *out = fopen("calls", "a");
    fputc(event, out);
    fclose(out);
}
int32_t observed_mixed(int32_t x, double d, float f) {
    mark('m');
    return mixed(x, d, f);
}
uint64_t observed_unsigned(uint64_t x) {
    mark('u');
    return echo_u64(x);
}
double observed_double(double x) {
    mark('d');
    return echo_double(x);
}
void observed_void(void) {
    mark('v');
}
#ifdef REFERENCE_STATIC
int main(void) {
    int32_t integer = observed_mixed(40, 1.0, 1.0f);
    uint64_t wide = observed_unsigned(UINT64_MAX);
    double floating = observed_double(1.0);
    observed_void();
    uint64_t bits;
    memcpy(&bits, &floating, sizeof(bits));
    printf("(%" PRId32 ", %" PRIu64 ", %" PRIu64 ")\n", integer, wide, bits);
    return 0;
}
#endif
"#
        ),
    )
    .unwrap();
    for output in [
        Command::new("cc")
            .args(["-std=c11", "-c"])
            .arg(&c)
            .arg("-o")
            .arg(&object)
            .output()
            .unwrap(),
        Command::new("ar")
            .arg("crs")
            .arg(&archive)
            .arg(&object)
            .output()
            .unwrap(),
        Command::new("cc")
            .args(["-std=c11", "-DREFERENCE_STATIC"])
            .arg(&c)
            .arg("-o")
            .arg(&reference)
            .output()
            .unwrap(),
    ] {
        check_success(&output);
    }
    fs::write(
        &entry,
        r#"import @builtin.machine as M

pub foreign library StaticFixture {
    profile "x86_64-unknown-linux-gnu"
    symbol Mixed : (M.I32, M.F64, M.F32) -> M.I32 { name "observed_mixed" callable mixed }
    symbol Unsigned : M.U64 -> M.U64 { name "observed_unsigned" callable unsigned }
    symbol Double : M.F64 -> M.F64 { name "observed_double" callable double }
    symbol Mark : Unit -> Unit { name "observed_void" callable mark }
}

main : Unit -> (Int, Int, Int) ! {Mixed, Unsigned, Double, Mark}
main () = match (M.i32_from_int 40, M.f32_from_bits 1065353216, M.f64_from_bits 4607182418800017408, M.u64_from_int 18446744073709551615) {
    (M.I32Converted(n), M.F32Converted(f), M.F64Converted(d), M.U64Converted(u)) => {
        let integer = mixed(n, d, f)
        let wide = unsigned u
        let floating = double d
        let () = mark ()
        (M.i32_to_int integer, M.u64_to_int wide, M.f64_to_bits floating)
    }
    _ => (0, 0, 0)
}
"#,
    )
    .unwrap();
    for (output, standalone) in [(&core, false), (&native, true)] {
        check_success(
            &fixture
                .build_options(
                    output,
                    standalone,
                    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
                )
                .arg("--native-static")
                .arg(&archive)
                .arg(&entry)
                .output()
                .unwrap(),
        );
    }

    let previous = fs::read(&native).unwrap();
    let missing = fixture.build(&entry, &native, true);
    assert!(!missing.status.success());
    assert_eq!(fs::read(&native).unwrap(), previous);
    assert!(!trace.exists());
    assert!(
        fs::read_dir(fixture.0.join(".ash-build"))
            .unwrap()
            .any(|directory| {
                fs::read_to_string(directory.unwrap().path().join("native-build.log")).is_ok_and(
                    |log| {
                        log.contains("observed_mixed")
                            && (log.contains("undefined reference")
                                || log.contains("undefined symbol"))
                    },
                )
            })
    );
    fs::remove_file(entry).unwrap();
    fs::remove_dir_all(fixture.0.join(".ash-build")).unwrap();
    let run = |executable: &Path| {
        let output = Command::new(executable)
            .current_dir(&fixture.0)
            .output()
            .unwrap();
        check_success(&output);
        assert!(output.stderr.is_empty());
        assert_eq!(fs::read(&trace).unwrap(), b"mudv");
        fs::remove_file(&trace).unwrap();
        output.stdout
    };
    let expected = run(&reference);
    assert_eq!(run(&core), expected);
    assert_typed_result(&run(&native), &expected);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_cached_runtime_archive_eliminates_c_compilation_on_warm_builds() {
    use ash::{
        build::{
            BuildBackend, BuildConfiguration, build_prepared, module_cache::ModuleCache,
            prepare_program, standalone_runtime_c_compilation_count,
        },
        driver::{RunConfiguration, compile_path},
        module::ModuleRoots,
    };

    let fixture = Fixture::new();
    let cache_dir = fixture.0.join("cache");
    let archive_path = ModuleCache::new(cache_dir.clone())
        .native_cache_dir()
        .join("libash_rt_v1.a");
    let sha_path = ModuleCache::new(cache_dir.clone())
        .native_cache_dir()
        .join("libash_rt_v1.a.sha256");

    let build_one = |name: &str, source: &str| {
        let entry = fixture.0.join(format!("{name}.ash"));
        let output = fixture.0.join(name);
        fs::write(&entry, source).unwrap();
        let compiled = compile_path(RunConfiguration {
            entry: entry.clone(),
            roots: ModuleRoots::empty(),
            cache_dir: None,
        })
        .unwrap();
        let mut config = BuildConfiguration::new(output);
        config.backend = BuildBackend::Standalone;
        config.cache_dir = Some(cache_dir.clone());
        let prepared = prepare_program(&compiled, config).unwrap();
        let built = build_prepared(prepared).unwrap();
        fs::remove_file(&entry).unwrap();
        built
    };

    // Cold build: populates libash_rt_v1.a once (7 C runtime slices + control.ll).
    let before_cold = standalone_runtime_c_compilation_count();
    let cold_bool = {
        let _cold = warm_runtime::ColdRuntime::allow(&fixture.0);
        build_one("cold-bool", SCALAR)
    };
    let cold_compilations = standalone_runtime_c_compilation_count() - before_cold;
    assert_eq!(
        cold_compilations, 7,
        "cold build must compile all 7 C runtime slices once"
    );
    assert!(archive_path.is_file());
    assert!(sha_path.is_file());
    let cold_project = cold_bool.generated_source().parent().unwrap();
    assert!(cold_project.join("ash-glue.ll").is_file());
    assert!(cold_project.join("ash-glue.o").is_file());
    assert!(
        !fs::read_to_string(cold_bool.generated_source())
            .unwrap()
            .contains("define i32 @main(")
    );
    let cold_out = Command::new(cold_bool.executable())
        .env_clear()
        .output()
        .unwrap();
    check_success(&cold_out);
    assert_eq!(cold_out.stdout, b"true : Bool\n");

    // Warm builds across distinct result/runtime shapes must perform 0 C compilations.
    let cases = [
        ("warm-bool", SCALAR, "true : Bool\n"),
        (
            "warm-int",
            "main : Unit -> Int\nmain () = 18446744073709551616 * 18446744073709551616 + 7\n",
            "340282366920938463463374607431768211463 : Int\n",
        ),
        (
            "warm-compound-nominal",
            r#"type Chain = End
    | Link(Int, Chain)

main : Unit -> (Chain, Chain)
main () = {
    let rec cycle : Chain = Link(2, cycle)
    (Link(1, End), cycle)
}
"#,
            "(Link(1, End), Link(2, <cycle>)) : (Chain, Chain)\n",
        ),
        (
            "warm-packed",
            r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (String, Bytes, Bool)
main () = {
    let text = "ash\n\0"
    let bytes = T.to_utf8 text
    (text, bytes, B.length bytes == 5)
}
"#,
            "(\"ash\\n\\0\", [97, 115, 104, 10, 0], true) : (String, Bytes, Bool)\n",
        ),
        (
            "warm-machine",
            r#"import @builtin.machine as M

main : Unit -> (M.I32, M.F64)
main () = match M.i32_from_int 42 {
    M.I32Converted(n) => (n, 1.5)
    M.I32OutOfRange => main ()
}
"#,
            "(42, 1.5) : (I32, F64)\n",
        ),
    ];

    let mut executables = Vec::new();
    for (name, source, expected) in cases {
        let before = standalone_runtime_c_compilation_count();
        let built = build_one(name, source);
        assert_eq!(
            standalone_runtime_c_compilation_count() - before,
            0,
            "warm build `{name}` must perform 0 C runtime compilations"
        );
        executables.push((name, built.executable().to_path_buf(), expected));
    }

    for (name, executable, expected) in &executables {
        let output = Command::new(executable).env_clear().output().unwrap();
        check_success(&output);
        assert_eq!(output.stdout, expected.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}");
    }

    // Verify diagnostic format and localization parity on a warm-built executable.
    let json_usage = Command::new(&executables[1].1)
        .env_clear()
        .args(["--message-format", "json", "--unknown"])
        .output()
        .unwrap();
    assert_eq!(json_usage.status.code(), Some(2));
    assert!(json_usage.stdout.is_empty());
    let report: serde_json::Value = serde_json::from_slice(&json_usage.stderr).unwrap();
    assert_eq!(report["reason"], "invocation.usage");

    let en_usage = Command::new(&executables[2].1)
        .env_clear()
        .args(["--locale", "en-US", "--unknown"])
        .output()
        .unwrap();
    let bg_usage = Command::new(&executables[2].1)
        .env_clear()
        .args(["--locale", "bg", "--unknown"])
        .output()
        .unwrap();
    assert_eq!(en_usage.status.code(), Some(2));
    assert_eq!(bg_usage.status.code(), Some(2));
    let bg_text = String::from_utf8_lossy(&bg_usage.stderr);
    assert!(bg_text.contains("invocation.usage"), "{bg_text}");
    assert_ne!(bg_usage.stderr, en_usage.stderr);

    // End-to-end CLI verification: wrap clang-21 to reject any .c input on a warm --cache-dir build.
    let cli_entry = fixture.0.join("cli-warm.ash");
    let cli_out = fixture.0.join("cli-warm");
    fs::write(&cli_entry, "main : Unit -> Int\nmain () = 20 + 22\n").unwrap();
    let (path, clang) = fixture.clang_probe(
        r#"#!/bin/sh
for arg do
    case "$arg" in
        *.c)
            echo "unexpected C compilation on warm cache: $arg" >&2
            exit 92
            ;;
    esac
done
exec "$ASH_TEST_LLVM_CLANG" "$@"
"#,
    );
    let cli_build = fixture
        .build_options(
            &cli_out,
            true,
            Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
        )
        .arg("--cache-dir")
        .arg(&cache_dir)
        .arg(&cli_entry)
        .env("PATH", path)
        .env("ASH_TEST_LLVM_CLANG", clang)
        .output()
        .unwrap();
    check_success(&cli_build);
    let run_cli = Command::new(&cli_out).env_clear().output().unwrap();
    check_success(&run_cli);
    assert_eq!(run_cli.stdout, b"42 : Int\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_cached_runtime_archive_quarantines_and_rebuilds_corrupt_entries() {
    use ash::{
        build::{
            BuildBackend, BuildConfiguration, build_path, module_cache::ModuleCache,
            standalone_runtime_c_compilation_count,
        },
        driver::RunConfiguration,
        module::ModuleRoots,
    };

    let fixture = Fixture::new();
    let cache_dir = fixture.0.join("cache");
    let native_dir = ModuleCache::new(cache_dir.clone()).native_cache_dir();
    let archive_path = native_dir.join("libash_rt_v1.a");
    let sha_path = native_dir.join("libash_rt_v1.a.sha256");
    let entry = fixture.0.join("entry.ash");
    fs::write(&entry, "main : Unit -> Int\nmain () = 6 * 7\n").unwrap();

    let run_build = |name: &str, cold: bool| {
        let _cold = cold.then(|| warm_runtime::ColdRuntime::allow(&fixture.0));
        let output = fixture.0.join(name);
        let mut config = BuildConfiguration::new(output);
        config.backend = BuildBackend::Standalone;
        config.cache_dir = Some(cache_dir.clone());
        let built = build_path(
            RunConfiguration {
                entry: entry.clone(),
                roots: ModuleRoots::empty(),
                cache_dir: Some(cache_dir.clone()),
            },
            config,
        )
        .unwrap();
        let out = Command::new(built.executable())
            .env_clear()
            .output()
            .unwrap();
        check_success(&out);
        assert_eq!(out.stdout, b"42 : Int\n");
    };

    // Cold build creates valid archive.
    run_build("cold", true);
    let original_bytes = fs::read(&archive_path).unwrap();
    assert!(original_bytes.len() > 100);

    // 1. Truncated archive is quarantined and rebuilt cleanly.
    fs::write(&archive_path, &original_bytes[..20]).unwrap();
    let before_trunc = standalone_runtime_c_compilation_count();
    run_build("after-truncate", true);
    assert_eq!(standalone_runtime_c_compilation_count() - before_trunc, 7);
    let before_warm_1 = standalone_runtime_c_compilation_count();
    run_build("warm-after-truncate", false);
    assert_eq!(standalone_runtime_c_compilation_count() - before_warm_1, 0);

    // 2. Single-bit flip in the middle of the archive is caught by SHA-256 and rebuilt.
    let mut flipped = fs::read(&archive_path).unwrap();
    let mid = flipped.len() / 2;
    flipped[mid] ^= 0x01;
    fs::write(&archive_path, &flipped).unwrap();
    let before_flip = standalone_runtime_c_compilation_count();
    run_build("after-bitflip", true);
    assert_eq!(standalone_runtime_c_compilation_count() - before_flip, 7);
    let before_warm_2 = standalone_runtime_c_compilation_count();
    run_build("warm-after-bitflip", false);
    assert_eq!(standalone_runtime_c_compilation_count() - before_warm_2, 0);

    // 3. Missing .sha256 sidecar triggers clean rebuild and republishes sidecar.
    fs::remove_file(&sha_path).unwrap();
    let before_missing_sha = standalone_runtime_c_compilation_count();
    run_build("after-missing-sha", true);
    assert_eq!(
        standalone_runtime_c_compilation_count() - before_missing_sha,
        7
    );
    assert!(sha_path.is_file());
    let before_warm_3 = standalone_runtime_c_compilation_count();
    run_build("warm-after-missing-sha", false);
    assert_eq!(standalone_runtime_c_compilation_count() - before_warm_3, 0);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_linked_binary_audits_zero_leaked_runtime_symbols_and_keeps_provider_isolation() {
    use ash::{
        build::{
            BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared,
            module_cache::ModuleCache, prepare_program,
        },
        driver::{RunConfiguration, compile_path},
        module::ModuleRoots,
    };

    let fixture = Fixture::new();
    let cache_dir = fixture.0.join("cache");
    warm_runtime::seed(&cache_dir);
    let entry = fixture.0.join("audit.ash");
    fs::write(
        &entry,
        r#"import @builtin.machine as M
import @builtin.string as T

type Pair = Pair(Int, String)

main : Unit -> (Pair, M.F64)
main () = (Pair(18446744073709551616 + 1, "ok"), 2.5)
"#,
    )
    .unwrap();
    let compiled = compile_path(RunConfiguration {
        entry: entry.clone(),
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let mut config = BuildConfiguration::new(fixture.0.join("audited"));
    config.backend = BuildBackend::Standalone;
    config.cache_dir = Some(cache_dir.clone());
    let built = build_prepared(prepare_program(&compiled, config).unwrap()).unwrap();
    let project = built.generated_source().parent().unwrap();
    let program_obj = project.join("ash-program.o");

    // Audit merged ash-program.o after --localize-hidden: only `main` may be globally defined.
    let obj_nm = Command::new("llvm-nm-21")
        .args(["--extern-only", "--defined-only"])
        .arg(&program_obj)
        .output()
        .unwrap();
    check_success(&obj_nm);
    let obj_globals: Vec<_> = String::from_utf8(obj_nm.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| line.split_whitespace().last().map(str::to_owned))
        .collect();
    assert_eq!(
        obj_globals,
        vec!["main".to_owned()],
        "ash-program.o leaked unexpected global symbols: {obj_globals:?}"
    );

    // Audit final linked executable: zero global/weak __ash_s0_* symbols.
    let exe_nm = Command::new("llvm-nm-21")
        .args(["--extern-only", "--defined-only"])
        .arg(built.executable())
        .output()
        .unwrap();
    check_success(&exe_nm);
    let exe_nm_text = String::from_utf8(exe_nm.stdout).unwrap();
    let leaked_exe: Vec<_> = exe_nm_text
        .lines()
        .filter(|line| line.contains("__ash_s0_"))
        .collect();
    assert!(
        leaked_exe.is_empty(),
        "final executable leaked global runtime symbols: {leaked_exe:?}"
    );

    // Verify colliding foreign provider keeps helper_namespace isolation even when --cache-dir is set
    // and leaves the shared cached libash_rt_v1.a intact.
    let archive_path = ModuleCache::new(cache_dir.clone())
        .native_cache_dir()
        .join("libash_rt_v1.a");
    let cached_before = fs::read(&archive_path).unwrap();

    let provider_c = fixture.0.join("colliding.c");
    let provider_o = fixture.0.join("colliding.o");
    let provider_a = fixture.0.join("libcolliding.a");
    fs::write(
        &provider_c,
        r#"static int marker;
void *__ash_s0_start(void) { return &marker; }
void *__ash_s0_integer_equal(void) { return &marker; }
"#,
    )
    .unwrap();
    check_success(
        &Command::new("cc")
            .args(["-c", "-o"])
            .arg(&provider_o)
            .arg(&provider_c)
            .output()
            .unwrap(),
    );
    check_success(
        &Command::new("ar")
            .arg("crs")
            .arg(&provider_a)
            .arg(&provider_o)
            .output()
            .unwrap(),
    );

    let colliding_entry = fixture.0.join("colliding.ash");
    fs::write(
        &colliding_entry,
        r#"import @builtin.foreign as F

foreign library Colliding {
    profile "x86_64-unknown-linux-gnu"
    symbol Start : Unit -> F.Address { name "__ash_s0_start" callable foreign_start }
    symbol Eq : Unit -> F.Address { name "__ash_s0_integer_equal" callable foreign_eq }
}

main : Unit -> (Bool, Bool, Int) ! {Start, Eq}
main () = (F.is_null(foreign_start(())), F.is_null(foreign_eq(())), 20 + 22)
"#,
    )
    .unwrap();
    let mut colliding_cfg = BuildConfiguration::new(fixture.0.join("colliding-bin"));
    colliding_cfg.backend = BuildBackend::Standalone;
    colliding_cfg.cache_dir = Some(cache_dir.clone());
    colliding_cfg
        .native_inputs
        .push(NativeLinkInput::StaticArchive(provider_a));
    let colliding_compiled = compile_path(RunConfiguration {
        entry: colliding_entry,
        roots: ModuleRoots::empty(),
        cache_dir: None,
    })
    .unwrap();
    let colliding_built =
        build_prepared(prepare_program(&colliding_compiled, colliding_cfg).unwrap()).unwrap();
    let out = Command::new(colliding_built.executable())
        .env_clear()
        .output()
        .unwrap();
    check_success(&out);
    assert_eq!(out.stdout, b"(false, false, 42) : (Bool, Bool, Int)\n");
    assert!(out.stderr.is_empty());
    assert_eq!(
        fs::read(&archive_path).unwrap(),
        cached_before,
        "helper_namespace fallback must not mutate shared cached libash_rt_v1.a"
    );
    let colliding_obj_nm = Command::new("llvm-nm-21")
        .args(["--extern-only", "--defined-only"])
        .arg(
            colliding_built
                .generated_source()
                .parent()
                .unwrap()
                .join("ash-program.o"),
        )
        .output()
        .unwrap();
    check_success(&colliding_obj_nm);
    let colliding_globals: Vec<_> = String::from_utf8(colliding_obj_nm.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| line.split_whitespace().last().map(str::to_owned))
        .collect();
    assert_eq!(colliding_globals, vec!["main".to_owned()]);
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_no_cache_writes_nothing_outside_build_dir() {
    let fixture = Fixture::new();
    let out_dir = fixture.0.join("out");
    let unused_cache = fixture.0.join("unused-cache");
    fs::create_dir(&out_dir).unwrap();
    let entry = fixture.0.join("entry.ash");
    let binary = out_dir.join("program");
    fs::write(&entry, SCALAR).unwrap();

    let output = {
        let _cold = warm_runtime::ColdRuntime::allow(&out_dir);
        fixture
            .build_options(
                &binary,
                true,
                Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/libraries/std")),
            )
            .env("ASH_CACHE_DIR", &unused_cache)
            .arg("--no-cache")
            .arg(&entry)
            .output()
            .unwrap()
    };
    check_success(&output);
    assert!(!unused_cache.exists());
    assert!(!fixture.0.join("xdg-cache").exists());

    let mut entries: Vec<_> = fs::read_dir(&out_dir)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    entries.sort();
    assert_eq!(entries, vec![".ash-build".to_owned(), "program".to_owned()]);

    let run = Command::new(&binary).env_clear().output().unwrap();
    check_success(&run);
    assert_eq!(run.stdout, b"true : Bool\n");
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_default_cache_reuses_core_and_native_outputs() {
    use ash::build::module_cache::ModuleCache;

    let fixture = Fixture::new();
    let entry = fixture.0.join("entry.ash");
    let binary = fixture.0.join("program");
    fs::write(&entry, SCALAR).unwrap();
    let cache = ModuleCache::new(fixture.0.join("xdg-cache/ash"));
    let build = |expected_log: &str| {
        let output = fixture
            .build_command(&entry, &binary, true)
            .env_remove("ASH_CACHE_DIR")
            .output()
            .unwrap();
        check_success(&output);
        assert!(output.stderr.is_empty(), "{output:?}");
        let run = Command::new(&binary).output().unwrap();
        check_success(&run);
        assert_eq!(run.stdout, b"true : Bool\n");
        assert!(run.stderr.is_empty(), "{run:?}");
        assert!(
            fs::read_dir(fixture.0.join(".ash-build"))
                .unwrap()
                .any(|project| {
                    fs::read_to_string(project.unwrap().path().join("native-build.log"))
                        .is_ok_and(|log| log.contains(expected_log))
                }),
            "missing {expected_log}"
        );
    };
    {
        let _cold = warm_runtime::ColdRuntime::allow(&fixture.0);
        build("standalone modules: hits=0 codegen=1");
    }
    let mut cached_files = fs::read_dir(cache.core_cache_dir())
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect::<Vec<_>>();
    assert!(!cached_files.is_empty());
    cached_files.push(cache.native_cache_dir().join("libash_rt_v1.a"));
    let marker_time = std::time::SystemTime::UNIX_EPOCH;
    for path in &cached_files {
        fs::File::options()
            .write(true)
            .open(path)
            .unwrap()
            .set_modified(marker_time)
            .unwrap();
    }
    build("standalone modules: hits=1 codegen=0");
    assert_eq!(
        fs::read_dir(cache.core_cache_dir()).unwrap().count() + 1,
        cached_files.len()
    );
    for path in cached_files {
        assert_eq!(fs::metadata(path).unwrap().modified().unwrap(), marker_time);
    }
}

#[test]
#[ignore = "requires the qualified LLVM toolchain"]
fn standalone_build_succeeds_when_default_cache_storage_is_unavailable() {
    for blocked_path in ["xdg-cache/ash", "xdg-cache/ash/native"] {
        let fixture = Fixture::new();
        let entry = fixture.0.join("entry.ash");
        let binary = fixture.0.join("program");
        fs::write(&entry, SCALAR).unwrap();
        let blocked = fixture.0.join(blocked_path);
        fs::create_dir_all(blocked.parent().unwrap()).unwrap();
        fs::write(&blocked, b"not a directory").unwrap();

        let _cold = warm_runtime::ColdRuntime::allow(&fixture.0);
        let output = fixture
            .build_command(&entry, &binary, true)
            .env_remove("ASH_CACHE_DIR")
            .output()
            .unwrap();
        check_success(&output);
        assert!(output.stderr.is_empty(), "{output:?}");
        let run = Command::new(&binary).output().unwrap();
        check_success(&run);
        assert_eq!(run.stdout, b"true : Bool\n");
        assert_eq!(fs::read(blocked).unwrap(), b"not a directory");
    }
}
