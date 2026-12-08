use std::{
    fs,
    path::{Path, PathBuf},
};

use ash::{lexer, parser, source::SourceFile};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn collect_ash_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("failed to read `{}`: {error}", dir.display()))
        .map(|entry| {
            entry
                .unwrap_or_else(|error| {
                    panic!("failed to read entry in `{}`: {error}", dir.display())
                })
                .path()
        })
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_ash_files(&path, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("ash") {
            out.push(path);
        }
    }
}

fn collect_dirs_with_ash_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|error| panic!("failed to read `{}`: {error}", dir.display()))
        .map(|entry| {
            entry
                .unwrap_or_else(|error| {
                    panic!("failed to read entry in `{}`: {error}", dir.display())
                })
                .path()
        })
        .collect();
    entries.sort();

    let mut has_ash = false;
    for path in &entries {
        if path.is_dir() {
            collect_dirs_with_ash_files(path, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("ash") {
            has_ash = true;
        }
    }
    if has_ash {
        out.push(dir.to_path_buf());
    }
}

/// Checks that a module has a non-empty `//!` header and that every top-level
/// `pub` declaration (excluding `pub import` re-exports) has a non-empty `///`
/// doc comment immediately preceding it.
///
/// Covers functions, types, opaque types, newtypes, interfaces,
/// implementations, effects, laws, proofs, index declarations, foreign
/// libraries, and syntax declarations.
fn check_module_doc_comments(display_path: &str, text: &str) -> Vec<String> {
    let mut violations = Vec::new();
    let lines: Vec<&str> = text.lines().collect();

    // 1. Module-level `//!` doc comment at the top of the file.
    let mut has_module_doc = false;
    for line in &lines {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(body) = trimmed.strip_prefix("//!") {
            if !body.trim().is_empty() {
                has_module_doc = true;
            }
            continue;
        }
        break;
    }
    if !has_module_doc {
        violations.push(format!(
            "{display_path}:1: missing non-empty module-level `//!` doc comment"
        ));
    }

    // 2. Item-level `///` doc comments on every top-level `pub` declaration
    //    except `pub import`.
    for (index, line) in lines.iter().enumerate() {
        if !line.starts_with("pub ") {
            continue;
        }
        let rest = line["pub ".len()..].trim_start();
        if rest.starts_with("import ") || rest.starts_with("import\t") {
            continue;
        }

        // Walk upward through contiguous `///` lines directly above the item.
        let mut cursor = index;
        let mut has_non_empty_doc = false;
        while cursor > 0 {
            let prev = lines[cursor - 1].trim();
            if let Some(body) = prev.strip_prefix("///") {
                if !body.trim().is_empty() {
                    has_non_empty_doc = true;
                }
                cursor -= 1;
            } else {
                break;
            }
        }

        if !has_non_empty_doc {
            violations.push(format!(
                "{display_path}:{}: missing non-empty `///` doc comment above `{}`",
                index + 1,
                line.trim()
            ));
        }
    }

    violations
}

#[test]
fn stdlib_public_declarations_have_doc_comments_and_parse_cleanly() {
    let root = workspace_root();
    let mut files = Vec::new();
    collect_ash_files(&root.join("libraries/std"), &mut files);
    files.push(root.join("libraries/cabi/linux-x64/posix_sys.ash"));

    assert!(
        files.len() >= 30,
        "expected at least 30 library modules, found {}",
        files.len()
    );

    let mut violations = Vec::new();
    for path in files {
        let relative = path
            .strip_prefix(&root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let text = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read `{relative}`: {error}"));

        // Verify lexical and syntactic validity alongside doc comments.
        let source = SourceFile::new(relative.clone(), text.clone()).unwrap_or_else(|error| {
            panic!("failed to create SourceFile for `{relative}`: {error:?}")
        });
        let lexed = lexer::lex(&source)
            .unwrap_or_else(|error| panic!("lexer failed on `{relative}`: {error:?}"));
        assert!(
            lexed.diagnostics.is_empty(),
            "`{relative}` has lexical diagnostics: {:?}",
            lexed.diagnostics
        );
        let parsed = parser::parse(lexed);
        assert!(
            parsed.parse_diagnostics().is_empty(),
            "`{relative}` has parse diagnostics: {:?}",
            parsed.parse_diagnostics()
        );

        violations.extend(check_module_doc_comments(&relative, &text));
    }

    assert!(
        violations.is_empty(),
        "undocumented public declarations found ({}):\n{}",
        violations.len(),
        violations.join("\n")
    );
}

#[test]
fn stdlib_directories_have_readme_overviews() {
    let root = workspace_root();
    let std_root = root.join("libraries/std");
    let mut dirs = vec![std_root.clone()];
    collect_dirs_with_ash_files(&std_root, &mut dirs);
    dirs.sort();
    dirs.dedup();

    let mut missing = Vec::new();
    for dir in dirs {
        let readme = dir.join("README.md");
        let relative = readme
            .strip_prefix(&root)
            .unwrap_or(&readme)
            .to_string_lossy()
            .replace('\\', "/");
        match fs::read_to_string(&readme) {
            Ok(content) if !content.trim().is_empty() => {}
            Ok(_) => missing.push(format!("{relative}: README.md is empty")),
            Err(_) => missing.push(format!("{relative}: missing README.md")),
        }
    }

    assert!(
        missing.is_empty(),
        "missing standard library README overviews:\n{}",
        missing.join("\n")
    );
}

#[test]
fn doc_comment_checker_rejects_undocumented_declarations() {
    let sample = "\
pub import @std.core.eq (Eq)

pub type Widget = Widget(Int)

///
pub empty_doc : Int -> Int
empty_doc x = x

pub interface Foo<A> {
    foo : A -> A
}

pub impl Foo<Int> {
    foo x = x
}

pub law IdLaw<A>(f : A -> A) = forall (x : A). f(x) = x

pub proof id_proof : IdLaw<Int>(empty_doc) = trivial
";

    let violations = check_module_doc_comments("sample.ash", sample);
    assert_eq!(
        violations.len(),
        7,
        "expected 7 violations (missing //! + 6 undocumented pub items), got:\n{}",
        violations.join("\n")
    );
    assert!(violations.iter().any(|v| v.contains("module-level `//!`")));
    assert!(violations.iter().any(|v| v.contains("pub type Widget")));
    assert!(violations.iter().any(|v| v.contains("pub empty_doc")));
    assert!(violations.iter().any(|v| v.contains("pub interface Foo")));
    assert!(violations.iter().any(|v| v.contains("pub impl Foo<Int>")));
    assert!(violations.iter().any(|v| v.contains("pub law IdLaw")));
    assert!(violations.iter().any(|v| v.contains("pub proof id_proof")));
}
