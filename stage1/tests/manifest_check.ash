//! Manifest configuration and CLI admission properties.
import @builtin.string as S
import @std.core.option (Some, None)
import @std.core.result (Ok, Err)
import @std.data.list (List, Nil, Cons)
import @stage1.module.header as H
import @stage1.module.manifest as M
import @stage1.cli as CLI

valid_manifest : Unit -> Bool
valid_manifest () = {
    let source = "[package]\nname = \"demo\"\nentry = \"src/main.ash\"\n[roots]\nstd = \"@toolchain\"\nlocal = \"lib\"\n[build]\nbackend = \"standalone\"\noutput = \"dist/demo\"\n[test]\nentries = [\n \"tests/a.ash\", # retained comment\n \"tests/b.ash\",\n]\n"
    match M.parse_manifest((source, "/project/Ash.toml", "/project", Some("/installed/std"))) {
        Err(_) => false
        Ok(m) => check_paths(m)
    }
}

check_paths : M.Manifest -> Bool
check_paths m = match M.manifest_entry(m) {
    Some(entry) => match S.equal((entry, "/project/src/main.ash")) {
        true => check_roots_and_tests(m)
        false => false
    }
    None => false
}

check_roots_and_tests : M.Manifest -> Bool
check_roots_and_tests m = {
    let roots = M.merge_roots((M.manifest_roots(m), Cons(H.RootConfig("std", "/override"), Nil)))
    match roots {
        Cons(H.RootConfig(local_name, local_path), Cons(H.RootConfig(std_name, std_path), Nil)) => {
            let paths = match M.manifest_test_entries(m) {
                Cons(a, Cons(b, Nil)) => (S.equal((a, "/project/tests/a.ash")), S.equal((b, "/project/tests/b.ash")))
                _ => (false, false)
            }
            match (S.equal((local_name, "local")), S.equal((local_path, "/project/lib")), S.equal((std_name, "std")), S.equal((std_path, "/override")), paths) {
                (true, true, true, true, (true, true)) => true
                _ => false
            }
        }
        _ => false
    }
}

invalid_manifest : Unit -> Bool
invalid_manifest () = match M.parse_manifest(("[roots]\nstd = \"@toolchain\"\n", "Ash.toml", ".", None)) {
    Err(_) => true
    Ok(_) => false
}

check_cli : Unit -> Bool
check_cli () = {
    let head = Cons("ash1", Cons("check", Nil))
    let bare = match CLI.parse_argv(head) {
        CLI.CmdCheck(None, None, Nil, false, false) => true
        _ => false
    }
    let bad = CLI.parse_argv(Cons("ash1", Cons("check", Cons("main.ash", Cons("--deny-assumed", Nil)))))
    match (bare, bad) {
        (true, CLI.CmdCheckUsage(_)) => true
        _ => false
    }
}

main : Unit -> Bool
main () = match (valid_manifest (), invalid_manifest (), check_cli ()) {
    (true, true, true) => true
    _ => false
}
