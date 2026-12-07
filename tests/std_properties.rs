//! Randomized property tests for @std invariants via CompilerServices::run_spec_test.

use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicBool, AtomicU64, Ordering},
};

use ash::driver::services::{CompilerServices, SkeletonRequest, SpecTestRequest, Status};
use serde_json::json;

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        static IDS: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = IDS.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir()
                .join(format!("ash-std-properties-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("temp dir: {error}"),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

const SPEC_MODULE: &str = r#"pub true_int : Int -> Bool ensures result = true
true_int _ = true

pub true_pair : (Int, Int) -> Bool ensures result = true
true_pair _ = true

pub true_triple : (Int, Int, Int) -> Bool ensures result = true
true_triple _ = true
"#;

const PROPERTY_MODULE: &str = r#"import @builtin.integer as I
import @std.core.option (Option, Some, None)
import @std.core.ord (Ordering, Lt, EqOrd, Gt, compare_int, sub_int, negate_int)
import @std.core.result (Result, Ok, Err)
import @std.algebra.semigroup (combine)
import @std.algebra.monoid (Sum, Product, identity, impl Semigroup, impl Monoid)
import @std.data.int_map as IM
import @std.data.queue as Q
import @std.text.format as Fmt
import @std.codec.json as J
import spec_mod as Spec

pub prop_sub_int_inverse : (Int, Int) -> Bool
prop_sub_int_inverse (a, b) = I.equal((I.add((sub_int((a, b)), b)), a))

flip_ord : Ordering -> Ordering
flip_ord Lt = Gt
flip_ord EqOrd = EqOrd
flip_ord Gt = Lt

ord_eq : (Ordering, Ordering) -> Bool
ord_eq (Lt, Lt) = true
ord_eq (EqOrd, EqOrd) = true
ord_eq (Gt, Gt) = true
ord_eq (_, _) = false

pub prop_ord_antisymmetric : (Int, Int) -> Bool
prop_ord_antisymmetric (a, b) = ord_eq((compare_int((a, b)), flip_ord(compare_int((b, a)))))

unwrap_sum : Sum -> Int
unwrap_sum (Sum(n)) = n

pub prop_sum_monoid : (Int, Int, Int) -> Bool
prop_sum_monoid (a, b, c) = {
    let assoc = I.equal((
        unwrap_sum(combine((combine((Sum(a), Sum(b))), Sum(c)))),
        unwrap_sum(combine((Sum(a), combine((Sum(b), Sum(c))))))
    ))
    let left_id = I.equal((unwrap_sum(combine((identity(()), Sum(a)))), a))
    let right_id = I.equal((unwrap_sum(combine((Sum(a), identity(())))), a))
    match (assoc, left_id, right_id) {
        (true, true, true) => true
        _ => false
    }
}

unwrap_product : Product -> Int
unwrap_product (Product(n)) = n

pub prop_product_monoid : (Int, Int, Int) -> Bool
prop_product_monoid (a, b, c) = {
    let assoc = I.equal((
        unwrap_product(combine((combine((Product(a), Product(b))), Product(c)))),
        unwrap_product(combine((Product(a), combine((Product(b), Product(c))))))
    ))
    let left_id = I.equal((unwrap_product(combine((identity(()), Product(a)))), a))
    let right_id = I.equal((unwrap_product(combine((Product(a), identity(())))), a))
    match (assoc, left_id, right_id) {
        (true, true, true) => true
        _ => false
    }
}

pub prop_int_map_crud : (Int, Int, Int) -> Bool
prop_int_map_crud (k, v1, v2) = {
    let k2 = I.add((k, 1))
    let m0 = IM.empty(())
    let m1 = IM.insert((k, v1, m0))
    let m2 = IM.insert((k2, v2, m1))
    let got1 = match IM.get((k, m2)) {
        Some(x) => I.equal((x, v1))
        None => false
    }
    let m3 = IM.remove((k, m2))
    let gone = match IM.get((k, m3)) {
        None => true
        Some(_) => false
    }
    let kept = match IM.get((k2, m3)) {
        Some(x) => I.equal((x, v2))
        None => false
    }
    match (got1, gone, kept) {
        (true, true, true) => true
        _ => false
    }
}

pop_expect_empty : (Q.Queue<Int>, Int) -> Bool
pop_expect_empty (q, expected) = match Q.dequeue(q) {
    Some((x, rest)) => match I.equal((x, expected)) {
        true => Q.is_empty(rest)
        false => false
    }
    None => false
}

pop_expect_then : (Q.Queue<Int>, Int, Int) -> Bool
pop_expect_then (q, second, third) = match Q.dequeue(q) {
    Some((x, rest)) => match I.equal((x, second)) {
        true => pop_expect_empty((rest, third))
        false => false
    }
    None => false
}

pub prop_queue_fifo : (Int, Int, Int) -> Bool
prop_queue_fifo (a, b, c) = {
    let q0 = Q.empty(())
    let q1 = Q.enqueue((a, q0))
    let q2 = Q.enqueue((b, q1))
    let q3 = Q.enqueue((c, q2))
    match Q.dequeue(q3) {
        Some((x1, r1)) => match I.equal((x1, a)) {
            true => pop_expect_then((r1, b, c))
            false => false
        }
        None => false
    }
}

pub prop_decimal_roundtrip : Int -> Bool
prop_decimal_roundtrip n = match Fmt.parse_int(Fmt.int_to_string(n)) {
    Some(parsed) => I.equal((parsed, n))
    None => false
}

pub prop_json_int_roundtrip : Int -> Bool
prop_json_int_roundtrip n = match J.parse(J.stringify(J.JsonInt(n))) {
    Ok(J.JsonInt(parsed)) => I.equal((parsed, n))
    _ => false
}

main : Unit -> Bool
main () = match Spec.true_int(0) {
    true => prop_decimal_roundtrip(negate_int(42))
    false => false
}
"#;

#[test]
fn std_properties_pass_randomized_spec_tests() {
    let dir = TempDir::new();
    fs::write(dir.0.join("spec_mod.ash"), SPEC_MODULE).unwrap();
    fs::write(dir.0.join("props.ash"), PROPERTY_MODULE).unwrap();
    let std_root = repo_root().join("libraries/std");

    let mut service = CompilerServices::new(
        dir.0.clone(),
        vec![("std".to_owned(), std_root)],
        Some(dir.0.join("results")),
    )
    .expect("initialize CompilerServices");
    let cancel = AtomicBool::new(false);

    let opened = service.check_skeleton(SkeletonRequest::new("props.ash".into()), &cancel);
    assert_eq!(opened.status, Status::Checked, "{opened:#?}");
    let revision = opened.revision.expect("revision present");

    let int_gen = json!({"kind": "integer_range", "minimum": "-500", "maximum": "500"});
    let int_val = |n: i64| json!({"kind": "int", "value": n.to_string()});
    let pair_samples: Vec<_> = [
        (0, 0),
        (1, 0),
        (0, 1),
        (-1, 1),
        (1, -1),
        (-42, -42),
        (-100, 250),
        (250, -100),
        (999, 1000),
        (-999, -1000),
        (7, 13),
        (-17, 5),
    ]
    .into_iter()
    .map(|(a, b)| json!({"kind": "tuple", "fields": [int_val(a), int_val(b)]}))
    .collect();
    let triple_samples: Vec<_> = [
        (0, 0, 0),
        (1, 2, 3),
        (-1, 0, 1),
        (-10, 20, -30),
        (42, -42, 7),
        (100, 200, 300),
        (-5, -5, -5),
        (13, -7, 0),
        (99, 1, -100),
        (-250, 125, -62),
    ]
    .into_iter()
    .map(|(a, b, c)| json!({"kind": "tuple", "fields": [int_val(a), int_val(b), int_val(c)]}))
    .collect();
    let pair_gen = json!({"kind": "samples", "values": pair_samples});
    let triple_gen = json!({"kind": "samples", "values": triple_samples});

    let properties = [
        (
            "spec_mod.true_pair",
            "props.prop_sub_int_inverse",
            &pair_gen,
            12,
        ),
        (
            "spec_mod.true_pair",
            "props.prop_ord_antisymmetric",
            &pair_gen,
            12,
        ),
        (
            "spec_mod.true_triple",
            "props.prop_sum_monoid",
            &triple_gen,
            10,
        ),
        (
            "spec_mod.true_triple",
            "props.prop_product_monoid",
            &triple_gen,
            10,
        ),
        (
            "spec_mod.true_triple",
            "props.prop_int_map_crud",
            &triple_gen,
            10,
        ),
        (
            "spec_mod.true_triple",
            "props.prop_queue_fifo",
            &triple_gen,
            10,
        ),
        (
            "spec_mod.true_int",
            "props.prop_decimal_roundtrip",
            &int_gen,
            40,
        ),
        (
            "spec_mod.true_int",
            "props.prop_json_int_roundtrip",
            &int_gen,
            30,
        ),
    ];

    for (declaration, subject, generator, cases) in properties {
        let request: SpecTestRequest = serde_json::from_value(json!({
            "revision": revision,
            "spec": {
                "kind": "property",
                "property": {"kind": "contract", "declaration": declaration},
                "subject": subject,
                "boundary": [],
                "generator": generator,
                "shrinker": "structural",
                "cases": cases,
                "seed": "0123456789abcdef"
            }
        }))
        .unwrap();
        let observed = service.run_spec_test(request, &cancel);
        assert_eq!(
            observed.status,
            Status::Checked,
            "property {subject} failed to run: {observed:#?}"
        );
        let test = observed.test.expect("test result present");
        assert_eq!(
            test["status"], "passed",
            "property {subject} did not pass: {test:#?}"
        );
        assert_eq!(test["admitted"], cases, "property {subject} admitted count");
    }
}
