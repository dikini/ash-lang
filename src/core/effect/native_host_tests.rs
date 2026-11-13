//! The family Host fence inspects handlers as well as Region frames.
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

fn pair_graph() -> (Vec<EffectExprKind>, NodeId) {
    struct Fixture(PathBuf);
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    static IDS: AtomicU64 = AtomicU64::new(0);
    let id = IDS.fetch_add(1, Ordering::Relaxed);
    let fixture = Fixture(
        std::env::temp_dir().join(format!("ash-native-pair-host-{}-{id}", std::process::id(),)),
    );
    fs::create_dir(&fixture.0).unwrap();
    let entry = fixture.0.join("entry.ash");
    fs::write(
        &entry,
        "import @builtin.foreign as F\n\
         foreign library C {\n\
             profile \"x86_64-unknown-linux-gnu\"\n\
             symbol Pair : Unit -> (F.Address, F.Address) { name \"ash_host_pair\" }\n\
         }\n\
         main : Unit -> Int ! {Pair}\n\
         main () = match perform Pair.call () {\n\
             (first, second) => 21\n\
         }\n",
    )
    .unwrap();
    let compiled = compile_path(RunConfiguration {
        entry,
        roots: ModuleRoots::empty(),
    })
    .unwrap();
    let (program, _) = compiled.effect_build_input().unwrap();
    (
        program
            .nodes()
            .iter()
            .map(|node| node.kind.clone())
            .collect(),
        program.root(),
    )
}

#[test]
fn native_pair_host_fence_refuses_an_extra_default_alloc_handler_without_an_extra_region() {
    let (mut kinds, root) = pair_graph();
    let mut work = TypeWorkBudget::unbounded();
    value_usage::native_pair_host_backing(
        root,
        kinds.len(),
        &|index| kinds.get(index),
        &mut |units| work.charge(units),
    )
    .expect("the authenticated generated Host adapter passes");
    let handler = kinds
        .iter()
        .find_map(|kind| match kind {
            EffectExprKind::Operation(EffectOperation::Handler(handler))
                if crate::resolved::RegionApi::for_module(handler.effect().effect().module())
                    .is_some_and(|api| handler.effect().effect() == api.default_alloc()) =>
            {
                Some(handler.clone())
            }
            _ => None,
        })
        .expect("the Host entry has its generated allocation adapter");
    let regions_before = kinds
        .iter()
        .filter(|kind| matches!(kind, EffectExprKind::Operation(EffectOperation::Region(_))))
        .count();
    assert_eq!(regions_before, 1);
    let extra = kinds.len();
    kinds.push(EffectExprKind::Operation(EffectOperation::Handler(handler)));
    assert_eq!(
        kinds
            .iter()
            .filter(|kind| matches!(kind, EffectExprKind::Operation(EffectOperation::Region(_))))
            .count(),
        regions_before,
    );
    assert_eq!(
        value_usage::native_pair_host_backing(
            root,
            kinds.len(),
            &|index| kinds.get(index),
            &mut |units| work.charge(units),
        ),
        Err((false, Some(extra))),
        "the complete family fence rejects even a copy of the adapter outside its entry",
    );
}

#[test]
fn native_pair_host_fence_charges_the_existing_work_ledger() {
    let (kinds, root) = pair_graph();
    let mut measured = TypeWorkBudget::unbounded();
    value_usage::native_pair_host_backing(
        root,
        kinds.len(),
        &|index| kinds.get(index),
        &mut |units| measured.charge(units),
    )
    .unwrap();
    let required = measured.used();
    assert!(required > 0);
    for prefix in [0, 13] {
        let mut short = TypeWorkBudget::with_limit(prefix + required - 1);
        short.charge(prefix).unwrap();
        assert!(matches!(
            value_usage::native_pair_host_backing(
                root,
                kinds.len(),
                &|index| kinds.get(index),
                &mut |units| short.charge(units),
            ),
            Err((true, _)),
        ));
        let mut exact = TypeWorkBudget::with_limit(prefix + required);
        exact.charge(prefix).unwrap();
        value_usage::native_pair_host_backing(
            root,
            kinds.len(),
            &|index| kinds.get(index),
            &mut |units| exact.charge(units),
        )
        .unwrap();
        assert_eq!(exact.used(), prefix + required);
    }
}
