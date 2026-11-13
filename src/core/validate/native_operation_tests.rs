//! Native callable-shape admission uses an actual Source-produced symbol seal.

use super::native_operation::permits_effectful_signature;
use super::*;
use crate::{
    elaborate::check_module,
    foreign::checked_source::{ForeignBindingContext, bind_foreign_symbol},
    module::{ModuleRoots, load_module_graph},
    resolve::{DependencyExports, resolve_module},
    resolved::{CheckedModule, ResolvedEffectDeclaration, ResolvedRegistry},
    types::{
        AuthorityContract, AuthorityStep, ComputationType, EffectId, KindedArgument, ScopeAtom,
        ScopePhase,
    },
};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

fn fixture() -> (ResolvedRegistry, EffectId) {
    struct Fixture(PathBuf);
    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
    static IDS: AtomicU64 = AtomicU64::new(0);
    let id = IDS.fetch_add(1, Ordering::Relaxed);
    let fixture = Fixture(std::env::temp_dir().join(format!(
        "ash-native-operation-signature-{}-{id}",
        std::process::id(),
    )));
    fs::create_dir(&fixture.0).unwrap();
    let entry = fixture.0.join("entry.ash");
    fs::write(
        &entry,
        concat!(
            "pub foreign library Native {\n",
            "    profile \"x86_64-unknown-linux-gnu\"\n",
            "    symbol Touch<S: Scope> : Unit -> Unit state {S: Live -> Live} {\n",
            "        name \"ash_touch\"\n",
            "        callable touch\n",
            "    }\n",
            "}\n",
        ),
    )
    .unwrap();
    let graph = load_module_graph(&entry, &ModuleRoots::empty()).unwrap();
    let mut checked = Vec::<CheckedModule>::new();
    for loaded in graph.modules() {
        let dependencies = loaded
            .dependencies()
            .iter()
            .map(|edge| {
                let dependency = checked
                    .iter()
                    .find(|checked| checked.module() == edge.target())
                    .expect("dependencies precede their importer");
                DependencyExports::new(edge, dependency.exports()).unwrap()
            })
            .collect::<Vec<_>>();
        let resolved = resolve_module(loaded, &dependencies).unwrap();
        if loaded.id() == graph.entry() {
            let effect = resolved
                .registry()
                .effects()
                .iter()
                .find(|effect| effect.spelling == "Touch")
                .unwrap();
            assert!(matches!(
                effect.operations[0].annotation.ty,
                Type::EffectfulFunction(_, _)
            ));
            let sealed = resolved
                .registry()
                .native_symbol(effect.operations[0].id)
                .expect("the ordinary source resolver seals this declared native operation");
            assert!(Arc::ptr_eq(
                effect.native_contract.as_ref().unwrap(),
                sealed
            ));
            return (resolved.registry().as_ref().clone(), effect.id);
        }
        checked.push(check_module(resolved).unwrap());
    }
    panic!("the loaded graph retains its entry module");
}

fn permits(registry: &ResolvedRegistry, effect: EffectId, work: &mut TypeWorkBudget) -> bool {
    let declaration = registry.effect(effect).unwrap();
    permits_effectful_signature(registry, declaration, &declaration.operations[0], work).unwrap()
}

fn replace(
    registry: &ResolvedRegistry,
    replacement: ResolvedEffectDeclaration,
) -> ResolvedRegistry {
    let effects = registry
        .effects()
        .iter()
        .map(|effect| {
            if effect.id == replacement.id {
                replacement.clone()
            } else {
                effect.clone()
            }
        })
        .collect();
    // This in-memory test-only clone preserves the original native-symbol Arc
    // map. Rebuilding the effect table does not mint or replace a symbol seal.
    registry.clone().with_effects(effects)
}

#[test]
fn actual_source_scope_native_signature_is_admitted() {
    let (registry, effect) = fixture();
    assert!(permits(&registry, effect, &mut TypeWorkBudget::unbounded()));
}

#[test]
fn native_signature_requires_the_actual_registered_declaration_and_operation() {
    let (registry, effect) = fixture();
    let actual = registry.effect(effect).unwrap();
    let copied = actual.clone();
    assert!(
        !permits_effectful_signature(
            &registry,
            &copied,
            &copied.operations[0],
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    );
    let copied_operation = actual.operations[0].clone();
    assert!(
        !permits_effectful_signature(
            &registry,
            actual,
            &copied_operation,
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap()
    );
}

#[test]
fn native_signature_cannot_remove_or_change_the_sealed_authority_contract() {
    let (registry, effect) = fixture();
    for remove in [false, true] {
        let mut changed = registry.effect(effect).unwrap().clone();
        let scope = ScopeAtom::Variable(changed.parameters[0].id);
        changed.operations[0].annotation.ty = if remove {
            Type::function(Type::Unit, Type::Unit)
        } else {
            Type::function_computation(
                Type::Unit,
                ComputationType::with_authority(
                    Type::Unit,
                    EffectRow::empty(),
                    AuthorityContract::new_with_budget(
                        [AuthorityStep::new(
                            scope,
                            ScopePhase::Live,
                            ScopePhase::Closed,
                        )],
                        &mut TypeWorkBudget::unbounded(),
                    )
                    .unwrap(),
                ),
            )
        };
        assert!(!permits(
            &replace(&registry, changed),
            effect,
            &mut TypeWorkBudget::unbounded(),
        ));
    }
}

#[test]
fn native_signature_cannot_add_an_original_operation_row() {
    let (registry, effect) = fixture();
    let mut changed = registry.effect(effect).unwrap().clone();
    let scope = changed.parameters[0].id;
    let authority = changed.operations[0]
        .annotation
        .ty
        .function_view()
        .unwrap()
        .authority()
        .unwrap()
        .clone();
    changed.operations[0].annotation.ty = Type::function_computation(
        Type::Unit,
        ComputationType::with_authority(
            Type::Unit,
            EffectRow::closed(Box::new([EffectInstance::new_kinded(
                effect,
                Box::new([KindedArgument::TypeArg(Type::Variable(scope))]),
            )])),
            authority,
        ),
    );
    assert!(!permits(
        &replace(&registry, changed),
        effect,
        &mut TypeWorkBudget::unbounded(),
    ));
}

#[test]
fn native_signature_requires_the_original_tagged_arc() {
    let (registry, effect) = fixture();
    let mut changed = registry.effect(effect).unwrap().clone();
    changed.native_contract = None;
    assert!(!permits(
        &replace(&registry, changed),
        effect,
        &mut TypeWorkBudget::unbounded(),
    ));
}

#[test]
fn equal_independently_sealed_symbol_does_not_replace_the_registered_arc() {
    let (registry, effect) = fixture();
    let declaration = registry.effect(effect).unwrap();
    let original = registry
        .native_symbol(declaration.operations[0].id)
        .unwrap();
    let alternate = Arc::new(
        bind_foreign_symbol(
            original.library(),
            Arc::clone(original.prepared()),
            original.symbol_index(),
            declaration,
            &ForeignBindingContext::new(&registry),
            &mut TypeWorkBudget::unbounded(),
        )
        .unwrap(),
    );
    assert_eq!(original.as_ref(), alternate.as_ref());
    assert!(!Arc::ptr_eq(original, &alternate));
    let mut changed = declaration.clone();
    changed.native_contract = Some(alternate);
    assert!(!permits(
        &replace(&registry, changed),
        effect,
        &mut TypeWorkBudget::unbounded(),
    ));
}

#[test]
fn native_tag_without_a_registered_original_is_refused() {
    let (registry, effect) = fixture();
    let declaration = registry.effect(effect).unwrap().clone();
    let missing_original = ResolvedRegistry::default()
        .with_additional_type_variables(declaration.parameters.iter().cloned())
        .with_effects(vec![declaration]);
    assert!(!permits(
        &missing_original,
        effect,
        &mut TypeWorkBudget::unbounded(),
    ));
}

#[test]
fn ordinary_effect_cannot_supply_an_effectful_native_signature() {
    let (registry, effect) = fixture();
    let mut declaration = registry.effect(effect).unwrap().clone();
    declaration.native_contract = None;
    let ordinary = ResolvedRegistry::default()
        .with_additional_type_variables(declaration.parameters.iter().cloned())
        .with_effects(vec![declaration]);
    assert!(!permits(
        &ordinary,
        effect,
        &mut TypeWorkBudget::unbounded()
    ));
}

#[test]
fn native_signature_checks_charge_the_complete_cumulative_work() {
    let (registry, effect) = fixture();
    let declaration = registry.effect(effect).unwrap();
    let operation = &declaration.operations[0];
    let mut measured = TypeWorkBudget::unbounded();
    assert!(permits_effectful_signature(&registry, declaration, operation, &mut measured).unwrap());
    let total = measured.used();
    assert!(total > 0);
    for prefix in [0, 17] {
        for suffix in 0..total {
            let mut short = TypeWorkBudget::with_limit(prefix + suffix);
            short.charge(prefix).unwrap();
            assert!(
                permits_effectful_signature(&registry, declaration, operation, &mut short).is_err()
            );
        }
        let mut exact = TypeWorkBudget::with_limit(prefix + total);
        exact.charge(prefix).unwrap();
        assert!(
            permits_effectful_signature(&registry, declaration, operation, &mut exact).unwrap()
        );
        assert_eq!(exact.used(), prefix + total);
    }
}
