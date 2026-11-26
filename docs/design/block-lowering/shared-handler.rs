//! Follow-up fixture checks for the shared handler boundary.

use std::{env, path::Path};

use serde::Deserialize;

use super::*;
use crate::{dn0071::checks::compile_handler, driver::execute};

#[derive(Deserialize)]
struct Case {
    op: String,
    inputs: [bool; 4],
    expected: bool,
    reply: Option<bool>,
}

fn check_routes(
    core: &ValidatedEffectProgram,
    module: ModuleId,
    source: &SourceFile,
    fixed: &FixedSlot,
) -> Result<()> {
    let members = entry_members(core, module)?;
    let next_type = CoreType::function(CoreType::Bool, CoreType::Bool);
    for op in ["dispatch_xor", "dispatch_and"] {
        let dispatch = named_worker(members, module, source, op)?;
        let dispatch = parameter_arm(core, function(core, dispatch.initializer())?)?;
        let [accept, payload, flip, _] = bound_fields(dispatch.pattern(), [&CoreType::Bool; 4])?;
        let (runner_call, body) = apply(core, dispatch.body())?;
        let (runner, accept_arg) = apply(core, runner_call)?;
        expect_variables(core, [accept_arg], [accept])?;
        verify_runner(core, members, definition(core, members, runner)?)?;

        let arm = parameter_arm(core, function(core, body)?)?;
        let [installed, _] = bound_fields(arm.pattern(), [&CoreType::Bool, &next_type])?;
        let (request, arguments) = apply(core, arm.body())?;
        expect_variables(core, [request], [fixed.entry])?;
        let [slot_arg, operands, _] = tuple(core, arguments)?;
        expect_variables(core, [slot_arg], [installed])?;
        expect_variables(core, tuple(core, operands)?, [payload, flip])?;
    }

    // FixedSlot authenticates one exact published slot. Check the shared
    // entry's corresponding ordinary operands and implementation binder.
    let request = function(core, member(members, fixed.entry)?)?;
    let arm = parameter_arm(core, request)?;
    let [slot, operands, finish] = pattern_fields(arm.pattern())?;
    let slot = pattern_binder(slot, &CoreType::Bool)?;
    let operands = bound_fields(operands, [&CoreType::Bool; 2])?;
    pattern_binder(finish, &next_type)?;
    let (method, arguments) = apply(core, arm.body())?;
    let [handler, payload, _] = tuple(core, arguments)?;
    expect_variables(core, [method, handler], [fixed.method, slot])?;
    expect_variables(core, tuple(core, payload)?, operands)
}

#[test]
#[ignore = "run via the DN-0071 verification script"]
fn shared_fixture() {
    let entry = env::var_os("ASH_DN0071_ENTRY").expect("fixture path");
    let (compiled, fixed) = compile_handler(Path::new(&entry));
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    check_routes(core, source.0, &source.1, &fixed.unwrap()).expect("same checked slot and method");
    let cases: Vec<Case> = serde_json::from_str(include_str!("shared-handler-cases.json")).unwrap();
    assert_eq!(cases.len(), 32);
    for (i, case) in cases.iter().enumerate() {
        assert_eq!(case.op, if i < 16 { "xor" } else { "and" });
        assert_eq!(case.inputs, [8, 4, 2, 1].map(|mask| i & mask != 0));
        let [accept, payload, flip, _] = case.inputs;
        assert_eq!(case.reply, accept.then_some(payload ^ flip));
    }
    let expected = cases
        .iter()
        .map(|case| case.expected.to_string())
        .collect::<Vec<_>>();
    assert_eq!(
        execute(&compiled).unwrap().value_display(),
        format!("({})", expected.join(", "))
    );
    println!("Both wrappers forward the same checked slot to the same method on 32 Core cases");
}
