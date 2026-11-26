//! Measurements for the validated-Core handler comparison in DN-0071.

use std::{env, fs, hint::black_box, path::Path, time::Instant};

use serde::Deserialize;
use serde_json::json;

use super::{
    checks::{compile, compile_handler},
    lower::handler::lower_handler,
};
use crate::{
    core::{EffectExprKind, PureComputation, PureExprKind},
    driver::execute,
    eval::{TraceEvent, evaluate_effect},
};

#[derive(Deserialize)]
struct Cases {
    handler: [[bool; 4]; 8],
}

#[derive(Deserialize)]
struct Settings {
    samples: usize,
    core_rounds: u32,
    block_rounds: u32,
}

pub(super) fn measure<T>(f: impl FnOnce() -> T) -> (T, u128) {
    let start = Instant::now();
    let result = f();
    (result, start.elapsed().as_nanos())
}

pub(super) fn time_batches(rounds: u32, mut batch: impl FnMut()) -> u128 {
    // Warm up this lane before recording each sample.
    for _ in 0..(rounds / 10).max(1) {
        batch();
    }
    measure(|| {
        for _ in 0..rounds {
            batch();
        }
    })
    .1
}

#[test]
#[ignore = "run via the DN-0071 benchmark script in release mode"]
fn fixed_handler_costs() {
    let entry = env::var_os("ASH_DN0071_ENTRY").expect("source path");
    let entry = Path::new(&entry);
    let settings: Settings =
        serde_json::from_str(&env::var("ASH_DN0071_BENCH").expect("benchmark settings")).unwrap();
    let cases: Cases = serde_json::from_str(include_str!("cases.json")).unwrap();
    let input = cases.handler.map(|[a, p, m, _]| [a, p, m]);
    let expected = cases.handler.map(|row| row[3]);
    let expected_display = format!("({})", expected.map(|bit| bit.to_string()).join(", "));
    let run_cases = |dispatch: &dyn Fn([bool; 3]) -> bool| black_box(input).map(dispatch);

    let compiled = compile(entry);
    let (core, _) = compiled.effect_build_input().unwrap();
    let evaluated = evaluate_effect(core).unwrap();
    assert_eq!(evaluated.value.to_string(), expected_display);
    let applications = evaluated
        .trace
        .iter()
        .filter(|&&TraceEvent::Enter(id)| {
            matches!(
                core.node(id).unwrap().kind,
                EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(_)))
            )
        })
        .count();
    let core_counts = json!({
        "applications": applications,
        "requests": evaluated.effect_trace().len(),
        "heap_cells": evaluated.retained_heap_cells(),
        "peak_frames": evaluated.max_frame_depth,
    });
    drop(evaluated);

    let (linked, fixed) = compile_handler(entry);
    let fixed = fixed.unwrap();
    let (handler_core, sources) = linked.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    let handler = lower_handler(handler_core, source.0, &source.1, &fixed).unwrap();
    let ordinary = handler.validate(handler_core).unwrap();
    let local = ordinary.local_success().unwrap();
    let local = local.validate(handler_core).unwrap();
    let dispatches: [&dyn Fn([bool; 3]) -> bool; 2] =
        [&|input| ordinary.dispatch(input), &|input| {
            local.local_dispatch(input)
        }];
    let ir = [ordinary.emit_llvm(), local.emit_llvm()];
    for (i, variant) in ["ordinary", "local"].into_iter().enumerate() {
        assert_eq!(run_cases(dispatches[i]), expected);
        fs::write(entry.with_extension(format!("{variant}.ll")), &ir[i]).unwrap();
    }

    let mut samples = Vec::new();
    for sample in 0..settings.samples {
        let mut lanes = [const { serde_json::Value::Null }; 3];
        for lane in (0..3).map(|offset| (offset + sample) % 3) {
            lanes[lane] = if lane == 0 {
                let worker_ns = time_batches(settings.core_rounds, || {
                    drop(black_box(evaluate_effect(black_box(core)).unwrap()));
                });
                let start = Instant::now();
                let (compiled, prepare_ns) = measure(|| compile(entry));
                assert_eq!(
                    execute(&compiled).unwrap().value_display(),
                    expected_display
                );
                drop(compiled);
                json!({"worker_ns": worker_ns, "prepare_ns": prepare_ns,
                       "end_to_end_ns": start.elapsed().as_nanos()})
            } else {
                let worker_ns = time_batches(settings.block_rounds, || {
                    black_box(run_cases(dispatches[lane - 1]));
                });

                let start = Instant::now();
                let (linked, fixed) = compile_handler(entry);
                let fixed = fixed.unwrap();
                let (core, sources) = linked.effect_build_input().unwrap();
                let source = sources.last().unwrap();
                let handler = lower_handler(core, source.0, &source.1, &fixed).unwrap();
                let ordinary = handler.validate(core).unwrap();
                let local_program = (lane == 2).then(|| ordinary.local_success().unwrap());
                let local = local_program
                    .as_ref()
                    .map(|program| program.validate(core).unwrap());
                let prepare_ns = start.elapsed().as_nanos();
                let (_, run_ns) = measure(|| {
                    let observed = match &local {
                        Some(local) => run_cases(&|input| local.local_dispatch(input)),
                        None => run_cases(&|input| ordinary.dispatch(input)),
                    };
                    assert_eq!(observed, expected);
                });
                let variant = ["ordinary", "local"][lane - 1];
                let (_, emit_ns) = measure(|| {
                    let emitted = match &local {
                        Some(local) => local.emit_llvm(),
                        None => ordinary.emit_llvm(),
                    };
                    assert_eq!(emitted, ir[lane - 1]);
                    fs::write(entry.with_extension(format!("{variant}.ll")), emitted).unwrap();
                });
                let (_, teardown_ns) = measure(|| {
                    drop(local_program);
                    drop(handler);
                    drop(linked);
                });
                json!({"worker_ns": worker_ns, "prepare_ns": prepare_ns,
                       "end_to_end_ns": prepare_ns + run_ns + teardown_ns,
                       "emit_ns": emit_ns, "teardown_ns": teardown_ns})
            };
        }
        samples.push(lanes);
    }
    fs::write(
        entry.with_extension("rust.json"),
        serde_json::to_string(&json!({"samples": samples, "core_counts": core_counts})).unwrap(),
    )
    .unwrap();
}
