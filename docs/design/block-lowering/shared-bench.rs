//! Release measurements of the shared handler experiment.

use std::{fs, hint::black_box, time::Instant};

use serde_json::{Value as Json, json};

use super::*;
use crate::{
    core::EffectExprKind,
    dn0071::{
        benchmark::{measure, time_batches},
        checks::compile,
    },
    driver::CompiledProgram,
};

#[derive(Deserialize)]
struct Settings {
    samples: usize,
    core_rounds: u32,
    block_rounds: u32,
}

struct Workload<'a> {
    path: &'a Path,
    cases: Vec<&'a Case>,
    expected: String,
}

impl<'a> Workload<'a> {
    fn new(path: &'a Path, cases: impl Iterator<Item = &'a Case>) -> Self {
        let cases: Vec<_> = cases.collect();
        let expected: Vec<_> = cases.iter().map(|case| case.expected.to_string()).collect();
        Self {
            path,
            cases,
            expected: format!("({})", expected.join(", ")),
        }
    }

    fn verify_core(&self, executed: &crate::eval::Evaluation) {
        assert_eq!(executed.value.to_string(), self.expected);
    }
}

fn prepare(compiled: &CompiledProgram, fixed: &FixedSlot) -> SharedProgram {
    let (core, sources) = compiled.effect_build_input().unwrap();
    let source = sources.last().unwrap();
    lower_shared(core, source.0, &source.1, fixed).unwrap()
}

#[test]
#[ignore = "run via the DN-0071 shared benchmark in release mode"]
fn shared_costs() {
    let entry = env::var_os("ASH_DN0071_ENTRY").unwrap();
    let entry = Path::new(&entry);
    let settings: Settings = serde_json::from_str(&env::var("ASH_DN0071_BENCH").unwrap()).unwrap();
    let accept = entry.with_extension("accept.ash");
    let decline = entry.with_extension("decline.ash");
    let cases = cases();
    let workloads = [
        Workload::new(&accept, cases.iter().filter(|case| case.reply.is_some())),
        Workload::new(&decline, cases.iter().filter(|case| case.reply.is_none())),
        Workload::new(entry, cases.iter()),
    ];
    let compiled: Vec<_> = workloads.iter().map(|batch| compile(batch.path)).collect();
    let cores: Vec<_> = compiled
        .iter()
        .map(|compiled| compiled.effect_build_input().unwrap().0)
        .collect();
    let core_counts: Vec<_> = workloads
        .iter()
        .zip(&cores)
        .map(|(workload, core)| {
            let evaluated = evaluate_effect(core).unwrap();
            workload.verify_core(&evaluated);
            let applications = evaluated
                .trace
                .iter()
                .filter(|&&TraceEvent::Enter(node)| {
                    matches!(
                        core.node(node).unwrap().kind,
                        EffectExprKind::Pure(PureExprKind::Computation(PureComputation::Apply(_)))
                    )
                })
                .count();
            json!({"applications": applications, "heap_cells": evaluated.retained_heap_cells(),
               "peak_frames": evaluated.max_frame_depth})
        })
        .collect();

    let (linked, fixed) = compile_handler(entry);
    let ordinary = prepare(&linked, &fixed.unwrap());
    let (core, _) = linked.effect_build_input().unwrap();
    let ordinary = ordinary.validate(core).unwrap();
    let local = ordinary.local_success().unwrap();
    let local = local.validate(core).unwrap();
    let block_workers = [&ordinary, &local];
    for (form, worker) in ["ordinary", "local"].into_iter().zip(block_workers) {
        let (caller, method) = worker.emit_split(false);
        fs::write(entry.with_extension(format!("{form}.caller.ll")), caller).unwrap();
        fs::write(entry.with_extension(format!("{form}.method.ll")), method).unwrap();
        for case in &cases {
            assert_eq!(worker.dispatch(case.op, case.inputs, |_| {}), case.expected);
        }
    }

    let mut samples = Vec::new();
    for index in 0..settings.samples {
        let mut lanes = [const { Json::Null }; 3];
        for lane in if index % 2 == 0 { [0, 1, 2] } else { [2, 1, 0] } {
            let times: Vec<_> = workloads
                .iter()
                .enumerate()
                .map(|(i, batch)| {
                    if lane == 0 {
                        time_batches(settings.core_rounds, || {
                            drop(black_box(evaluate_effect(black_box(cores[i])).unwrap()));
                        })
                    } else {
                        let worker = block_workers[lane - 1];
                        time_batches(settings.block_rounds, || {
                            let mut sum = 0;
                            for case in &batch.cases {
                                sum += usize::from(worker.dispatch(
                                    case.op,
                                    black_box(case.inputs),
                                    |_| {},
                                ));
                            }
                            black_box(sum);
                        })
                    }
                })
                .collect();

            let start = Instant::now();
            if lane == 0 {
                let (compiled, core_ns) = measure(|| compile(entry));
                assert_eq!(
                    execute(&compiled).unwrap().value_display(),
                    workloads[2].expected
                );
                drop(compiled);
                lanes[lane] = json!({"steady_ns": times, "core_ns": core_ns,
                                     "end_to_end_ns": start.elapsed().as_nanos()});
            } else {
                let ((compiled, fixed), core_ns) = measure(|| compile_handler(entry));
                let ((ordinary, local), construct_ns) = measure(|| {
                    let ordinary = prepare(&compiled, &fixed.unwrap());
                    let local = (lane == 2).then(|| {
                        let core = compiled.effect_build_input().unwrap().0;
                        ordinary.validate(core).unwrap().local_success().unwrap()
                    });
                    (ordinary, local)
                });
                let program = local.as_ref().unwrap_or(&ordinary);
                let (worker, validate_ns) = measure(|| {
                    program
                        .validate(compiled.effect_build_input().unwrap().0)
                        .unwrap()
                });
                let lower_ns = construct_ns + validate_ns;
                let (_, run_ns) = measure(|| {
                    for case in &cases {
                        assert_eq!(worker.dispatch(case.op, case.inputs, |_| {}), case.expected);
                    }
                });
                let form = ["ordinary", "local"][lane - 1];
                let (_, emit_ns) = measure(|| {
                    let (caller, method) = worker.emit_split(false);
                    fs::write(entry.with_extension(format!("{form}.caller.ll")), caller).unwrap();
                    fs::write(entry.with_extension(format!("{form}.method.ll")), method).unwrap();
                });
                let (_, drop_ns) = measure(|| {
                    drop(local);
                    drop(ordinary);
                    drop(compiled);
                });
                lanes[lane] = json!({"steady_ns": times, "core_ns": core_ns, "lower_ns": lower_ns,
                                     "emit_ns": emit_ns, "drop_ns": drop_ns,
                                     "end_to_end_ns": core_ns + lower_ns + run_ns + drop_ns});
            }
        }
        samples.push(lanes);
    }
    let receipt = json!({"samples": samples, "core_counts": core_counts});
    fs::write(entry.with_extension("rust.json"), receipt.to_string()).unwrap();
}
