//! Differential and native link checks for the standalone profile.

use super::{execute, ir, llvm, lower};
use crate::types::TypeWorkBudget;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::Instant,
};

use crate::{
    build::{BuildBackend, BuildConfiguration, NativeLinkInput, build_prepared, prepare_program},
    driver::{CompiledProgram, RunConfiguration, compile_path},
    eval::{evaluate_effect, machine_test_hooks},
};

mod deep_execution;
mod generic_observation;
mod native_binding;
mod remaining_data;
mod tail_calls;

fn control_fixture(function: ir::Function) -> ir::Program {
    ir::Program {
        native_library: false,
        helper_namespace: None,
        types: vec![ir::Repr::Bool, ir::Repr::Unit, ir::Repr::Storage],
        layouts: Vec::new(),
        functions: vec![function],
        imports: Vec::new(),
        display: None,
        uses_integers: false,
        integer_literals: Vec::new(),
        recursive_data: false,
        recursive_groups: Vec::new(),
        uses_packed: false,
        uses_machine: false,
        uses_deferred: false,
        packed_literals: Vec::new(),
    }
}

#[test]
fn standalone_preparation_rejects_invalid_return_types() {
    let mut function = ir::Function::new(ir::UNIT, ir::BOOL);
    function.end(0, ir::End::Return(0));
    assert!(matches!(
        super::prepare(
            control_fixture(function),
            &[],
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_preparation_rejects_an_unknown_callee_before_tail_lowering() {
    let mut function = ir::Function::new(ir::UNIT, ir::UNIT);
    let mut block = 0;
    let result = function.invoke(
        &mut block,
        ir::UNIT,
        ir::Invoke::Call {
            callee: ir::Callee::Direct(usize::MAX),
            arguments: ir::Arguments::Value(0),
        },
    );
    function.end(block, ir::End::Return(result));
    assert!(matches!(
        super::prepare(
            control_fixture(function),
            &[],
            &mut TypeWorkBudget::unbounded()
        ),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_tail_lowering_preserves_native_cleanup_after_a_call() {
    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    let mut block = 0;
    let result = entry.invoke(
        &mut block,
        ir::UNIT,
        ir::Invoke::Call {
            callee: ir::Callee::Direct(1),
            arguments: ir::Arguments::Value(0),
        },
    );
    entry.emit(
        block,
        ir::UNIT,
        ir::Instruction::NativeCall {
            import: 0,
            arguments: Vec::new(),
            backing: None,
        },
    );
    entry.end(block, ir::End::Return(result));
    let mut program = control_fixture(entry);
    let mut target = ir::Function::new(ir::UNIT, ir::UNIT);
    target.end(0, ir::End::Return(0));
    program.functions.push(target);
    program.imports.push(ir::NativeImport {
        slot: None,
        name: "fixture_release".to_owned(),
        arguments: Vec::new(),
        result: ir::NativeReturn::Void,
        library: None,
        target: Default::default(),
    });
    let mut work = TypeWorkBudget::unbounded();
    lower::normalize(&mut program, &mut work).unwrap();
    super::tail::lower(&mut program, &mut work).unwrap();
    super::verify::program(&program, &mut work).unwrap();
    assert!(
        matches!(program.functions[0].blocks[0].end, Some(ir::End::Invoke { operation: ir::Invoke::Call { .. }, success, .. }) if success == block)
    );
    assert!(matches!(
        program.functions[0].blocks[block].instructions.as_slice(),
        [(_, ir::Instruction::NativeCall { import: 0, .. })]
    ));
}

#[test]
fn standalone_verifier_rejects_values_outside_their_success_path() {
    let mut function = ir::Function::new(ir::UNIT, ir::UNIT);
    let test = function.emit(0, ir::BOOL, ir::Instruction::Bool(true));
    let mut taken = function.block(None);
    let skipped = function.block(None);
    function.end(
        0,
        ir::End::Branch {
            test,
            yes: taken,
            no: skipped,
        },
    );
    let result = function.invoke(&mut taken, ir::UNIT, ir::Invoke::PrepareArguments(1));
    function.end(taken, ir::End::Return(result));
    function.end(skipped, ir::End::Return(0));
    let mut program = control_fixture(function);
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();
    program.functions[0].blocks[skipped].end = Some(ir::End::Return(result));
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(
            "standalone operand has no dominating definition"
        ))
    ));
}

#[test]
fn standalone_verifier_rejects_wrong_variant_layout() {
    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    entry.end(0, ir::End::Return(0));
    let mut program = control_fixture(entry);
    let nominal = program.types.len();
    program.types.push(ir::Repr::Nominal);
    let other_nominal = program.types.len();
    program.types.push(ir::Repr::Nominal);
    let selected = program.layout(false, Some((nominal, 0)), vec![ir::UNIT]);
    let unrelated = program.layout(false, Some((other_nominal, 0)), vec![ir::UNIT]);

    let mut function = ir::Function::new(nominal, ir::UNIT);
    let test = function.emit(
        0,
        ir::BOOL,
        ir::Instruction::TagIs {
            record: 0,
            layout: selected,
        },
    );
    let yes = function.block(None);
    let no = function.block(None);
    function.end(0, ir::End::Branch { test, yes, no });
    let result = function.emit(
        yes,
        ir::UNIT,
        ir::Instruction::Field {
            record: 0,
            layout: selected,
            index: 0,
        },
    );
    function.end(yes, ir::End::Return(result));
    let unit = function.emit(no, ir::UNIT, ir::Instruction::Unit);
    function.end(no, ir::End::Return(unit));
    program.functions.push(function);
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();
    program.functions[1].blocks[yes].instructions[0].1 = ir::Instruction::Field {
        record: 0,
        layout: unrelated,
        index: 0,
    };
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(
            "standalone field lacks a matching layout refinement"
        ))
    ));
    program.functions[1].blocks[0].instructions[0].1 = ir::Instruction::TagIs {
        record: 0,
        layout: unrelated,
    };
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_rejects_false_producer_signatures() {
    let invalid = |program| {
        assert!(matches!(
            super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
            Err(ir::Failure::Invalid(_))
        ));
    };

    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    let reg = entry.emit(0, ir::UNIT, ir::Instruction::Bool(true));
    entry.end(0, ir::End::Return(reg));
    invalid(control_fixture(entry));

    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    let test = entry.emit(0, ir::BOOL, ir::Instruction::Bool(true));
    let returned = entry.block(None);
    entry.end(
        0,
        ir::End::Branch {
            test,
            yes: returned,
            no: 1,
        },
    );
    entry.end(returned, ir::End::Return(0));
    invalid(control_fixture(entry));

    let mut entry = ir::Function::new(ir::UNIT, ir::BOOL);
    let mut block = 0;
    let result = entry.invoke(
        &mut block,
        ir::BOOL,
        ir::Invoke::PackedTest {
            test: ir::PackedTest::Equal,
            source: 0,
            other: None,
        },
    );
    entry.end(block, ir::End::Return(result));
    invalid(control_fixture(entry));

    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    let closure = program.types.len();
    program.types.push(ir::Repr::Closure {
        domain: ir::UNIT,
        result: ir::UNIT,
    });
    entry.emit(
        0,
        closure,
        ir::Instruction::Closure {
            function: 1,
            environment: None,
        },
    );
    entry.end(0, ir::End::Return(0));
    program.functions[0] = entry;
    invalid(program);
}

#[test]
fn standalone_verifier_rejects_reinitializing_a_published_record() {
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    let layout = program.layout(true, None, vec![ir::BOOL]);
    let tuple = program.types.len();
    program.types.push(ir::Repr::Tuple(layout));

    let function = &mut program.functions[0];
    function.result = tuple;
    let mut block = 0;
    let record = function.invoke(
        &mut block,
        ir::STORAGE,
        ir::Invoke::Reserve {
            layout,
            work: 1,
            site: ir::Reservation::Ordinary,
        },
    );
    let yes = function.emit(block, ir::BOOL, ir::Instruction::Bool(true));
    let no = function.emit(block, ir::BOOL, ir::Instruction::Bool(false));
    let original = function.emit(
        block,
        tuple,
        ir::Instruction::Initialize {
            record,
            layout,
            fields: vec![yes],
        },
    );
    function.end(block, ir::End::Return(original));
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    let function = &mut program.functions[0];
    let end = function.blocks[block].end.take().unwrap();
    function.emit(
        block,
        tuple,
        ir::Instruction::Initialize {
            record,
            layout,
            fields: vec![no],
        },
    );
    function.end(block, end);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_rejects_replacing_a_capture_entry() {
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    let layout = program.capture_layout(vec![ir::UNIT]);
    let closure = program.types.len();
    program.types.push(ir::Repr::Closure {
        domain: ir::UNIT,
        result: ir::UNIT,
    });
    for _ in 0..2 {
        let mut target = ir::Function::new(ir::UNIT, ir::UNIT);
        target.capture_layout = Some(layout);
        target.end(0, ir::End::Return(0));
        program.functions.push(target);
    }
    let body = &mut program.functions[0];
    let mut block = 0;
    let reserved = body.invoke(
        &mut block,
        ir::STORAGE,
        ir::Invoke::Reserve {
            layout,
            work: 1,
            site: ir::Reservation::Ordinary,
        },
    );
    let environment = body.emit(
        block,
        ir::STORAGE,
        ir::Instruction::Initialize {
            record: reserved,
            layout,
            fields: vec![0],
        },
    );
    body.emit(
        block,
        closure,
        ir::Instruction::Closure {
            function: 1,
            environment: Some(environment),
        },
    );
    body.end(block, ir::End::Return(0));
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    let body = &mut program.functions[0];
    let end = body.blocks[block].end.take().unwrap();
    body.emit(
        block,
        closure,
        ir::Instruction::Closure {
            function: 2,
            environment: Some(environment),
        },
    );
    body.end(block, end);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_rejects_a_cycle_of_ordinary_branches() {
    let mut body = ir::Function::new(ir::UNIT, ir::UNIT);
    let test = body.emit(0, ir::BOOL, ir::Instruction::Bool(true));
    let next = body.block(None);
    let done = body.block(None);
    body.end(
        0,
        ir::End::Branch {
            test,
            yes: next,
            no: done,
        },
    );
    body.end(next, ir::End::Return(0));
    body.end(done, ir::End::Return(0));
    let mut program = control_fixture(body);
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    program.functions[0].blocks[next].end = Some(ir::End::Branch {
        test,
        yes: next,
        no: done,
    });
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_rejects_retagging_to_a_wider_tuple() {
    let mut entry = ir::Function::new(ir::UNIT, ir::UNIT);
    entry.end(0, ir::End::Return(0));
    let mut program = control_fixture(entry);
    program.types.push(ir::Repr::Erased);
    let source_layout = program.layout(true, None, vec![ir::BOOL, ir::BOOL]);
    let destination_layout = program.layout(true, None, vec![ir::ERASED, ir::BOOL]);
    let source = program.types.len();
    program.types.push(ir::Repr::Tuple(source_layout));
    let destination = program.types.len();
    program.types.push(ir::Repr::Tuple(destination_layout));

    let mut function = ir::Function::new(source, destination);
    let result = function.emit(0, destination, ir::Instruction::Retag(0));
    function.end(0, ir::End::Return(result));
    program.functions.push(function);
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    program.layouts[destination_layout].fields.push(ir::BOOL);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_checks_the_owner_of_a_recursive_slot() {
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    let owner = program.types.len();
    program.types.extend([ir::Repr::Nominal, ir::Repr::Nominal]);
    let slot_layout = program.recursive_slot_layout(owner);
    let variant_layout = program.layout(false, Some((owner, 0)), vec![]);
    program.recursive_data = true;
    program.recursive_groups.push(vec![slot_layout]);
    let mut block = 0;
    let function = &mut program.functions[0];
    let record = function.invoke(
        &mut block,
        ir::STORAGE,
        ir::Invoke::ReserveRecursive { group: 0, work: 2 },
    );
    let slot = function.emit(
        block,
        ir::STORAGE,
        ir::Instruction::RecursivePart {
            record,
            group: 0,
            index: 0,
        },
    );
    let reference = function.emit(block, owner, ir::Instruction::RecursiveRef(slot));
    let record = function.invoke(
        &mut block,
        ir::STORAGE,
        ir::Invoke::Reserve {
            layout: variant_layout,
            work: 1,
            site: ir::Reservation::Nullary,
        },
    );
    let value = function.emit(
        block,
        owner,
        ir::Instruction::Initialize {
            record,
            layout: variant_layout,
            fields: Vec::new(),
        },
    );
    function.emit(
        block,
        ir::UNIT,
        ir::Instruction::SetRecursive { slot, value },
    );
    function.end(block, ir::End::Return(0));
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    program.functions[0].registers[reference] = owner + 1;
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
    program.functions[0].registers[reference] = owner;
    program.functions[0].blocks[block].instructions[1].1 = ir::Instruction::SetRecursive {
        slot,
        value: reference,
    };
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
    program.functions[0].blocks[block].instructions.pop();
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));

    let function = &mut program.functions[0];
    let return_to_caller = function.blocks[block].end.take().unwrap();
    let forwarded = function.block(Some(owner));
    function.end(
        block,
        ir::End::Jump {
            block: forwarded,
            value: reference,
        },
    );
    let alias = function.parameter(forwarded);
    function.emit(
        forwarded,
        ir::UNIT,
        ir::Instruction::SetRecursive { slot, value: alias },
    );
    function.end(forwarded, return_to_caller);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));

    let function = &mut program.functions[0];
    function.blocks[forwarded].instructions[0].1 = ir::Instruction::SetRecursive { slot, value };
    let before_write = function
        .blocks
        .iter()
        .position(|block| block.instructions.iter().any(|(reg, _)| *reg == reference))
        .unwrap();
    let initialize = function.blocks[before_write].end.take().unwrap();
    let selected = function.block(None);
    let skipped = function.block(None);
    let branch = function.emit(before_write, ir::BOOL, ir::Instruction::Bool(false));
    function.end(
        before_write,
        ir::End::Branch {
            test: branch,
            yes: selected,
            no: skipped,
        },
    );
    function.end(selected, initialize);
    function.emit(
        skipped,
        ir::BOOL,
        ir::Instruction::TagIs {
            record: reference,
            layout: variant_layout,
        },
    );
    function.end(skipped, ir::End::Unreachable);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
    let skipped_body = &mut program.functions[0].blocks[skipped];
    skipped_body.instructions.clear();
    skipped_body.end = Some(ir::End::Return(0));
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));

    let function = &mut program.functions[0];
    let initialize = function.blocks[selected]
        .end
        .replace(ir::End::Unreachable)
        .unwrap();
    function.blocks[skipped].end = Some(ir::End::Unreachable);
    function.blocks[before_write].end = None;
    let mut call = before_write;
    let tested = function.invoke(
        &mut call,
        ir::BOOL,
        ir::Invoke::Call {
            callee: ir::Callee::Direct(1),
            arguments: ir::Arguments::Value(reference),
        },
    );
    function.end(call, initialize);
    function.result = ir::BOOL;
    function.blocks[forwarded].end = Some(ir::End::Return(tested));
    let mut reader = ir::Function::new(owner, ir::BOOL);
    let tag = reader.emit(
        0,
        ir::BOOL,
        ir::Instruction::TagIs {
            record: 0,
            layout: variant_layout,
        },
    );
    reader.end(0, ir::End::Return(tag));
    program.functions.push(reader);
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(
            "standalone recursive record is read before initialization"
        ))
    ));
}

#[test]
fn standalone_verifier_requires_the_native_pair_reply_reservation() {
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    program.types.extend([ir::Repr::Erased, ir::Repr::Address]);
    program.imports.push(ir::NativeImport {
        slot: None,
        name: "fixture_pair".to_owned(),
        arguments: Vec::new(),
        result: ir::NativeReturn::PointerPair,
        library: None,
        target: Default::default(),
    });
    let layout = program.layout(true, None, vec![ir::ADDRESS, ir::ADDRESS]);
    let tuple = program.types.len();
    program.types.push(ir::Repr::Tuple(layout));

    let function = &mut program.functions[0];
    function.result = tuple;
    let mut block = 0;
    let record = function.invoke(
        &mut block,
        ir::STORAGE,
        ir::Invoke::Reserve {
            layout,
            work: 3,
            site: ir::Reservation::NativePair(0),
        },
    );
    let reply = function.emit(
        block,
        tuple,
        ir::Instruction::NativeCall {
            import: 0,
            arguments: Vec::new(),
            backing: Some((record, layout)),
        },
    );
    function.end(block, ir::End::Return(reply));
    super::verify::program(&program, &mut TypeWorkBudget::unbounded()).unwrap();

    let Some(ir::End::Invoke {
        operation: ir::Invoke::Reserve { site, .. },
        ..
    }) = &mut program.functions[0].blocks[0].end
    else {
        unreachable!("expected the native reply reservation");
    };
    *site = ir::Reservation::Ordinary;
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));

    let Some(ir::End::Invoke {
        operation: ir::Invoke::Reserve { site, work, .. },
        ..
    }) = &mut program.functions[0].blocks[0].end
    else {
        unreachable!("expected reservation");
    };
    *site = ir::Reservation::NativePair(0);
    *work = 2;
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));

    let Some(ir::End::Invoke {
        operation: ir::Invoke::Reserve { work, .. },
        ..
    }) = &mut program.functions[0].blocks[0].end
    else {
        unreachable!("expected reservation");
    };
    *work = 3;
    program.imports.push(ir::NativeImport {
        slot: None,
        name: "fixture_trace".into(),
        arguments: vec![],
        result: ir::NativeReturn::Void,
        library: None,
        target: Default::default(),
    });
    let function = &mut program.functions[0];
    let trace = function.registers.len();
    function.registers.push(ir::UNIT);
    function.blocks[block].instructions.insert(
        0,
        (
            trace,
            ir::Instruction::NativeCall {
                import: 1,
                arguments: vec![],
                backing: None,
            },
        ),
    );
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
fn standalone_verifier_rejects_a_two_word_scheme_result() {
    let mut program = control_fixture(ir::Function::new(ir::UNIT, ir::UNIT));
    program
        .types
        .extend([ir::Repr::Erased, ir::Repr::Address, ir::Repr::Int]);
    let result = program.types.len();
    program.types.push(ir::Repr::MachineResult);
    let recipe = program.types.len();
    program.types.push(ir::Repr::Closure {
        domain: ir::UNIT,
        result,
    });
    let scheme = program.types.len();
    program.types.push(ir::Repr::ValueScheme(result));
    program.uses_deferred = true;

    let mut function = ir::Function::new(ir::UNIT, result);
    let value = function.emit(0, ir::INT, ir::Instruction::SmallInt(1));
    let aggregate = function.emit(
        0,
        result,
        ir::Instruction::MachineConstruct {
            kind: crate::machine_scalar::ScalarKind::I32,
            value,
        },
    );
    function.end(0, ir::End::Return(aggregate));
    program.functions.push(function);

    let entry = &mut program.functions[0];
    let callable = entry.emit(
        0,
        recipe,
        ir::Instruction::Closure {
            function: 1,
            environment: None,
        },
    );
    let value = entry.emit(0, scheme, ir::Instruction::Deferred(callable));
    let mut block = 0;
    entry.invoke(&mut block, result, ir::Invoke::Instantiate(value));
    entry.end(block, ir::End::Return(0));
    assert!(matches!(
        super::verify::program(&program, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_lowers_checked_nullary_constructor_schemes() {
    use crate::{
        core::{EffectCoreBuilder, validate_effect},
        module::ModuleId,
        resolved::{
            ResolvedConstructor, ResolvedNominalDeclarationKind, ResolvedNominalType,
            ResolvedRegistry, ResolvedTypeVariable,
        },
        source::{ByteRange, Origin, SourceFile},
        types::{ConstructorId, Kind, NominalTypeId, Type, TypeVariableId, ValueUsage},
    };
    use std::sync::Arc;

    let source = SourceFile::new("constructor-abstraction.ash", "type Marker<A> = Mark\n").unwrap();
    let declaration = Origin::Source(source.span(ByteRange::new(0, 21).unwrap()).unwrap());
    let origin = Origin::Source(source.span(ByteRange::new(17, 21).unwrap()).unwrap());
    let module = ModuleId::from(source.id());
    let nominal = NominalTypeId::new(module, 0);
    let constructor = ConstructorId::new(nominal, 0);
    let formal = TypeVariableId::resolved(module, 0);
    let registry = Arc::new(
        ResolvedRegistry::new(
            vec![ResolvedNominalType {
                id: nominal,
                declaration_kind: ResolvedNominalDeclarationKind::Data,
                usage: ValueUsage::Unrestricted,
                support: None,
                spelling: "Marker".to_owned(),
                constructors: Box::new([constructor]),
                representation: None,
                representation_provenance: None,
                origin: declaration,
            }],
            vec![ResolvedConstructor {
                id: constructor,
                owner: nominal,
                spelling: "Mark".to_owned(),
                payload: None,
                origin: origin.clone(),
            }],
        )
        .with_type_parameters(vec![(
            nominal,
            vec![ResolvedTypeVariable {
                id: formal,
                spelling: "A".to_owned(),
                kind: Kind::Type,
                origin: Origin::Source(source.span(ByteRange::new(12, 13).unwrap()).unwrap()),
            }],
        )]),
    );
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-scheme-{}", std::process::id())),
            PathBuf::from,
        )
        .join("value-scheme");
    fs::create_dir_all(&directory).unwrap();
    let marker = |argument| Type::Application(Box::new(Type::Nominal(nominal)), Box::new(argument));
    let constructor_type = Type::Forall(
        Box::new([(formal, Kind::Type)]),
        Box::new(marker(Type::Variable(formal))),
    );
    for (name, expected_value, expected_type, cells) in [
        ("instantiated-abstraction", "Mark", "Marker<Bool>", 1),
        ("stored-abstraction", "Mark", "Marker<Bool>", 1),
        ("captured-abstraction", "Mark", "Marker<Bool>", 1),
        ("unused-abstraction", "()", "Unit", 0),
        (
            "reused-abstraction",
            "(Mark, Mark)",
            "(Marker<Bool>, Marker<Bool>)",
            3,
        ),
        ("constructor-alias", "Mark", "Marker<Bool>", 1),
        ("unused-constructor-binding", "()", "Unit", 1),
    ] {
        let mut builder = EffectCoreBuilder::with_effect_registry(Arc::clone(&registry));
        let value = builder
            .constructor(constructor, constructor_type.clone(), origin.clone())
            .unwrap();
        let result = marker(Type::Bool);
        let root = if name.ends_with("abstraction") {
            let body = builder
                .type_application(value, vec![Type::Bool], result.clone(), origin.clone())
                .unwrap();
            let (body, capture) = if name == "captured-abstraction" {
                let binder = builder.binder(result.clone(), origin.clone()).unwrap();
                let variable = builder
                    .variable(binder.id(), result.clone(), origin.clone())
                    .unwrap();
                (variable, Some((binder, body)))
            } else {
                (body, None)
            };
            let parameters = vec![(TypeVariableId::new(0), Kind::Type)];
            let scheme_type = Type::Forall(
                parameters.clone().into_boxed_slice(),
                Box::new(result.clone()),
            );
            let scheme = builder
                .type_abstraction(parameters, body, scheme_type.clone(), origin.clone())
                .unwrap();
            let root = if name == "instantiated-abstraction" {
                builder
                    .type_application(scheme, vec![Type::Unit], result.clone(), origin.clone())
                    .unwrap()
            } else {
                let binder = builder.binder(scheme_type.clone(), origin.clone()).unwrap();
                let mut instantiate = |argument| {
                    let variable = builder
                        .variable(binder.id(), scheme_type.clone(), origin.clone())
                        .unwrap();
                    builder
                        .type_application(variable, vec![argument], result.clone(), origin.clone())
                        .unwrap()
                };
                let (body, body_type) = match name {
                    "unused-abstraction" => (
                        builder.unit(Type::Unit, origin.clone()).unwrap(),
                        Type::Unit,
                    ),
                    "reused-abstraction" => {
                        let values = vec![instantiate(Type::Unit), instantiate(Type::Int)];
                        let pair = Type::Tuple(Box::new([result.clone(), result.clone()]));
                        (
                            builder.tuple(values, pair.clone(), origin.clone()).unwrap(),
                            pair,
                        )
                    }
                    _ => (instantiate(Type::Unit), result.clone()),
                };
                builder
                    .binding(binder, scheme, body, body_type, origin.clone())
                    .unwrap()
            };
            if let Some((binder, initializer)) = capture {
                builder
                    .binding(binder, initializer, root, result, origin.clone())
                    .unwrap()
            } else {
                root
            }
        } else {
            let binder = builder
                .binder(constructor_type.clone(), origin.clone())
                .unwrap();
            let (body, result) = if name == "constructor-alias" {
                let variable = builder
                    .variable(binder.id(), constructor_type.clone(), origin.clone())
                    .unwrap();
                (
                    builder
                        .type_application(
                            variable,
                            vec![Type::Bool],
                            result.clone(),
                            origin.clone(),
                        )
                        .unwrap(),
                    result,
                )
            } else {
                (
                    builder.unit(Type::Unit, origin.clone()).unwrap(),
                    Type::Unit,
                )
            };
            builder
                .binding(binder, value, body, result, origin.clone())
                .unwrap()
        };
        let core = validate_effect(builder.finish(root).unwrap(), &[&source]).unwrap();
        let evaluation = evaluate_effect(&core).unwrap();
        assert_eq!(evaluation.value.to_string(), expected_value, "{name}");
        assert_eq!(evaluation.retained_heap_cells(), cells, "{name}");
        let mut work = TypeWorkBudget::unbounded();
        let graph = lower::lower(&core, &mut work).unwrap();
        assert_eq!(
            execute::execute_display(&graph).unwrap(),
            expected_value,
            "{name}"
        );
        let prepared = super::prepare_effect(&core, &[], &[], &mut work).unwrap();
        let binary = link_ir(&directory, name, &graph, &[], &prepared.llvm);
        let output = command(Command::new(binary).env_clear());
        let expected_output = format!("{expected_value} : {expected_type}\n");
        assert_eq!(output.stdout, expected_output.as_bytes(), "{name}");
        assert!(output.stderr.is_empty(), "{name}");
        if matches!(
            name,
            "unused-abstraction" | "stored-abstraction" | "captured-abstraction"
        ) {
            let site = if name == "captured-abstraction" {
                ir::Reservation::Ordinary
            } else {
                ir::Reservation::Nullary
            };
            let native = link(
                &directory,
                &format!("{name}-reservation"),
                &graph,
                Some(site),
                false,
                &[],
            );
            let output = Command::new(native).env_clear().output().unwrap();
            if site == ir::Reservation::Nullary {
                machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
                let evaluation = evaluate_effect(&core);
                let remaining = machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false);
                if name == "unused-abstraction" {
                    assert!(remaining);
                    assert_eq!(evaluation.unwrap().value.to_string(), expected_value);
                } else {
                    assert!(!remaining);
                    assert_eq!(
                        evaluation.unwrap_err().reason_code(),
                        super::STORAGE_REFUSED
                    );
                }
            }
            if name == "unused-abstraction" {
                assert!(output.status.success());
                assert_eq!(output.stdout, expected_output.as_bytes());
            } else {
                assert_eq!(output.status.code(), Some(2));
                assert!(output.stdout.is_empty());
                let reason = if name == "captured-abstraction" {
                    "runtime.environment-capacity"
                } else {
                    super::STORAGE_REFUSED
                };
                assert_runtime_reason(&output.stderr, reason);
            }
        }
    }

    let mut builder = EffectCoreBuilder::with_effect_registry(registry);
    let binder = builder.binder(Type::Bool, origin.clone()).unwrap();
    let initial = builder.boolean(true, Type::Bool, origin.clone()).unwrap();
    let captured = builder
        .variable(binder.id(), Type::Bool, origin.clone())
        .unwrap();
    let parameters = vec![(TypeVariableId::new(0), Kind::Type)];
    let scheme = builder
        .type_abstraction(
            parameters.clone(),
            captured,
            Type::Forall(parameters.into_boxed_slice(), Box::new(Type::Bool)),
            origin.clone(),
        )
        .unwrap();
    let body = builder
        .type_application(scheme, vec![Type::Unit], Type::Bool, origin.clone())
        .unwrap();
    let root = builder
        .binding(binder, initial, body, Type::Bool, origin)
        .unwrap();
    let core = validate_effect(builder.finish(root).unwrap(), &[&source]).unwrap();
    assert_eq!(evaluate_effect(&core).unwrap().value.to_string(), "true");
    let mut work = TypeWorkBudget::unbounded();
    let graph = lower::lower(&core, &mut work).unwrap();
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let prepared = super::prepare_effect(&core, &[], &[], &mut work).unwrap();
    let threshold = format!(
        "icmp ult i32 %depth, {}",
        super::NATIVE_STACK_FRAME_SPILL_DEPTH
    );
    assert!(prepared.llvm.contains(&threshold));
    let explicit = prepared.llvm.replace(&threshold, "icmp ult i32 %depth, 0");
    for (name, llvm) in [
        ("scalar-recipe", prepared.llvm.as_str()),
        ("explicit-scalar-recipe", explicit.as_str()),
    ] {
        let executable = link_ir(&directory, name, &graph, &[], llvm);
        let output = command(Command::new(executable).env_clear());
        assert_eq!(output.stdout, b"true : Bool\n", "{name}");
        assert!(output.stderr.is_empty(), "{name}");
    }
}

const CAPTURED_SCHEME: &str = r#"main : Unit -> ((Bool, Int), (Int, Int))
main () = {
    let captured = 42
    let pair = fn(value) {
        (value, captured)
    }
    (pair false, pair 21)
}
"#;

fn command(command: &mut Command) -> Output {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("{command:?}: {error}"));
    assert!(
        output.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn assert_runtime_reason(stderr: &[u8], reason: &str) {
    let report = std::str::from_utf8(stderr).expect("runtime diagnostic is UTF-8");
    let mut lines = report.lines();
    assert!(
        lines
            .next()
            .is_some_and(|line| line.ends_with(&format!(" [{reason}]"))),
        "{report}"
    );
    assert!(
        lines
            .last()
            .is_some_and(|line| line.starts_with("Cleanup status: ")),
        "{report}"
    );
}

fn runtime_failure(failed: &crate::driver::FileFailure) -> crate::eval::RuntimeFailure {
    let Some(crate::driver::PipelineFailure::Runtime(failure)) = failed.pipeline_failure() else {
        panic!("expected a Core failure: {failed:?}");
    };
    *failure
}

fn runtime_report(
    failure: crate::eval::RuntimeFailure,
    format: crate::diagnostic_options::MessageFormat,
    locale: crate::message::Locale,
) -> Vec<u8> {
    let catalogue = crate::message::Catalogue::new(locale).unwrap();
    let messages = crate::render::PreparedRuntimeMessages::new(&catalogue).unwrap();
    let mut diagnostic = Vec::new();
    crate::render::write_runtime_diagnostic(&mut diagnostic, failure, format, Some(&messages))
        .unwrap();
    diagnostic
}

fn compile(entry: PathBuf) -> CompiledProgram {
    compile_path(RunConfiguration {
        entry,
        roots: Default::default(),
        cache_dir: None,
    })
    .expect("compile validated Core")
}

fn link(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    refuse: Option<ir::Reservation>,
    counts: bool,
    archives: &[PathBuf],
) -> PathBuf {
    link_with_work(directory, name, program, refuse, counts, archives, u64::MAX)
}

fn link_with_work(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    refuse: Option<ir::Reservation>,
    counts: bool,
    archives: &[PathBuf],
    runtime_work: u64,
) -> PathBuf {
    let emitted = llvm::emit_with_limits(
        program,
        refuse,
        counts,
        runtime_work,
        u64::MAX,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    link_ir_with_glue(
        directory,
        name,
        program,
        archives,
        &emitted.module,
        &emitted.glue,
    )
}

fn control_limited_ir(graph: &ir::Program, bytes: u64) -> llvm::EmittedLlvm {
    let emitted = llvm::emit_with_limits(
        graph,
        None,
        false,
        u64::MAX,
        bytes,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    assert!(emitted.glue.contains(&format!(
        "@__ash_s0_control_limit_value = hidden constant i64 {}",
        bytes as i64
    )));
    emitted
}

fn link_ir(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    archives: &[PathBuf],
    contents: &str,
) -> PathBuf {
    let glue = llvm::emit_program_glue(
        program,
        false,
        u64::MAX,
        u64::MAX,
        &mut TypeWorkBudget::unbounded(),
    )
    .unwrap();
    link_ir_with_glue(directory, name, program, archives, contents, &glue)
}

fn link_ir_with_glue(
    directory: &Path,
    name: &str,
    program: &ir::Program,
    archives: &[PathBuf],
    module_ir: &str,
    glue_ir: &str,
) -> PathBuf {
    let stem = directory.join(name);
    let ir = stem.with_extension("ll");
    let object = stem.with_extension("o");
    let glue_path = stem.with_extension("glue.ll");
    let glue_object = stem.with_extension("glue.o");
    let program_object = stem.with_extension("program.o");
    let map = stem.with_extension("map");
    fs::write(&ir, module_ir).expect("write emitted LLVM IR");
    fs::write(&glue_path, glue_ir).expect("write emitted glue LLVM IR");
    for (source, out) in [(&glue_path, &glue_object), (&ir, &object)] {
        command(
            Command::new("opt-21")
                .args(["-passes=verify", "-disable-output"])
                .arg(source),
        );
        command(
            Command::new("clang-21")
                .args(["-O3", "-fPIC", "-c"])
                .arg(source)
                .arg("-o")
                .arg(out),
        );
    }
    let rt_dir = directory.join(format!("{name}-rt"));
    fs::create_dir_all(&rt_dir).expect("create probe runtime dir");
    let log = fs::File::create(rt_dir.join("rt.log")).expect("create probe rt log");
    let runtime_archive = super::ensure_runtime_archive(
        &rt_dir,
        &log,
        None,
        &super::NativeRuntime::for_program(program),
        program.helper_namespace,
    )
    .expect("build probe runtime archive");
    command(
        Command::new("clang-21")
            .args(["-nostdlib", "-r"])
            .arg(&glue_object)
            .arg(&object)
            .arg(&runtime_archive)
            .arg("-o")
            .arg(&program_object),
    );
    command(
        Command::new("llvm-objcopy-21")
            .arg("--localize-hidden")
            .arg(&program_object),
    );
    command(
        Command::new("clang-21")
            .arg(&program_object)
            .args(archives)
            .arg("-Xlinker")
            .arg("-Map")
            .arg("-Xlinker")
            .arg(&map)
            .arg("-o")
            .arg(&stem),
    );
    audit(&stem, &map, &program_object, archives);
    stem
}

fn audit(executable: &Path, map: &Path, object: &Path, native_inputs: &[PathBuf]) {
    let dynamic = command(Command::new("readelf").arg("-d").arg(executable));
    let dynamic = String::from_utf8(dynamic.stdout).expect("readelf output");
    let libraries: Vec<_> = dynamic
        .lines()
        .filter(|line| line.contains("(NEEDED)"))
        .map(|line| line.split_once('[').unwrap().1.trim_end_matches(']'))
        .collect();
    assert_eq!(libraries, ["libc.so.6"]);
    for line in fs::read_to_string(map).expect("native link map").lines() {
        if let Some(input) = line.strip_prefix("LOAD ") {
            let filename = Path::new(input).file_name().unwrap().to_str().unwrap();
            assert!(
                Path::new(input) == object
                    || native_inputs.iter().any(|path| path == Path::new(input))
                    || matches!(
                        filename,
                        "Scrt1.o"
                            | "crt1.o"
                            | "crti.o"
                            | "crtn.o"
                            | "crtbeginS.o"
                            | "crtendS.o"
                            | "libgcc.a"
                            | "libgcc_s.so"
                            | "libgcc_s.so.1"
                            | "libdl.a"
                            | "libdl.so"
                            | "libc.so"
                            | "libc.so.6"
                            | "libc_nonshared.a"
                            | "ld-linux-x86-64.so.2"
                    ),
                "unexpected link input {input}"
            );
        }
    }
}

fn publish(compiled: &CompiledProgram, output: PathBuf, archives: &[PathBuf]) -> PathBuf {
    let mut config = BuildConfiguration::new(output);
    config.backend = BuildBackend::Standalone;
    config.native_inputs = archives
        .iter()
        .cloned()
        .map(NativeLinkInput::StaticArchive)
        .collect();
    let prepared = prepare_program(compiled, config).expect("prepare standalone program");
    assert!(prepared.generated_rust().is_empty());
    assert!(prepared.generated_llvm().is_some());
    let built = build_prepared(prepared).expect("publish standalone program");
    let project = built.generated_source().parent().unwrap();
    assert!(!project.join("Cargo.toml").exists());
    audit(
        built.executable(),
        &project.join("native-link.map"),
        &project.join("ash-program.o"),
        archives,
    );
    built.executable().to_owned()
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn checked_core_admission() {
    use crate::driver::{PipelineFailure, compile_path_to_pure_for_test};

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-admission-{}", std::process::id())),
            PathBuf::from,
        )
        .join("admission");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let entry = directory.join("entry.ash");
    let map_fold = fs::read_to_string(root.join("benchmarks/pure/boolean_map_fold.ash")).unwrap();
    for (name, source, expected) in [
        ("pure-map-fold", map_fold.as_str(), "false"),
        (
            "pure-captured-scheme",
            CAPTURED_SCHEME,
            "((false, 42), (21, 42))",
        ),
    ] {
        fs::write(&entry, source).unwrap();
        let compiled = compile_path_to_pure_for_test(RunConfiguration {
            entry: entry.clone(),
            roots: Default::default(),
            cache_dir: None,
        })
        .unwrap();
        let (core, _) = compiled.pure_build_input().unwrap();
        let observed = crate::driver::execute(&compiled).unwrap();
        assert_eq!(observed.value_display(), expected);
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower_pure(core, &mut work).unwrap();
        lower::normalize(&mut graph, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert!(!graph.uses_deferred);
        if graph.display.is_some() {
            assert_eq!(execute::execute_display(&graph).unwrap(), expected);
        } else {
            assert_eq!(execute::execute(&graph, false).0, Ok(false));
        }
        let native = publish(&compiled, directory.join(name), &[]);
        fs::remove_file(&entry).unwrap();
        fs::remove_dir_all(directory.join(".ash-build")).unwrap();
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!("{expected} : {}\n", observed.type_display()).as_bytes()
        );
        assert!(output.stderr.is_empty());
    }

    let quotes = root.join("tests/fixtures/surface-macros/quote-no-host");
    let reached = fs::read_to_string(quotes.join("reached-main.ash")).unwrap();
    let helper = fs::read_to_string(quotes.join("reached-helper.ash")).unwrap();
    let conditional = r#"import @builtin.compiler.syntax as Syntax

use_fragment : Syntax.ExpressionFragment -> Int
use_fragment fragment = 99

choose : Bool -> Int
choose choice = match choice {
    true => use_fragment(syntax { 1 })
    false => 42
}

main : Unit -> Int
main () = choose(false)
"#;
    let taken = conditional.replace("choose(false)", "choose(true)");
    for (name, source, fails) in [
        ("reached", reached.as_str(), true),
        ("helper", helper.as_str(), true),
        ("taken", taken.as_str(), true),
        ("skipped", conditional, false),
    ] {
        fs::write(&entry, source).unwrap();
        let compiled = compile(entry.clone());
        let (core, _) = compiled.effect_build_input().unwrap();
        let guards = compiled.effect_build_quote_guards().unwrap();
        assert!(!guards.is_empty(), "{name} must retain a checked guard");
        let core_result = crate::driver::execute(&compiled);
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower_effect(core, guards, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        let result = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute_integer(&graph)
        };
        let native = publish(&compiled, directory.join(name), &[]);
        fs::remove_file(&entry).unwrap();
        fs::remove_dir_all(directory.join(".ash-build")).unwrap();
        let output = Command::new(native).env_clear().output().unwrap();
        if fails {
            let failure = core_result.unwrap_err();
            let Some(PipelineFailure::Runtime(error)) = failure.pipeline_failure() else {
                panic!("expected a Core runtime failure: {failure:?}");
            };
            let reason = error.reason_code();
            assert_eq!(reason, super::FOREIGN_BINDING);
            assert_eq!(result, Err(reason));
            assert_eq!(output.status.code(), Some(2), "{output:?}");
            assert!(output.stdout.is_empty());
            assert_runtime_reason(&output.stderr, reason);
        } else {
            let expected = core_result.unwrap().value_display();
            assert_eq!(expected, "42");
            assert_eq!(result, Ok(expected.clone()));
            assert!(output.status.success(), "{output:?}");
            assert!(output.stderr.is_empty());
            assert_eq!(output.stdout, format!("{expected} : Int\n").as_bytes());
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn boolean_map_fold() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT").map_or_else(
        || env::temp_dir().join(format!("ash-dn0072-{}", std::process::id())),
        PathBuf::from,
    );
    fs::create_dir_all(&directory).expect("native output directory");
    let directory = directory.canonicalize().unwrap();

    for (name, entry) in [
        ("boolean-map-fold", "benchmarks/pure/boolean_map_fold.ash"),
        ("capturing", "docs/design/stage-0/capturing.ash"),
        ("polymorphic", "docs/design/stage-0/polymorphic.ash"),
        (
            "interface-effects",
            "docs/design/stage-0/interface_effects.ash",
        ),
    ] {
        let compiled = compile(root.join(entry));
        let (core, _) = compiled
            .effect_build_input()
            .expect("validated Effect Core");
        let start = Instant::now();
        let graph =
            lower::lower(core, &mut TypeWorkBudget::unbounded()).expect("lower checked program");
        let lowering = start.elapsed();
        let observed = evaluate_effect(core).expect("evaluate Core");
        let expected = observed.value.to_string();
        if name == "interface-effects" {
            assert_eq!(expected, "true", "resumed, declined and forwarded cases");
        }
        let (evaluated, count) = execute::execute(&graph, false);
        assert_eq!(evaluated.unwrap().to_string(), expected);
        let native = publish(&compiled, directory.join(name), &[]);
        if name == "polymorphic" {
            let mut config = BuildConfiguration::new(directory.join("polymorphic-inspection"));
            config.backend = BuildBackend::Standalone;
            let prepared = prepare_program(&compiled, config).unwrap();
            let ir = prepared.generated_llvm().unwrap();
            let definitions: Vec<_> = ir
                .lines()
                .filter_map(|line| line.strip_prefix("define internal i64 "))
                .collect();
            assert_eq!(definitions.len(), 1);
            let (shared, _) = definitions[0].split_once('(').unwrap();
            assert_eq!(ir.matches(&format!("call i64 {shared}(")).count(), 2);
            assert!(ir.contains("ptrtoint ptr"));
            assert!(ir.contains("inttoptr i64"));
        }
        let output = command(Command::new(&native).env_clear().current_dir(&directory));
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Bool\n")
        );
        assert!(output.stderr.is_empty());
        let counted = link(
            &directory,
            &format!("{name}-counts"),
            &graph,
            None,
            true,
            &[],
        );
        let output = command(Command::new(counted).env_clear().current_dir(&directory));
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Bool\nbacking reservations {count}\n")
        );
        eprintln!(
            "{name}: Core result {expected}, {} retained Core heap cells, {count} native reservations, {lowering:?} lowering",
            observed.retained_heap_cells()
        );

        if name == "boolean-map-fold" {
            machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
            let failed = evaluate_effect(core).expect_err("Core must refuse a nullary constructor");
            assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
            let reason = failed.reason_code();
            let (failed, _) = execute::execute(&graph, true);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "boolean-map-fold-refuses",
                &graph,
                Some(ir::Reservation::Nullary),
                false,
                &[],
            );
            let output = Command::new(refusing)
                .env_clear()
                .current_dir(&directory)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_runtime_reason(&output.stderr, reason);
        }
    }
    eprintln!("DN-0072 artifacts: {}", directory.display());
}

mod scoped {
    use super::*;
    use crate::{
        core::{EffectExprKind, EffectOperation},
        driver::execute_with_source_native_bindings,
        foreign::source_runtime::{
            NativeArgument, NativeCallError, NativeCallback, NativePointerPair, NativeReply,
            SourceNativeBindings,
        },
    };
    use std::{
        cell::{Cell, RefCell},
        sync::Arc,
    };

    thread_local! {
        static FAIL: Cell<bool> = const { Cell::new(false) };
        static EVENTS: RefCell<Vec<&'static str>> = const { RefCell::new(Vec::new()) };
    }

    static OWNER: u8 = 1;
    static VIEW: u8 = 2;
    static REPLY: u8 = 3;

    fn pointer(value: &'static u8) -> *mut core::ffi::c_void {
        std::ptr::from_ref(value).cast_mut().cast()
    }

    fn acquire(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert!(arguments.is_empty());
        EVENTS.with_borrow_mut(|events| events.push("acquire"));
        Ok(NativeReply::PointerPair(NativePointerPair {
            first: pointer(&OWNER),
            second: pointer(&VIEW),
        }))
    }

    fn read(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert_eq!(
            arguments,
            [
                NativeArgument::Pointer(pointer(&OWNER)),
                NativeArgument::Pointer(pointer(&VIEW))
            ]
        );
        EVENTS.with_borrow_mut(|events| events.push("read"));
        Ok(NativeReply::PointerPair(NativePointerPair {
            first: pointer(&OWNER),
            second: if FAIL.get() {
                std::ptr::null_mut()
            } else {
                pointer(&REPLY)
            },
        }))
    }

    fn release(arguments: &[NativeArgument]) -> Result<NativeReply, NativeCallError> {
        assert_eq!(arguments, [NativeArgument::Pointer(pointer(&OWNER))]);
        EVENTS.with_borrow_mut(|events| events.push("release"));
        Ok(NativeReply::Void)
    }

    fn callback(name: &str) -> NativeCallback {
        match name {
            "dn0072_acquire" => acquire,
            "dn0072_read" => read,
            "release" => release,
            _ => panic!("unexpected native link name {name}"),
        }
    }

    fn native(
        import: &ir::NativeImport,
        arguments: &[NativeArgument],
    ) -> Result<NativeReply, NativeCallError> {
        callback(&import.name)(arguments)
    }

    fn assert_linked_failure(
        executable: &Path,
        failure: crate::eval::RuntimeFailure,
        events: &[&str],
        shim: Option<(&Path, &str)>,
    ) {
        use crate::{diagnostic_options::MessageFormat, message::Locale};
        for (arguments, format, locale) in [
            (&[][..], MessageFormat::Human, Locale::English),
            (
                &["--locale", "bg_BG.UTF-8"][..],
                MessageFormat::Human,
                Locale::Bulgarian,
            ),
            (
                &["--message-format", "short"][..],
                MessageFormat::Short,
                Locale::English,
            ),
            (
                &["--message-format", "short", "--locale", "bg"][..],
                MessageFormat::Short,
                Locale::Bulgarian,
            ),
            (
                &["--message-format", "json", "--locale", "en"][..],
                MessageFormat::Json,
                Locale::English,
            ),
            (
                &["--message-format", "json", "--locale", "bg"][..],
                MessageFormat::Json,
                Locale::Bulgarian,
            ),
        ] {
            let mut run = Command::new(executable);
            run.env_clear().args(arguments);
            if let Some((library, operation)) = shim {
                run.env("LD_PRELOAD", library)
                    .env("ASH_TEST_OBSERVATION_FAILURE", operation);
            }
            let output = run.output().unwrap();
            assert_eq!(output.status.code(), Some(2), "{arguments:?}, {output:?}");
            assert!(output.stdout.is_empty(), "{arguments:?}, {output:?}");
            let mut diagnostic = Vec::new();
            for event in events {
                diagnostic.extend_from_slice(event.as_bytes());
                diagnostic.push(b'\n');
            }
            diagnostic.extend(runtime_report(failure, format, locale));
            assert_eq!(
                String::from_utf8_lossy(&output.stderr),
                String::from_utf8_lossy(&diagnostic),
                "{arguments:?}"
            );
        }
    }

    fn observation_failures(
        compiled: &CompiledProgram,
        bindings: &mut SourceNativeBindings,
        executable: &Path,
        shim: &Path,
    ) {
        use crate::eval::{
            CleanupStatus, ResourceFailure, ResourceFailureCause, RuntimeFailure, RuntimePhase,
            RuntimeResource,
        };

        let expected = ["acquire", "read", "release"];
        FAIL.set(false);
        machine_test_hooks::FAIL_OBSERVATION_OWNER.set(true);
        let failed = execute_with_source_native_bindings(compiled, bindings).unwrap_err();
        assert!(!machine_test_hooks::FAIL_OBSERVATION_OWNER.get());
        assert_eq!(EVENTS.with(|events| events.take()), expected);
        let failure = runtime_failure(&failed);
        assert_linked_failure(executable, failure, &expected, Some((shim, "open")));

        let observation = execute_with_source_native_bindings(compiled, bindings).unwrap();
        assert_eq!(observation.value_display(), "(true, false)");
        assert_eq!(EVENTS.with(|events| events.take()), expected);
        // Core's structural disposal and the memstream close have different
        // resources. Use the source runtime writer as the presentation oracle
        // for the standalone operation's own facts.
        let teardown = ResourceFailure::new(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Teardown,
            RuntimeResource::ResultHeapCells,
            None,
            None,
        );
        let mut failure = RuntimeFailure::resource(teardown);
        if let RuntimeFailure::Report(report) = &mut failure {
            report.cleanup = CleanupStatus::Incomplete;
        }
        assert_linked_failure(executable, failure, &expected, Some((shim, "close")));

        let observation = RuntimeFailure::HeapCapacity.with_resource_details(ResourceFailure::new(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Evaluation,
            RuntimeResource::ResultHeapCells,
            None,
            None,
        ));
        assert_linked_failure(
            executable,
            observation.with_teardown_failure(teardown, CleanupStatus::Incomplete),
            &expected,
            Some((shim, "write-close")),
        );
    }

    const OBSERVATION_SHIM: &str = r#"
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static FILE *observing;
static unsigned close_attempts;

/* The open refusal leaves the allocator unavailable through reporting. */
static int allocation_forbidden;
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);

void *malloc(size_t bytes) {
    if (allocation_forbidden)
        _Exit(91);
    return __libc_malloc(bytes);
}

void *calloc(size_t count, size_t bytes) {
    if (allocation_forbidden)
        _Exit(92);
    return __libc_calloc(count, bytes);
}

void *realloc(void *old, size_t bytes) {
    if (allocation_forbidden)
        _Exit(93);
    return __libc_realloc(old, bytes);
}

FILE *open_memstream(char **buffer, size_t *length) {
    FILE *(*open_real)(char **, size_t *) = dlsym(RTLD_NEXT, "open_memstream");
    if (strcmp(getenv("ASH_TEST_OBSERVATION_FAILURE"), "open") == 0) {
        allocation_forbidden = 1;
        errno = ENOMEM;
        return NULL;
    }
    observing = open_real(buffer, length);
    return observing;
}

int fputs(const char *text, FILE *stream) {
    int (*put_real)(const char *, FILE *) = dlsym(RTLD_NEXT, "fputs");
    if (stream == observing && strcmp(getenv("ASH_TEST_OBSERVATION_FAILURE"), "write-close") == 0) {
        errno = ENOMEM;
        return EOF;
    }
    return put_real(text, stream);
}

int fclose(FILE *stream) {
    int (*close_real)(FILE *) = dlsym(RTLD_NEXT, "fclose");
    if (stream == observing && close_attempts++ != 0)
        abort();
    int status = close_real(stream);
    if (stream == observing) {
        errno = ENOMEM;
        return EOF;
    }
    return status;
}
"#;

    #[test]
    #[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
    fn native_resources() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
        let directory = env::var_os("ASH_DN0072_OUTPUT")
            .map_or_else(
                || env::temp_dir().join(format!("ash-dn0072-resources-{}", std::process::id())),
                PathBuf::from,
            )
            .join("resources");
        fs::create_dir_all(&directory).unwrap();
        let directory = directory.canonicalize().unwrap();
        let object = directory.join("scoped_provider.o");
        command(
            Command::new("clang-21")
                .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-c"])
                .arg(root.join("scoped_provider.c"))
                .arg("-o")
                .arg(&object),
        );
        let archive = directory.join("libscoped_provider.a");
        command(Command::new("ar").arg("crs").arg(&archive).arg(&object));

        let source = directory.join("observer-shim.c");
        let shim = directory.join("observer-shim.so");
        fs::write(&source, OBSERVATION_SHIM).unwrap();
        command(
            Command::new("clang-21")
                .args(["-shared", "-fPIC"])
                .arg(source)
                .arg("-o")
                .arg(&shim),
        );
        let compound = directory.join("scoped_compound.ash");
        fs::copy(
            root.join("scoped_native.ash"),
            directory.join("scoped_native.ash"),
        )
        .unwrap();
        let scoped = fs::read_to_string(root.join("scoped_call.ash")).unwrap();
        fs::write(
            &compound,
            scoped.replace("main", "read")
                + "\nmain : Unit -> (Bool, Bool)\nmain () = (read (), false)\n",
        )
        .unwrap();

        for (fixture, source) in [
            ("scoped_call", root.join("scoped_call.ash")),
            ("scoped_effects", root.join("scoped_effects.ash")),
            ("argument_order", root.join("argument_order.ash")),
            ("scoped_compound", compound),
        ] {
            let compiled = compile(source);
            let (core, _) = compiled.effect_build_input().unwrap();
            let graph =
                lower::lower(core, &mut TypeWorkBudget::unbounded()).expect("lower scoped program");
            let mut bindings = SourceNativeBindings::default();
            for node in core.nodes() {
                if let EffectExprKind::Operation(EffectOperation::NativeInterpret(interpret)) =
                    &node.kind
                {
                    for entry in interpret.interpretations() {
                        let symbol = entry.symbol();
                        if !bindings.contains_checked_symbol(symbol) {
                            bindings
                                .insert(
                                    Arc::clone(symbol),
                                    callback(symbol.symbol().native_name()),
                                    &mut TypeWorkBudget::unbounded(),
                                )
                                .unwrap();
                        }
                    }
                }
            }
            let executable = publish(
                &compiled,
                directory.join(fixture),
                std::slice::from_ref(&archive),
            );
            let invalid = Command::new(&executable)
                .env_clear()
                .args(["--message-format", "json", "--locale"])
                .output()
                .unwrap();
            assert_eq!(invalid.status.code(), Some(2));
            assert!(invalid.stdout.is_empty());
            let diagnostic: serde_json::Value = serde_json::from_slice(&invalid.stderr).unwrap();
            assert_eq!(diagnostic["reason"], "invocation.usage");
            let mut refusals = vec![
                (Some((0, "dn0072_acquire")), &[][..]),
                (Some((1, "dn0072_read")), &["acquire"][..]),
            ];
            if fixture == "argument_order" {
                assert!(
                    graph
                        .functions
                        .iter()
                        .any(|function| function.parameters.len() == 2)
                );
                refusals.push((None, &["acquire", "read", "release"]));
            }
            for (index, (pair, events)) in refusals.into_iter().enumerate() {
                let refusal = if let Some((after, symbol)) = pair {
                    machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER.set(Some(after));
                    let import = graph
                        .imports
                        .iter()
                        .position(|entry| entry.name == symbol)
                        .unwrap();
                    Some(ir::Reservation::NativePair(import))
                } else {
                    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
                    Some(ir::Reservation::Nullary)
                };
                let failed = execute_with_source_native_bindings(&compiled, &mut bindings)
                    .expect_err("Core must refuse backing before invoking the provider");
                assert!(
                    machine_test_hooks::FAIL_NATIVE_PAIR_RESERVATION_AFTER
                        .get()
                        .is_none()
                );
                let reason = failed.reason_code();
                assert_eq!(reason, super::super::STORAGE_REFUSED);
                assert_eq!(EVENTS.with(|events| events.take()), events);
                assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
                assert_eq!(
                    execute::execute_with_native(&graph, refusal, Some(native)).0,
                    Err(reason.as_str()),
                );
                assert_eq!(EVENTS.with(|events| events.take()), events);
                let refusing = link(
                    &directory,
                    &format!("{fixture}-refuses-{index}"),
                    &graph,
                    refusal,
                    false,
                    std::slice::from_ref(&archive),
                );
                assert_linked_failure(&refusing, runtime_failure(&failed), events, None);
            }

            if fixture == "scoped_compound" {
                assert!(graph.display.is_some());
                observation_failures(&compiled, &mut bindings, &executable, &shim);
                continue;
            }
            assert!(graph.display.is_none());

            for fails in [false, true] {
                FAIL.set(fails);
                EVENTS.with_borrow_mut(Vec::clear);
                let observed =
                    execute_with_source_native_bindings(&compiled, &mut bindings).unwrap();
                assert_eq!(observed.value_display(), (!fails).to_string());
                let expected = EVENTS.with(|events| events.take());
                assert_eq!(expected, ["acquire", "read", "release"]);
                assert_eq!(
                    execute::execute_with_native(&graph, None, Some(native)).0,
                    Ok(!fails)
                );
                assert_eq!(EVENTS.with(|events| events.take()), expected);
                let mut run = Command::new(&executable);
                run.env_clear().current_dir(&directory);
                if fails {
                    run.env("ASH_DN0072_READ_FAIL", "1");
                }
                let output = command(&mut run);
                assert_eq!(output.stdout, format!("{} : Bool\n", !fails).as_bytes());
                assert_eq!(
                    output.stderr,
                    format!("{}\n", expected.join("\n")).as_bytes()
                );
            }
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn ordinary_integers() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-integers-{}", std::process::id())),
            PathBuf::from,
        )
        .join("integers");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    for (name, source) in [
        ("fibonacci", "benchmarks/pure/fibonacci.ash"),
        ("factorial", "benchmarks/pure/factorial.ash"),
        ("integer_edges", "docs/design/stage-0/integer_edges.ash"),
    ] {
        let compiled = compile(root.join(source));
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = crate::driver::execute(&compiled).unwrap().value_display();
        let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
        assert_eq!(execute::execute_integer(&graph).unwrap(), expected);
        if name == "fibonacci" {
            assert!(
                graph
                    .functions
                    .iter()
                    .any(|function| function.parameters.len() == 2)
            );
            assert!(
                graph
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .all(|block| {
                        !matches!(
                            block.end,
                            Some(ir::End::Invoke {
                                operation: ir::Invoke::Reserve {
                                    site: ir::Reservation::Ordinary,
                                    ..
                                },
                                ..
                            })
                        )
                    }),
                "Fibonacci prepares fields without reserving a tuple"
            );
        }

        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert!(output.stderr.is_empty());
        assert_eq!(
            String::from_utf8_lossy(&output.stdout),
            format!("{expected} : Int\n")
        );
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn generic_collections() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-collections-{}", std::process::id())),
            PathBuf::from,
        )
        .join("collections");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("docs/design/stage-0/collection.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let reference = crate::driver::execute(&compiled).unwrap().value_display();
    assert_eq!(reference, "true");

    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let mut shared = Vec::new();
    for (id, function) in graph.functions.iter().enumerate() {
        if let ir::Repr::Tuple(layout) = graph.types[function.registers[0]]
            && let Some(&first) = graph.layouts[layout].fields.first()
            && matches!(
                graph.types[first],
                ir::Repr::Closure {
                    domain: ir::ERASED,
                    ..
                }
            )
        {
            shared.push(id);
        }
    }
    assert_eq!(shared.len(), 2, "one map body and one fold body");
    for shared in shared {
        let call_sites = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
            matches!(&block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), .. }, .. }) if *target == shared)
        }).count();
        assert!(
            call_sites >= 3,
            "two instantiations and recursion call the shared body"
        );
    }
    let escaping = compile(root.join("docs/design/stage-0/escaping_tuple.ash"));
    assert_eq!(
        crate::driver::execute(&escaping).unwrap().value_display(),
        "true"
    );
    let (core, _) = escaping.effect_build_input().unwrap();
    let escaped_graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&escaped_graph, false).0, Ok(true));
    let escaped_native = publish(&escaping, directory.join("escaping_tuple"), &[]);
    assert_eq!(
        command(Command::new(escaped_native).env_clear()).stdout,
        b"true : Bool\n"
    );

    let callable_tuple = directory.join("callable_tuple.ash");
    fs::write(
        &callable_tuple,
        r#"type Box<A> = Box(A)
type Tagged<A> = Tagged(A)

box_pair<A> : (A, A) -> Box<(A, A)>
box_pair pair = Box(pair)

discard : Bool -> Bool
discard value = false

main : Unit -> Bool
main () = {
    let captured = true
    let keep : Bool -> Bool = fn(value) {
        match captured {
            true => value
            false => false
        }
    }
    let tag : Bool -> Tagged<Bool> = Tagged
    let Box(pair) = box_pair (discard, keep)
    let (_, right) = pair
    let Box(make) = Box(tag)
    let Tagged(got) = make (right true)
    got
}
"#,
    )
    .unwrap();
    let callable_tuple = compile(callable_tuple);
    let (core, _) = callable_tuple.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(
        crate::driver::execute(&callable_tuple)
            .unwrap()
            .value_display(),
        "true"
    );
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let native = publish(&callable_tuple, directory.join("callable-tuple"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"true : Bool\n"
    );

    let native = publish(&compiled, directory.join("collection"), &[]);
    let output = command(Command::new(native).env_clear());
    assert!(output.stderr.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        format!("{reference} : Bool\n")
    );
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn shared_callables() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixtures = root.join("tests/fixtures");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-callables-{}", std::process::id())),
            PathBuf::from,
        )
        .join("callables");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let method_product = fixtures.join("method-parameters/linked-product");
    for (source, destination) in [
        ("interface.ash", "api.ash"),
        ("implementation.ash", "carrier.ash"),
        ("entry.ash", "method-product.ash"),
    ] {
        fs::copy(method_product.join(source), directory.join(destination)).unwrap();
    }
    let local = directory.join("local.ash");
    fs::write(&local, CAPTURED_SCHEME).unwrap();
    let roots = crate::module::ModuleRoots::new([("std", root.join("libraries/std"))]).unwrap();
    let effects = fixtures.join("interface-effects");
    fs::copy(
        effects.join("fixed_choice.ash"),
        directory.join("fixed_choice.ash"),
    )
    .unwrap();
    fs::copy(
        effects.join("handler_payload_selection.ash"),
        directory.join("contract.ash"),
    )
    .unwrap();
    let coalesced = fs::read_to_string(effects.join("coalesced.ash")).unwrap();
    let distinct = coalesced
        .replace("run body = body (identity, identity)", "run body = body (first, second)")
        .replace(
            "identity : Int -> Int\nidentity value = value",
            "first : Int -> Int\nfirst value = value + 1\n\nsecond : Int -> Int\nsecond value = value * 2",
        );
    let forwarding = fs::read_to_string(effects.join("handler_payload_forwarding.ash")).unwrap();
    let swapped = forwarding.replace("body (10, 20, finish)", "body (20, 10, finish)");
    for (name, text) in [
        ("coalesced", coalesced),
        ("distinct-slots", distinct),
        ("ordered-payloads", forwarding),
        ("swapped-payloads", swapped),
    ] {
        fs::write(directory.join(format!("{name}.ash")), text).unwrap();
    }
    let restricted = directory.join("restricted.ash");
    fs::copy(effects.join("coalesced_restricted.ash"), &restricted).unwrap();
    assert!(matches!(
        compile_path(RunConfiguration { entry: restricted, roots: roots.clone(), cache_dir: None }),
        Err(failure) if matches!(failure.pipeline_failure(), Some(crate::driver::PipelineFailure::Typing(_)))
    ));
    for (name, entry) in [
        (
            "memory",
            fixtures.join("interface-effects/memory_syntax.ash"),
        ),
        (
            "exception",
            fixtures.join("interface-effects/exception_syntax.ash"),
        ),
        (
            "forwarding",
            fixtures.join("interface-effects/exception_outward_syntax.ash"),
        ),
        ("search", fixtures.join("std-search/syntax_entry.ash")),
        (
            "ticket",
            fixtures.join("generic-capture/pure_coroutine_entry.ash"),
        ),
        ("imported-methods", directory.join("method-product.ash")),
        ("coalesced", directory.join("coalesced.ash")),
        ("distinct-slots", directory.join("distinct-slots.ash")),
        ("ordered-payloads", directory.join("ordered-payloads.ash")),
        ("swapped-payloads", directory.join("swapped-payloads.ash")),
        ("local-scheme", local),
    ] {
        let compiled = compile_path(RunConfiguration {
            entry,
            roots: roots.clone(),
            cache_dir: None,
        })
        .expect("compile validated Core");
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap_or_else(|failure| {
            panic!("{name}: {failure:?}");
        });
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(
            execute::execute_display(&graph).unwrap(),
            expected.value_display(),
            "{name}"
        );
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");
    }

    let deferred = directory.join("deferred.ash");
    fs::write(
        &deferred,
        r#"interface Default<A> {
    default : Unit -> A
}

impl Default<Bool> {
    default () = true
}

type Both<A, B> = Both(A, B)

interface Functor<F : Type -> Type> {
    map<A, B> : (A -> B, F<A>) -> F<B>
}

impl Functor<Both<P>> where Default<P> {
    map (convert, Both(_, value)) = Both(default (), convert value)
}

convert : Bool -> Int
convert false = 0
convert true = 42

probe<F : Type -> Type> : F<Bool> -> F<Int> where Functor<F>
probe input = map((convert, input))

main : Unit -> (Bool, Int)
main () = match probe (Both(false, true)) {
    Both(flag, value) => (flag, value)
}
"#,
    )
    .unwrap();
    let compiled = compile(deferred);
    assert_eq!(
        crate::driver::execute(&compiled).unwrap().value_display(),
        "(true, 42)"
    );
    let (core, _) = compiled.effect_build_input().unwrap();
    let mut graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert!(graph.uses_deferred);
    assert_eq!(execute::execute_display(&graph).unwrap(), "(true, 42)");
    let native = publish(&compiled, directory.join("deferred"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"(true, 42) : (Bool, Int)\n"
    );
    graph.uses_deferred = false;
    assert!(matches!(
        super::verify::program(&graph, &mut TypeWorkBudget::unbounded()),
        Err(ir::Failure::Invalid(_))
    ));
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn generic_list_search() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-search-{}", std::process::id())),
            PathBuf::from,
        )
        .join("search");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let search = root.join("docs/design/stage-0/list_search.ash");
    let failing = directory.join("visited_poison.ash");
    let source = fs::read_to_string(&search).unwrap();
    let source = source
        .strip_suffix("main () = verify false\n")
        .expect("fixture selects the normal search");
    fs::write(&failing, format!("{source}main () = verify true\n")).unwrap();

    for (name, entry, visits_poison) in [("normal", search, false), ("poison", failing, true)] {
        let compiled = compile(entry);
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = evaluate_effect(core).unwrap();
        assert_eq!(expected.value.to_string(), "true");

        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        let regular = execute::execute(&graph, false);
        let refusal = execute::execute(&graph, true);
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(
            graph
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .filter(|block| matches!(
                    block.end,
                    Some(ir::End::TailSelf {
                        arguments: ir::Arguments::Fields { .. },
                        ..
                    })
                ))
                .count(),
            1,
            "the same contains body receives both element types"
        );
        assert_eq!(regular.0, Ok(true));
        assert_eq!(execute::execute(&graph, false), regular);
        assert_eq!(execute::execute(&graph, true), refusal);

        let path = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(path).env_clear());
        assert_eq!(output.stdout, b"true : Bool\n");
        assert!(output.stderr.is_empty());

        machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
        let observed = evaluate_effect(core);
        let injected_guard = machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false);
        let guarded = link(
            &directory,
            &format!("{name}-guarded"),
            &graph,
            Some(ir::Reservation::Nullary),
            false,
            &[],
        );
        let native = Command::new(guarded).env_clear().output().unwrap();
        if visits_poison {
            assert!(!injected_guard);
            let reason = observed.unwrap_err().reason_code();
            assert_eq!(reason, super::STORAGE_REFUSED);
            assert_eq!(refusal.0, Err(reason));
            assert_eq!(native.status.code(), Some(2));
            assert_runtime_reason(&native.stderr, reason);
            assert!(native.stdout.is_empty());
        } else {
            assert!(injected_guard);
            assert_eq!(observed.unwrap().value.to_string(), "true");
            assert_eq!(refusal, regular);
            assert!(native.status.success());
            assert_eq!(native.stdout, b"true : Bool\n");
            assert!(native.stderr.is_empty());
        }
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn direct_arguments() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-arguments-{}", std::process::id())),
            PathBuf::from,
        )
        .join("arguments");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("direct_arguments.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let observed = evaluate_effect(core).unwrap();
    assert_eq!(observed.value.to_string(), "true");
    let mut graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let (expected, _) = execute::execute(&graph, false);
    assert_eq!(expected, Ok(true));
    let mut generic = graph.functions.iter().enumerate().filter(|(_, function)| {
        function.parameters.len() == 2 && function.registers[function.parameters[1]] == ir::ERASED
    });
    let (worker, _) = generic.next().expect("generic field entry");
    assert!(generic.next().is_none(), "one body for both type arguments");
    let calls = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
        matches!(block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), arguments: ir::Arguments::Fields { .. } }, .. }) if target == worker)
    }).count();
    assert_eq!(calls, 2);
    assert!(
        graph.functions.iter().any(|function| {
            function.parameters == [0]
                && matches!(graph.types[function.result], ir::Repr::Closure { .. })
                && matches!(graph.types[function.registers[0]], ir::Repr::Tuple(layout)
                if graph.layouts[layout].fields == [ir::BOOL, ir::BOOL])
        }),
        "whole tuple capture uses the managed argument entry"
    );
    assert!(
        observed.retained_heap_cells() > 0,
        "whole tuple capture retains backing"
    );
    super::tail::lower(&mut graph, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(execute::execute(&graph, false).0, expected);
    let path = publish(&compiled, directory.join("mixed-and-captured"), &[]);
    assert_eq!(
        command(Command::new(path).env_clear()).stdout,
        b"true : Bool\n"
    );

    let entry = directory.join("work-order.ash");
    fs::write(&entry, "type Marker = Visit\nboth : (Bool, Bool) -> Bool\nboth (first, second) = match first {\n    true => second\n    false => false\n}\nmain : Unit -> Bool\nmain () = both (match Visit {\n    Visit => true\n}, false)\n").unwrap();
    let compiled = compile(entry);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    for (budget, work_refuses) in [(4, true), (6, false)] {
        machine_test_hooks::TUPLE_PREPARATION_WORK.set(Some(budget));
        machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
        let failure = evaluate_effect(core).unwrap_err();
        let reason = failure.reason_code();
        assert!(machine_test_hooks::TUPLE_PREPARATION_WORK.get().is_none());
        assert_eq!(
            machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.replace(false),
            work_refuses
        );
        assert_eq!(
            reason,
            if work_refuses {
                super::WORK_EXHAUSTED
            } else {
                super::STORAGE_REFUSED
            }
        );
        assert_eq!(
            execute::execute_with_work(&graph, ir::Reservation::Nullary, budget),
            Err(reason)
        );
        let native = link_with_work(
            &directory,
            &format!("work-{budget}"),
            &graph,
            Some(ir::Reservation::Nullary),
            false,
            &[],
            budget as u64,
        );
        let output = Command::new(native).env_clear().output().unwrap();
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        let expected = runtime_report(
            failure,
            crate::diagnostic_options::MessageFormat::Human,
            crate::message::Locale::English,
        );
        assert_eq!(output.stderr, expected);
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn binary_callbacks() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/design/stage-0");
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-binary-{}", std::process::id())),
            PathBuf::from,
        )
        .join("binary-callbacks");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let compiled = compile(root.join("binary_callbacks.ash"));
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    assert_eq!(evaluate_effect(core).unwrap().value.to_string(), "true");
    assert_eq!(execute::execute(&graph, false).0, Ok(true));
    let shared = graph
        .functions
        .iter()
        .enumerate()
        .filter(|(_, function)| {
            matches!(function.parameters.as_slice(), [_, a, b]
            if function.registers[*a] == ir::ERASED && function.registers[*b] == ir::ERASED)
        })
        .map(|(id, _)| id)
        .collect::<Vec<_>>();
    let [shared] = shared.as_slice() else {
        panic!("expected one generic binary invoker")
    };
    let call_sites = graph.functions.iter().flat_map(|function| &function.blocks).filter(|block| {
        matches!(block.end, Some(ir::End::Invoke { operation: ir::Invoke::Call { callee: ir::Callee::Direct(target), .. }, .. }) if target == *shared)
    }).count();
    assert_eq!(call_sites, 3);
    let native = publish(&compiled, directory.join("binary-callbacks"), &[]);
    assert_eq!(
        command(Command::new(native).env_clear()).stdout,
        b"true : Bool\n"
    );

    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
    let reason = evaluate_effect(core).unwrap_err().reason_code();
    assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
    assert_eq!(reason, super::STORAGE_REFUSED);
    assert_eq!(execute::execute(&graph, true).0, Err(reason));
    let native = link(
        &directory,
        "binary-callbacks-refusal",
        &graph,
        Some(ir::Reservation::Nullary),
        false,
        &[],
    );
    let result = Command::new(native).env_clear().output().unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert!(result.stdout.is_empty());
    assert_runtime_reason(&result.stderr, reason);
}

fn backtracking_source(directory: &Path, depth: usize, goal: usize, check_route: bool) -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    fs::create_dir_all(directory).unwrap();
    fs::copy(
        root.join("tests/fixtures/backtracking-graph/search.ash"),
        directory.join("search.ash"),
    )
    .unwrap();
    fs::write(directory.join("size.ash"), format!("pub depth : Unit -> Int\ndepth () = {depth}\n\npub goal : Unit -> Int\ngoal () = {goal}\n")).unwrap();
    let path = directory.join("entry.ash");
    let source = fs::read_to_string(root.join("benchmarks/search/entry.ash")).unwrap();
    if check_route {
        let (body, _) = source.rsplit_once("\nmain : ").expect("benchmark entry");
        fs::write(&path, format!("{body}\nmain : Unit -> Bool\nmain () = match S.find((equal, outgoing, Start, Step(C.goal(())))) {{\n    S.Hit(S.Route((_, S.Cons((S.Edge((label, _)), _))))) => label == 20\n    _ => false\n}}\n")).unwrap();
    } else {
        fs::write(&path, source).unwrap();
    }
    path
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn backtracking_context() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-backtracking-{}", std::process::id())),
            PathBuf::from,
        )
        .join("backtracking-context");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    for (goal, expected) in [(8, true), (9, false)] {
        let case = directory.join(format!("goal-{goal}"));
        let compiled = compile(backtracking_source(&case, 5, goal, true));
        let (core, _) = compiled.effect_build_input().unwrap();
        assert_eq!(
            crate::driver::execute(&compiled).unwrap().value_display(),
            expected.to_string()
        );
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        assert_eq!(execute::execute(&graph, false).0, Ok(expected));
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(execute::execute(&graph, false).0, Ok(expected));
        let native = publish(&compiled, case.join("search"), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(output.stdout, format!("{expected} : Bool\n").as_bytes());
        assert!(output.stderr.is_empty());
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn nominal_results() {
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-nominal-{}", std::process::id())),
            PathBuf::from,
        )
        .join("nominal-results");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let verify = |source, executable, expected_hit: Option<bool>| {
        let compiled = compile(source);
        let (core, _) = compiled.effect_build_input().unwrap();
        let expected = crate::driver::execute(&compiled).unwrap();
        let observed = expected.value_display();
        if let Some(hit) = expected_hit {
            assert_eq!(observed.starts_with("Hit(Route(Start, Cons(Edge(20,"), hit);
            if !hit {
                assert_eq!(observed, "Miss");
            }
        }
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        assert_eq!(execute::execute_display(&graph).unwrap(), observed);
        assert_eq!(
            graph.display.as_ref().unwrap().label,
            expected.type_display()
        );
        let binary = publish(&compiled, executable, &[]);
        let output = command(Command::new(binary).env_clear());
        assert!(output.stderr.is_empty());
        assert_eq!(
            output.stdout,
            format!("{observed} : {}\n", expected.type_display()).as_bytes()
        );
    };
    for depth in [6, 9, 12] {
        for goal in [8, 9] {
            let case = directory.join(format!("depth-{depth}-goal-{goal}"));
            verify(
                backtracking_source(&case, depth, goal, false),
                case.join("search"),
                Some(goal == 8),
            );
        }
    }
    let mixed = directory.join("mixed.ash");
    fs::write(&mixed, "type Box<A> = Box(A)\ntype Mixed = Mixed(Box<Bool>, Box<Int>)\nmain : Unit -> Mixed\nmain () = Mixed(Box(true), Box(9999999999999999999999999999999999))\n").unwrap();
    verify(mixed, directory.join("mixed"), None);

    let source = directory.join("refusal.ash");
    fs::write(
        &source,
        "type Flag = Ready\nmain : Unit -> Flag\nmain () = Ready\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.set(true);
    let reason = evaluate_effect(core).unwrap_err().reason_code();
    assert!(!machine_test_hooks::FAIL_NULLARY_CONSTRUCTION.get());
    let refusing = link(
        &directory,
        "refusal",
        &graph,
        Some(ir::Reservation::Nullary),
        false,
        &[],
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_runtime_reason(&output.stderr, reason);

    let source = directory.join("observation-refusal.ash");
    fs::write(
        &source,
        "type Flag = Ready(Bool)\nmain : Unit -> Flag\nmain () = Ready(true)\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    let refusing = link_with_work(
        &directory,
        "observation-refusal",
        &graph,
        None,
        false,
        &[],
        2,
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_runtime_reason(&output.stderr, super::WORK_EXHAUSTED);
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_recursive_reads_share_forwarding_paths() {
    use std::fmt::Write as _;

    const JOINS: usize = 24;
    let mut source = String::from(
        r#"type Stream = End
    | Next(Stream)

read : Stream -> Bool
read stream = match stream {
    End => false
    Next(_) => true
}

choose : Bool -> Bool
choose flag = {
    let stream0 = match flag {
        true => {
            let rec cycle : Stream = Next(cycle)
            cycle
        }
        false => End
    }
"#,
    );
    for index in 0..JOINS {
        writeln!(
            source,
            "    let stream{} = match flag {{\n        true => stream{index}\n        false => stream{index}\n    }}",
            index + 1
        )
        .unwrap();
    }
    writeln!(
        source,
        "    read stream{JOINS}\n}}\n\nmain : Unit -> (Bool, Bool)\nmain () = (choose true, choose false)"
    )
    .unwrap();

    let directory = env::temp_dir().join(format!("ash-recursive-joins-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let entry = directory.join("entry.ash");
    fs::write(&entry, source).unwrap();
    let compiled = compile(entry);
    let expected = crate::driver::execute(&compiled).unwrap();
    assert_eq!(expected.value_display(), "(true, false)");
    let (core, _) = compiled.effect_build_input().unwrap();
    let mut work = TypeWorkBudget::default();
    let mut graph = lower::lower(core, &mut work).expect("lower repeated shared joins");
    super::tail::lower(&mut graph, &mut work).unwrap();
    super::verify::program(&graph, &mut work).unwrap();
    assert_eq!(
        execute::execute_display(&graph),
        Ok(expected.value_display())
    );
    let native = publish(&compiled, directory.join("program"), &[]);
    let output = command(Command::new(native).env_clear());
    assert_eq!(
        output.stdout,
        format!(
            "{} : {}\n",
            expected.value_display(),
            expected.type_display()
        )
        .as_bytes()
    );
    assert!(output.stderr.is_empty());
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn ordinary_data() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-data-{}", std::process::id())),
            PathBuf::from,
        )
        .join("data");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let fixtures = root.join("tests/fixtures");
    let mut entries = vec![
        (
            "module-newtype",
            fixtures.join("module-newtypes/nominal-observation.ash"),
        ),
        (
            "mutual-functions",
            fixtures.join("recursion/valid/local-mutual.ash"),
        ),
    ];
    for (name, source) in [
        (
            "branch-local-recursion",
            r#"type Stream = End
    | Next(Stream)

choose : Bool -> Bool
choose flag = {
    let stream = match flag {
        true => {
            let rec cycle : Stream = Next(cycle)
            cycle
        }
        false => End
    }
    match stream {
        End => false
        Next(_) => true
    }
}

main : Unit -> (Bool, Bool)
main () = (choose true, choose false)
"#,
        ),
        (
            "mutual-data",
            r#"type Stream = Next(Int, Stream)

head : Stream -> Int
head stream = {
    let Next(value, _) = stream
    value
}

observe : Bool -> (Int, Stream, Stream)
observe flag = {
    let rec ones : Stream = Next(1, twos)
    and twos : Stream = Next(2, ones)
    let selected = match flag {
        true => ones
        false => twos
    }
    (head selected + head selected + head twos, ones, ones)
}

main : Unit -> (Int, Stream, Stream)
main () = observe true
"#,
        ),
        (
            "mixed-recursion",
            r#"type Data = Point(Int, Unit -> Int)

main : Unit -> (Int, Data)
main () = {
    let expected = 42
    let rec data : Data = Point(1, read)
    and read : Unit -> Int = fn(unit) {
        let Point(n, _) = data
        n + expected
    }
    let Point(_, action) = data
    (action (), data)
}
"#,
        ),
        (
            "local-newtype",
            r#"newtype Wrap<A> = Wrap(A)
type Box<A> = Box(A)

main : Unit -> (Box<Wrap<(Int, Bool)>>, Int)
main () = {
    newtype Local = Local(Int)
    let Local(value) = Local(42)
    (Box(Wrap((21, true))), value)
}
"#,
        ),
        (
            "packed",
            r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (String, Bytes, Int, Bool, B.ReadResult)
main () = {
    let text = "é héllo 世界\0\n\"'😀"
    let decode = T.from_utf8
    let bytes = T.to_utf8 text
    match decode bytes {
        T.Decoded(result) => (result, bytes, B.length bytes, T.equal (result, text), B.at (bytes, 10))
        T.InvalidUtf8 => ("", B.empty (), 0, false, B.InvalidIndex)
    }
}
"#,
        ),
        (
            "invalid-packed",
            r#"import @builtin.bytes as B
import @builtin.string as T

main : Unit -> (T.DecodeResult, B.AppendResult, B.ReadResult, B.ReadResult, Bool)
main () = {
    let empty = B.empty ()
    match B.append_byte (empty, 255) {
        B.BytesAppended(bytes) => (T.from_utf8 bytes, B.append_byte (bytes, 256), B.at (bytes, 1), B.at (bytes, 999999999999999999999999999999999), B.equal (empty, T.to_utf8 ""))
        B.InvalidByte => (T.InvalidUtf8, B.InvalidByte, B.InvalidIndex, B.InvalidIndex, false)
    }
}
"#,
        ),
    ] {
        let file = directory.join(format!("{name}.ash"));
        fs::write(&file, source).unwrap();
        entries.push((name, file));
    }

    for (name, entry) in entries {
        let compiled = compile(entry);
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph =
            lower::lower(core, &mut work).unwrap_or_else(|error| panic!("{name}: {error:?}"));
        super::tail::lower(&mut graph, &mut work).unwrap();
        if name == "mixed-recursion" {
            assert_eq!(graph.recursive_groups.len(), 1);
            assert_eq!(graph.recursive_groups[0].len(), 2);
        }
        let actual = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute_integer(&graph)
        };
        assert_eq!(actual, Ok(expected.value_display()), "{name}");
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");

        if name == "packed" {
            let reason = (0..64)
                .find_map(|after| {
                    use crate::eval::{RuntimeFailure, RuntimeResource};
                    machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(Some(after));
                    let result = evaluate_effect(core);
                    machine_test_hooks::FAIL_RUNTIME_RESERVATION_AFTER.set(None);
                    match result {
                        Err(failure @ RuntimeFailure::Report(report))
                            if report.primary.resource().is_some_and(|failure| {
                                failure.resource == RuntimeResource::PackedBytes
                            }) =>
                        {
                            Some(failure.reason_code())
                        }
                        _ => None,
                    }
                })
                .expect("Core must reach a packed backing reservation");
            let (failed, _) =
                execute::execute_with_native(&graph, Some(ir::Reservation::Packed), None);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "packed-refuses",
                &graph,
                Some(ir::Reservation::Packed),
                false,
                &[],
            );
            let output = Command::new(refusing).env_clear().output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_runtime_reason(&output.stderr, reason);

            let (registers, instructions, position) = graph
                .functions
                .iter_mut()
                .find_map(|body| {
                    body.blocks
                        .iter_mut()
                        .find_map(|block| {
                            let position =
                                block.instructions.iter().position(|(_, instruction)| {
                                    matches!(instruction, ir::Instruction::PackedByte { .. })
                                })?;
                            Some((&mut block.instructions, position))
                        })
                        .map(|(instructions, position)| {
                            (&mut body.registers, instructions, position)
                        })
                })
                .expect("packed read in the checked fixture");
            let unchecked = registers.len();
            registers.push(ir::INT);
            let ir::Instruction::PackedByte { index, .. } = &mut instructions[position].1 else {
                unreachable!("selected the packed read");
            };
            *index = unchecked;
            instructions.insert(position, (unchecked, ir::Instruction::SmallInt(0)));
            assert!(matches!(
                super::verify::program(&graph, &mut TypeWorkBudget::unbounded()),
                Err(ir::Failure::Invalid(_))
            ));
        }
    }

    let source = directory.join("packed-observation-refusal.ash");
    fs::write(
        &source,
        "main : Unit -> (String, String)\nmain () = {\n    let text = \"abcd\"\n    (text, text)\n}\n",
    )
    .unwrap();
    let compiled = compile(source);
    let (core, _) = compiled.effect_build_input().unwrap();
    let graph = lower::lower(core, &mut TypeWorkBudget::unbounded()).unwrap();
    // Pay for the literal and tuple, visit both fields, and render the first
    // string. The second field's byte pass must refuse without publishing.
    let refusing = link_with_work(
        &directory,
        "packed-observation-refusal",
        &graph,
        None,
        false,
        &[],
        (4 + 1) + (2 * 2 + 1) + 1 + (1 + 4) + 1,
    );
    let output = Command::new(refusing).env_clear().output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_runtime_reason(&output.stderr, super::WORK_EXHAUSTED);
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn machine_scalars() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = env::var_os("ASH_DN0072_OUTPUT")
        .map_or_else(
            || env::temp_dir().join(format!("ash-dn0072-machine-{}", std::process::id())),
            PathBuf::from,
        )
        .join("machine");
    fs::create_dir_all(&directory).unwrap();
    let directory = directory.canonicalize().unwrap();
    let bits = directory.join("bits.ash");
    fs::write(
        &bits,
        r#"no prelude
import @builtin.machine as M

exact : M.F64Conversion -> Int
exact M.F64Converted(value) = M.f64_to_bits value
exact _ = 0

main : Unit -> (M.F32, M.F64, M.F32Conversion, M.F32Conversion, Int, M.U64Arithmetic, M.U64Arithmetic)
main () = {
    let single : M.F32 = 0.1
    let double : M.F64 = 0.00000000000000000001
    match (M.u64_from_int 18446744073709551615, M.u64_from_int 2, M.u64_from_int 0) {
        (M.U64Converted(max), M.U64Converted(two), M.U64Converted(zero)) => (single, double, M.f32_from_bits 2147483648, M.f32_from_bits 3369739348, exact (M.f64_from_bits 9221120237041090561), M.u64_add(max, two), M.u64_div(max, zero))
        _ => main ()
    }
}
"#,
    )
    .unwrap();
    let fixtures = root.join("tests/fixtures");
    let roots = crate::module::ModuleRoots::new([("lib", root.join("libraries"))]).unwrap();
    let boundaries = directory.join("float-boundaries.ash");
    fs::write(
        &boundaries,
        "no prelude\nimport @builtin.machine as M\nmain : Unit -> (M.F32Conversion, M.F64Conversion)\nmain () = (M.f32_from_bits 260046848, M.f64_from_bits 27021597764222976)\n",
    )
    .unwrap();
    let terminal = directory.join("terminal.ash");
    fs::write(
        &terminal,
        r#"import @builtin.machine as M
import @builtin.string as S

main : Unit -> M.I32Arithmetic
main () = match M.i32_from_int 42 {
    M.I32Converted(value) => M.i32_handle (fn(_) {
        let text = "work"
        match S.equal(text, text) {
            true => value
            false => M.i32_checked_add(value, value)
        }
    })
    _ => main ()
}
"#,
    )
    .unwrap();
    for (name, entry) in [
        (
            "checked-i32",
            fixtures.join("program-build-llvm/checked-i32.ash"),
        ),
        ("checked", fixtures.join("machine-numerics/checked.ash")),
        (
            "direct",
            fixtures.join("machine-numerics/direct_checked.ash"),
        ),
        (
            "operand-order",
            fixtures.join("machine-numerics/direct_checked_operands.ash"),
        ),
        ("bits", bits),
        ("float-boundaries", boundaries),
        ("terminal", terminal),
    ] {
        let compiled = compile_path(RunConfiguration {
            entry,
            roots: roots.clone(),
            cache_dir: None,
        })
        .unwrap();
        let expected = crate::driver::execute(&compiled).unwrap();
        let (core, _) = compiled.effect_build_input().unwrap();
        let mut work = TypeWorkBudget::unbounded();
        let mut graph = lower::lower(core, &mut work).unwrap();
        super::tail::lower(&mut graph, &mut work).unwrap();
        let actual = if graph.display.is_some() {
            execute::execute_display(&graph)
        } else {
            execute::execute(&graph, false)
                .0
                .map(|value| value.to_string())
        };
        assert_eq!(actual, Ok(expected.value_display()), "{name}");
        let native = publish(&compiled, directory.join(name), &[]);
        let output = command(Command::new(native).env_clear());
        assert_eq!(
            output.stdout,
            format!(
                "{} : {}\n",
                expected.value_display(),
                expected.type_display()
            )
            .as_bytes(),
            "{name}"
        );
        assert!(output.stderr.is_empty(), "{name}");
        if name == "terminal" {
            let reason = super::HEAP_CAPACITY;
            let (failed, _) =
                execute::execute_with_native(&graph, Some(ir::Reservation::Packed), None);
            assert_eq!(failed, Err(reason));
            let refusing = link(
                &directory,
                "terminal-refusal",
                &graph,
                Some(ir::Reservation::Packed),
                false,
                &[],
            );
            let output = Command::new(refusing).env_clear().output().unwrap();
            assert_eq!(output.status.code(), Some(2));
            assert!(output.stdout.is_empty());
            assert_runtime_reason(&output.stderr, reason);
        }
    }
}
