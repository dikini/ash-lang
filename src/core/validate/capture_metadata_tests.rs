//! Derived execution facts consume the existing independent-validation ledger.
use super::*;
use crate::{
    core::CoreBuilder,
    source::{ByteRange, Origin, SourceFile},
};

#[test]
fn derived_capture_layout_preserves_validation_work_and_refuses_short_prefixes() {
    let source = SourceFile::new("capture-layout-ledger.ash", "captured callback").unwrap();
    let origin = Origin::Source(
        source
            .span(ByteRange::new(0, source.text().len() as u32).unwrap())
            .unwrap(),
    );
    let mut builder = CoreBuilder::new();
    let captured = builder.binder(Type::Unit, origin.clone()).unwrap();
    let captured_id = captured.id();
    let parameter = builder.binder(Type::Unit, origin.clone()).unwrap();
    let body = builder
        .variable(captured_id, Type::Unit, origin.clone())
        .unwrap();
    let function_type = Type::function(Type::Unit, Type::Unit);
    let function = builder
        .function(parameter, body, function_type.clone(), origin.clone())
        .unwrap();
    let value = builder.unit(Type::Unit, origin.clone()).unwrap();
    let root = builder
        .binding(captured, value, function, function_type, origin)
        .unwrap();
    let program = builder.finish(root).unwrap();
    let mut measured = Validator::new(&program, &[&source]);
    measured.derive_execution_metadata().unwrap();
    let required = measured.type_work.get();
    assert!(required > 0);

    for prefix in [0, 17] {
        let mut short = Validator::new(&program, &[&source]);
        short.type_work_limit = prefix + required - 1;
        short.charge_type_work(prefix).unwrap();
        let error = short.derive_execution_metadata().unwrap_err();
        assert_eq!(error.reason(), ValidationReason::Resource);
        assert!(short.execution_metadata.is_none());
        assert!(short.type_work.get() >= prefix);

        let mut exact = Validator::new(&program, &[&source]);
        exact.type_work_limit = prefix + required;
        exact.charge_type_work(prefix).unwrap();
        exact.derive_execution_metadata().unwrap();
        assert_eq!(exact.type_work.get(), prefix + required);
        assert_eq!(
            exact
                .execution_metadata
                .as_ref()
                .unwrap()
                .get(function.value() as usize),
            Some([captured_id].as_slice()),
        );
    }
}
