#[test]
fn validated_code_and_binding_tables_have_thread_safe_rust_ownership() {
    fn require_send_sync<T: Send + Sync>() {}

    require_send_sync::<ash::core::ValidatedEffectProgram>();
    require_send_sync::<ash::foreign::source_runtime::SourceNativeBindings>();
}
