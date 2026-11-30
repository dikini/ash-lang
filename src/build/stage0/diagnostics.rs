//! Data for the standalone writer, prepared with the source CLI's renderers.

use std::{fmt::Write as _, sync::OnceLock};

use crate::{
    diagnostic_options::MessageFormat,
    eval::{CleanupStatus, ResourceFailureCause, RuntimeFailure, RuntimePhase, RuntimeResource},
    message::{Catalogue, Locale},
    presentation::{
        compile_output_write_diagnostic, compile_standalone_usage_diagnostic,
        write_compile_diagnostic,
    },
    render::{DIAGNOSTIC_SCHEMA_VERSION, PreparedRuntimeMessages},
};

// The array indices agree with the corresponding enums in runtime.c.
const REASONS: [&str; 10] = [
    "",
    ResourceFailureCause::WorkBudgetExhausted.reason_code(),
    ResourceFailureCause::StorageReservationFailed.reason_code(),
    ResourceFailureCause::ConfiguredCapacity.reason_code(),
    RuntimeFailure::HeapCapacity.reason_code(),
    ResourceFailureCause::AllocatorRefused.reason_code(),
    RuntimeFailure::CapturedControlCapacity.reason_code(),
    RuntimeFailure::ForeignBinding.reason_code(),
    RuntimeFailure::InvalidControlState.reason_code(),
    RuntimeFailure::EnvironmentCapacity.reason_code(),
];
const PHASES: [RuntimePhase; 4] = [
    RuntimePhase::Evaluation,
    RuntimePhase::Access,
    RuntimePhase::Capture,
    RuntimePhase::Teardown,
];
const RESOURCES: [RuntimeResource; 6] = [
    RuntimeResource::WorkUnits,
    RuntimeResource::HeapCells,
    RuntimeResource::ResultHeapCells,
    RuntimeResource::PackedBytes,
    RuntimeResource::EnvironmentBindings,
    RuntimeResource::FrameStorage,
];
const CLEANUP: [CleanupStatus; 3] = [
    CleanupStatus::Unknown,
    CleanupStatus::Complete,
    CleanupStatus::Incomplete,
];

pub(super) fn data() -> &'static str {
    static DATA: OnceLock<String> = OnceLock::new();
    DATA.get_or_init(|| {
        let mut source = String::new();
        writeln!(
            source,
            "static const char ash_schema_version[] = \"{DIAGNOSTIC_SCHEMA_VERSION}\";"
        )
        .unwrap();
        for (name, labels) in [
            ("ash_reasons", REASONS.as_slice()),
            ("ash_phases", &PHASES.map(RuntimePhase::label)),
            ("ash_resources", &RESOURCES.map(RuntimeResource::label)),
            ("ash_cleanup", &CLEANUP.map(CleanupStatus::label)),
        ] {
            write!(source, "static const char *const {name}[] = ").unwrap();
            strings(&mut source, labels.iter().copied());
            source.push_str(";\n");
        }
        source.push_str("static const struct AshMessages ash_messages[2] = {\n");
        for locale in [Locale::English, Locale::Bulgarian] {
            let catalogue = Catalogue::new(locale).ok();
            source.push_str("{\n");
            if let Some(messages) = catalogue
                .as_ref()
                .and_then(|catalogue| PreparedRuntimeMessages::new(catalogue).ok())
            {
                for (field, texts) in [
                    (
                        ".reasons",
                        REASONS
                            .map(|reason| {
                                if reason.is_empty() {
                                    ""
                                } else {
                                    messages.reason_text(reason)
                                }
                            })
                            .as_slice(),
                    ),
                    (".phases", &PHASES.map(|phase| messages.phase_text(phase))),
                    (
                        ".resources",
                        &RESOURCES.map(|resource| messages.resource_text(resource)),
                    ),
                    (
                        ".cleanup",
                        &CLEANUP.map(|status| messages.cleanup_text(status)),
                    ),
                    (".labels", &messages.field_labels()),
                ] {
                    write!(source, "{field} = ").unwrap();
                    strings(&mut source, texts.iter().copied());
                    source.push_str(",\n");
                }
            }
            for (field, diagnostic) in [
                (".usage", compile_standalone_usage_diagnostic()),
                (".output", compile_output_write_diagnostic()),
            ] {
                let texts = [
                    MessageFormat::Human,
                    MessageFormat::Short,
                    MessageFormat::Json,
                ]
                .map(|format| {
                    let mut text = Vec::new();
                    write_compile_diagnostic(&mut text, &diagnostic, format, catalogue.as_ref())
                        .expect("write a prepared diagnostic to memory");
                    String::from_utf8(text).expect("diagnostic renderers emit UTF-8")
                });
                write!(source, "{field} = ").unwrap();
                strings(&mut source, texts.iter().map(String::as_str));
                source.push_str(",\n");
            }
            source.push_str("},\n");
        }
        source.push_str("};\n");
        source
    })
}

fn strings<'a>(source: &mut String, texts: impl IntoIterator<Item = &'a str>) {
    source.push('{');
    for text in texts {
        source.push('"');
        for byte in text.bytes() {
            write!(source, "\\{byte:03o}").unwrap();
        }
        source.push_str("\",\n");
    }
    source.push('}');
}
