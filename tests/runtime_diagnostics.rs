use ash::{
    eval::{
        CleanupStatus, ResourceFailure, ResourceFailureCause, RuntimeFailure, RuntimePhase,
        RuntimeResource,
    },
    render,
};

fn prepared_locales() -> [render::PreparedRuntimeMessages; 2] {
    use ash::message::{Catalogue, Locale};
    [Locale::English, Locale::Bulgarian].map(|locale| {
        render::PreparedRuntimeMessages::new(&Catalogue::new(locale).unwrap()).unwrap()
    })
}

enum Format<'a> {
    Json,
    Human(&'a render::PreparedRuntimeMessages),
    Short(&'a render::PreparedRuntimeMessages),
}

impl Format<'_> {
    fn write(
        &self,
        writer: &mut impl std::io::Write,
        failure: RuntimeFailure,
    ) -> std::io::Result<()> {
        match self {
            Self::Json => render::write_runtime_json(writer, failure),
            Self::Human(messages) => render::write_runtime_human(writer, failure, messages),
            Self::Short(messages) => render::write_runtime_short(writer, failure, messages),
        }
    }
}

fn failure() -> RuntimeFailure {
    RuntimeFailure::MissingBinding
        .with_resource_details(ResourceFailure::new(
            ResourceFailureCause::StorageReservationFailed,
            RuntimePhase::Capture,
            RuntimeResource::FrameStorage,
            Some(usize::MAX),
            None,
        ))
        .with_teardown_failure(
            ResourceFailure::new(
                ResourceFailureCause::AllocatorRefused,
                RuntimePhase::Teardown,
                RuntimeResource::TypeDisposal,
                Some(1),
                Some(0),
            ),
            CleanupStatus::Incomplete,
        )
}

#[test]
fn runtime_dispatch_preserves_json_when_preexecution_preparation_failed() {
    use ash::diagnostic_options::MessageFormat;
    let mut expected = [0; 4096];
    let mut remaining = expected.as_mut_slice();
    render::write_runtime_json(&mut remaining, failure()).unwrap();
    let length = 4096 - remaining.len();
    for format in [
        MessageFormat::Human,
        MessageFormat::Short,
        MessageFormat::Json,
    ] {
        let mut output = [0; 4096];
        let mut remaining = output.as_mut_slice();
        render::write_runtime_diagnostic(&mut remaining, failure(), format, None).unwrap();
        let used = 4096 - remaining.len();
        assert_eq!(&output[..used], &expected[..length]);
    }
}

#[test]
fn runtime_human_leads_with_an_explanation() {
    let catalogue = ash::message::Catalogue::new(ash::message::Locale::English).unwrap();
    let messages = render::PreparedRuntimeMessages::new(&catalogue).unwrap();
    drop(catalogue);
    let mut output = [0; 8192];
    let mut remaining = output.as_mut_slice();
    render::write_runtime_human(&mut remaining, failure(), &messages).unwrap();
    let used = 8192 - remaining.len();
    let text = std::str::from_utf8(&output[..used]).unwrap();
    assert!(text.starts_with(
        "The runtime could not find a variable's lexical binding. [runtime.missing-binding]"
    ));
}

#[test]
fn packed_resource_failures_render_from_prepared_localized_text() {
    use ash::message::{Catalogue, Locale};
    for (locale, packed, admission) in [
        (
            Locale::English,
            "packed bytes",
            "Resource admission was refused",
        ),
        (
            Locale::Bulgarian,
            "пакетирани байтове",
            "Заявката за ресурс е отказана",
        ),
    ] {
        let messages =
            render::PreparedRuntimeMessages::new(&Catalogue::new(locale).unwrap()).unwrap();
        let (resource, label) = (RuntimeResource::PackedBytes, packed);
        for cause in [
            ResourceFailureCause::StorageReservationFailed,
            ResourceFailureCause::ResourceAdmissionRefused,
        ] {
            let failure = RuntimeFailure::resource(ResourceFailure::new(
                cause,
                RuntimePhase::Access,
                resource,
                None,
                None,
            ));
            for format in [Format::Human(&messages), Format::Short(&messages)] {
                let mut output = [0; 4096];
                let mut remaining = output.as_mut_slice();
                format.write(&mut remaining, failure).unwrap();
                let used = 4096 - remaining.len();
                let text = std::str::from_utf8(&output[..used]).unwrap();
                assert!(text.contains(label), "{text}");
                assert!(text.contains(cause.reason_code()), "{text}");
                if cause == ResourceFailureCause::ResourceAdmissionRefused {
                    assert!(text.contains(admission), "{text}");
                }
            }
            let mut output = [0; 4096];
            let mut remaining = output.as_mut_slice();
            render::write_runtime_json(&mut remaining, failure).unwrap();
            let used = 4096 - remaining.len();
            let json: serde_json::Value = serde_json::from_slice(&output[..used]).unwrap();
            let facts = json["facts"].as_array().unwrap();
            let fact =
                |name| facts.iter().find(|fact| fact["name"] == name).unwrap()["value"].clone();
            assert_eq!(fact("underlying_cause"), "undetermined");
            assert_eq!(fact("resource"), resource.label());
            assert!(
                !facts
                    .iter()
                    .any(|fact| matches!(fact["name"].as_str(), Some("requested" | "available")))
            );
        }
    }
}

#[test]
fn runtime_json_preserves_primary_teardown_and_cleanup_facts() {
    let mut output = [0; 4096];
    let mut remaining = output.as_mut_slice();
    render::write_runtime_json(&mut remaining, failure()).unwrap();
    let used = 4096 - remaining.len();
    let json: serde_json::Value = serde_json::from_slice(&output[..used]).unwrap();
    assert_eq!(json["schema_version"], 1);
    assert_eq!(json["reason"], "runtime.missing-binding");
    assert_eq!(json["responsibility"], "runtime");
    assert_eq!(json["labels"], serde_json::json!([]));
    let facts = json["facts"].as_array().unwrap();
    let fact = |name| facts.iter().find(|fact| fact["name"] == name).unwrap()["value"].clone();
    assert_eq!(fact("cause"), "runtime.storage-reservation-failed");
    assert_eq!(fact("phase"), "capture");
    assert_eq!(fact("resource"), "control frames");
    assert_eq!(fact("requested"), usize::MAX);
    assert!(!facts.iter().any(|fact| fact["name"] == "available"));
    assert_eq!(fact("underlying_cause"), "undetermined");
    assert_eq!(fact("teardown_cause"), "runtime.allocator-refused");
    assert_eq!(fact("teardown_phase"), "teardown");
    assert_eq!(fact("teardown_resource"), "type disposal tasks");
    assert_eq!(fact("teardown_requested"), 1);
    assert_eq!(fact("teardown_available"), 0);
    assert_eq!(fact("cleanup"), "incomplete");
    assert_eq!(
        output[..used].iter().filter(|&&byte| byte == b'\n').count(),
        1
    );
}

#[test]
fn runtime_json_covers_existing_base_reasons_without_inventing_resource_details() {
    let messages = prepared_locales();
    for failure in [
        RuntimeFailure::MissingNode,
        RuntimeFailure::UnexpectedPrimitiveValue,
        RuntimeFailure::UnexpectedFunctionValue,
        RuntimeFailure::MissingBinding,
        RuntimeFailure::UnexpectedRecursiveBinding,
        RuntimeFailure::EnvironmentCapacity,
        RuntimeFailure::InvalidControlState,
        RuntimeFailure::ForeignBinding,
        RuntimeFailure::HeapCapacity,
        RuntimeFailure::CapturedControlCapacity,
        RuntimeFailure::ResourceCapacity,
        RuntimeFailure::InvalidLocation,
        RuntimeFailure::UninitializedLocation,
        RuntimeFailure::AliasLoop,
        RuntimeFailure::ImpossibleMatch,
    ] {
        let mut output = [0; 4096];
        let mut remaining = output.as_mut_slice();
        render::write_runtime_json(&mut remaining, failure).unwrap();
        let used = 4096 - remaining.len();
        let json: serde_json::Value = serde_json::from_slice(&output[..used]).unwrap();
        assert_eq!(json["reason"], failure.reason_code());
        for prepared in &messages {
            for format in [Format::Human(prepared), Format::Short(prepared)] {
                format.write(&mut output.as_mut_slice(), failure).unwrap();
            }
        }
        assert_eq!(
            json["facts"],
            serde_json::json!([
                {"name": "cleanup", "kind": "cleanup-status", "value": "unknown"}
            ])
        );
    }
}

#[test]
fn runtime_formats_stop_at_every_failed_write_without_retry_or_flush() {
    use std::io::{self, Write};
    struct Writer {
        remaining: usize,
        failed: bool,
        zero: bool,
    }
    impl Write for Writer {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            assert!(!self.failed, "must not retry after a failed write");
            if self.remaining == 0 {
                self.failed = true;
                return if self.zero {
                    Ok(0)
                } else {
                    Err(io::ErrorKind::Interrupted.into())
                };
            }
            let count = bytes.len().min(self.remaining).min(3);
            self.remaining -= count;
            Ok(count)
        }
        fn flush(&mut self) -> io::Result<()> {
            assert!(!self.failed, "must not flush after a failed write");
            Ok(())
        }
    }
    let [english, bulgarian] = prepared_locales();
    for format in [
        Format::Json,
        Format::Human(&english),
        Format::Short(&english),
        Format::Human(&bulgarian),
        Format::Short(&bulgarian),
    ] {
        let mut output = [0; 4096];
        let mut remaining = output.as_mut_slice();
        format.write(&mut remaining, failure()).unwrap();
        let length = 4096 - remaining.len();
        for zero in [false, true] {
            for remaining in 0..length {
                let mut writer = Writer {
                    remaining,
                    failed: false,
                    zero,
                };
                let error = format.write(&mut writer, failure()).unwrap_err();
                assert_eq!(
                    error.kind(),
                    if zero {
                        io::ErrorKind::WriteZero
                    } else {
                        io::ErrorKind::Interrupted
                    }
                );
            }
            format
                .write(
                    &mut Writer {
                        remaining: length,
                        failed: false,
                        zero,
                    },
                    failure(),
                )
                .unwrap();
        }
    }
}

#[test]
fn runtime_formats_return_flush_failure_without_retry() {
    use std::io::{self, Write};
    struct Writer {
        flushed: bool,
    }
    impl Write for Writer {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            assert!(!self.flushed);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            assert!(!self.flushed);
            self.flushed = true;
            Err(io::ErrorKind::Interrupted.into())
        }
    }
    let [english, bulgarian] = prepared_locales();
    for format in [
        Format::Json,
        Format::Human(&english),
        Format::Short(&english),
        Format::Human(&bulgarian),
        Format::Short(&bulgarian),
    ] {
        let mut writer = Writer { flushed: false };
        assert_eq!(
            format.write(&mut writer, failure()).unwrap_err().kind(),
            io::ErrorKind::Interrupted
        );
        assert!(writer.flushed);
    }
}

#[test]
#[ignore = "requires the GNU x86-64 LLVM and binutils toolchain"]
fn standalone_and_source_cli_report_the_same_failed_stdout_write() {
    use std::{
        fs,
        process::{Command, Stdio},
    };
    let directory =
        std::env::temp_dir().join(format!("ash-standalone-output-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let cli = env!("CARGO_BIN_EXE_ash");
    for (name, body, expected) in [
        (
            "scalar",
            "main : Unit -> Bool\nmain () = true\n",
            "true : Bool\n",
        ),
        (
            "scalar-int",
            r#"import @builtin.machine as M

main : Unit -> Int
main () = match (M.i32_from_int 0, M.i32_from_int 1) {
    (M.I32Converted(zero), M.I32Converted(one)) => match M.i32_sub(zero, one) {
        M.I32Value(negative) => M.i32_to_int(negative) * 123456789012345678901234567890
        _ => 0
    }
    _ => 0
}
"#,
            "-123456789012345678901234567890 : Int\n",
        ),
        (
            "compound",
            "main : Unit -> (Bool, Bool)\nmain () = (true, false)\n",
            "(true, false) : (Bool, Bool)\n",
        ),
    ] {
        let source = directory.join(format!("{name}.ash"));
        let executable = directory.join(name);
        fs::write(&source, body).unwrap();
        let build = Command::new(cli)
            .args(["build", "--backend", "standalone", "--output"])
            .arg(&executable)
            .arg(&source)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let full = || {
            Stdio::from(
                fs::OpenOptions::new()
                    .write(true)
                    .open("/dev/full")
                    .unwrap(),
            )
        };
        type Selection = (
            &'static [&'static str],
            &'static [(&'static str, &'static str)],
        );
        let cases: &[Selection] = &[
            (&[], &[]),
            (&["--message-format", "human"], &[("LANG", "bg_BG.UTF-8")]),
            (&["--message-format", "short"], &[]),
            (
                &["--message-format", "short"],
                &[
                    ("LC_ALL", ""),
                    ("LC_MESSAGES", "bg-Cyrl-BG"),
                    ("LANG", "en"),
                ],
            ),
            (
                &["--locale", "bg", "--message-format", "short"],
                &[("LC_ALL", "C")],
            ),
            (
                &["--message-format", "human", "--locale", "unknown"],
                &[("LC_ALL", "bg")],
            ),
            (&["--locale", ""], &[("LC_ALL", "bg")]),
            (&["--locale", "bG_123_9ABC@x"], &[("LC_ALL", "C")]),
            (&["--locale", "bg-BG-Latn"], &[("LC_ALL", "bg")]),
            (&["--locale", "bg--BG"], &[("LC_ALL", "bg")]),
            (
                &[],
                &[("LC_ALL", "POSIX"), ("LC_MESSAGES", "bg"), ("LANG", "bg")],
            ),
            (&[], &[("LC_ALL", "zz"), ("LC_MESSAGES", "bg")]),
            (&["--message-format", "json", "--locale", "en"], &[]),
            (
                &["--locale", "bg", "--message-format", "json"],
                &[("LC_ALL", "bg")],
            ),
        ];
        for (arguments, environment) in cases {
            let reference = Command::new(cli)
                .env_clear()
                .envs(environment.iter().copied())
                .args(*arguments)
                .arg(&source)
                .stdout(full())
                .output()
                .unwrap();
            let linked = Command::new(&executable)
                .env_clear()
                .envs(environment.iter().copied())
                .args(*arguments)
                .stdout(full())
                .output()
                .unwrap();
            assert_eq!(reference.status.code(), Some(2), "{name}, {arguments:?}");
            assert_eq!(linked.status, reference.status, "{name}, {arguments:?}");
            assert!(reference.stdout.is_empty() && linked.stdout.is_empty());
            assert_eq!(
                String::from_utf8_lossy(&linked.stderr),
                String::from_utf8_lossy(&reference.stderr),
                "{name}, {arguments:?}, {environment:?}"
            );
        }
        let reference = Command::new(cli).env_clear().arg(&source).output().unwrap();
        let linked = Command::new(&executable).env_clear().output().unwrap();
        assert_eq!(reference.status.code(), Some(0), "{name}");
        assert_eq!(reference.stdout, expected.as_bytes(), "{name}");
        assert_eq!(linked.status, reference.status, "{name}");
        assert_eq!(linked.stdout, reference.stdout, "{name}");
        assert!(reference.stderr.is_empty() && linked.stderr.is_empty());

        // Cover EPIPE as well as ENOSPC, including when both channels fail.
        let broken = || {
            let (reader, writer) = std::io::pipe().unwrap();
            drop(reader);
            Stdio::from(writer)
        };
        let output = Command::new(&executable)
            .env_clear()
            .args(["--message-format", "json"])
            .stdout(broken())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{name}");
        assert!(output.stdout.is_empty());
        let json: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(json["reason"], "internal.output-write");
        for (stdout, stderr) in [(broken(), broken()), (full(), full())] {
            let output = Command::new(&executable)
                .env_clear()
                .stdout(stdout)
                .stderr(stderr)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2), "{name}");
            assert!(output.stdout.is_empty() && output.stderr.is_empty());
        }

        assert_interrupted_writes(&executable, &reference.stdout, full());

        for (arguments, json, bulgarian, short) in [
            (&["--message-format", "xml"][..], false, false, false),
            (&["--locale"][..], false, false, false),
            (
                &["--locale", "--message-format", "json"][..],
                true,
                false,
                false,
            ),
            (
                &["--unexpected", "--message-format", "json"][..],
                true,
                false,
                false,
            ),
            (
                &["--message-format", "json", "unexpected"][..],
                true,
                false,
                false,
            ),
            (
                &["unexpected", "--message-format", "json"][..],
                false,
                false,
                false,
            ),
            (
                &["--message-format", "json", "--message-format"][..],
                false,
                false,
                false,
            ),
            (
                &[
                    "--message-format",
                    "short",
                    "--locale",
                    "bg",
                    "--unexpected",
                ][..],
                false,
                true,
                true,
            ),
            (
                &[
                    "--message-format",
                    "short",
                    "--locale",
                    "bg",
                    "--locale",
                    "bg",
                ][..],
                false,
                false,
                true,
            ),
            (&["--locale=bg"][..], false, false, false),
        ] {
            let output = Command::new(&executable)
                .env_clear()
                .args(arguments)
                .output()
                .unwrap();
            assert_eq!(output.status.code(), Some(2), "{name}, {arguments:?}");
            assert!(output.stdout.is_empty(), "{name}, {arguments:?}");
            if json {
                let cli_usage = Command::new(cli)
                    .env_clear()
                    .args(["--message-format", "json"])
                    .output()
                    .unwrap();
                assert_eq!(output.stderr, cli_usage.stderr, "{name}, {arguments:?}");
            } else {
                let message = std::str::from_utf8(&output.stderr).unwrap();
                assert!(message.contains("invocation.usage"), "{message}");
                assert!(
                    message.contains(if bulgarian {
                        "Очаква се:"
                    } else {
                        "Expected:"
                    }),
                    "{message}"
                );
                assert_eq!(
                    message.lines().count(),
                    if short { 1 } else { 2 },
                    "{message}"
                );
            }
        }
    }
    fs::remove_dir_all(directory).unwrap();
}

fn assert_interrupted_writes(
    executable: &std::path::Path,
    expected: &[u8],
    full: std::process::Stdio,
) {
    use std::{fs, io, process::Command};

    // Trace the executable's own system calls so provider symbols remain on
    // the same binding path during the fault. The stream tests above also run
    // on qualified hosts without the optional tracer.
    let trace = executable.with_extension("write-trace");
    let run = |inject| {
        let mut command = Command::new("strace");
        command
            .env_clear()
            .args(["-qq", "-e", "trace=write", "-e", inject, "-o"])
            .arg(&trace)
            .arg(executable)
            .args(["--message-format", "json"]);
        command
    };
    let output = match run("inject=write:error=EINTR:when=1").output() {
        Ok(output) => output,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return,
        Err(error) => panic!("run strace: {error}"),
    };
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, expected);
    assert!(output.stderr.is_empty());
    let interrupted = |line: &str| line.contains("EINTR") && line.contains("(INJECTED)");
    let writes = fs::read_to_string(&trace).unwrap();
    assert!(interrupted(writes.lines().next().unwrap()), "{writes}");
    assert!(
        writes
            .lines()
            .filter(|line| line.starts_with("write(1,"))
            .count()
            > 1,
        "{writes}"
    );

    let output = run("inject=write:error=EINTR:when=2")
        .stdout(full)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(output.stdout.is_empty() && output.stderr.is_empty());
    let writes = fs::read_to_string(trace).unwrap();
    let lines: Vec<_> = writes.lines().collect();
    assert_eq!(lines.len(), 2, "{writes}");
    assert!(
        lines[0].starts_with("write(1,") && lines[0].contains("ENOSPC"),
        "{writes}"
    );
    assert!(
        lines[1].starts_with("write(2,") && interrupted(lines[1]),
        "{writes}"
    );
}
