//! MCP stdio framing, lifecycle and tool presentation.

use std::{
    collections::HashMap,
    io::{self, BufRead, Write},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
        mpsc::{self, TrySendError},
    },
    thread,
};

use serde_json::{Value, json};

use super::{
    CandidateRequest, CompilerServices, InspectRequest, ServiceReport, SkeletonRequest,
    SpecTestRequest, Status,
};

const REQUEST_LIMIT: usize = 256 * 1024;
const RESPONSE_LIMIT: usize = 1024 * 1024;
const PROTOCOL_VERSION: &str = "2025-11-25";
const QUEUED_REQUESTS: usize = 4;
const CHECKER_STACK: usize = 8 * 1024 * 1024;

type Pending = Arc<Mutex<HashMap<Value, Arc<AtomicBool>>>>;

struct Frame {
    value: Value,
    id: Option<Value>,
    cancel: Arc<AtomicBool>,
}

/// Runs the local JSON-RPC endpoint. Input is read while the compiler works, so
/// cancellation does not wait behind the request it targets.
///
/// # Errors
/// Returns unrecoverable stdio and worker failures.
pub fn serve(
    mut compiler: CompilerServices,
    reader: &mut impl BufRead,
    writer: impl Write + Send,
) -> io::Result<()> {
    let output = Arc::new(Mutex::new(writer));
    let pending = Pending::default();
    let (sender, receiver) = mpsc::sync_channel::<Frame>(QUEUED_REQUESTS);
    thread::scope(|scope| {
        let pending_worker = Arc::clone(&pending);
        let output_worker = Arc::clone(&output);
        let worker = thread::Builder::new()
            .name("ash-mcp".to_owned())
            .stack_size(CHECKER_STACK)
            .spawn_scoped(scope, move || {
                let mut protocol = Protocol::default();
                for Frame { value, id, cancel } in receiver {
                    let result = if cancel.load(Ordering::Relaxed) {
                        None
                    } else {
                        protocol.dispatch(&mut compiler, &value, id.as_ref(), &cancel)
                    };
                    if let Some(id) = id {
                        let mut pending = pending_worker
                            .lock()
                            .unwrap_or_else(std::sync::PoisonError::into_inner);
                        pending.remove(&id);
                    }
                    if let Some(result) = result
                        && !cancel.load(Ordering::Relaxed)
                    {
                        write_frame(&output_worker, &result)?;
                    }
                }
                Ok::<_, io::Error>(())
            })?;
        let read = receive(reader, &sender, &pending, &output);
        // EOF cancels active execution and frees retained source when the worker exits.
        for cancel in pending
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .values()
        {
            cancel.store(true, Ordering::Relaxed);
        }
        drop(sender);
        let completion = worker
            .join()
            .map_err(|_| io::Error::other("MCP compiler worker stopped"))?;
        read.and(completion)
    })
}

fn receive(
    reader: &mut impl BufRead,
    sender: &mpsc::SyncSender<Frame>,
    pending: &Pending,
    output: &Mutex<impl Write>,
) -> io::Result<()> {
    loop {
        let bytes = match read_frame(reader)? {
            ReadFrame::Bytes(bytes) => bytes,
            ReadFrame::Oversized => {
                write_frame(
                    output,
                    &error(Value::Null, -32600, "request exceeds 256 KiB"),
                )?;
                continue;
            }
            ReadFrame::End => return Ok(()),
        };
        let request = match serde_json::from_slice::<Value>(&bytes) {
            Ok(request) => request,
            Err(_) => {
                write_frame(output, &error(Value::Null, -32700, "invalid JSON"))?;
                continue;
            }
        };
        let id = request.get("id").filter(|id| valid_id(id)).cloned();
        let method = request.get("method").and_then(Value::as_str);
        if request["jsonrpc"] != "2.0"
            || method.is_none()
            || (request.get("id").is_some() && id.is_none())
        {
            write_frame(
                output,
                &error(
                    id.unwrap_or(Value::Null),
                    -32600,
                    "invalid JSON-RPC request",
                ),
            )?;
            continue;
        }
        if method == Some("notifications/cancelled") && id.is_none() {
            if let Some(cancel) = pending
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .get(&request["params"]["requestId"])
            {
                cancel.store(true, Ordering::Relaxed);
            }
            continue;
        }
        let cancel = Arc::new(AtomicBool::new(false));
        if let Some(id) = &id {
            let duplicate = {
                let mut pending = pending
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                if pending.contains_key(id) {
                    true
                } else {
                    pending.insert(id.clone(), Arc::clone(&cancel));
                    false
                }
            };
            if duplicate {
                write_frame(
                    output,
                    &error(id.clone(), -32600, "request ID is already in use"),
                )?;
                continue;
            }
        }
        match sender.try_send(Frame {
            value: request,
            id: id.clone(),
            cancel,
        }) {
            Ok(()) => {}
            Err(TrySendError::Disconnected(_)) => return Ok(()),
            Err(TrySendError::Full(_)) => {
                if let Some(id) = id {
                    pending
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .remove(&id);
                    write_frame(output, &error(id, -32001, "request queue is full"))?;
                }
            }
        }
    }
}

fn valid_id(id: &Value) -> bool {
    id.is_string() || id.is_i64() || id.is_u64()
}

#[derive(Default)]
struct Protocol {
    negotiated: Option<&'static str>,
    ready: bool,
}

impl Protocol {
    fn dispatch(
        &mut self,
        service: &mut CompilerServices,
        message: &Value,
        id: Option<&Value>,
        cancel: &AtomicBool,
    ) -> Option<Value> {
        let method = message["method"].as_str()?;
        let params = &message["params"];
        if method == "notifications/initialized" && id.is_none() && self.negotiated.is_some() {
            self.ready = true;
        }
        let id = id?.clone();
        let result = match method {
            "ping" => json!({}),
            "initialize" if self.negotiated.is_none() => {
                let Some(version) = params["protocolVersion"].as_str() else {
                    return Some(error(id, -32602, "initialize needs protocolVersion"));
                };
                if !params["capabilities"].is_object()
                    || !params["clientInfo"]["name"].is_string()
                    || !params["clientInfo"]["version"].is_string()
                {
                    return Some(error(
                        id,
                        -32602,
                        "initialize needs capabilities and clientInfo",
                    ));
                }
                let negotiated = match version {
                    "2024-11-05" => "2024-11-05",
                    "2025-03-26" => "2025-03-26",
                    "2025-06-18" => "2025-06-18",
                    "2025-11-25" => PROTOCOL_VERSION,
                    _ => PROTOCOL_VERSION,
                };
                self.negotiated = Some(negotiated);
                json!({
                    "protocolVersion": negotiated,
                    "capabilities": {"tools": {"listChanged": false}},
                    "serverInfo": {"name": "ash", "version": env!("CARGO_PKG_VERSION")}
                })
            }
            _ if !self.ready => {
                return Some(error(id, -32002, "server is awaiting initialization"));
            }
            "tools/list" => json!({"tools": tools()}),
            "tools/call" => {
                let Some(name) = params["name"].as_str() else {
                    return Some(error(id, -32602, "tools/call needs a tool name"));
                };
                let result = call_tool(service, name, params["arguments"].clone(), cancel);
                let report = match result {
                    Ok(report) => report,
                    Err(ToolError::Unknown) => return Some(error(id, -32602, "unknown tool")),
                    Err(ToolError::Arguments(detail)) => return Some(error(id, -32602, &detail)),
                };
                let structured = self
                    .negotiated
                    .is_some_and(|version| version >= "2025-06-18");
                match tool_result(&report, structured) {
                    Ok(result) => result,
                    Err(_) => {
                        let fallback = ServiceReport::new(Status::Exhausted, report.revision)
                            .with_diagnostic("service.response-limit", "response exceeds 1 MiB");
                        tool_result(&fallback, structured).ok()?
                    }
                }
            }
            _ => return Some(error(id, -32601, "method not found")),
        };
        Some(json!({"jsonrpc": "2.0", "id": id, "result": result}))
    }
}

enum ToolError {
    Unknown,
    Arguments(String),
}

fn parse<T: serde::de::DeserializeOwned>(arguments: Value) -> Result<T, ToolError> {
    serde_json::from_value(arguments).map_err(|error| ToolError::Arguments(error.to_string()))
}

fn call_tool(
    service: &mut CompilerServices,
    name: &str,
    arguments: Value,
    cancel: &AtomicBool,
) -> Result<ServiceReport, ToolError> {
    match name {
        "check_skeleton" => {
            Ok(service.check_skeleton(parse::<SkeletonRequest>(arguments)?, cancel))
        }
        "inspect_hole" => Ok(service.inspect_hole(parse::<InspectRequest>(arguments)?, cancel)),
        "check_candidates" => {
            Ok(service.check_candidates(parse::<CandidateRequest>(arguments)?, cancel))
        }
        "run_spec_test" => Ok(service.run_spec_test(parse::<SpecTestRequest>(arguments)?, cancel)),
        _ => Err(ToolError::Unknown),
    }
}

fn tool_result(report: &ServiceReport, structured: bool) -> io::Result<Value> {
    // Limit both the raw report and its legacy JSON-in-text encoding. The
    // response frame also carries the modern structured representation.
    let mut body = BoundedBytes::new(RESPONSE_LIMIT / 4);
    serde_json::to_writer(&mut body, report).map_err(io::Error::other)?;
    let display = String::from_utf8(body.bytes).map_err(io::Error::other)?;
    let mut result = json!({
        "content": [{"type": "text", "text": display}],
        "isError": false,
    });
    if structured {
        result["structuredContent"] = serde_json::to_value(report).map_err(io::Error::other)?;
    }
    Ok(result)
}

fn tools() -> Value {
    let text = json!({"type": "string"});
    let hole = json!({
        "type": "object",
        "properties": {"file": text, "label": text, "offset": {"type": "integer", "minimum": 0}},
        "required": ["file", "label", "offset"], "additionalProperties": false
    });
    let fill = json!({
        "type": "object",
        "properties": {"hole": hole, "expression": text},
        "required": ["hole", "expression"], "additionalProperties": false
    });
    let replay = json!({
        "type": "object",
        "properties": {
            "revision": text, "siblings": {"type": "array", "items": fill}, "candidate": fill,
            "index": {"type": "integer", "minimum": 0, "maximum": 15}, "binding": text
        },
        "required": ["revision", "siblings", "candidate", "index", "binding"],
        "additionalProperties": false
    });
    json!([
        {
            "name": "check_skeleton",
            "description": "Check the reachable source graph and return a revision and the reached holes.",
            "inputSchema": {
                "type": "object", "properties": {
                    "entry": text,
                    "assumption_policy": {"enum": ["allow", "deny"]},
                    "selections": {"type": "array", "items": fill, "maxItems": 64},
                    "replay": replay
                },
                "required": ["entry"], "additionalProperties": false
            }
        },
        {
            "name": "inspect_hole",
            "description": "Read the expected computation and enclosing checker obligations for an exact hole.",
            "inputSchema": {
                "type": "object", "properties": {
                    "revision": text, "hole": hole, "expanded": {"type": "boolean"},
                    "binding_start": {"type": "integer", "minimum": 0}
                },
                "required": ["revision", "hole"], "additionalProperties": false
            }
        },
        {
            "name": "check_candidates",
            "description": "Check an ordered candidate list against a reached hole and its fixed siblings.",
            "inputSchema": {
                "type": "object", "properties": {
                    "revision": text, "hole": hole,
                    "candidates": {"type": "array", "items": text, "minItems": 1, "maxItems": 16},
                    "max_trials": {"type": "integer", "minimum": 0, "maximum": 16}
                },
                "required": ["revision", "hole", "candidates"], "additionalProperties": false
            }
        },
        {
            "name": "run_spec_test",
            "description": "Admit a complete entry and execute a fixture or a property under explicit limits.",
            "inputSchema": {
                "type": "object", "properties": {
                    "revision": text, "replay": replay,
                    "spec": {
                        "type": "object",
                        "properties": {"kind": {"enum": ["fixture", "property"]}},
                        "required": ["kind"]
                    }
                },
                "required": ["revision", "spec"], "additionalProperties": false
            }
        }
    ])
}

fn error(id: Value, code: i32, message: &str) -> Value {
    json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
}

enum ReadFrame {
    Bytes(Vec<u8>),
    Oversized,
    End,
}

fn read_frame(reader: &mut impl BufRead) -> io::Result<ReadFrame> {
    let mut frame = Vec::new();
    let mut oversized = false;
    loop {
        let part = reader.fill_buf()?;
        if part.is_empty() {
            return Ok(ReadFrame::End);
        }
        let end = part.iter().position(|byte| *byte == b'\n');
        let used = end.map_or(part.len(), |index| index + 1);
        if !oversized {
            if frame.len() + used <= REQUEST_LIMIT {
                frame.extend_from_slice(&part[..used]);
            } else {
                oversized = true;
                frame.clear();
            }
        }
        reader.consume(used);
        if end.is_some() {
            return Ok(if oversized {
                ReadFrame::Oversized
            } else {
                ReadFrame::Bytes(frame)
            });
        }
    }
}

struct BoundedBytes {
    bytes: Vec<u8>,
    limit: usize,
}

impl BoundedBytes {
    fn new(limit: usize) -> Self {
        Self {
            bytes: Vec::new(),
            limit,
        }
    }
}

impl Write for BoundedBytes {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.limit - self.bytes.len() {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn write_frame(writer: &Mutex<impl Write>, value: &Value) -> io::Result<()> {
    let mut frame = BoundedBytes::new(RESPONSE_LIMIT);
    let response = serde_json::to_writer(&mut frame, value)
        .map_err(io::Error::other)
        .and_then(|()| writeln!(frame));
    if response.is_err() {
        frame.bytes.clear();
        serde_json::to_writer(
            &mut frame,
            &error(
                value.get("id").cloned().unwrap_or(Value::Null),
                -32003,
                "response exceeds 1 MiB",
            ),
        )
        .map_err(io::Error::other)?;
        writeln!(frame)?;
    }
    let mut writer = writer
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    writer.write_all(&frame.bytes)?;
    writer.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn oversized_request_cannot_consume_the_following_frame() {
        let mut bytes = vec![b' '; REQUEST_LIMIT + 1];
        bytes.extend_from_slice(b"\n{}\n");
        let mut reader = Cursor::new(bytes);
        assert!(matches!(
            read_frame(&mut reader).unwrap(),
            ReadFrame::Oversized
        ));
        assert!(
            matches!(read_frame(&mut reader).unwrap(), ReadFrame::Bytes(bytes) if bytes == b"{}\n")
        );
        assert!(matches!(read_frame(&mut reader).unwrap(), ReadFrame::End));
    }
}
