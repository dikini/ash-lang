#!/usr/bin/env python3
"""Render a static view of the catalog, lane assessments, and saved receipts."""

import argparse
import hashlib
import json
import shlex
import shutil
from collections import Counter, defaultdict
from html import escape
from pathlib import Path
from statistics import median
from urllib.parse import quote, urlsplit

DASHBOARD = Path(__file__).resolve().parent
SUITE = DASHBOARD.parent
REPO = SUITE.parent.parent
STATUSES = {
    "Verified": "The full case builds, runs, and passes its oracle.",
    "Feasible": "The capabilities have been demonstrated. A full port is pending.",
    "Blocked": "A demonstrated missing capability or default limit prevents the case.",
    "Unverified": "The current evidence leaves coverage undecided.",
}
SOURCE_PREFIXES = (
    "benchmarks/pure/",
    "benchmarks/search/",
    "benchmarks/suite/",
    "libraries/cabi/",
    "tests/fixtures/",
)
GRAPH_SOURCES = {
    "entry.ash": "benchmarks/search/entry.ash",
    "search.ash": "tests/fixtures/backtracking-graph/search.ash",
}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def render_value(value):
    if isinstance(value, (list, dict)):
        value = json.dumps(value, ensure_ascii=False, sort_keys=True)
    return escape(str(value))


def link(url, title):
    if url.startswith(("#", "./")) or urlsplit(url).scheme in {"http", "https"}:
        return f'<a href="{escape(url)}">{escape(title)}</a>'
    return escape(title)


def facts(fields):
    rows = [
        f"<dt>{escape(label)}</dt><dd>{render_value(value)}</dd>"
        for label, value in fields
        if value is not None and value != ""
    ]
    return f'<dl class="facts">{"".join(rows)}</dl>' if rows else ""


def links(items):
    return (
        '<ul class="links">' + "".join(f"<li>{item}</li>" for item in items) + "</ul>"
        if items else ""
    )


def receipt_url(receipt):
    return "./receipts/" + quote(receipt["_file"].name)


def prepare_source(output, source):
    name = source["path"]
    expected = source.get("sha256")
    path = (REPO / name).resolve()
    if "content" in source:
        content = source["content"].encode("utf-8")
    elif name.startswith(SOURCE_PREFIXES) and path.is_relative_to(REPO) and path.is_file():
        content = path.read_bytes()
    elif expected and path.parent.name.startswith("graph-") and path.name in GRAPH_SOURCES:
        original = REPO / GRAPH_SOURCES[path.name]
        content = original.read_bytes() if original.is_file() else None
    else:
        return None
    if content is None:
        return None
    actual = hashlib.sha256(content).hexdigest()
    if expected is not None and actual != expected:
        return None
    destination = output / "sources" / f"{actual[:16]}-{path.name}.txt"
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(content)
    return "./sources/" + quote(destination.name)


def workload_source(source, output):
    url = source["url"]
    if urlsplit(url).scheme in {"http", "https"}:
        return link(url, source["label"])
    if url.startswith("repo:"):
        url = url.removeprefix("repo:")
    resolved = (SUITE / url).resolve()
    if resolved.is_relative_to(REPO) and resolved.is_file() and not (REPO / url).is_file():
        url = resolved.relative_to(REPO).as_posix()
    saved = prepare_source(output, {"path": url})
    return link(saved, source["label"]) if saved else escape(source["label"])


def valid_runs(lane):
    return [
        sample for sample in lane.get("samples", [])
        if sample["phase"] == "run" and sample["valid"] is True
        and sample["returncode"] == 0 and not sample.get("timed_out")
    ]


def median_metric(samples, key):
    values = [sample[key] for sample in samples if sample.get(key) is not None]
    return median(values) if values else None


def paired_speedup(case, lane_id):
    if lane_id == "core":
        return None
    groups = case["lanes"]

    def by_round(lane):
        return {
            sample["round"]: sample["wall_seconds"]
            for sample in valid_runs(lane)
            if sample.get("round") is not None and sample.get("wall_seconds", 0) > 0
        }

    baseline = by_round(groups.get("core", {}))
    current = by_round(groups.get(lane_id, {}))
    matched = sorted(baseline.keys() & current.keys())
    if not matched:
        return None
    return median([baseline[round_id] / current[round_id] for round_id in matched]), len(matched)


def numeric(value, milliseconds=False):
    if value is None:
        return "—"
    if milliseconds:
        return f"{value * 1000:,.3f}"
    return f"{value:,.0f}"


def check_status(label):
    return label.strip().capitalize()


def status_markup(label):
    label = check_status(label)
    if label not in STATUSES:
        raise ValueError(f"Unknown lane status {label!r}")
    return f'<span class="status {label.lower()}">{label}</span>'


def description(fields):
    return f'<p class="muted">{escape(" · ".join(str(field) for field in fields if field))}</p>'


def chart(case, receipt, lanes):
    values = [
        (lane["title"], median_metric(valid_runs(case["lanes"].get(lane["id"], {})), "wall_seconds"))
        for lane in lanes
    ]
    values = [(title, value) for title, value in values if value is not None]
    max_wall = max(value for _, value in values)
    rows = []
    for title, value in values:
        percent = value / max_wall * 100 if max_wall else 0
        rows.append(
            f"<li><span>{escape(title)}</span>"
            f'<span class="feature-track" aria-hidden="true"><span class="feature-bar" style="width:{percent:.3f}%"></span></span>'
            f"<span>{numeric(value, milliseconds=True)}</span></li>"
        )
    anchor = f'#{case_anchor(case, receipt)}'
    return (
        '<figure class="feature">'
        f'<figcaption class="feature-top">{link(anchor, case["title"])}<p>Median wall · ms</p></figcaption>'
        f'<ol aria-label="Median wall time in milliseconds">{"".join(rows)}</ol>'
        f'<p class="chart-note">{escape(receipt["id"])} · {len(values)} measured lanes</p></figure>'
    )


def catalog_table(workloads, assessment, lanes):
    rows = []
    for item in workloads:
        identifier = item["id"]
        labels = [check_status(assessment[identifier][lane["id"]]["status"]) for lane in lanes]
        statuses = " ".join(label.lower() for label in labels)
        term = escape(f'{identifier} {item["title"]}'.lower())
        title = link(f"#workload-{identifier}", item["title"])
        cells = "".join(f"<td>{status_markup(label)}</td>" for label in labels)
        rows.append(
            f'<tr class="catalog-row" data-search="{term}" data-statuses="{statuses}">'
            f'<th scope="row">{title}</th>{cells}</tr>'
        )
    headings = "".join(f'<th scope="col">{escape(lane["title"])}</th>' for lane in lanes)
    return (
        '<div class="scroller" tabindex="0" role="region" aria-label="Workload status matrix">'
        '<table class="catalog-table"><thead><tr><th scope="col">Workload</th>'
        f'{headings}</tr></thead><tbody>{"".join(rows)}</tbody></table></div>'
    )


def evidence_table(item, assessment, lanes, roadmap, probes):
    entries = []
    for lane in lanes:
        info = assessment[item["id"]][lane["id"]]
        work = " · ".join(link(f"#work-{job}", roadmap[job]["title"]) for job in info.get("work", []))
        evidence = " · ".join(
            link(f"#probe-{probe}", probes[probe]["title"]) if probe in probes
            else escape(f"{probe} (receipt unavailable)")
            for probe in info.get("probes", [])
        )
        entries.append(
            f'<div class="lane-evidence"><strong>{escape(lane["title"])}</strong>'
            f'{status_markup(info["status"])}<div><p>{render_value(info["evidence"])}</p>'
            + (f'<p>Probe evidence · {evidence}</p>' if evidence else "")
            + (f'<p>Proposed work · {work}</p>' if work else "")
            + "</div></div>"
        )
    return f'<div class="assessments">{"".join(entries)}</div>'


def source_entries(sources, output):
    rows = []
    for source in sources:
        url = prepare_source(output, source)
        name = source["path"]
        rendered = link(url, name) if url else escape(name)
        digest = source.get("sha256")
        rendered += f' <code>{escape(digest)}</code>' if digest else ""
        rows.append(rendered)
    return rows


def command(argv):
    return escape(shlex.join([str(value) for value in argv]))


def run_artifacts(case, lanes, output):
    rows = []
    for lane in lanes:
        lane_data = case["lanes"].get(lane["id"])
        if lane_data is None:
            continue
        sources = source_entries(lane_data.get("sources", []), output)
        if lane_data.get("issue"):
            sources.append(escape(lane_data["issue"]))
        if lane_data.get("build_boundary"):
            sources.append(escape(lane_data["build_boundary"]))
        artifact = lane_data.get("artifact")
        if artifact:
            sources.append(f'Artifact SHA-256 <code>{escape(artifact["sha256"])}</code>')
        builds = list(dict.fromkeys(shlex.join(entry["argv"]) for entry in lane_data.get("builds", [])))
        for line in builds:
            sources.append(f'<code>{escape(line)}</code>')
        runs = list(dict.fromkeys(shlex.join(entry["argv"]) for entry in lane_data.get("samples", [])))
        for line in runs:
            sources.append(f'<code>{escape(line)}</code>')
        failures = [
            sample for sample in [*lane_data.get("builds", []), *lane_data.get("samples", [])]
            if sample["valid"] is not True or sample["returncode"] != 0 or sample.get("timed_out")
        ]
        for failure in failures:
            detail = failure.get("stderr") or failure.get("stdout") or "No diagnostic output"
            phase = failure.get("failure_phase") or failure["phase"]
            message = outcome(failure)
            sources.append(f'{escape(phase)} · {escape(message)}<pre>{escape(detail[:1500])}</pre>')
        items = "".join(f"<li>{line}</li>" for line in sources)
        if items:
            rows.append(f'<div class="probe-lane"><strong>{escape(lane["title"])}</strong><ul>{items}</ul></div>')
    return '<details class="run-artifacts"><summary>Sources, commands, and diagnostics</summary>' + "".join(rows) + "</details>"


def result_table(case, lanes, compare):
    rows = []
    for lane in lanes:
        identifier = lane["id"]
        lane_data = case["lanes"].get(identifier, {})
        runs = valid_runs(lane_data)
        attempts = sum(sample["phase"] == "run" for sample in lane_data.get("samples", []))
        builds = [
            sample for sample in lane_data.get("builds", [])
            if sample["valid"] is True and sample["returncode"] == 0 and not sample.get("timed_out")
        ]
        build_ms = numeric(median_metric(builds, "wall_seconds"), milliseconds=True)
        if builds:
            build_ms += f' ({escape(builds[0]["phase"])})'
        ratio = paired_speedup(case, identifier) if compare else None
        speedup = f'{ratio[0]:,.2f}× ({ratio[1]})' if ratio else "—"
        if compare and identifier == "core" and runs:
            speedup = "Baseline"
        fields = (
            f"{len(runs)}/{attempts}" if lane_data else "—",
            numeric(median_metric(runs, "wall_seconds"), milliseconds=True),
            numeric(median_metric(runs, "user_seconds"), milliseconds=True),
            numeric(median_metric(runs, "system_seconds"), milliseconds=True),
            numeric(median_metric(runs, "peak_rss_kib")),
            build_ms,
            speedup,
        )
        cells = "".join(f"<td>{value}</td>" for value in fields)
        rows.append(f'<tr><th scope="row">{escape(lane["title"])}</th>{cells}</tr>')
    headers = (
        "Lane", "Pass / run", "Wall ms", "User ms", "System ms", "Peak RSS KiB",
        "Build or transpile ms", "Speedup vs Core (pairs)",
    )
    head = "".join(f'<th scope="col">{value}</th>' for value in headers)
    return (
        '<div class="scroller" tabindex="0" role="region" aria-label="Case measurements">'
        f'<table class="result-table"><thead><tr>{head}</tr></thead><tbody>{"".join(rows)}</tbody></table></div>'
    )


def render_case(case, receipt, lanes, output):
    lanes = receipt_lanes(receipt, lanes)
    compare = receipt.get("complete", True)
    comparison_note = (
        "Speedup uses the median of paired Core wall time divided by lane wall time."
        if compare else "Speedup is unavailable because receipt collection ended early."
    )
    lane_outputs = []
    for lane in lanes:
        expected = case["lanes"].get(lane["id"], {}).get("expected_stdout")
        if expected is not None:
            lane_outputs.append((f'{lane["title"]} expected stdout', expected))
    common_label = "Expected stdout for other lanes" if lane_outputs else "Expected stdout"
    outputs = [(common_label, case["expected_stdout"]), *lane_outputs]
    displayed_outputs = [
        (label, expected if len(expected) <= 500 else
         f"{len(expected.encode('utf-8')):,} UTF-8 bytes. The full oracle is in the raw receipt.")
        for label, expected in outputs
    ]
    return (
        f'<details class="run-case" id="{escape(case_anchor(case, receipt))}"><summary>{escape(case["title"])}'
        f'<small>{escape(receipt["id"])}</small></summary>'
        + facts([("Input", case["input"]), ("Boundary", case["boundary"]),
                 ("Oracle", case.get("oracle")), *displayed_outputs,
                 ("Adaptation", case.get("adaptation")),
                 ("Implementation", case.get("implementation"))])
        + result_table(case, lanes, compare)
        + '<p class="muted">Cells show medians of successful samples within this case and receipt. '
        + comparison_note + "</p>"
        + f'<p>{link(receipt_url(receipt), "Raw run receipt")}</p>'
        + run_artifacts(case, lanes, output)
        + "</details>"
    )


def case_anchor(case, receipt):
    return f'case-{receipt["id"]}-{case["id"]}'


def render_workload(item, cases, assessment, lanes, roadmap, probes, output):
    content = [f'<p>{render_value(item["contract"])}</p>']
    content.append(facts([
        ("Inputs and sizes", item["inputs"]), ("Oracle", item["oracle"]),
        ("Measurement boundary", item["boundary"]), ("Required capabilities", item["requires"]),
        ("Implementation choices", item["choices"]), ("Adaptation", item.get("adaptation")),
    ]))
    content.append(links([workload_source(source, output) for source in item["sources"]]))
    content.append(evidence_table(item, assessment, lanes, roadmap, probes))
    content.append(
        "".join(render_case(case, receipt, lanes, output) for case, receipt in cases)
        or '<p class="muted">No saved run for this workload.</p>'
    )
    suffix = f'<small>{len(cases)} saved cases</small>' if cases else ""
    return (
        f'<details class="workload" id="workload-{escape(item["id"])}">'
        f'<summary><strong>{escape(item["title"])}</strong>{suffix}</summary>'
        f'<div class="workload-content">{"".join(content)}</div></details>'
    )


def roadmap_item(item):
    fields = [
        (key.replace("_", " ").capitalize(), value)
        for key, value in item.items()
        if key not in {"id", "title", "summary"}
    ]
    summary = f'<p>{render_value(item["summary"])}</p>' if "summary" in item else ""
    return (
        f'<article id="work-{escape(item["id"])}"><h3>{escape(item["title"])}</h3>'
        + summary + facts(fields) + "</article>"
    )


def run_card(receipt):
    machine = receipt["machine"]
    versions = [
        (tool, spec.get("issue") or spec.get("version")) for tool, spec in receipt["tools"].items()
    ]
    return (
        f'<article class="receipt-card"><h3>{escape(receipt["id"])}</h3>'
        + description([receipt["profile"], receipt.get("started_at"), f'{len(receipt["cases"])} cases'])
        + facts([
            ("Ash revision", receipt["ash_revision"]),
            ("Upstream revision", receipt["upstream_revision"]),
            ("Machine", machine.get("cpu_model")),
            ("System", machine.get("system")),
            ("CPU affinity", machine.get("affinity")),
            ("Seed and repeats", f'{receipt["seed"]} / {receipt["repeats"]}'),
            ("Finished", receipt.get("finished_at")),
            ("Collection error", receipt.get("error")),
        ])
        + '<details class="run-artifacts"><summary>Toolchain versions</summary>' + facts(versions) + '</details>'
        + f'<p>{link(receipt_url(receipt), "Download run receipt")}</p></article>'
    )


def outcome(sample):
    if sample["valid"]:
        return "passed" if sample["returncode"] == 0 else f'expected exit {sample["returncode"]}'
    if sample.get("timed_out"):
        return "timeout"
    failure = sample.get("failure")
    if sample["returncode"] is None:
        return failure or "command unavailable"
    message = f'exit {sample["returncode"]}'
    return f"{failure} · {message}" if failure else message


def probe_observation(probe, receipt, lanes, output):
    body = []
    for lane in receipt_lanes(receipt, lanes):
        lane_data = probe["lanes"].get(lane["id"])
        if lane_data is None:
            continue
        input_sources = lane_data.get("sources", [])
        source = source_entries(input_sources, output)
        provider = receipt.get("provider", {})
        archive_digest = provider.get("archive", {}).get("sha256")
        if archive_digest and any(entry["sha256"] == archive_digest for entry in input_sources):
            source.extend(source_entries(provider["sources"], output))
        samples = [*lane_data.get("builds", []), *lane_data.get("samples", [])]
        diagnostics = []
        if "expected_stdout" in lane_data:
            diagnostics.append(facts([
                ("Expected stdout", lane_data["expected_stdout"]),
                ("Expected diagnostic", lane_data.get("expected_reason")),
            ]))
        if lane_data.get("issue"):
            diagnostics.append(f'<p>{escape(lane_data["issue"])}</p>')
        for sample in samples:
            phase = sample.get("failure_phase") or sample["phase"]
            result = outcome(sample)
            detail = sample.get("stderr") or sample.get("stdout") or ""
            diagnostics.append(
                f'<p class="muted">{escape(phase)} · {escape(result)}</p>'
                f'<p><code>{command(sample["argv"])}</code></p>'
                + (f'<pre>{escape(detail[:1500])}</pre>' if detail else "")
            )
        body.append(
            f'<div class="probe-lane"><strong>{escape(lane["title"])}</strong>'
            + links(source) + "".join(diagnostics) + "</div>"
        )
    return (
        '<article class="probe-observation">'
        + description([receipt["id"], receipt["ash_revision"]])
        + facts([("Purpose", probe.get("purpose")), ("Expected stdout", probe.get("expected_stdout"))])
        + "".join(body)
        + f'<p>{link(receipt_url(receipt), "Raw probe receipt")}</p></article>'
    )


def probe_card(observations, lanes, output):
    probe = observations[0][0]
    return (
        f'<details class="probe" id="probe-{escape(probe["id"])}"><summary>{escape(probe["title"])}</summary>'
        + "".join(probe_observation(*pair, lanes, output) for pair in observations)
        + "</details>"
    )


def prepare_receipts(directory, output):
    measurements = []
    probes = defaultdict(list)
    ids = set()
    for path in sorted(directory.glob("*.json")):
        receipt = read_json(path)
        if receipt["schema_version"] != 1:
            raise ValueError(f"{path} uses an unsupported receipt schema")
        if receipt["id"] in ids:
            raise ValueError(f'Duplicate receipt {receipt["id"]}')
        ids.add(receipt["id"])
        receipt["_file"] = path
        if receipt["kind"] == "measurement":
            measurements.append(receipt)
        elif receipt["kind"] == "probe":
            for probe in receipt["probes"]:
                probes[probe["id"]].append((probe, receipt))
        else:
            raise ValueError(f'{path} has an unknown receipt kind {receipt["kind"]!r}')
        destination = output / "receipts" / path.name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, destination)
    return sorted(measurements, key=lambda receipt: receipt.get("started_at", ""), reverse=True), probes


def receipt_lanes(receipt, lanes):
    ash_llvm = ({"id": "standalone", "title": "Ash standalone LLVM"}
                if receipt.get("ash_backends", {}).get("standalone") == "standalone"
                else {"id": "llvm", "title": "Ash hosted LLVM"})
    return [ash_llvm if lane["id"] == "llvm" else lane for lane in lanes]


def render(output, receipt_directory):
    reference = read_json(SUITE / "reference.json")
    local = read_json(SUITE / "ash.json")
    assessment = read_json(SUITE / "assessment.json")
    lanes = receipt_lanes({}, assessment["lanes"])
    roadmap = {item["id"]: item for item in assessment["roadmap"]}
    statuses = assessment["workloads"]
    workloads = [*local["workloads"], *reference["workloads"]]
    if {item["id"] for item in workloads} != statuses.keys():
        raise ValueError("The assessment must cover the exact workload catalog")
    if any(set(by_lane) != {lane["id"] for lane in lanes} for by_lane in statuses.values()):
        raise ValueError("The assessment must cover the exact lane list for each workload")
    output.mkdir(parents=True, exist_ok=True)
    measurements, probe_receipts = prepare_receipts(receipt_directory, output)
    probe_map = {identifier: observations[0][0] for identifier, observations in probe_receipts.items()}

    cases = defaultdict(list)
    featured = None
    featured_count = 0
    for receipt in measurements:
        for case in receipt["cases"]:
            if case["workload"] not in statuses:
                raise ValueError(f'Unknown receipt workload {case["workload"]}')
            cases[case["workload"]].append((case, receipt))
            count = sum(bool(valid_runs(result)) for result in case["lanes"].values())
            if receipt.get("complete", True) and count > featured_count:
                featured = (case, receipt)
                featured_count = count
    if featured:
        case, receipt = featured
        feature = chart(case, receipt, receipt_lanes(receipt, lanes))
    else:
        feature = '<div class="feature"><p>No saved measurements.</p></div>'

    workloads.sort(key=lambda item: (not bool(cases[item["id"]]), item["title"].casefold()))
    accounts = Counter(check_status(info["status"]) for workload in statuses.values() for info in workload.values())
    catalog = catalog_table(workloads, statuses, lanes)
    legend = facts([(f"{label} ({accounts[label]})", meaning) for label, meaning in STATUSES.items()])
    details = "".join(
        render_workload(item, cases[item["id"]], statuses, lanes, roadmap, probe_map, output)
        for item in workloads
    )
    work = "".join(roadmap_item(item) for item in roadmap.values())
    receipts = "".join(run_card(receipt) for receipt in measurements)
    probe_cards = "".join(probe_card(observations, lanes, output) for observations in probe_receipts.values())
    upstream = reference["upstream"]
    upstream_revision = upstream["revision"]
    upstream_link = link(upstream["repository"].removesuffix(".git") + "/tree/" + upstream_revision, upstream_revision[:12])
    upstream_sources = links([link(source["url"], source["label"]) for source in upstream.get("sources", [])])
    upstream_provenance = facts([
        ("Catalog", upstream.get("provenance")),
        ("Verification", upstream.get("verification")),
    ])
    filter_options = '<option value="">All statuses</option>' + "".join(
        f'<option value="{label.lower()}">{label}</option>' for label in STATUSES
    )
    document = f"""<!doctype html>
<html lang="en" data-type="software">
<head>
    <meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <meta name="description" content="Ash benchmark results, run receipts, and workload coverage across six language and backend lanes.">
    <meta name="page-type" content="software">
    <meta name="site-kind" content="software">
    <meta property="og:title" content="Ash Benchmarks">
    <meta property="og:description" content="Benchmark results and coverage across six lanes.">
    <title>Ash Benchmarks</title>
    <link rel="icon" href="data:,">
    <link rel="stylesheet" href="./style.css">
    <script src="./catalog.js" defer></script>
</head>
<body id="top">
<a class="skip" href="#main">Skip to content</a>
<header class="masthead">
    <div class="frame masthead-inner">
        <a class="brand" href="#top">Ash Benchmarks</a>
        <nav aria-label="Primary">
            <a href="#catalog">Catalog</a>
            <a href="#roadmap">Historical roadmap</a>
            <a href="#receipts">Receipts</a>
        </nav>
    </div>
</header>
<main id="main">
    <div class="hero">
        <div class="frame hero-inner" data-enter>
            <div>
                <p class="kicker">{len(workloads)} workloads / {len(lanes)} lanes</p>
                <h1>Ash<br>benchmarks</h1>
                <p class="hero-copy">Compare Ash, C, Rust, Python, and TypeScript using saved runs with recorded backends.</p>
                <a class="hero-link" href="#catalog">Explore the workload catalog</a>
            </div>
            {feature}
        </div>
    </div>
    <section id="catalog">
        <div class="frame">
            <div class="section-heading">
                <h2>Workload catalog</h2>
                <p>Reference revision {upstream_link}. Coverage labels come from the historical assessment.</p>
            </div>
            <form class="catalog-tools" id="catalog-filters" hidden>
                <label>Find a workload<input id="catalog-search" type="search" placeholder="Search by name"></label>
                <label>By lane status<select id="catalog-status">{filter_options}</select></label>
                <p class="muted" id="catalog-count" aria-live="polite">{len(workloads)} of {len(workloads)} workloads</p>
            </form>
            {catalog}
            <p class="empty" id="catalog-empty" hidden>No workloads match these filters.</p>
            <details class="legend"><summary>Status definitions</summary>{legend}</details>
            <div>{details}</div>
        </div>
    </section>
    <section id="roadmap">
        <div class="frame">
            <div class="section-heading">
                <h2>Historical coverage roadmap</h2>
                <p>The assessment covers evaluator and hosted LLVM builds. Standalone results appear in the run receipts.</p>
            </div>
            <div class="roadmap">{work}</div>
        </div>
    </section>
    <section id="receipts">
        <div class="frame">
            <div class="section-heading"><h2>Run receipts</h2></div>
            {receipts or '<p class="muted">No saved measurements.</p>'}
            {probe_cards}
            <article class="receipt-card">
                <h3>Reference provenance</h3>
                {upstream_provenance}
                {upstream_sources}
            </article>
        </div>
    </section>
</main>
<footer class="frame foot">
    <p>{link(upstream["site"], "Programming Language Benchmarks reference")} · <a href="#top">Back to top</a></p>
</footer>
</body>
</html>
"""
    (output / "index.html").write_text(document, encoding="utf-8")
    for asset in ("style.css", "catalog.js"):
        shutil.copyfile(DASHBOARD / asset, output / asset)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=SUITE / "dist")
    parser.add_argument("--receipts", type=Path, default=SUITE / "receipts")
    args = parser.parse_args()
    render(args.output, args.receipts)


if __name__ == "__main__":
    main()
