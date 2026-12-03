"""Local, versioned formalization benchmarks with no cluster connection."""

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
from graphlib import TopologicalSorter
from pathlib import Path

from .guard import MAX_PROOF_BYTES, visible_source
from .local_config import build_lean_env
from .verifier import DECLARATION_NAME, STANDARD_AXIOMS, Verifier

REGISTRY = Path(__file__).with_name("benchmark_data")
DIGEST = re.compile(r"[a-f0-9]{64}")
IDENTIFIER = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")
DIAGNOSTIC = re.compile(r"^.*?\.lean:\d+:\d+: (error|warning)(?=[:(])", re.M)
INPUT_PROFILES = ("public_regression", "original_input")
POLICY_VERSION = 2
REAL_ORIGINS = {"historical_external", "local_lean"}
RECORD_STATUSES = {"STRICT_PASS", "COMPILE_FAILED", "TERMINAL_BLOCKED", "GUARD_REJECTED",
                   "AUDIT_FAILED", "ENV_BLOCKED", "NOT_RUN", "TIMEOUT", "RESOURCE_LIMIT",
                   "ROOT_MISSING", "CONTRACT_MISMATCH", "SEMANTIC_REVIEW_REQUIRED", "INTERRUPTED", "ERROR"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def parse_json(data):
    def reject_constant(value):
        raise ValueError(f"non-finite JSON number: {value}")

    def finite_float(value):
        result = float(value)
        if not math.isfinite(result):
            reject_constant(value)
        return result

    def unique_keys(items):
        result = {}
        for key, value in items:
            require(key not in result, f"duplicate JSON key: {key}")
            result[key] = value
        return result

    return json.loads(data, parse_constant=reject_constant, parse_float=finite_float,
                      object_pairs_hook=unique_keys)


def read_json(path):
    return parse_json(path.read_text(encoding="utf-8-sig"))


def write_json(path, payload):
    path.write_bytes(json_bytes(payload))


def json_bytes(payload):
    return (json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False, sort_keys=True) + "\n").encode("utf-8")


def publish_json(path, payload):
    publish_bytes(path, json_bytes(payload))


def publish_bytes(path, data):
    path = path.resolve()
    temp = tempfile.NamedTemporaryFile(dir=path.parent, delete=False)
    staged = Path(temp.name)
    try:
        with temp:
            temp.write(data)
        staged.replace(path)
    finally:
        staged.unlink(missing_ok=True)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def matches(pattern, value):
    return isinstance(value, str) and re.fullmatch(pattern, value) is not None


def asset(root, spec, *, required=True):
    name = spec["file"]
    require(isinstance(name, str) and re.fullmatch(r"[\w.-]+", name) and name not in {".", ".."},
            "invalid asset filename")
    require(matches(DIGEST, spec["sha256"]), f"{name}: invalid SHA256")
    path = root / name
    require(not path.is_symlink(), f"{name}: symlink assets are unsupported")
    if not required and not path.exists():
        return None
    data = path.read_bytes()
    require(digest(data) == spec["sha256"], f"{name}: SHA256 mismatch")
    return data


def load(root, benchmark_id):
    require(matches(IDENTIFIER, benchmark_id), "invalid benchmark id")
    folder = root / benchmark_id
    require(not folder.is_symlink(), "benchmark directory must not be a symlink")
    raw = (folder / "benchmark.json").read_bytes()
    manifest = parse_json(raw)
    require(type(manifest["schema_version"]) is int and manifest["schema_version"] == 1, "unknown schema version")
    require(manifest["benchmark_id"] == benchmark_id, "benchmark id does not match directory")
    for field in ("description", "difficulty", "isolation", "source", "publication"):
        require(isinstance(manifest[field], str) and manifest[field].strip(), f"invalid {field}")
    toolchain = manifest["toolchain"]
    require(matches(r"\d+\.\d+\.\d+", toolchain["lean_version"]), "invalid Lean version")
    for name in ("lean_commit", "mathlib_commit"):
        require(matches(r"[a-f0-9]{40}", toolchain[name]), f"invalid {name}")
    budget = manifest["budget"]
    for name in ("attempts", "timeout_seconds", "max_heartbeats"):
        require(type(budget[name]) is int and budget[name] > 0, f"invalid {name}")
    contract = manifest["contract"]
    for names in (manifest["allowed_imports"], contract["roots"], contract["reference_audits"], contract["certificates"]):
        require(isinstance(names, list) and names and all(matches(DECLARATION_NAME, n) for n in names)
                and len(set(names)) == len(names), "invalid import or declaration list")
    require(set(contract["roots"]) <= set(contract["reference_audits"]), "reference audits do not cover roots")
    require(set(contract["reference_audits"]).isdisjoint(contract["certificates"]),
            "reference declarations and contract certificates must be distinct")
    require(set(manifest["axiom_allowlist"]) == STANDARD_AXIOMS, "invalid axiom allowlist")
    for spec in (manifest["task"], contract["checks"]):
        asset(folder, spec)
    for spec in [manifest["reference"], *manifest["original_inputs"]]:
        asset(folder, spec, required=False)
    filenames = [spec["file"] for spec in (manifest["task"], contract["checks"], manifest["reference"],
                                          *manifest["original_inputs"])]
    require(len(filenames) == len(set(filenames)) and "task.json" not in filenames, "colliding asset filenames")
    return folder, manifest, digest(raw)


def resolve_lean_bin(lean_bin):
    selected = lean_bin or os.getenv("PROOFMESH_LEAN_BIN")
    return str(Path(selected).expanduser().resolve()) if selected else None


def probe(project, lean_bin, expected):
    """Check the physical compiler, manifest and actual Mathlib checkout used by Lake."""
    env = build_lean_env(lean_bin, include_git=True)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake executable unavailable")

    def output(command, cwd, process_env=None):
        result = subprocess.run(command, cwd=cwd, env=process_env, check=False,
                                capture_output=True, timeout=30, text=True, encoding="utf-8")
        require(result.returncode == 0, result.stderr.strip() or f"preflight exited with code {result.returncode}")
        return result.stdout.strip()

    require((project / "lean-toolchain").read_text(encoding="utf-8").strip()
            == "leanprover/lean4:v" + expected["lean_version"], "lean-toolchain pin mismatch")
    manifest = read_json(project / "lake-manifest.json")
    pinned = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(pinned) == 1 and pinned[0]["rev"] == expected["mathlib_commit"], "Mathlib manifest pin mismatch")
    checkout = project / manifest["packagesDir"] / "mathlib"
    actual_mathlib = output(["git", "rev-parse", "--verify", "HEAD"], checkout, env)
    require(actual_mathlib == expected["mathlib_commit"], "Mathlib checkout pin mismatch")
    require(not output(["git", "status", "--porcelain", "--untracked-files=no"], checkout, env),
            "Mathlib checkout has modified tracked files")
    actual = output([lake, "env", "lean", "--version"], project, env)
    match = re.search(r"version ([\d.]+), .*?commit ([a-f0-9]{40}),", actual)
    require(match and match.groups() == (expected["lean_version"], expected["lean_commit"]),
            f"Lean pin mismatch: {actual}")
    return {"lean": actual, "mathlib": actual_mathlib}


def diagnostic_counts(text):
    kinds = DIAGNOSTIC.findall(text)
    return {"errors": kinds.count("error"), "warnings": kinds.count("warning"),
            "heartbeat_events": sum("heartbeat" in line.lower() for line in text.splitlines()
                                    if DIAGNOSTIC.match(line))}


def source_counts(data):
    def lines(text):
        return text.removesuffix("\n").split("\n") if text else []

    source = data.decode("utf-8-sig")
    masked = visible_source(source)
    return dict(candidate_bytes=len(data), candidate_lines=len(lines(source)),
                candidate_effective_lines=None if masked is None else sum(bool(line.strip()) for line in lines(masked)))


def input_files(folder, manifest, profile, assets):
    task = manifest["task"]
    files = [(task["file"], asset(folder, task))]
    if profile == "public_regression":
        return files
    require(profile == "original_input" and assets is not None, "original_input requires --assets")
    specs = manifest["original_inputs"]
    require(specs, "original inputs unavailable for this benchmark")
    files.extend((spec["file"], asset(assets, spec)) for spec in specs)
    return files


def input_receipt(profile, files):
    return dict(profile=profile, files={name: digest(data) for name, data in files})


def reserve(directory, limit):
    directory.mkdir(parents=True, exist_ok=True)
    for number in range(1, limit + 1):
        path = directory / str(number)
        try:
            path.mkdir()
        except FileExistsError:
            continue
        return number, path
    raise ValueError("verification budget exhausted for this run directory")


def bind_run(directory, binding):
    # Serialize before claiming the directory, so invalid configuration never
    # leaves an initialization marker behind.
    data = json_bytes(dict(run_id=uuid.uuid4().hex, binding=binding))
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / "run.json"
    marker = directory / ".binding"
    try:
        marker.mkdir()
    except FileExistsError:
        deadline = time.monotonic() + 2
        while not path.is_file() and time.monotonic() < deadline:
            time.sleep(0.05)
        require(path.is_file(), "run initialization incomplete: use a new run directory")
    else:
        try:
            publish_bytes(path, data)
        except BaseException:
            # Only the marker owner may remove it, and never after publication.
            if not path.exists():
                marker.rmdir()
            raise
    saved = read_json(path)
    require(json_bytes(saved["binding"]) == json_bytes(binding), "run identity changed: use a new run directory")
    return saved["run_id"]


def run_state(directory, limit):
    attempts = []
    for number in range(1, limit + 1):
        path = directory / str(number)
        if path.is_dir():
            result = path / "result.json"
            row = read_json(result) if result.is_file() else dict(status="PENDING_OR_INTERRUPTED", compiler_invoked=None)
            attempts.append(dict(sequence=number, status=row["status"], compiler_invoked=row["compiler_invoked"]))
    return dict(reservations=len(attempts), lean_invocations=sum(a["compiler_invoked"] is True for a in attempts),
                unknown_invocations=sum(a["compiler_invoked"] is None for a in attempts),
                remaining=limit-len(attempts), submissions=attempts)


def experiment_config(path):
    config = read_json(path) if path else {}
    require(isinstance(config, dict), "experiment configuration must be an object")
    for field in ("model", "skill", "prompt", "adapter", "costs", "decomposition"):
        require(config.get(field) is None or isinstance(config[field], dict), f"invalid {field} configuration")
    decomposition = config.get("decomposition") or {}
    nodes = decomposition.get("nodes", [])
    require(isinstance(nodes, list), "decomposition nodes must be an array")
    graph = {}
    for node in nodes:
        require(isinstance(node, dict), "decomposition node must be an object")
        name, dependencies = node["id"], node.get("depends_on", [])
        require(matches(IDENTIFIER, name) and name not in graph, "invalid or duplicate decomposition node id")
        require(isinstance(dependencies, list) and all(matches(IDENTIFIER, dep) for dep in dependencies),
                "invalid decomposition dependencies")
        graph[name] = dependencies
    require(all(dep in graph for deps in graph.values() for dep in deps), "unknown decomposition dependency")
    tuple(TopologicalSorter(graph).static_order())
    return config


def successful_exit(record):
    return (type(record.get("exit_code")) is int and record["exit_code"] == 0
            and record.get("termination_signal") is None)


def strict_diagnostics_clear(record):
    # Missing fields are allowed for old receipts. Explicit evidence must be
    # unambiguous: no audit issues and no truncated diagnostics.
    return (record.get("axiom_report_issues", {}) == {}
            and record.get("diagnostic_truncated", False) is False)


def evaluate(args, folder, manifest, manifest_hash):
    reference = manifest["reference"]
    if args.action == "reference":
        data = asset(args.assets, reference)
    else:
        with args.candidate.open("rb") as handle:
            data = handle.read(MAX_PROOF_BYTES + 1)
    require(0 < len(data) <= MAX_PROOF_BYTES, "candidate outside ProofMesh proof size limit")
    sha = digest(data)
    require(sha == (reference["sha256"] if args.action == "reference" else args.sha256),
            "candidate SHA256 does not match the submitted identity")
    source = data.decode("utf-8")
    reviewed = args.action == "reference"
    budget = manifest["budget"]
    config = experiment_config(args.config)
    inputs = input_receipt(args.input_profile, input_files(folder, manifest, args.input_profile, args.assets))
    contract = manifest["contract"]
    ledger = args.run_dir / manifest["benchmark_id"]
    memory_limit = os.getenv("PROOFMESH_L1_MEMORY_LIMIT", "8g")
    selected_lean_bin = resolve_lean_bin(args.lean_bin)
    binding = dict(policy_version=POLICY_VERSION, manifest_sha256=manifest_hash, budget=budget,
                   experiment=config, input=inputs,
                   action=args.action, contract_sha256=contract["checks"]["sha256"],
                   sandbox="none" if args.trusted_host else "bwrap", sandbox_memory=memory_limit,
                   project=str(args.project.resolve()),
                   lean_bin=selected_lean_bin)
    run_id = bind_run(ledger, binding)
    run = dict(schema_version=1, origin="local_lean", benchmark_id=manifest["benchmark_id"],
               run_id=run_id, manifest_sha256=manifest_hash, candidate_sha256=sha,
               contract_sha256=contract["checks"]["sha256"],
               **source_counts(data), experiment=config, budget=budget, input=inputs,
               verified_parts=[], mathematical_target_passed=False)
    try:
        pins = probe(args.project.resolve(), selected_lean_bin, manifest["toolchain"])
        verifier = Verifier(backend="lean", project_dir=args.project.resolve(), lean_bin=selected_lean_bin,
                            l1_timeout=budget["timeout_seconds"], require_l1_sandbox=True,
                            l1_sandbox="none" if args.trusted_host else "bwrap",
                            l1_memory_limit=memory_limit, unsafe_host_l1=args.trusted_host, allow_unsafe_host_env=False)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        result = dict(**run, status="ENV_BLOCKED", reason=str(exc), verification_attempts=0,
                      compiler_invoked=False, launcher_invoked=False, sequence=None, run_state=run_state(ledger, budget["attempts"]))
        publish_json(ledger / f"preflight-{uuid.uuid4().hex}.json", result)
        return result
    suffix = asset(folder, contract["checks"]).decode("utf-8")
    number, receipt = reserve(ledger, budget["attempts"])
    publish_json(receipt / "started.json", dict(**run, sequence=number, status="RESERVED", compiler_invoked=None))
    try:
        outcome = verifier.verify_module(
            source, declarations=contract["reference_audits" if reviewed else "roots"],
            certificates=contract["certificates"],
            allowed_imports=manifest["allowed_imports"], reviewed_source=reviewed,
            trusted_suffix=suffix, max_heartbeats=budget["max_heartbeats"],
        )
    except (Exception, KeyboardInterrupt) as exc:
        status = "INTERRUPTED" if isinstance(exc, KeyboardInterrupt) else "ERROR"
        result = dict(**run, sequence=number, status=status, compiler_invoked=None, launcher_invoked=None,
                      verification_attempts=None, reason=str(exc))
        publish_json(receipt / "result.json", result)
        return dict(**result, run_state=run_state(ledger, budget["attempts"]))
    raw_log = outcome.pop("diagnostic")
    (receipt / "lean.log").write_bytes(raw_log.encode("utf-8"))
    status = outcome.pop("status")
    counts = diagnostic_counts(raw_log)
    if status == "VERIFIED":
        audits = set(contract["reference_audits" if reviewed else "roots"]) | set(contract["certificates"])
        reports = outcome.get("axioms", {})
        if (successful_exit(outcome) and counts["errors"] == 0
                and outcome.get("compiler_invoked") is True and audits <= reports.keys()
                and outcome.get("launcher_invoked") is not False
                and outcome.get("compiler_checked", True) is True
                and all(set(uses) <= STANDARD_AXIOMS for uses in reports.values())
                and strict_diagnostics_clear(outcome)):
            status = "STRICT_PASS"
            run["mathematical_target_passed"] = True
            run["verified_parts"] = contract["roots"]
        else:
            status = "ERROR"
            outcome["errors"].append("compiler status conflicts with its invocation or audit evidence")
    messages = outcome.pop("errors")
    invoked = outcome.pop("compiler_invoked", None)
    result = dict(**run, **outcome, **counts, verifier_messages=messages,
                  status=status, toolchain=pins, sequence=number,
                  mathematical_success_certified=status == "STRICT_PASS",
                  compiler_invoked=invoked, verification_attempts=None if invoked is None else int(invoked),
                  isolation=verifier.active_sandbox,
                  termination_reason=messages[0] if messages else None,
                  log_sha256=digest(raw_log.encode("utf-8")), log_file="lean.log")
    state = run_state(ledger, budget["attempts"])
    for submission in state["submissions"]:
        if submission["sequence"] == number:
            submission.update(status=status, compiler_invoked=invoked)
    if invoked is not None:
        state["unknown_invocations"] -= 1
    state["lean_invocations"] += int(invoked is True)
    result["run_state"] = state
    publish_json(receipt / "result.json", result)
    return result


def validate_record(row, registry, evidence_dir):
    origin, status = row["origin"], row["status"]
    require(type(row["schema_version"]) is int and row["schema_version"] == 1
            and origin in REAL_ORIGINS | {"mock", "self_reported"}, "invalid record origin or version")
    require(matches(IDENTIFIER, row["benchmark_id"]) and status in RECORD_STATUSES, "invalid benchmark id or status")
    passed = row.get("mathematical_target_passed", False)
    require(type(passed) is bool and (status == "STRICT_PASS") == passed,
            "STRICT_PASS and mathematical_target_passed disagree")
    no_compile = status in {"GUARD_REJECTED", "NOT_RUN", "ENV_BLOCKED"}
    unknown = ("compiler_invoked" in row and row["compiler_invoked"] is None
               and "verification_attempts" in row and row["verification_attempts"] is None
               and (row.get("launcher_invoked") is True or (status in {"ERROR", "INTERRUPTED"}
                    and row.get("launcher_invoked") is None))
               and status in {"ERROR", "INTERRUPTED", "TIMEOUT", "RESOURCE_LIMIT"})
    if "launcher_invoked" in row:
        require(row["launcher_invoked"] is None or type(row["launcher_invoked"]) is bool,
                "invalid launcher invocation state")
        if row["launcher_invoked"] is False:
            require("compiler_invoked" not in row or row["compiler_invoked"] is False,
                    "compiler invocation requires a launcher")
            require(type(row.get("verification_attempts")) is int and row["verification_attempts"] == 0,
                    "launcher not invoked requires zero compiler invocations")
            require(not passed, "STRICT_PASS requires a launcher invocation")
            require(row.get("exit_code") is None and row.get("termination_signal") is None,
                    "launcher not invoked cannot have a process exit code or signal")
    require(row.get("exit_code") is None or type(row["exit_code"]) is int,
            "invalid process exit code")
    for flag in ("compiler_checked", "diagnostic_truncated"):
        require(flag not in row or type(row[flag]) is bool, f"invalid {flag}")
    if row.get("termination_signal") is not None:
        signum = row["termination_signal"]
        require(type(signum) is int and signum > 0 and type(row.get("exit_code")) is int
                and row["exit_code"] == -signum, "termination signal conflicts with process exit code")
    compiled = status in {"COMPILE_FAILED", "AUDIT_FAILED", "TIMEOUT", "RESOURCE_LIMIT",
                          "ROOT_MISSING", "CONTRACT_MISMATCH", "SEMANTIC_REVIEW_REQUIRED"}
    if no_compile:
        require(type(row.get("verification_attempts")) is int and row["verification_attempts"] == 0,
                f"{status} requires zero compiler invocations")
        require("compiler_invoked" not in row or row["compiler_invoked"] is False,
                f"{status} requires compiler_invoked=false when provided")
        require("launcher_invoked" not in row or row["launcher_invoked"] is False,
                f"{status} requires launcher_invoked=false when provided")
        require(row.get("exit_code") is None and row.get("termination_signal") is None,
                f"{status} cannot have a process exit code or signal")
    if compiled and not unknown:
        require(type(row.get("verification_attempts")) is int and row["verification_attempts"] > 0,
                f"verification attempts outside budget: {status} requires positive compiler invocations")
        require("compiler_invoked" not in row or row["compiler_invoked"] is True,
                f"{status} requires compiler_invoked=true when provided")
    if not passed and "compiler_invoked" in row and not no_compile and not compiled:
        flag = row["compiler_invoked"]
        count = row.get("verification_attempts")
        require((flag is True and type(count) is int and count > 0)
                or (flag is False and type(count) is int and count == 0)
                or unknown, "compiler invocation and attempts disagree")
    if origin in REAL_ORIGINS:
        if origin == "historical_external" or passed:
            require(all(matches(DIGEST, row[key]) for key in ("candidate_sha256", "log_sha256")),
                    "real validation requires candidate and log fingerprints")
        attempts = row.get("verification_attempts")
        budget = row.get("budget", {}).get("attempts") if isinstance(row.get("budget"), dict) else None
        if origin == "historical_external" or passed or "budget" in row:
            require(type(budget) is int and budget >= 1, "benchmark budget attempts must be positive")
        if (origin == "historical_external" or passed or attempts is not None) and not unknown:
            require(type(budget) is int and budget >= 1, "benchmark budget attempts must be positive")
            min_attempts = 0 if (no_compile or row.get("compiler_invoked") is False
                                 or row.get("launcher_invoked") is False) else 1
            require(type(attempts) is int and min_attempts <= attempts <= budget,
                    "verification attempts outside budget")
        if "sequence" in row and row["sequence"] is not None:
            require(type(row["sequence"]) is int and 1 <= row["sequence"] <= row["budget"]["attempts"],
                    "submission sequence outside budget")
        if origin == "local_lean" and attempts is not None:
            require(type(attempts) is int and 0 <= attempts <= 1,
                    "a local submission can invoke Lean at most once")
        if status in {"COMPILE_FAILED", "ROOT_MISSING", "CONTRACT_MISMATCH", "SEMANTIC_REVIEW_REQUIRED"}:
            require(type(row.get("exit_code")) is int and row["exit_code"] > 0,
                    "compile failure requires a positive exit code")
            require(row["exit_code"] not in {124, 137, 143},
                    "compile failure conflicts with a timeout or termination exit code")
        if status == "AUDIT_FAILED":
            require(successful_exit(row), "AUDIT_FAILED requires a successful compiler exit")
        if status in {"ROOT_MISSING", "CONTRACT_MISMATCH", "SEMANTIC_REVIEW_REQUIRED"}:
            require(not row.get("diagnostic_truncated", False),
                    "precise failure classification requires complete diagnostics")
    axioms = row.get("axioms")
    if axioms is None:
        axioms = {}
    require(isinstance(axioms, dict) and all(matches(DECLARATION_NAME, name) and isinstance(uses, list)
            and all(matches(DECLARATION_NAME, axiom) for axiom in uses) for name, uses in axioms.items()),
            "invalid axiom observations")
    issues = row.get("axiom_report_issues", {})
    require(isinstance(issues, dict) and all(matches(DECLARATION_NAME, name)
            and issue in ("missing", "ambiguous", "unapproved") for name, issue in issues.items()),
            "invalid axiom report issues")
    parts = row.get("verified_parts", [])
    require(isinstance(parts, list) and all(matches(DECLARATION_NAME, name) for name in parts),
            "invalid verified parts")
    require(all(name in axioms and set(axioms[name]) <= STANDARD_AXIOMS for name in parts),
            "verified parts require approved axiom reports")
    require(set(parts).isdisjoint(issues), "verified parts conflict with axiom report issues")
    # A report is either absent/ambiguous, or present with a known axiom set.
    # Legacy failure receipts can omit the issues map, but an explicit map
    # must agree with the recorded observations in both directions.
    if "axiom_report_issues" in row:
        require(all((name not in axioms if issue in {"missing", "ambiguous"}
                     else name in axioms and bool(set(axioms[name]) - STANDARD_AXIOMS))
                    for name, issue in issues.items()), "axiom report issues conflict with observations")
        require(all((set(uses) <= STANDARD_AXIOMS) or issues.get(name) == "unapproved"
                    for name, uses in axioms.items()), "unapproved axioms must have an audit issue")
    # A zero-call record cannot contain observations from a Lean audit. This
    # applies to preflight failures and to other explicitly uninvoked states.
    no_audit = (no_compile or row.get("launcher_invoked") is False
                or row.get("compiler_invoked") is False or row.get("verification_attempts") == 0)
    if no_audit and not passed:
        require(not axioms and not parts and not issues,
                "zero compiler invocations cannot have axiom observations, issues or verified parts")
        require(not row.get("compiler_checked", False) and row.get("compiler_invocation_evidence") is None,
                "zero compiler invocations cannot have compiler execution evidence")
    if unknown:
        require(not axioms and not parts and not any(issue != "missing" for issue in issues.values())
                and not row.get("compiler_checked", False) and row.get("compiler_invocation_evidence") is None,
                "observed compiler evidence conflicts with unknown invocation")
    if passed:
        require(origin in REAL_ORIGINS, "only real verifier records may claim STRICT_PASS")
        require("compiler_invoked" not in row or row["compiler_invoked"] is True,
                "STRICT_PASS requires compiler_invoked=true when provided")
        require(successful_exit(row) and type(row.get("errors")) is int and row["errors"] == 0,
                "STRICT_PASS requires successful compilation and zero errors")
        require("compiler_checked" not in row or row["compiler_checked"] is True,
                "STRICT_PASS requires compiler_checked=true when provided")
        require(strict_diagnostics_clear(row), "STRICT_PASS requires complete diagnostics and no axiom report issues")
        _, manifest, _ = load(registry, row["benchmark_id"])
        require(row["budget"]["attempts"] <= manifest["budget"]["attempts"], "strict record exceeds benchmark budget")
        contract = manifest["contract"]
        roots = set(contract["roots"])
        require(roots <= set(parts) and roots <= axioms.keys(),
                "STRICT_PASS requires all benchmark roots and their axiom reports")
        require(all(set(uses) <= STANDARD_AXIOMS for uses in axioms.values()),
                "STRICT_PASS has unapproved axioms")
        if origin == "local_lean":
            actual = row.get("compiled_source_sha256")
            require(row.get("compiler_invoked") is True and matches(DIGEST, actual),
                    "local STRICT_PASS requires an observed compiler call and compiled-source hash")
            require(set(contract["certificates"]) <= axioms.keys(), "missing trusted contract certificate audits")
            require(row.get("contract_sha256") == contract["checks"]["sha256"],
                    "local STRICT_PASS requires the current contract fingerprint")
            require(actual != row["candidate_sha256"], "local STRICT_PASS must compile the appended contract")
            if row["candidate_sha256"] == manifest["reference"]["sha256"]:
                require(set(contract["reference_audits"]) <= axioms.keys(), "missing reference declaration audits")
    # Assessor metadata supplied by record producers is never carried through as a trust claim.
    clean = {key: value for key, value in row.items() if key not in {"evidence_level", "mathematical_success_certified"}}
    clean.update(evidence_level="asserted" if origin not in REAL_ORIGINS else "internally_consistent",
                 mathematical_success_certified=False)
    if evidence_dir is not None and (origin == "historical_external" or "evidence_files" in row):
        references = row["evidence_files"]
        candidate = asset(evidence_dir, dict(file=references["candidate"], sha256=row["candidate_sha256"]))
        log = asset(evidence_dir, dict(file=references["log"], sha256=row["log_sha256"]))
        text = log.decode("utf-8-sig")
        require(all(row.get(key) == value for key, value in source_counts(candidate).items()),
                "source metrics differ from evidence")
        require(all(row.get(key) == value for key, value in diagnostic_counts(text).items()),
                "diagnostic counts differ from evidence")
        _, manifest, _ = load(registry, row["benchmark_id"])
        contract = manifest["contract"]
        # Include reports not mentioned in the receipt, including ambiguous
        # reports that cannot appear in its successful observations map.
        targets = set(axioms) | set(issues) | Verifier._reported_axiom_names(text)
        if not no_audit:
            targets.update(contract["roots"])
            if origin == "local_lean":
                targets.update(contract["certificates"])
                if row["candidate_sha256"] == manifest["reference"]["sha256"]:
                    targets.update(contract["reference_audits"])
        require(not no_audit or not targets,
                "zero compiler invocations cannot have axiom reports in the log")
        observed = {}
        Verifier._module_result(text, row.get("exit_code") if type(row.get("exit_code")) is int else 0,
                                None, sorted(targets), observed,
                                truncated=row.get("diagnostic_truncated", False))
        if no_audit:
            Verifier._observe_lean_invocation(text, observed, any_source=True)
            require(observed["compiler_invoked"] is not True,
                    "zero compiler invocations conflict with Lean execution evidence in the log")
        if unknown:
            # Keep live-run attribution to its own source (dependency errors
            # alone do not prove that the candidate compiler was launched).
            requested = row.get("requested_command")
            if isinstance(requested, list) and requested and isinstance(requested[-1], str):
                observed["requested_command"] = requested
            Verifier._observe_lean_invocation(text, observed)
            require(observed["compiler_invoked"] is not True,
                    "observed compiler evidence conflicts with unknown invocation")
        if origin == "local_lean" and passed:
            suffix = asset(registry / row["benchmark_id"], contract["checks"]).decode("utf-8")
            source = candidate.decode("utf-8")
            if row["candidate_sha256"] == manifest["reference"]["sha256"]:
                generated, _ = Verifier._append_module_audits(
                    Verifier._reference_source(source, suffix), contract["certificates"])
            else:
                generated, _ = Verifier._candidate_layout(source, contract["roots"], suffix)
                generated, _ = Verifier._append_module_audits(
                    generated, contract["roots"] + contract["certificates"])
            require(row["compiled_source_sha256"] == digest(generated.encode("utf-8")),
                    "local STRICT_PASS compiled source fingerprint differs from reconstructed evidence")
        if status in {"ROOT_MISSING", "CONTRACT_MISMATCH", "SEMANTIC_REVIEW_REQUIRED"}:
            # A fine-grained classification requires the actual generated
            # module layout, not a producer-supplied line range. Reconstruct
            # from the candidate and current trusted contract and check its hash.
            requested = row.get("requested_command")
            require(isinstance(requested, list) and requested
                    and all(isinstance(arg, str) for arg in requested)
                    and requested[-1].replace("\\", "/").rsplit("/", 1)[-1] in {"Proof.lean", "proof.lean"},
                    "precise failure classification requires the generated source path")
            require(row.get("contract_sha256") == contract["checks"]["sha256"],
                    "precise failure classification requires the current contract fingerprint")
            suffix = asset(registry / row["benchmark_id"], contract["checks"]).decode("utf-8")
            generated, layout = Verifier._candidate_layout(candidate.decode("utf-8"), contract["roots"], suffix)
            generated, audit_lines = Verifier._append_module_audits(
                generated, contract["roots"] + contract["certificates"])
            require(row.get("compiled_source_sha256") == digest(generated.encode("utf-8")),
                    "precise failure classification requires a matching generated source fingerprint")
            require(observed["status"] == "COMPILE_FAILED" and not row.get("diagnostic_truncated", False)
                    and Verifier._classify_candidate_failure(text, requested[-1], layout,
                                                             audit_lines.values()) == status,
                    "precise failure classification conflicts with the reconstructed diagnostic locations")
        require(status != "AUDIT_FAILED" or observed["status"] == "AUDIT_FAILED",
                "AUDIT_FAILED conflicts with the audit status reconstructed from the log")
        require(observed["axioms"] == {k: sorted(set(v)) for k, v in axioms.items()}
                and (not passed or observed["status"] == "VERIFIED"),
                "record differs from the axiom evidence")
        require("axiom_report_issues" not in row or issues == observed["axiom_report_issues"],
                "record differs from the axiom report issues in the log")
        require(not unknown or not any(issue != "missing" for issue in observed["axiom_report_issues"].values()),
                "observed compiler evidence conflicts with unknown invocation")
        clean["axiom_report_issues"] = observed["axiom_report_issues"]
        clean["evidence_level"] = "files_checked"
    return clean


def compare(paths, registry=REGISTRY, evidence_dir=None):
    records = []
    for path in paths:
        value = read_json(path)
        records.extend(value if isinstance(value, list) else [value])
    return [validate_record(row, registry, evidence_dir) for row in records]


def comparison(records, baseline_index=None):
    deltas = []
    if baseline_index is None:
        return dict(status="OK", records=records, deltas=deltas)
    require(0 <= baseline_index < len(records), "baseline index outside record list")
    left = records[baseline_index]
    for index, row in enumerate(records):
        if baseline_index == index or row["benchmark_id"] != left["benchmark_id"]:
            continue
        metrics = {field: row[field] - left[field]
                   for field in ("duration_ms", "errors", "warnings", "candidate_lines", "candidate_effective_lines")
                   if type(row.get(field)) in {int, float} and type(left.get(field)) in {int, float}}
        deltas.append(dict(baseline_index=baseline_index, record_index=index, differences=metrics))
    return dict(status="OK", records=records, deltas=deltas)


def main(argv=None):
    parser = argparse.ArgumentParser(prog="proofmesh benchmark", description=__doc__)
    parser.add_argument("--registry", type=Path, default=REGISTRY)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("list")
    for name in ("check", "export", "environment", "run", "reference", "run-status"):
        command = commands.add_parser(name)
        command.add_argument("benchmark_id")
        if name in {"check", "export", "run", "reference"}:
            command.add_argument("--assets", type=Path, required=name == "reference")
        if name in {"export", "run", "reference"}:
            command.add_argument("--input-profile", choices=INPUT_PROFILES, default="public_regression")
        if name == "export":
            command.add_argument("destination", type=Path)
        if name in {"run", "reference", "environment"}:
            command.add_argument("--project", required=True, type=Path)
            command.add_argument("--lean-bin", type=Path)
        if name in {"run", "reference", "run-status"}:
            command.add_argument("--run-dir", required=True, type=Path)
        if name in {"run", "reference"}:
            command.add_argument("--config", type=Path)
            command.add_argument("--trusted-host", action="store_true", help="use a private trusted host without L1 isolation")
        if name == "run":
            command.add_argument("candidate", type=Path)
            command.add_argument("--sha256", required=True)
    for name in ("compare", "import-history"):
        command = commands.add_parser(name)
        command.add_argument("records", nargs="+" if name == "compare" else 1, type=Path)
        command.add_argument("--evidence-dir", type=Path)
        if name == "import-history":
            command.add_argument("--output", required=True, type=Path)
        else:
            command.add_argument("--baseline-index", type=int, help="zero-based record index across input files")
    args = parser.parse_args(argv)
    try:
        result = dispatch(args)
        serialized = json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2)
    except (OSError, ValueError, KeyError, TypeError, OverflowError, subprocess.SubprocessError) as exc:
        result = dict(status="ENV_BLOCKED" if args.action == "environment" else "INVALID", reason=str(exc))
        serialized = json.dumps(result, ensure_ascii=False, allow_nan=False, indent=2)
    print(serialized)
    return 0 if not isinstance(result, dict) or result.get("status") in {"OK", "STRICT_PASS"} else 1


def dispatch(args):
    if args.action == "list":
        return [{"benchmark_id": name, "difficulty": load(args.registry, name)[1]["difficulty"]}
                for name in sorted(p.parent.name for p in args.registry.glob("*/benchmark.json"))]
    if args.action in {"compare", "import-history"}:
        records = compare(args.records, args.registry, args.evidence_dir)
        if args.action == "compare":
            return comparison(records, args.baseline_index)
        require(all(row["origin"] in {"historical_external", "self_reported"} for row in records),
                "history import only accepts historical or self-reported records")
        serialized = json.dumps(records, indent=2, allow_nan=False) + "\n"
        with args.output.open("x", encoding="utf-8") as target:
            target.write(serialized)
        return dict(status="OK", imported=len(records))
    folder, manifest, manifest_hash = load(args.registry, args.benchmark_id)
    if args.action == "check":
        verified = []
        if args.assets:
            for spec in (manifest["reference"], *manifest["original_inputs"]):
                asset(args.assets, spec)
                verified.append(spec["file"])
        return dict(status="OK", manifest_sha256=manifest_hash, verified_external_assets=verified)
    if args.action == "export":
        files = input_files(folder, manifest, args.input_profile, args.assets)
        args.destination.mkdir()
        for name, data in files:
            (args.destination / name).write_bytes(data)
        fields = ("benchmark_id", "schema_version", "description", "difficulty", "toolchain", "budget",
                  "axiom_allowlist", "allowed_imports", "isolation", "publication")
        inputs = input_receipt(args.input_profile, files)
        write_json(args.destination / "task.json", dict(**{field: manifest[field] for field in fields}, input=inputs))
        return dict(status="OK", destination=str(args.destination), input=inputs)
    if args.action == "environment":
        return dict(status="OK", **probe(args.project.resolve(), resolve_lean_bin(args.lean_bin), manifest["toolchain"]))
    if args.action == "run-status":
        ledger = args.run_dir / args.benchmark_id
        info = read_json(ledger / "run.json")
        return dict(status="OK", **info, **run_state(ledger, info["binding"]["budget"]["attempts"]))
    return evaluate(args, folder, manifest, manifest_hash)


if __name__ == "__main__":
    sys.exit(main())
