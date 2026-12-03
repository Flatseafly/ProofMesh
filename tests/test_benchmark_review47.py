"""Targeted regressions for the review comments on PR #47."""

import os
import subprocess
import sys
import time
from pathlib import Path

import pytest

from proofmesh import benchmark, verifier as verifier_module
from proofmesh.guard import visible_source
from proofmesh.verifier import Verifier


def _reference_receipt():
    _, manifest, _ = benchmark.load(benchmark.REGISTRY, "LONG-B")
    contract = manifest["contract"]
    sha = manifest["reference"]["sha256"]
    return manifest, dict(schema_version=1, origin="local_lean", benchmark_id="LONG-B",
                          status="STRICT_PASS", mathematical_target_passed=True, exit_code=0,
                          errors=0, verification_attempts=1, compiler_invoked=True,
                          sequence=2, budget={"attempts": 3}, candidate_sha256=sha,
                          compiled_source_sha256=sha, log_sha256="b" * 64,
                          axioms={name: ["propext"] for name in contract["reference_audits"]},
                          verified_parts=contract["roots"])


@pytest.mark.parametrize("origin", ["historical_external", "local_lean"])
def test_guard_receipt_counts_zero_invocations(origin):
    _, row = _reference_receipt()
    row.update(origin=origin, status="GUARD_REJECTED", mathematical_target_passed=False,
               exit_code=None, errors=1, verification_attempts=0, compiler_invoked=False,
               axioms={}, verified_parts=[])
    valid = benchmark.validate_record(row, benchmark.REGISTRY, None)
    assert valid["sequence"] == 2 and valid["verification_attempts"] == 0
    for changes in ({"verification_attempts": 1}, {"verification_attempts": True},
                    {"compiler_invoked": True}, {"compiler_invoked": None},
                    {"compiler_invoked": 0}):
        with pytest.raises(ValueError, match="GUARD_REJECTED requires"):
            benchmark.validate_record(dict(row, **changes), benchmark.REGISTRY, None)
    # Old historical receipts may omit the invocation flag, but not the count.
    del row["compiler_invoked"]
    benchmark.validate_record(row, benchmark.REGISTRY, None)
    del row["verification_attempts"]
    with pytest.raises(ValueError, match="zero compiler invocations"):
        benchmark.validate_record(row, benchmark.REGISTRY, None)


def test_pinned_reference_receipt_requires_every_audit():
    manifest, row = _reference_receipt()
    contract = manifest["contract"]
    assert len(contract["reference_audits"]) == 12
    assert benchmark.validate_record(row, benchmark.REGISTRY, None)["status"] == "STRICT_PASS"
    for name in set(contract["reference_audits"]) - set(contract["roots"]):
        incomplete = dict(row, axioms={k: v for k, v in row["axioms"].items() if k != name})
        with pytest.raises(ValueError, match="missing reference declaration audits"):
            benchmark.validate_record(incomplete, benchmark.REGISTRY, None)
    # Ordinary candidates still need the trusted certificate audits instead.
    row.update(candidate_sha256="a" * 64, compiled_source_sha256="c" * 64,
               axioms={name: [] for name in contract["roots"] + contract["certificates"]})
    benchmark.validate_record(row, benchmark.REGISTRY, None)
    del row["axioms"][contract["certificates"][0]]
    with pytest.raises(ValueError, match="missing trusted contract certificate audits"):
        benchmark.validate_record(row, benchmark.REGISTRY, None)


@pytest.mark.parametrize("prefix", ["", "import Mathlib\n", "import Mathlib /- trailing\n  -/\n"])
def test_multiline_comment_does_not_swallow_wrapper(monkeypatch, prefix):
    source = (prefix + "/- header\n /- nested -/\n-/ theorem root : True := True.intro\n"
              "theorem another : True := True.intro\n")
    seen = []

    def compile_stub(command, *, output, **_):
        seen.append(Path(command[-1]).read_text(encoding="utf-8"))
        output.write(b"'root' does not depend on any axioms\n")
        return 0, None

    monkeypatch.setattr(verifier_module, "run_compiler", compile_stub)
    if "trailing" in prefix:
        # The pre-existing import guard rejects this layout; test just the
        # wrapper's boundary independently of that grammar.
        from proofmesh.guard import GuardResult
        monkeypatch.setattr(verifier_module, "check_lean_source", lambda *_, **__: GuardResult(True))
    verifier = Verifier(backend="lean", l1_sandbox="none", unsafe_host_l1=True)
    result = verifier.verify_module(source, declarations=["root"], allowed_imports=["Mathlib"])
    assert result["status"] == "VERIFIED"
    visible = visible_source(seen[0])
    assert visible is not None
    scope = "section ProofMeshBenchmarkCandidate"
    assert scope in visible and visible.index(scope) < visible.index("theorem root")
    if prefix:
        assert visible.index("import Mathlib") < visible.index(scope)
    assert "/- header\n /- nested -/\n-/ theorem root" in seen[0]


def test_non_wait4_timeout_kills_child_and_finishes_diagnostics(tmp_path):
    marker = tmp_path / "child-survived"
    child = "import sys, time; print('child-ready', time.monotonic(), flush=True); time.sleep(8); open(sys.argv[1], 'w').close()"
    parent = ("import subprocess, sys, time; "
              "subprocess.Popen([sys.executable, '-S', '-c', sys.argv[1], sys.argv[2]]); "
              "print('parent-ready', flush=True); time.sleep(12)")
    with (tmp_path / "output.log").open("wb+") as output:
        with pytest.raises(subprocess.TimeoutExpired):
            verifier_module.run_compiler([sys.executable, "-S", "-c", parent, child, str(marker)],
                                         output=output, cwd=tmp_path, timeout=4, local=False,
                                         max_output_bytes=4096)
        timed_out_at = time.monotonic()
        output.seek(0)
        log = output.read()
    assert b"parent-ready" in log and b"child-ready" in log
    # Measure from the child's own readiness, not the parent's startup.
    child_ready = float(log.split(b"child-ready ", 1)[1].splitlines()[0])
    assert timed_out_at < child_ready + 8, "timeout waited for an inherited stdout handle"
    time.sleep(max(0, child_ready + 8.5 - time.monotonic()))
    assert not marker.exists()


@pytest.mark.parametrize("local", [False, True])
def test_bounded_compiler_output_is_drained(local, tmp_path):
    truncated = []
    with (tmp_path / "out.log").open("wb+") as output:
        code, peak = verifier_module.run_compiler(
            [sys.executable, "-c", "import sys; sys.stdout.buffer.write(b'x' * 200000)"],
            output=output, cwd=tmp_path, timeout=5, local=local, max_output_bytes=128,
            on_truncate=lambda: truncated.append(True))
        output.seek(0)
        assert output.read() == b"x" * 128
    assert code == 0 and truncated
    if local and hasattr(os, "wait4"):
        assert peak is not None


def test_historical_strict_pass_requires_true_if_invocation_is_explicit():
    _, row = _reference_receipt()
    row["origin"] = "historical_external"
    for flag in (False, None, 0, 1, "true"):
        with pytest.raises(ValueError, match="STRICT_PASS requires compiler_invoked=true"):
            benchmark.validate_record(dict(row, compiler_invoked=flag), benchmark.REGISTRY, None)
    assert benchmark.validate_record(row, benchmark.REGISTRY, None)["status"] == "STRICT_PASS"
    del row["compiler_invoked"]
    assert benchmark.validate_record(row, benchmark.REGISTRY, None)["status"] == "STRICT_PASS"


@pytest.mark.parametrize("use_env", [False, True])
def test_relative_toolchain_is_resolved_for_probe_and_verifier(tmp_path, monkeypatch, use_env):
    monkeypatch.chdir(tmp_path)
    project = tmp_path / "project"
    project.mkdir()
    bin_dir = tmp_path / "toolchain" / "bin"
    bin_dir.mkdir(parents=True)
    options = [] if use_env else ["--lean-bin", "./toolchain/bin"]
    if use_env:
        monkeypatch.setenv("PROOFMESH_LEAN_BIN", "./toolchain/bin")
    else:
        monkeypatch.delenv("PROOFMESH_LEAN_BIN", raising=False)
    probes, verifiers = [], []

    def probe(project_arg, bin_arg, expected):
        probes.append((project_arg, bin_arg))
        assert project_arg == project and Path(bin_arg) == bin_dir
        return {}

    class FakeVerifier:
        active_sandbox = "none"

        def __init__(self, **kwargs):
            verifiers.append(kwargs)
            assert kwargs["project_dir"] == project and Path(kwargs["lean_bin"]) == bin_dir

        def verify_module(self, *_, **__):
            return dict(status="GUARD_REJECTED", errors=[], diagnostic="", axioms={}, compiler_invoked=False)

    monkeypatch.setattr(benchmark, "probe", probe)
    monkeypatch.setattr(benchmark, "Verifier", FakeVerifier)
    assert benchmark.main(["environment", "LONG-B", "--project", "./project", *options]) == 0
    candidate = tmp_path / "candidate.lean"
    candidate.write_bytes(b"theorem root : True := True.intro\n")
    assert benchmark.main(["run", "LONG-B", str(candidate), "--sha256", benchmark.digest(candidate.read_bytes()),
                           "--project", "./project", "--run-dir", "./run", "--trusted-host", *options]) == 1
    assert len(probes) == 2 and len(verifiers) == 1
    receipt = benchmark.read_json(tmp_path / "run" / "LONG-B" / "1" / "result.json")
    assert receipt["status"] == "GUARD_REJECTED" and receipt["verification_attempts"] == 0


@pytest.mark.parametrize("started", [False, True])
def test_compiler_io_error_preserves_invocation(monkeypatch, started):
    def compiler(command, *, on_invoke, output, **_):
        if started:
            on_invoke(command)
            output.write(b"partial diagnostic\n")
        raise OSError("simulated output failure" if started else "simulated spawn failure")

    monkeypatch.setattr(verifier_module, "run_compiler", compiler)
    verifier = Verifier(backend="lean", l1_sandbox="none", unsafe_host_l1=True)
    result = verifier.verify_module("theorem root : True := True.intro", declarations=["root"], allowed_imports=[])
    assert result["status"] == ("ERROR" if started else "ENV_BLOCKED")
    assert result["compiler_invoked"] is started
    assert ("command" in result) is started
    assert result["exit_code"] is None
    assert not result["compiler_checked"]
    assert result["diagnostic"] == ("partial diagnostic\n" if started else "")


@pytest.mark.parametrize("origin", ["historical_external", "local_lean"])
@pytest.mark.parametrize("status, attempts, invoked", [
    ("NOT_RUN", 0, False),
    ("COMPILE_FAILED", 1, True),
    ("AUDIT_FAILED", 1, True),
    ("TIMEOUT", 1, True),
    ("RESOURCE_LIMIT", 1, True),
    ("ROOT_MISSING", 1, True),
    ("CONTRACT_MISMATCH", 1, True),
    ("SEMANTIC_REVIEW_REQUIRED", 1, True),
])
def test_receipt_status_invocation_consistency(origin, status, attempts, invoked):
    _, row = _reference_receipt()
    row.update(origin=origin, status=status, mathematical_target_passed=False,
               exit_code=1 if status == "COMPILE_FAILED" else None,
               verification_attempts=attempts, compiler_invoked=invoked,
               axioms={}, verified_parts=[])
    assert benchmark.validate_record(row, benchmark.REGISTRY, None)["status"] == status
    for flag in (not invoked, None, 0, 1):
        with pytest.raises(ValueError, match="requires compiler_invoked"):
            benchmark.validate_record(dict(row, compiler_invoked=flag), benchmark.REGISTRY, None)
    for count in (1 - attempts, True, None):
        with pytest.raises(ValueError, match="compiler invocations"):
            benchmark.validate_record(dict(row, verification_attempts=count), benchmark.REGISTRY, None)
    del row["compiler_invoked"]
    benchmark.validate_record(row, benchmark.REGISTRY, None)


def test_io_error_retains_partial_axiom_reports(monkeypatch):
    def compiler(command, *, on_invoke, output, **_):
        on_invoke(command)
        output.write(b"'good' depends on axioms: [propext]\r\n"
                     b"'bad' depends on axioms: [sorryAx]\r\n"
                     b"'ambiguous' does not depend on any axioms\n"
                     b"'ambiguous' does not depend on any axioms\n")
        raise OSError("pipe read failed")

    monkeypatch.setattr(verifier_module, "run_compiler", compiler)
    verifier = Verifier(backend="lean", l1_sandbox="none", unsafe_host_l1=True)
    result = verifier.verify_module("theorem root : True := True.intro", allowed_imports=[],
                                    declarations=["good", "bad", "ambiguous", "missing"])
    assert result["status"] == "ERROR" and result["compiler_invoked"] is True
    assert result["exit_code"] is None and not result["compiler_checked"]
    assert result["errors"][0] == "pipe read failed"
    assert result["axioms"] == {"good": ["propext"], "bad": ["sorryAx"]}
    assert result["axiom_report_issues"] == {"bad": "unapproved", "ambiguous": "ambiguous", "missing": "missing"}
