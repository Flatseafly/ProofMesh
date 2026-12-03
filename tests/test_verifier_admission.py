"""Check the three verifier permission boundaries and source-versioned delivery."""

import base64
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import asdict
from types import SimpleNamespace

import pytest

from proofmesh import cli, goldbach, verifier as compiler, worker as worker_module
from proofmesh.admission import PROBES, digest
from proofmesh.db import ProofMeshDB
from proofmesh.service import ProofMeshService, authenticated_as
from proofmesh.verifier import Verifier, VerifyResult
from proofmesh.verifier_pool import LeaseConflict, RemoteVerifier, verification_requester
from proofmesh.worker import CertificateSessionTooShort, VerifierWorker
from test_mcp_and_merger import http
from test_v02_ops import children, team_server
from test_v20a_multi_planner_dispatch import roster
from test_v20b_decoupled_verifier_pool import rejected


IMAGE = "example.invalid/proofmesh@sha256:" + "a" * 64
NEXT_IMAGE = "example.invalid/proofmesh@sha256:" + "b" * 64
BASELINE = dict(goldbach_commit="c" * 40, lean_toolchain="leanprover/lean4:v4.36.0", lake_manifest_sha256="d" * 64)
MODULE = "Conjectures.Demo.TeamCertificate"
SIGNATURE = "theorem admittedDraft : True"
SOURCE = SIGNATURE + " := by trivial\n"
SUCCESS = asdict(VerifyResult(True, True, [], "", "", 0, None, "lean", True))


def _policy(path, *, baseline=BASELINE, image=IMAGE, revoked=()):
    path.write_text(json.dumps(dict(baseline=baseline, images=[image], revoked_images=list(revoked),
                                    advanced_workers={"exporter": ["advance", "replacement"]})), encoding="utf-8")


@pytest.fixture
def pool(tmp_path):
    policy = tmp_path / "admission.json"
    _policy(policy)
    with closing(ProofMeshDB(tmp_path / "board.sqlite3")) as db:
        yield RemoteVerifier(db, "lean", l1_timeout=5, affinity_grace_seconds=0, admission_policy=policy)


def _json(base, route, token=None, data=None):
    return json.loads(http(base, route, data, token)[1])


def _register(base, token, worker_id, *, tier="shared", image=IMAGE):
    route = "/api/verifiers/"
    _json(base, route + "heartbeat", token, dict(worker_id=worker_id, backend="lean", worker_version="2.11.0"))
    policy = _json(base, route + "admission", token)
    probes = dict.fromkeys(PROBES, True)
    if tier == "advanced":
        probes["kproof"] = True
    return _json(base, route + "admission", token, dict(worker_id=worker_id, tier=tier, baseline_id=policy["baseline_id"],
                                                       image=image, probes=probes))["session"]


def _draft(pool):
    with verification_requester("alice"):
        return pool.verify(SOURCE, SIGNATURE, allow_sorry=True)


def test_shared_draft_admission_is_bound_to_member_instance_and_image(pool):
    keys, tokens = roster(alice="prover", bob="draft_verifier", another="draft_verifier")
    with team_server(ProofMeshService(pool.db, pool), tokens) as base, ThreadPoolExecutor(2) as clients:
        route = "/api/verifiers/"
        bob = keys["bob"]
        claim = dict(worker_id="bob-box", backend="lean", wait_seconds=0)
        _json(base, route + "heartbeat", bob, dict(worker_id=claim["worker_id"], backend="lean", worker_version="2.11.0"))
        policy = _json(base, route + "admission", bob)
        evidence = dict(worker_id=claim["worker_id"], tier="shared", image=IMAGE, baseline_id=policy["baseline_id"],
                        probes=dict.fromkeys(PROBES, True))
        rejected(403, http, base, route + "admission", dict(evidence, image=NEXT_IMAGE), bob)
        rejected(400, http, base, route + "admission", dict(evidence, probes={"mathlib": True}), bob)
        rejected(403, http, base, route + "admission", dict(evidence, tier="advanced"), bob)
        session = _json(base, route + "admission", bob, evidence)["session"]

        draft = clients.submit(_draft, pool)
        strict = clients.submit(pool.verify, SOURCE, SIGNATURE)
        assert _json(base, route + "jobs/claim", bob, claim)["job"] is None
        rejected(403, http, base, route + "jobs/claim", dict(claim, session=""), bob)
        rejected(403, http, base, route + "jobs/claim", dict(claim, session=session), keys["another"])
        rejected(403, http, base, route + "jobs/claim", dict(claim, worker_id="other-box", session=session), bob)

        job = _json(base, route + "jobs/claim", bob, dict(claim, session=session, wait_seconds=1))["job"]
        assert job["source"] == SOURCE and job["preferred_member_id"] == "alice" and job["trust_tier"] == "DRAFT"
        assert "worker_admission" not in job
        active = dict(worker_id=claim["worker_id"], lease_epoch=job["lease_epoch"], session=session)
        path = route + "jobs/" + job["job_id"]
        rejected(403, http, base, path + "/heartbeat", {k: v for k, v in active.items() if k != "session"}, bob)
        rejected(403, http, base, path + "/complete", dict(active, result=SUCCESS), keys["another"])
        assert _json(base, path + "/heartbeat", bob, active)["ok"]
        assert _json(base, path + "/complete", bob, dict(active, result=SUCCESS))["ok"]
        assert draft.result(timeout=2).ok
        assert _json(base, route + "jobs/claim", bob, dict(claim, session=session))["job"] is None
        pool.close()
        assert not strict.result(timeout=2).ok


@pytest.mark.parametrize("revoked", [False, True])
def test_baseline_upgrade_can_finish_old_leases_unless_image_revoked(pool, revoked):
    pool.record_heartbeat("bob-box", member_id="bob", trusted=False, backend="lean", worker_version="2.11.0")

    def grant(worker, member, image):
        return pool.admit(member, worker, tier="shared", image=image, baseline_id=pool.policy().baseline_id,
                          probes=dict.fromkeys(PROBES, True))["session"]

    old = grant("bob-box", "bob", IMAGE)
    with ThreadPoolExecutor(1) as clients:
        pending = clients.submit(_draft, pool)
        job = pool.claim_job("bob-box", member_id="bob", trusted=False, backend="lean", wait_seconds=1, session=old)["job"]
        _policy(pool.admission_policy, image=NEXT_IMAGE, baseline={**BASELINE, "goldbach_commit": "e" * 40},
                revoked=[IMAGE.replace("example.invalid", "mirror.invalid")] if revoked else [])
        with pytest.raises(PermissionError):
            pool.claim_job("bob-box", member_id="bob", trusted=False, backend="lean", session=old)
        lease = (job["job_id"], "bob-box", job["lease_epoch"])
        ownership = dict(member_id="bob", trusted=False, session=old)
        if revoked:
            with pytest.raises(PermissionError):
                pool.heartbeat_job(*lease, **ownership)
            with pytest.raises(PermissionError):
                pool.complete_job(*lease, SUCCESS, **ownership)
            pool.close()
            assert not pending.result(timeout=2).ok
        else:
            assert pool.heartbeat_job(*lease, **ownership)["ok"]
            assert pool.complete_job(*lease, SUCCESS, **ownership)["ok"]
            assert pending.result(timeout=2).ok
            fresh = grant("bob-box", "bob", NEXT_IMAGE)
            pending = clients.submit(_draft, pool)
            new_job = pool.claim_job("bob-box", member_id="bob", trusted=False, backend="lean", wait_seconds=1,
                                     session=fresh)["job"]
            assert new_job["baseline_id"] != job["baseline_id"]
            assert pool.complete_job(new_job["job_id"], "bob-box", new_job["lease_epoch"], SUCCESS,
                                     member_id="bob", trusted=False, session=fresh)["ok"]
            assert pending.result(timeout=2).ok


def test_worker_launcher_probes_before_claiming_peer_draft(pool, monkeypatch):
    keys, tokens = roster(bob="draft_verifier")
    monkeypatch.setattr(Verifier, "resolve_l1_sandbox", lambda self: "docker")
    events = []

    def probe(verifier, baseline, *, advanced):
        events.append(("probe", verifier.l1_image, baseline, advanced))
        return dict.fromkeys(PROBES, True)

    def verify(verifier, source, signature, **kwargs):
        events.append(("compile", source, signature, kwargs["allow_sorry"]))
        return VerifyResult(**SUCCESS)

    monkeypatch.setattr(goldbach, "probe", probe)
    monkeypatch.setattr(Verifier, "verify", verify)
    with team_server(ProofMeshService(pool.db, pool), tokens) as base, ThreadPoolExecutor(1) as clients:
        worker = VerifierWorker(base, worker_id="bob-box", token=keys["bob"], backend="lean", l1_sandbox="docker",
                                l1_image=IMAGE, admission="shared")
        result = clients.submit(_draft, pool)
        assert worker.run_once(wait_seconds=1)
        assert result.result(timeout=2).ok
        assert events == [("probe", IMAGE, BASELINE, False), ("compile", SOURCE, SIGNATURE, True)]


@pytest.fixture
def advanced_worker(monkeypatch):
    monkeypatch.delenv("PROOFMESH_L2_TIMEOUT", raising=False)
    monkeypatch.setattr(Verifier, "resolve_l1_sandbox", lambda self: "docker")
    monkeypatch.setattr(goldbach, "probe", lambda *args, **kwargs: dict.fromkeys((*PROBES, "kproof"), True))
    return VerifierWorker("https://host.example", worker_id="advance", token="test-token", backend="lean",
                          l1_sandbox="docker", l1_image=IMAGE, admission="advanced")


def test_advanced_worker_refreshes_before_claiming_with_less_than_the_export_budget(advanced_worker, monkeypatch):
    clock = SimpleNamespace(now=0)
    monkeypatch.setattr(worker_module, "time", SimpleNamespace(monotonic=lambda: clock.now))
    policy = dict(images=[IMAGE], advanced=True, baseline=BASELINE, baseline_id="team", session_seconds=3600)
    monkeypatch.setattr(advanced_worker, "_request", lambda path: policy)
    issued = []
    claimed = []

    def post(path, payload, timeout=10):
        if path == "admission":
            session = f"session-{len(issued) + 1}"
            issued.append(session)
            return dict(session=session, server_time=clock.now, expires_at=clock.now + 3600)
        if path == "certificates/claim":
            claimed.append(payload["session"])
        return {"job": None}

    monkeypatch.setattr(advanced_worker, "_post", post)
    for now in (0, 2500, 2620, 5910):
        clock.now = now
        assert not advanced_worker.run_once()

    assert issued == ["session-1", "session-2", "session-3"]
    assert claimed == ["session-1", "session-1", "session-2", "session-3"]


@pytest.mark.parametrize("advertised_lifetime", [900, 3600])
def test_advanced_worker_rejects_sessions_too_short_for_export(advanced_worker, monkeypatch, advertised_lifetime):
    policy = dict(images=[IMAGE], advanced=True, baseline=BASELINE, baseline_id="team",
                  session_seconds=advertised_lifetime)
    monkeypatch.setattr(advanced_worker, "_request", lambda path: policy)
    posts = []

    def post(path, payload, timeout=10):
        posts.append(path)
        if path == "admission":
            return dict(session="short-session", server_time=0, expires_at=900)

    monkeypatch.setattr(advanced_worker, "_post", post)
    with pytest.raises(CertificateSessionTooShort, match=r"990s.*session_seconds.*--l2-timeout"):
        advanced_worker.run_once()
    assert posts == ([] if advertised_lifetime == 900 else ["heartbeat", "admission"])


@pytest.mark.parametrize("options", [[], ["--retry"], ["--out-dir", "private-proof"]])
def test_certificate_rejects_remote_http_before_opening_transport(monkeypatch, capsys, options):
    def open_transport(*args, **kwargs):
        pytest.fail("remote HTTP must be rejected before opening the transport")

    monkeypatch.setattr(cli, "build_opener", open_transport)
    assert cli.main(["certificate", "toy", "--url", "http://host.example", "--token", "test-token", *options]) == 1
    assert "certificate access requires an HTTPS Host or local loopback" in capsys.readouterr().err


def test_admitted_draft_failover_keeps_source_and_rejects_previous_lease(pool):
    sessions = {}
    for worker in ("first", "second"):
        pool.record_heartbeat(worker, member_id=worker, trusted=False, backend="lean", worker_version="2.11.0")
        sessions[worker] = pool.admit(worker, worker, tier="shared", image=IMAGE, baseline_id=pool.policy().baseline_id,
                                      probes=dict.fromkeys(PROBES, True))["session"]
    with ThreadPoolExecutor(1) as clients:
        result = clients.submit(_draft, pool)
        first = pool.claim_job("first", member_id="first", trusted=False, backend="lean", wait_seconds=1,
                               session=sessions["first"])["job"]
        with pool.db.transaction() as conn:
            conn.execute("UPDATE verification_jobs SET lease_expires_at=0 WHERE job_id=?", (first["job_id"],))
        second = pool.claim_job("second", member_id="second", trusted=False, backend="lean",
                                session=sessions["second"])["job"]
        assert (second["job_id"], second["source"], second["baseline_id"]) == (
            first["job_id"], first["source"], first["baseline_id"])
        assert second["lease_epoch"] == first["lease_epoch"] + 1
        with pytest.raises((LeaseConflict, PermissionError)):
            pool.complete_job(first["job_id"], "first", first["lease_epoch"], SUCCESS, member_id="first",
                              trusted=False, session=sessions["first"])
        pool.complete_job(second["job_id"], "second", second["lease_epoch"], SUCCESS, member_id="second",
                          trusted=False, session=sessions["second"])
        assert result.result(timeout=2).ok


@pytest.mark.parametrize(("code", "message", "expected"), [
    (1, b"Proof.lean:1:0: error: object file 'GRH.olean' of module Main does not exist", "dependency missing"),
    (124, b"", "time budget"),
    (137, b"some compiler output", "OOM"),
])
def test_infrastructure_errors_are_separate_from_lean_proof_rejections(monkeypatch, code, message, expected):
    monkeypatch.setattr(Verifier, "resolve_l1_sandbox", lambda self: "none")

    def run(command, *, output, **kwargs):
        output.write(message)
        return code, None

    monkeypatch.setattr(compiler, "run_compiler", run)
    result = Verifier("lean").verify(SOURCE, SIGNATURE, allow_sorry=True)
    assert not result.ok and result.guard_ok and not result.compiler_checked and expected in result.diagnostic


def test_baseline_probe_checks_actual_imports_and_advanced_roundtrip(monkeypatch):
    metadata = [{"RepoDigests": [IMAGE], "Config": {"Labels": {"org.opencontainers.image.revision": BASELINE["goldbach_commit"]}}}]
    monkeypatch.setattr(goldbach.subprocess, "run", lambda *args, **kwargs:
                        SimpleNamespace(returncode=0, stdout=json.dumps(metadata).encode()))
    identity_checks = []
    monkeypatch.setattr(goldbach, "_docker", lambda image, args, **kwargs: identity_checks.append((image, args[-2:])))
    sources = []

    def compile_source(source, sig, **kwargs):
        sources.append(tuple(line.removeprefix("import ") for line in source.splitlines() if line.startswith("import ")))
        return VerifyResult(**SUCCESS)

    roundtrips = []
    monkeypatch.setattr(goldbach, "certificate", lambda *args: roundtrips.append(args[2:]))
    worker = SimpleNamespace(l1_image=IMAGE, active_sandbox="docker", l1_memory_limit="8g", l1_cpus=2, verify=compile_source)
    assert goldbach.probe(worker, BASELINE, advanced=True) == dict.fromkeys([*PROBES, "kproof"], True)
    assert identity_checks == [(IMAGE, [BASELINE["lean_toolchain"], BASELINE["lake_manifest_sha256"]])]
    assert sources == [("Mathlib",), ("Main", "Statements"), (goldbach.COMMUNITY_PROBE,)]
    assert roundtrips == [("Conjectures.Demo.ProofMeshCertificateProbe", "True", ["Mathlib"])]


def test_multileaf_delivery_retries_and_never_attaches_a_stale_certificate(pool, tmp_path, monkeypatch):
    keys, tokens = roster(owner="planner", outsider="planner", exporter="draft_verifier", helper="draft_verifier",
                          prover="prover")
    service = ProofMeshService(pool.db, pool)
    with team_server(service, tokens) as base, ThreadPoolExecutor(1) as clients:
        export_session = _register(base, keys["exporter"], "advance", tier="advanced")
        replacement = _register(base, keys["exporter"], "replacement", tier="advanced")
        rejected(403, lambda: _register(base, keys["exporter"], "personal-box", tier="advanced"))
        shared_session = _register(base, keys["helper"], "shared")
        pool.record_heartbeat("trusted", trusted=True, backend="lean", worker_version="2.11.0")

        def run_check(operation):
            pending = clients.submit(operation)
            job = pool.claim_job("trusted", trusted=True, backend="lean", wait_seconds=2)["job"]
            assert job["trust_tier"] == "AUTHORITATIVE"
            pool.complete_job(job["job_id"], "trusted", job["lease_epoch"], SUCCESS, trusted=True)
            return pending.result(timeout=2)

        def create():
            with authenticated_as("planner", "owner"):
                service.create_task(MODULE, "True", task_id="toy", root_node_id="root",
                                    child_specs=children("left", "right"), glue_proof="by exact left")

        def submit(node):
            service.claim_node(node, "prover", model_id="gpt-5.4")
            assert run_check(lambda: service.submit_proof(node, "prover", "by trivial"))["ok"]

        run_check(create)
        submit("left")
        submit("right")
        delivery = "/api/tasks/toy/certificate"
        route = "/api/verifiers/certificates/"
        pending = _json(base, delivery, keys["owner"])
        assert (pending["task_status"], pending["status"]) == ("MERGED", "QUEUED")
        rejected(403, http, base, route + "claim", dict(worker_id="shared", session=shared_session), keys["helper"])
        rejected(403, http, base, delivery, None, keys["outsider"])
        rejected(403, http, base, delivery, None, keys["prover"])
        rejected(401, http, base, delivery, None, None)

        def take(worker, session):
            job = _json(base, route + "claim", keys["exporter"], dict(worker_id=worker, session=session))["job"]
            assert digest(job["source"].encode()) == job["source_sha256"] and job["module"] == MODULE
            return job, dict(worker_id=worker, session=session, lease_epoch=job["lease_epoch"],
                             merge_version=job["merge_version"])

        first, first_lease = take("advance", export_session)
        assert "Node_left.goal" in first["source"] and first["statement"] == "True"
        with authenticated_as("planner", "owner"):
            service.replan_node("root")
        submit("root")
        rejected(409, http, base, route + "toy/complete", dict(first_lease, error="stale"), keys["exporter"])
        second, second_lease = take("advance", export_session)
        assert second["merge_version"] == first["merge_version"] + 1
        assert second["source_sha256"] != first["source_sha256"]
        with pool.db.transaction() as conn:
            conn.execute("UPDATE certificate_jobs SET lease_expires_at=0 WHERE task_id='toy'")
        third, third_lease = take("replacement", replacement)
        assert third["lease_epoch"] == second["lease_epoch"] + 1
        rejected(409, http, base, route + "toy/heartbeat", second_lease, keys["exporter"])
        assert _json(base, route + "toy/complete", keys["exporter"], dict(third_lease, error="fixture export failed"))["ok"]
        assert _json(base, delivery, keys["owner"])["status"] == "FAILED"
        assert _json(base, delivery + "/retry", keys["owner"], {})["status"] == "QUEUED"
        recovered, final_lease = take("replacement", replacement)
        assert recovered["source_sha256"] == second["source_sha256"]

        artifact = goldbach.KPROOF_MAGIC + b"fixture"
        result = dict(source_sha256=recovered["source_sha256"], kproof_sha256=digest(artifact),
                      kproof=base64.b64encode(artifact).decode(), dependencies=[])
        rejected(400, http, base, route + "toy/complete",
                 dict(final_lease, result={**result, "source_sha256": first["source_sha256"]}), keys["exporter"])
        assert _json(base, route + "toy/complete", keys["exporter"], dict(final_lease, result=result))["ok"]
        assert "kproof" not in _json(base, delivery, keys["owner"])
        output = tmp_path / "private"
        monkeypatch.setenv("PROOFMESH_TOKEN", keys["owner"])
        assert cli.main(["certificate", "toy", "--url", base, "--out-dir", str(output)]) == 0
        assert (output / "proof.kproof").read_bytes() == artifact
        assert (output / "proof.lean").read_bytes() == recovered["source"].encode()
        assert json.loads((output / "manifest.json").read_text())["source_sha256"] == second["source_sha256"]


@pytest.mark.skipif(os.name == "nt", reason="container certificate command uses POSIX shell")
def test_certificate_checks_frozen_statement_exports_dependencies_and_replays(tmp_path, monkeypatch):
    checker = tmp_path / ".lake/build/bin/checklemma"
    checker.parent.mkdir(parents=True)
    checker.write_text(
        '#!/bin/sh\nset -eu\ncase "$1" in\n'
        ' --export-kproof) printf "KPRF\\001%s" "$2" > "$3";;\n'
        ' --check-kproof) test "$(cat "$3")" = True; test "$4" = check; '
        'test "$#" -eq 6; test -s "$5"; test -s "$6";;\n'
        f' *) test "$1" = {MODULE}; test "$(cat "$2")" = True; test "$3" = check; '
        f'test -f "${{LEAN_PATH%%:*}}/{MODULE.replace(".", "/")}.olean"; '
        f'echo "MODULES Main {MODULE}";;\nesac\n', encoding="utf-8")
    lean = tmp_path / "lean"
    lean.write_text('#!/bin/sh\nset -eu\nwhile [ "$1" != "-o" ]; do shift; done\n'
                    'test -f "$3"; touch "$2"\n', encoding="utf-8")
    for executable in (checker, lean):
        executable.chmod(0o755)

    def sandbox(image, args, *, mounts, **kwargs):
        inputs, outputs = [host for host, _, _ in mounts]
        assert mounts[0][2] and not mounts[1][2]
        script = (args[4].replace("/proofmesh-in", str(inputs)).replace("/proofmesh-out", str(outputs))
                  .replace("/tmp/proofmesh-build", str(tmp_path / "compiled")))
        subprocess.run(["sh", "-c", script, *args[5:]], cwd=tmp_path,
                       env={**os.environ, "PATH": str(tmp_path) + os.pathsep + os.environ["PATH"]}, check=True)

    monkeypatch.setattr(goldbach, "_docker", sandbox)
    verifier = SimpleNamespace(l1_image=IMAGE, l2_timeout=90, l1_memory_limit="8g", l1_cpus=2)
    source = f"import Main\n\ntheorem {MODULE} : True := by trivial\n"
    result = goldbach.certificate(verifier, source, MODULE, "True", ["Main"])
    assert result["source_sha256"] == digest(source.encode())
    assert result["dependencies"] == [{"module": "Main", "sha256": digest(goldbach.KPROOF_MAGIC + b"Main")}]
