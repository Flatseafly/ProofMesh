"""Transport, lease fencing, importer, and authorization regressions."""

import json
import os
import secrets
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from http.client import HTTPConnection
from pathlib import Path
from urllib.parse import urlsplit

import pytest

from suite_helpers import case_context

from test_v02_ops import team_server as serving
from test_v28_p0_security_2_4 import peer_value

from proofmesh.db import ProofMeshDB
from proofmesh.guard import check_lean_source
from proofmesh.import_gap import load_goldbach_lease
from proofmesh.rpc import PLANNER_TOOLS
from proofmesh.service import ProofMeshService
from proofmesh.verifier import Verifier


def post(base, path, body, *, token=None, headers=None):
    url = urlsplit(base)
    fields = {"Content-Type": "application/json"}
    if token:
        fields["Authorization"] = "Bearer " + token
    with closing(HTTPConnection(url.hostname, url.port, timeout=15)) as conn:
        conn.request("POST", path, body, {**fields, **(headers or {})})
        response = conn.getresponse()
        return response.status, json.load(response)


def rpc(base, name, arguments, *, token=None):
    packet = dict(jsonrpc="2.0", id=1, method="tools/call", params=dict(name=name, arguments=arguments))
    status, reply = post(base, "/mcp", json.dumps(packet).encode(), token=token)
    assert status == 200 and reply["id"] == 1, reply
    return reply


def call(base, name, *, token=None, **arguments):
    result = rpc(base, name, arguments, token=token)["result"]
    text = result["content"][0]["text"]
    if result["isError"]:
        raise ValueError(text)
    return json.loads(text)


@pytest.fixture
def service(tmp_path, monkeypatch):
    monkeypatch.delenv("PROOFMESH_L2_IMAGE", raising=False)
    with closing(ProofMeshDB(tmp_path / "tasks.sqlite", lease_ttl=2)) as db:
        yield ProofMeshService(db, Verifier("mock", max_concurrency=2))


def make_task(service, **kwargs):
    return service.create_task("Conjectures.Demo.Chaos", "True", task_id="test", root_node_id="root", **kwargs)


def test_eight_agent_contention(service, monkeypatch):
    # Exercise the production two-slot semaphore with a bounded, timed compiler stand-in.
    verifier = Verifier("lean", max_concurrency=2)
    lock = threading.Lock()
    active = peak = 0

    def compile_fixture(source, l2, allow_sorry, audit_target=None):
        nonlocal active, peak
        with lock:
            active += 1
            peak = max(peak, active)
        try:
            time.sleep(0.06)
            return [], True, None
        finally:
            with lock:
                active -= 1

    monkeypatch.setattr(verifier, "_compile", compile_fixture)
    service.verifier = verifier
    leaves = [f"leaf{i}" for i in range(8)]
    children = [dict(node_id=n, statement="True") for n in leaves[:6]]
    children.append(dict(node_id="branch", statement="True", depends_on=["leaf4"]))
    make_task(service, child_specs=children, glue_proof="by exact branch")
    service.replan_node("branch", child_specs=[dict(node_id=n, statement="True") for n in leaves[6:]],
                        glue_proof="by exact leaf7")

    with serving(service) as base, ThreadPoolExecutor(max_workers=8) as pool:
        def race(batch, actions, offset=0):
            # Each pair lists the same OPEN node, attempts the claim, then learns both
            # results before its winner can release. Four pairs run concurrently.
            start = threading.Barrier(2 * len(batch), timeout=10)
            pairs = [threading.Barrier(2, timeout=10) for _ in batch]

            def worker(i):
                pair = i // 2
                node = batch[pair]
                agent = f"worker{(i + offset) % 8}"
                owner = dict(node_id=node, agent_id=agent)
                opened = call(base, "list_open_nodes", task_id="test")
                assert node in {entry["node_id"] for entry in opened}
                start.wait()
                # Spread initial TCP connections across a few scheduler ticks.
                time.sleep(i * 0.004)
                try:
                    claim = call(base, "claim_node", **owner, model_id="gpt-5.4")
                except ValueError as exc:
                    assert str(exc) == "node is not open"
                    claim = None
                pairs[pair].wait()
                if claim is None:
                    return None
                action = actions.get(node, "submit")
                if action == "crash":
                    return node, agent, claim["lease_expires_at"]
                if action == "checkpoint":
                    saved = call(base, "save_checkpoint", **owner, partial_code="by trivial", release=True)
                    assert saved["released"]
                elif action == "report":
                    report = call(base, "report_failure", **owner, failure_class="LOCAL_STUCK",
                                  tried_approach="waiting for handoff")
                    assert report["status"] == "OPEN"
                else:
                    if node == "leaf1":
                        assert peer_value(claim["draft_checkpoint"]["partial_code"]) == "by trivial"
                    if node == "leaf2":
                        assert claim["negative_cache"][0]["failure_class"] == "LOCAL_STUCK"
                    assert call(base, "renew_lease", **owner)["lease_expires_at"] >= claim["lease_expires_at"]
                    assert call(base, "verify_draft", **owner, proof_body="by trivial")["ok"]
                    assert call(base, "submit_proof", **owner, proof_body="by trivial")["ok"]
                return node, agent, None

            results = list(pool.map(worker, range(2 * len(batch))))
            winners = [r for r in results if r is not None]
            assert sorted(r[0] for r in winners) == sorted(batch)
            return {node: (agent, expiry) for node, agent, expiry in winners}

        first = race(leaves[:4], {"leaf0": "crash", "leaf1": "checkpoint", "leaf2": "report"})
        finished = race(leaves[4:], {})
        # Wait for the abandoned lease without touching it or advancing a fake clock.
        _, expiry = first["leaf0"]
        time.sleep(max(0, expiry - time.time()) + 0.02)
        recovered = race(leaves[:3], {}, offset=2)
        assert recovered["leaf0"][0] != first["leaf0"][0]
        winners = {**first, **finished, **recovered}
        overview = call(base, "get_task_overview", task_id="test")
        assert len(overview["nodes"]) == 10
        verified = {n["node_id"]: n["contributor"] for n in overview["nodes"] if n["status"] == "VERIFIED"}
        assert verified == {node: winner[0] for node, winner in winners.items()}
        merged = call(base, "get_merged_proof", task_id="test")
    assert peak == 2 and active == 0
    assert merged["status"] == "MERGED", merged["merge_error"]
    guard = check_lean_source(merged["merged_source"])
    assert guard.ok and guard.theorem_count == 10, guard.errors


@pytest.mark.parametrize("replacement", [None, "other", "original"])
def test_mid_compile_fence(service, monkeypatch, replacement):
    make_task(service)
    started, finish = threading.Event(), threading.Event()
    verify = service.verifier.verify

    def slow(source, *args, **kwargs):
        if "by trivial" in source:
            started.set()
            assert finish.wait(10)
        return verify(source, *args, **kwargs)

    monkeypatch.setattr(service.verifier, "verify", slow)
    with serving(service) as base, ThreadPoolExecutor(max_workers=1) as pool:
        owner = dict(node_id="root", agent_id="original")
        first = call(base, "claim_node", **owner, model_id="gpt-5.4")
        future = pool.submit(call, base, "submit_proof", **owner, proof_body="by trivial")
        try:
            assert started.wait(5)
            if replacement:
                assert call(base, "force_release_node", node_id="root")["released"]
                new_owner = dict(node_id="root", agent_id=replacement)
                new = call(base, "claim_node", **new_owner, model_id="gpt-5.4")
                # A stale heartbeat must never extend even a same-member re-claim.
                time.sleep(0.55)
                node, = call(base, "get_task_overview", task_id="test")["nodes"]
                assert node["lease_expires_at"] == new["lease_expires_at"]
                assert call(base, "save_checkpoint", **new_owner, partial_code="True.intro")["saved"]
            else:
                time.sleep(max(0, first["lease_expires_at"] - time.time()) + 0.15)
                assert service.db.reclaim_expired_leases() == 0
                assert not call(base, "list_open_nodes", task_id="test")
        finally:
            finish.set()
        if replacement:
            with pytest.raises(ValueError, match="^active lease required$"):
                future.result()
            node, = call(base, "get_task_overview", task_id="test")["nodes"]
            assert (node["status"], node["claimed_by"]) == ("LEASED", replacement)
            assert call(base, "submit_proof", **new_owner, proof_body="True.intro")["ok"]
        else:
            assert future.result()["ok"]
        merged = call(base, "get_merged_proof", task_id="test")
        assert merged["status"] == "MERGED"
        if replacement:
            assert "True.intro" in merged["merged_source"] and "by trivial" not in merged["merged_source"]
            with service.db.transaction(write=False) as conn:
                assert [r[0] for r in conn.execute("SELECT lease_epoch FROM verifications")] == [2]


def test_peer_data_handoff(service):
    make_task(service)
    dirty = "peer\u202e\u200b\x00\x1f\x85\u2063text"
    clean = "peertext"
    with serving(service) as base:
        call(base, "set_node_guidance", node_id="root", guidance=dirty)
        for agent in ("alice", "bob"):
            owner = dict(node_id="root", agent_id=agent)
            claim = call(base, "claim_node", **owner, model_id="gpt-5.4")
            assert "UNTRUSTED_PEER_DATA" in claim["peer_data_policy"]
            assert claim["planner_guidance"] == clean
            if agent == "alice":
                call(base, "save_checkpoint", **owner, note=dirty, partial_code=clean)
                call(base, "report_failure", **owner, failure_class="LOCAL_STUCK",
                     tried_approach=dirty, recommended_action=dirty)
            else:
                assert all(peer_value(claim["draft_checkpoint"][k]) == clean for k in ("note", "partial_code"))
                hint = claim["negative_cache"][0]["[AGENT-HYPOTHESIS]"]
                assert all(peer_value(hint[k]) == clean for k in ("tried_approach", "recommended_action"))
        node, = call(base, "get_task_overview", task_id="test")["nodes"]
        assert "UNTRUSTED_PEER_DATA" in node["peer_data_policy"]
        call(base, "force_release_node", node_id="root")
        node, = call(base, "list_open_nodes", task_id="test")
        assert "UNTRUSTED_PEER_DATA" in node["peer_data_policy"]


def test_http_auth_boundaries(service):
    make_task(service)
    alice, bob = secrets.token_urlsafe(), secrets.token_urlsafe()
    tokens = {alice: dict(role="prover", member_id="alice"), bob: dict(role="prover", member_id="bob")}
    with serving(service, tokens=tokens) as base:
        def status(headers, body=b"{}", path="/mcp"):
            return post(base, path, body, token=alice, headers=headers)[0]

        assert status({"Content-Length": str(16 * 1024**2 + 1)}, b"") == 413
        assert status({"Content-Type": "text/plain"}) == 415
        code, reply = post(base, "/mcp", b"{", token=alice)
        assert code == 400 and reply["error"]["code"] == -32700
        assert status({"Origin": "https://unrelated.invalid"}) == 403
        for invalid in (None, secrets.token_urlsafe()):
            assert post(base, "/mcp", b"{}", token=invalid)[0] == 401
        for path in ["/api/tasks", *[f"/api/tasks/test/nodes/root/{a}" for a in ("replan", "guidance", "release")]]:
            assert status({}, path=path) == 403
        for tool in PLANNER_TOOLS:
            assert rpc(base, tool, {}, token=alice)["error"]["code"] == -32003
        for other in ("bob", "bob:session"):
            denied = rpc(base, "claim_node", dict(node_id="root", agent_id=other), token=alice)
            assert denied["error"]["code"] == -32003
        assert call(base, "claim_node", node_id="root", agent_id="bob:session", token=bob, model_id="gpt-5.4")["node_id"] == "root"


def test_checks_every_member_credential(service, monkeypatch):
    import hmac

    members = {secrets.token_urlsafe(): dict(role="prover", member_id=name) for name in ("a", "b", "c")}
    compare_digest = hmac.compare_digest
    comparisons = []

    def counted(left, right):
        comparisons.append(1)
        return compare_digest(left, right)

    monkeypatch.setattr(hmac, "compare_digest", counted)
    with serving(service, tokens=members) as base:
        for token in [*members, secrets.token_urlsafe()]:
            comparisons.clear()
            code, _ = post(base, "/mcp", b'{"jsonrpc":"2.0","id":1,"method":"ping"}', token=token)
            assert code == (200 if token in members else 401)
            assert len(comparisons) == 3


def test_modulo_lease_and_secret_hygiene(tmp_path, capsys):
    from proofmesh.import_gap import main

    lease = tmp_path / "fixture.json"
    database = tmp_path / "task.sqlite"
    private = {k: secrets.token_urlsafe() for k in ("token", "handle", "checkout")}
    module = "Conjectures.Demo.Modulo"
    compact = "∀ n k q : Nat, n%q = k%q → k%q = 2%q → n%q = 2%q"
    expected = "∀ n k q : Nat, n % q = k % q → k % q = 2 % q → n % q = 2 % q"
    gap = dict(id="modulo", module=module, statement=compact, imports=["Mathlib"], **private)
    lease.write_text(json.dumps(dict(gap=gap, **private)))
    payload = load_goldbach_lease(lease)
    assert payload == dict(task_id="modulo", module_name=module, frozen_statement=expected, imports=["Mathlib"])
    source = f"import Mathlib\ntheorem {module} : {expected} := by intro n k q h₁ h₂; exact h₁.trans h₂"
    assert check_lean_source(source).ok
    assert not check_lean_source(source.replace(expected, compact)).ok
    main([str(lease), "--db", str(database), "--verifier-backend", "mock"])
    out, err = capsys.readouterr()
    assert (out.strip(), err) == ("modulo", "")
    with closing(ProofMeshDB(database)) as db:
        persisted = "\n".join(db.conn.iterdump())
    assert expected in persisted
    assert all(marker not in persisted for marker in private.values())


def test_real_goldbach_catalogues(tmp_path, capsys):
    repo = os.getenv("PROOFMESH_GOLDBACH_REPO")
    if not repo:
        pytest.skip("PROOFMESH_GOLDBACH_REPO unset")
    research = Path(repo, "research")
    gaps = json.loads((research / "gaps.json").read_text())["gaps"]
    problems = json.loads((research / "problems.json").read_text())
    other = [g for problem in problems.values() for g in problem["gaps"]]
    lease = tmp_path / "public.json"
    normalized = 0
    failures = []
    for gap in [*gaps, *other]:
        lease.write_text(json.dumps({"gap": gap}))
        try:
            task = load_goldbach_lease(lease)
        except ValueError as exc:
            failures.append((gap["id"], str(exc)))
        else:
            normalized += task["frozen_statement"] != gap["statement"].strip().replace("\r\n", "\n")
    assert not failures, failures
    # Later catalogues may grow. Always check every entry, including additions.
    assert len(gaps) + len(other) >= 2433
    with capsys.disabled():
        print(f"\nGoldbach catalogues: {len(gaps)} + {len(other)} = {len(gaps) + len(other)} tasks, "
              f"{normalized} normalized, 0 failures", flush=True)


def test_frozen_helper_contract(tmp_path):
    """Both candidate propositions are inhabited. Their exported types must still match."""
    import shutil
    import subprocess

    from proofmesh.merger import obligation

    if not shutil.which("lake"):
        pytest.skip("Lean 4.36.0 Lake unavailable")
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=tmp_path, text=True)
    assert "version 4.36.0," in version
    verifier = Verifier("lean", project_dir=tmp_path)
    for statement, helpers, body in [
        ("∀ x : Bool, x = x", "private abbrev Bool := Unit", "by intro x; rfl"),
        ("True", "variable (index : Nat)\ninclude index", "by trivial"),
        ("True", "private abbrev True := (1 : Nat) = 1", "by rfl"),
    ]:
        with case_context(statement=statement, helpers=helpers):
            source, sig = obligation("goal", statement, [], body, node_id="sample", helpers=helpers)
            result = verifier.verify(source, sig)
            assert result.guard_ok and result.compiler_checked
            assert not result.ok and "proofMeshFrozenType" in result.diagnostic, result.diagnostic
