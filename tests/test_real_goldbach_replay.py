"""Replay the accepted fixed-budget implication using its public statement only."""

import json
import os
import runpy
import subprocess
import time
from contextlib import closing
from pathlib import Path

import pytest

from proofmesh.smoke import Client
from proofmesh.db import ProofMeshDB
from proofmesh.service import ProofMeshService
from proofmesh.verifier import Verifier
from test_chaos_and_security import serving


MODULE = "Conjectures.Demo.DyadicBudgetReplay"
LOWER = "∀ (z : ℂ) (b : ℝ), ‖z‖ ≤ b → -b ≤ z.re"
MINOR = """∀ (n : ℝ) (a b d : ℂ),
  ‖a‖ ≤ (1/2304)*n → ‖b‖ ≤ (1/2304)*n → -n/288 ≤ d.re →
  -(11/2304)*n ≤ a.re + 2*b.re + d.re"""
MAJOR = """∀ (n m s total : ℝ) (a b d : ℂ),
  0 ≤ n → m + s = total → s = a.re + 2*b.re + d.re → n/144 ≤ m →
  ‖a‖ ≤ (1/2304)*n → ‖b‖ ≤ (1/2304)*n → -n/288 ≤ d.re →
  (1/2304)*n ≤ total"""

# Use the common threshold from the four eventual estimates, then apply
# the pointwise major/minor lemma to the real parts of both identities.
GLUE = """by
  intro split hmajor pieces hlow hcross hhigh
  obtain ⟨A, hA⟩ := hmajor
  obtain ⟨B, hB⟩ := hlow (1/2304) (by norm_num)
  obtain ⟨C, hC⟩ := hcross (1/2304) (by norm_num)
  obtain ⟨D, hD⟩ := hhigh
  refine ⟨1/2304, max (max A B) (max C D), by norm_num, ?_⟩
  intro X n hX hXn _ heven
  have hab := (le_max_left (max A B) (max C D)).trans (hX.trans hXn)
  have hcd := (le_max_right (max A B) (max C D)).trans (hX.trans hXn)
  specialize hA n ((le_max_left ..).trans hab) heven
  specialize hB n ((le_max_right ..).trans hab)
  specialize hC n ((le_max_left ..).trans hcd)
  specialize hD n ((le_max_right ..).trans hcd) heven
  have htotal := congrArg Complex.re (split n)
  have hminor := congrArg Complex.re (pieces n)
  dsimp only at htotal hminor hA hB hC hD ⊢
  simp only [pow_two, Complex.add_re, Complex.ofReal_re] at htotal
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hminor
  simp only [pow_two] at hA hB hC hD
  exact sub_major_combine _ _ _ _ _ _ _ (by positivity) htotal hminor hA hB hC hD"""


def test_fixed_budget_to_dyadic(tmp_path, capsys, monkeypatch):
    project = os.getenv("PROOFMESH_LEAN_PROJECT")
    if not project:
        pytest.skip("PROOFMESH_LEAN_PROJECT unset")
    repo = Path(os.getenv("PROOFMESH_GOLDBACH_REPO", Path(project).resolve().parent))
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=project, text=True)
    assert "version 4.36.0," in version
    gap, = (entry for entry in json.loads((repo / "research/gaps.json").read_text())["gaps"]
            if entry["module"] == "Conjectures.Goldbach.FixedBudgetToDyadic")
    assert (repo / gap["file"]).is_file()
    monkeypatch.delenv("PROOFMESH_L2_IMAGE", raising=False)
    verifier = Verifier("lean", project_dir=project)
    children = [dict(node_id="sub_re_lower", statement=LOWER),
                dict(node_id="sub_minor_combine", statement=MINOR, depends_on=["sub_re_lower"]),
                dict(node_id="sub_major_combine", statement=MAJOR, depends_on=["sub_minor_combine"])]
    proofs = [
        ("codex", "sub_re_lower", "by intro z b hb; exact (neg_le_neg hb).trans (reBound z)",
         "private lemma reBound (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1"),
        ("claude-code", "sub_minor_combine", """by
  intro n a b d ha hb hd
  linarith only [sub_re_lower a _ ha, sub_re_lower b _ hb, hd]""", ""),
        ("cursor", "sub_major_combine", """by
  intro n m s total a b d hn htotal hminor hm ha hb hd
  linarith only [hn, htotal, hminor, hm, sub_minor_combine n a b d ha hb hd]""", ""),
    ]
    start = time.monotonic()
    with closing(ProofMeshDB(tmp_path / "replay.sqlite")) as db:
        svc = ProofMeshService(db, verifier, tier_overrides={"replay-prover": "B"})
        svc.create_task(MODULE, gap["statement"], task_id="replay", root_node_id="root",
                        imports=["Mathlib"], child_specs=children, glue_proof=GLUE)
        with serving(svc) as base:
            for harness, node, proof, helpers in proofs:
                client = Client(base, harness, "unknown", "replay-prover")
                client.call("claim_node", node_id=node)
                result = client.call("submit_proof", node_id=node, proof_body=proof, helpers=helpers)
                assert result["ok"] and result["compiler_checked"], result["diagnostic"]
        merged = svc.get_merged_proof("replay")
    assert merged["status"] == "MERGED", merged["merge_error"]
    source = merged["merged_source"]
    audit = verifier.check_axioms(source, MODULE, allowed_imports={"Mathlib"})
    assert audit.ok and audit.compiler_checked, audit.diagnostic
    assert audit.peak_rss_mb and audit.duration_ms > 0

    proof = tmp_path / "DyadicBudgetReplay.lean"
    proof.write_text(source, encoding="utf-8")
    check = runpy.run_path(str(repo / "tools/goldbach.py"))["local_check_proof"]
    check(proof.read_bytes(), {**gap, "module": MODULE}, repo)
    imports = tmp_path / "imports.json"
    imports.write_text(json.dumps(gap["imports"]))
    guard = subprocess.run(["node", str(repo / ".github/scripts/outside-guard.mjs"), "imports",
                            str(proof), str(imports)], capture_output=True, text=True, check=True, timeout=30)
    with capsys.disabled():
        print(f"\nFixedBudgetToDyadic replay: {time.monotonic() - start:.2f}s wall, "
              f"merged compile + axiom audit {audit.duration_ms}ms, peak RSS {audit.peak_rss_mb} MiB; "
              f"local_check_proof passed; {guard.stdout.strip()}", flush=True)
