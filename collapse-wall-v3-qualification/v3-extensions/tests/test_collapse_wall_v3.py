"""Comprehensive Verification & Reproducibility Suite for The Collapse Wall (Version 3.0)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path
from typing import Dict

V3_EXT_DIR = Path(__file__).resolve().parent.parent
ROOT = V3_EXT_DIR.parent
sys.path.insert(0, str(V3_EXT_DIR))

from smt.collapse_wall_v3_smt import run_all_v3_obligations  # noqa: E402

STANDARD_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_V3_LEAN_THEOREMS = [
    "CollapseWallV3.quantitative_frontier_bound",
    "CollapseWallV3.tv_equiv_event_bound",
    "CollapseWallV3.tv_optimal_event_attains",
    "CollapseWallV3.tv_zero_recovers_collapse_wall",
    "CollapseWallV3.tv_zero_iff_pointwise_eq",
    "CollapseWallV3.thm6_fail_open_lower_bound",
    "CollapseWallV3.thm6_fail_open_exact_under_H62",
    "CollapseWallV3.thm6_threshold_suite_break_invariant",
    "CollapseWallV3.conjunctive_frechet_bound",
    "CollapseWallV3.conjunctive_independent_product",
    "CollapseWallV3.subset_break_propagation_destroys_product",
    "CollapseWallV3.dependent_anchor_destroys_product",
    "CollapseWallV3.straggler_window_fallback_collapse",
    "CollapseWallV3.singleton_admissibility_recovers_max_retire",
    "CollapseWallV3.strict_quorum_closes_before_max_retire",
    "CollapseWallV3.asymmetric_detection_split_brain",
    "CollapseWallV3.barrier_eliminates_s0_only_route",
    "CollapseWallV3.phase2_barrier_eliminates_straggler",
    "CollapseWallV3.empty_quorum_breaks_theorem8",
    "CollapseWallV3.mid_phase1_break_partial_lock",
]

# Construct regexes dynamically without embedding any literal local username
LOCAL_PATH_PATTERNS = [
    re.compile(r"/Users/[A-Za-z0-9._-]+"),
    re.compile(r"/home/[A-Za-z0-9._-]+"),
    re.compile(r"[A-Za-z]:\\\\Users\\\\[A-Za-z0-9._-]+"),
]


def _find_lean_bin() -> str:
    env_bin = os.environ.get("LEAN_BIN")
    if env_bin and Path(env_bin).exists():
        return env_bin
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    for parent in [ROOT, *ROOT.parents]:
        cand = parent / ".lean-4.19.0" / "lean-4.19.0-darwin_aarch64" / "bin" / "lean"
        if cand.exists():
            return str(cand)
    raise FileNotFoundError("Lean 4 binary not found via LEAN_BIN, PATH, or workspace toolchain.")


def _parse_sha256_manifest(manifest_path: Path) -> Dict[str, str]:
    mapping: Dict[str, str] = {}
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        digest, rel = stripped.split("  ", 1)
        mapping[rel] = digest
    return mapping


def _strip_runtime_ms(obj):
    if isinstance(obj, dict):
        return {k: _strip_runtime_ms(v) for k, v in obj.items() if k != "runtime_ms"}
    if isinstance(obj, list):
        return [_strip_runtime_ms(v) for v in obj]
    return obj


def test_v2_baseline_preserved_and_passes(tmp_path: Path) -> None:
    lean_bin = _find_lean_bin()
    v2_qual = ROOT / "v2-baseline" / "collapse-wall-qualification"
    v2_sec41 = ROOT / "v2-baseline" / "section-4.1-check"
    v2_sec41_lean = v2_sec41 / "section-4.1-lean"

    # Verify v2 Lean 4.19.0
    p_lean = subprocess.run([lean_bin, str(v2_qual / "lean" / "CollapseWall.lean")], text=True, capture_output=True, check=True)
    assert "sorryAx" not in p_lean.stdout
    assert "warning:" not in (p_lean.stdout + p_lean.stderr).lower()

    # Verify v2 pytest (zero regressions, isolated pytest cache)
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    subprocess.run(
        [sys.executable, "-m", "pytest", "-o", f"cache_dir={tmp_path / 'v2_pytest_cache'}", "-q", "tests/test_collapse_wall.py"],
        cwd=str(v2_qual),
        env=env,
        check=True,
    )

    # Verify exact V2 numbers matching Section 7 of V3 PDF
    sim_data = json.loads((v2_qual / "results" / "sim_results.json").read_text(encoding="utf-8"))
    totals = sim_data["bfs_exploration"]["totals"]
    assert totals["total_visited_states"] == 3432
    assert totals["total_evaluated_transitions"] == 9952
    assert totals["total_forged_rejections"] == 326
    assert sim_data["total_invariant_violations"] == 0

    # Verify Section 4.1 check (Z3, 2,556 / 17,591 finite enumeration, and Lean 4)
    p_smt = subprocess.run([sys.executable, "proof_smt.py"], cwd=str(v2_sec41), env=env, text=True, capture_output=True, check=True)
    assert "unsat" in p_smt.stdout and "sat" in p_smt.stdout
    p_fin = subprocess.run([sys.executable, "test_finite.py"], cwd=str(v2_sec41), env=env, text=True, capture_output=True, check=True)
    assert "2556 structures, 17591 policies; all assertions passed" in p_fin.stdout
    p_l41 = subprocess.run([lean_bin, "ObservationSeparation.lean"], cwd=str(v2_sec41_lean), text=True, capture_output=True, check=True)
    assert "sorryAx" not in p_l41.stdout


def test_lean_v3_compiles_zero_sorry_standard_axioms() -> None:
    lean_bin = _find_lean_bin()
    lean_file = V3_EXT_DIR / "lean" / "CollapseWallV3.lean"
    proc = subprocess.run([lean_bin, str(lean_file)], text=True, capture_output=True, check=True)
    combined = proc.stdout + "\n" + proc.stderr
    assert "warning:" not in combined.lower()
    assert "sorryAx" not in proc.stdout

    no_ax = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")
    dep_ax = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
    found = {}
    for line in proc.stdout.splitlines():
        s = line.strip()
        m1 = no_ax.match(s)
        if m1:
            found[m1.group(1)] = []
            continue
        m2 = dep_ax.match(s)
        if m2:
            axs = [a.strip() for a in m2.group(2).split(",") if a.strip()]
            assert all(a in STANDARD_LEAN_AXIOMS for a in axs), f"Nonstandard axiom in {m2.group(1)}: {axs}"
            found[m2.group(1)] = axs

    assert list(found.keys()) == EXPECTED_V3_LEAN_THEOREMS
    sealed = json.loads((V3_EXT_DIR / "results" / "lean_v3_audit.json").read_text(encoding="utf-8"))
    assert sealed["theorem_count"] == 20
    assert sealed["zero_sorry"] is True
    assert sealed["all_standard_axioms"] is True
    assert [d["declaration"] for d in sealed["declarations"]] == EXPECTED_V3_LEAN_THEOREMS


def test_z3_v3_obligations_and_mutations() -> None:
    report = run_all_v3_obligations()
    assert report["obligations_total"] == 8
    assert report["obligations_passed"] == 8
    assert report["mutations_total"] == 4
    assert report["mutations_passed"] == 4
    assert report["all_passed"] is True

    obs = {o["id"]: o for o in report["obligations"]}
    assert obs["Z5a"]["actual"] == "unsat"
    assert obs["Z5b"]["actual"] == "sat"
    assert obs["Z5b"]["optimality_gt_0_5_at_adv_0"] == "unsat"
    assert obs["Z5b"]["witness_model"]["tv"] == 0.5
    assert obs["Z5b"]["witness_model"]["hon_acc"] == 0.5
    assert obs["Z5b"]["witness_model"]["adv_acc"] == 0
    assert obs["Z5c"]["actual"] == "sat"
    assert obs["Z5c"]["witness_model"]["q_7of9_indep"] < obs["Z5c"]["witness_model"]["q_2of3_indep"]
    assert obs["Z5c"]["witness_model"]["unauth_acc_7of9_global"] >= 0.9
    assert obs["Z5d"]["actual"] == "unsat+sat"
    assert obs["Z6a"]["actual"] == "sat"
    assert obs["Z6a"]["witness_model"]["accept_fleet"] is True
    assert obs["Z6a"]["witness_model"]["accept_node_0"] is False
    assert obs["Z6a"]["witness_model"]["accept_node_3"] is True
    assert obs["Z6b"]["actual"] == "sat"
    assert obs["Z6b"]["witness_model"]["epoch_0"] == 0
    assert obs["Z6b"]["witness_model"]["epoch_1"] == 1
    assert obs["Z6c"]["actual"] == "unsat"
    assert obs["Z6d"]["actual"] == "sat"
    assert obs["Z6d"]["witness_model"]["node0_locked_pre"] is True
    assert obs["Z6d"]["witness_model"]["conj_nodes_reject_forged"] is True

    muts = {m["id"]: m for m in report["mutations"]}
    for mid in ("M1", "M2", "M3", "M4"):
        assert muts[mid]["flipped_unsat_to_sat"] is True

    sealed = json.loads((V3_EXT_DIR / "results" / "smt_v3_results.json").read_text(encoding="utf-8"))
    assert _strip_runtime_ms(sealed) == _strip_runtime_ms(report)


def test_quantitative_frontier_invariants_and_determinism(tmp_path: Path) -> None:
    script = V3_EXT_DIR / "sim" / "quantitative_frontier.py"
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    r1, r2 = tmp_path / "q1", tmp_path / "q2"
    subprocess.run([sys.executable, str(script), "--out-dir", str(r1)], env=env, check=True)
    subprocess.run([sys.executable, str(script), "--out-dir", str(r2)], env=env, check=True)

    for fname in ("quantitative_frontier_results.json", "fig_pareto_frontier.pdf", "fig_pareto_frontier.png"):
        assert (r1 / fname).read_bytes() == (r2 / fname).read_bytes()

    assert (r1 / "quantitative_frontier_results.json").read_bytes() == (
        V3_EXT_DIR / "results" / "quantitative_frontier_results.json"
    ).read_bytes()
    assert (r1 / "fig_pareto_frontier.pdf").read_bytes() == (
        V3_EXT_DIR / "figures" / "fig_pareto_frontier.pdf"
    ).read_bytes()
    assert (r1 / "fig_pareto_frontier.png").read_bytes() == (
        V3_EXT_DIR / "figures" / "fig_pareto_frontier.png"
    ).read_bytes()

    data = json.loads((r1 / "quantitative_frontier_results.json").read_text(encoding="utf-8"))
    assert data["all_theorem5_bounds_satisfied"] is True
    assert data["tv_zero_recovers_collapse_wall"] is True
    assert data["p01_snapshot"]["indep_7of9_compromise"] < data["p01_snapshot"]["indep_2of3_compromise"]
    assert data["p01_snapshot"]["global_break_7of9"] == 0.1


def test_async_fleet_sim_invariants_and_determinism(tmp_path: Path) -> None:
    script = V3_EXT_DIR / "sim" / "async_fleet_sim.py"
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    r1, r2 = tmp_path / "f1", tmp_path / "f2"
    subprocess.run([sys.executable, str(script), "--out-dir", str(r1)], env=env, check=True)
    subprocess.run([sys.executable, str(script), "--out-dir", str(r2)], env=env, check=True)

    for fname in ("async_fleet_results.json", "fig_fleet_cutover_timeline.pdf", "fig_fleet_cutover_timeline.png"):
        assert (r1 / fname).read_bytes() == (r2 / fname).read_bytes()

    assert (r1 / "async_fleet_results.json").read_bytes() == (
        V3_EXT_DIR / "results" / "async_fleet_results.json"
    ).read_bytes()
    assert (r1 / "fig_fleet_cutover_timeline.pdf").read_bytes() == (
        V3_EXT_DIR / "figures" / "fig_fleet_cutover_timeline.pdf"
    ).read_bytes()
    assert (r1 / "fig_fleet_cutover_timeline.png").read_bytes() == (
        V3_EXT_DIR / "figures" / "fig_fleet_cutover_timeline.png"
    ).read_bytes()

    data = json.loads((r1 / "async_fleet_results.json").read_text(encoding="utf-8"))
    assert data["run_count"] == 10
    assert data["total_oracle_violations"] == 0

    by_name = {r["name"]: r for r in data["runs"]}
    # Verify Theorem 7 audit window discrepancy: majority quorum window closes earlier than max t_retire
    assert by_name["N5_naive_rolling_majority_3of5"]["quorum_retire_window_end"] == 16
    assert by_name["N5_naive_rolling_singleton"]["max_node_t_retire"] == 22
    assert by_name["N10_naive_rolling_majority_6of10"]["quorum_retire_window_end"] == 16
    assert by_name["N10_naive_rolling_singleton"]["max_node_t_retire"] == 24
    assert by_name["N5_naive_rolling_singleton"]["split_brain_ticks"] > 0

    # Verify Theorem 8 3-phase barrier Order A and mid-Phase 2 survival
    for name in (
        "N5_three_phase_barrier_orderA",
        "N5_three_phase_break_mid_phase2",
        "N10_three_phase_barrier_orderA",
        "N10_three_phase_break_mid_phase2",
    ):
        assert by_name[name]["unsafe_forged_accepts"] == 0
        assert by_name[name]["split_brain_ticks"] == 0
        assert by_name[name]["partial_locked_nodes"] == 0
        assert by_name[name]["retired_nodes"] == by_name[name]["n_nodes"]

    # Verify mid-Phase 1 partial dead-epoch lock on Pre stragglers
    assert by_name["N5_three_phase_break_mid_phase1"]["unsafe_forged_accepts"] == 0
    assert by_name["N5_three_phase_break_mid_phase1"]["partial_locked_nodes"] == 2
    assert by_name["N10_three_phase_break_mid_phase1"]["unsafe_forged_accepts"] == 0
    assert by_name["N10_three_phase_break_mid_phase1"]["partial_locked_nodes"] == 4


def test_live_crypto_harness_and_determinism(tmp_path: Path) -> None:
    harness_dir = V3_EXT_DIR / "harness"
    cargo_target = tmp_path / "cargo_target"
    env = {**os.environ, "CARGO_TARGET_DIR": str(cargo_target)}
    subprocess.run(["cargo", "test", "--offline"], cwd=str(harness_dir), env=env, check=True)

    out_json = tmp_path / "live_harness_results.json"
    subprocess.run(
        ["cargo", "run", "--offline", "--", "--out", str(out_json)],
        cwd=str(harness_dir),
        env=env,
        check=True,
    )
    sealed_path = V3_EXT_DIR / "results" / "live_harness_results.json"
    assert out_json.read_bytes() == sealed_path.read_bytes()

    data = json.loads(out_json.read_text(encoding="utf-8"))
    assert data["kat_verification"]["rfc8032_ed25519_test1_passed"] is True
    assert data["kat_verification"]["fips204_mldsa65_cctv100_passed"] is True
    assert data["key_material"]["mldsa65_pk_bytes"] == 1952
    assert data["key_material"]["mldsa65_sig_bytes"] == 3309
    assert data["byte_identical_collapse_proof"]["byte_for_byte_identical"] is True
    assert data["byte_identical_collapse_proof"]["mldsa65_registrar_separates_conjunctive"] is True
    assert data["rolling_cutover_live_trace"]["naive_rolling_1of5_fleet_accepts"] is True
    assert data["rolling_cutover_live_trace"]["phase2_barrier_fleet_accepts"] is False
    assert len(data["scenario_verdicts"]) == 13


def _assert_tree_matches_manifest_and_zero_leaks(tree_root: Path, strict_no_extra: bool) -> None:
    manifest_path = tree_root / "SHA256SUMS"
    assert manifest_path.exists(), "SHA256SUMS missing"
    expected = _parse_sha256_manifest(manifest_path)
    assert len(expected) > 0

    actual_files = {}
    for path in sorted(tree_root.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(tree_root).as_posix()
        if rel == "SHA256SUMS":
            continue
        if not strict_no_extra:
            if any(part in {"__pycache__", ".pytest_cache", "target"} for part in path.parts):
                continue
        actual_files[rel] = hashlib.sha256(path.read_bytes()).hexdigest()

        # Zero local-path leak check on every file
        text = path.read_bytes().decode("utf-8", errors="ignore")
        for pat in LOCAL_PATH_PATTERNS:
            m = pat.search(text)
            assert m is None, f"Local path leak {m.group(0)!r} found in {rel}"

    missing = sorted(set(expected.keys()) - set(actual_files.keys()))
    extra = sorted(set(actual_files.keys()) - set(expected.keys()))
    assert not missing, f"Missing hashed files: {missing}"
    assert not extra, f"Extra unhashed files: {extra}"
    mismatched = [rel for rel, h in expected.items() if actual_files[rel] != h]
    assert not mismatched, f"Checksum mismatches: {mismatched}"


def test_clean_room_zip_manifest_and_zero_leaks(tmp_path: Path) -> None:
    _assert_tree_matches_manifest_and_zero_leaks(ROOT, strict_no_extra=False)

    env_zip = os.environ.get("CW_V3_ZIP")
    zip_path = Path(env_zip) if env_zip else ROOT.parent / "collapse-wall-v3-qualification.zip"
    assert zip_path.exists(), f"Expected sealed ZIP archive at {zip_path}"

    extract_dir = tmp_path / "clean_extract"
    with zipfile.ZipFile(zip_path, "r") as zf:
        zf.extractall(extract_dir)

    extracted_root = extract_dir / "collapse-wall-v3-qualification"
    assert extracted_root.is_dir(), "ZIP must extract top-level collapse-wall-v3-qualification/ directory"
    _assert_tree_matches_manifest_and_zero_leaks(extracted_root, strict_no_extra=True)
